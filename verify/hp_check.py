#!/usr/bin/env python3
"""60-digit mpmath independent verification for:
Sharp Thresholds, Spectral Phase Transitions, and Multi-Subspace Collapse
for Dual and Primal L_p-Moment Affine Quermassintegral Inequalities.
"""

import sys
import mpmath as mp
import sympy as sp

mp.mp.dps = 60


def poch_mp(x, m: int):
    r = mp.mpf(1)
    for j in range(m):
        r *= x + j
    return r


def mu_mp(n: int, k: int, m: int):
    if k == n:
        return mp.mpf(0)
    return (
        poch_mp(mp.mpf(n - k) / 2, m)
        * poch_mp(mp.mpf(1) / 2, m)
        / (poch_mp(mp.mpf(k) / 2, m) * poch_mp(mp.mpf(n - 1) / 2, m))
    )


def gegenbauer_norm_mp(n: int, m: int, x):
    lam = mp.mpf(n - 2) / 2
    return mp.gegenbauer(2 * m, lam, x) / mp.gegenbauer(2 * m, lam, mp.mpf(1))


def check_mu_quadrature() -> None:
    """Verify Pochhammer eigenvalue against direct 60-digit quadrature of P_{2m}^{(n)}."""
    for n in [3, 4, 5, 6, 9]:
        for k in range(2, n):
            for m in [1, 2, 3, 4]:
                num = mp.quad(lambda phi: gegenbauer_norm_mp(n, m, mp.sin(phi)) * (mp.cos(phi) ** (k - 2)), [0, mp.pi / 2])
                den = mp.quad(lambda phi: mp.cos(phi) ** (k - 2), [0, mp.pi / 2])
                val = num / den
                exact = mu_mp(n, k, m)
                err = abs(val - exact)
                assert err < mp.mpf("1e-50"), f"Mismatch n={n},k={k},m={m}: err={err}"
    print("[HP PASS] Direct 60-digit quadrature matches Pochhammer mu_{n,k,2m} (< 1e-50)")


def build_dual_vk_poly_mp(n: int, m: int, t_rat: sp.Rational, k: int):
    """Exact polynomial in r^2 for vol_k(C_t cap S)/kappa_k where rho_t(u) = 1 + t*P_{2m}^{(n)}(u_1)."""
    x = sp.Symbol("x")
    lam = sp.Rational(n - 2, 2)
    P = sp.gegenbauer(2 * m, lam, x) / sp.gegenbauer(2 * m, lam, 1)
    poly = sp.Poly(sp.expand((1 + t_rat * P) ** k), x)
    # E_{S^{k-1}}[w_1^{2j}] = prod_{s=0}^{j-1} (2s+1)/(k + 2s)
    coeffs = []
    for (deg,), c in poly.terms():
        assert deg % 2 == 0
        j = deg // 2
        mom = sp.Rational(1, 1)
        for s in range(j):
            mom *= sp.Rational(2 * s + 1, k + 2 * s)
        val = sp.Rational(c) * mom
        coeffs.append((deg, mp.mpf(int(val.p)) / mp.mpf(int(val.q))))
    return coeffs


def eval_poly_r(coeffs, r):
    s = mp.mpf(0)
    for deg, c in coeffs:
        s += c * (r ** deg)
    return s


def check_dual_strict_convexity(n: int, m: int, t_mp) -> None:
    """Verify polar support function g(theta) = 1/(1 + t*P_{2m}^{(n)}(cos theta)) has g + g'' > 0 and g + cot*g' > 0."""
    def g(th):
        return 1 / (1 + t_mp * gegenbauer_norm_mp(n, m, mp.cos(th)))
    for idx in range(1, 30):
        th = mp.pi * idx / 60
        g0 = g(th)
        gp = mp.diff(g, th, 1)
        gpp = mp.diff(g, th, 2)
        assert g0 > 0 and g0 + gpp > mp.mpf("0.1") and g0 + (mp.cos(th) / mp.sin(th)) * gp > mp.mpf("0.1")


def eval_dual_zonal_60dps(n: int, m: int, t_rat: sp.Rational, k_list, p_mp):
    t_mp = mp.mpf(int(t_rat.p)) / mp.mpf(int(t_rat.q))
    check_dual_strict_convexity(n, m, t_mp)
    out = {}
    for k in k_list:
        coeffs = build_dual_vk_poly_mp(n, m, t_rat, k)
        norm_phi = mp.beta(mp.mpf(k) / 2, mp.mpf(n - k) / 2) / 2
        Ik = mp.quad(
            lambda phi: (eval_poly_r(coeffs, mp.sin(phi)) ** p_mp)
            * (mp.sin(phi) ** (k - 1))
            * (mp.cos(phi) ** (n - k - 1)),
            [0, mp.pi / 2],
        ) / norm_phi
        out[k] = Ik ** (mp.mpf(1) / (k * p_mp))
    return out


def check_finite_t_dual_convex_bodies() -> None:
    # 1) Theorem 2 witness: (n=3, b=1, a=2, p=5/2) strictly inside (2, 3)
    res1 = eval_dual_zonal_60dps(3, 2, sp.Rational(1, 1000), [1, 2], mp.mpf(5) / 2)
    assert res1[2] < res1[1]
    print(f"[HP PASS] Dual (n=3, b=1, a=2, p=5/2, m=2, t=1e-3): M2 - M1 = {mp.nstr(res1[2] - res1[1], 12)} < 0")

    # 2) Theorem 2 witness: (n=4, b=1, a=3, p=7/2) strictly inside (3, 4)
    res2 = eval_dual_zonal_60dps(4, 2, sp.Rational(1, 1000), [1, 3], mp.mpf(7) / 2)
    assert res2[3] < res2[1]
    print(f"[HP PASS] Dual (n=4, b=1, a=3, p=7/2, m=2, t=1e-3): M3 - M1 = {mp.nstr(res2[3] - res2[1], 12)} < 0")

    # 3) Theorem 4 witness: interior pair (n=5, b=2, a=3, p=5) with m=2 (p_loc = 203/43 < 5)
    res3 = eval_dual_zonal_60dps(5, 2, sp.Rational(1, 1000), [2, 3], mp.mpf(5))
    assert res3[3] < res3[2]
    print(f"[HP PASS] Dual (n=5, b=2, a=3, p=5, m=2, t=1e-3): M3 - M2 = {mp.nstr(res3[3] - res3[2], 12)} < 0")

    # 4) Theorem 4 degree-transition witness at n=9, (b=2, a=3), p=53/10=5.3:
    #    m=2 gives p_loc = 1969/369 = 5.3360 > 5.3 (M3 > M2),
    #    m=3 gives p_loc = 4433/849 = 5.2214 < 5.3 (M3 < M2)!
    res4_m2 = eval_dual_zonal_60dps(9, 2, sp.Rational(1, 1000), [2, 3], mp.mpf(53) / 10)
    res4_m3 = eval_dual_zonal_60dps(9, 3, sp.Rational(1, 10000), [2, 3], mp.mpf(53) / 10)
    assert res4_m2[3] > res4_m2[2]
    assert res4_m3[3] < res4_m3[2]
    print(f"[HP PASS] Dual degree transition n=9, (2,3), p=5.3: m=2 -> {mp.nstr(res4_m2[3]-res4_m2[2], 10)} > 0, m=3 -> {mp.nstr(res4_m3[3]-res4_m3[2], 10)} < 0")


def check_finite_t_primal_convex_bodies() -> None:
    def eval_primal_b1_a2(n: int, t_rat: sp.Rational, q_mp):
        r_sym = sp.Symbol("r")
        lam = sp.Rational(n - 2, 2)
        P4 = sp.gegenbauer(4, lam, r_sym) / sp.gegenbauer(4, lam, 1)
        h = 1 + t_rat * P4
        hp = sp.diff(h, r_sym)

        # Verify strict convexity of K_t along meridian:
        t_mp = mp.mpf(int(t_rat.p)) / mp.mpf(int(t_rat.q))
        g_fn = lambda s: 1 + t_mp * gegenbauer_norm_mp(n, 2, mp.cos(s))
        for idx in range(1, 30):
            th = mp.pi * idx / 60
            assert g_fn(th) + mp.diff(g_fn, th, 2) > mp.mpf("0.1")
            assert g_fn(th) + (mp.cos(th) / mp.sin(th)) * mp.diff(g_fn, th, 1) > mp.mpf("0.1")

        # Exact polynomial for v2(r) = (2/pi) int_0^{pi/2} (h(r c)^2 - r^2 s^2 hp(r c)^2) dth:
        def E_c2k(jj: int):
            res = sp.Rational(1, 1)
            for j in range(1, jj + 1):
                res *= sp.Rational(2 * j - 1, 2 * j)
            return res

        v2_expr = sp.Integer(0)
        for (deg,), c in sp.Poly(sp.expand(h ** 2), r_sym).terms():
            v2_expr += c * r_sym ** deg * E_c2k(deg // 2)
        for (deg,), c in sp.Poly(sp.expand(hp ** 2), r_sym).terms():
            mm = deg // 2
            v2_expr -= c * r_sym ** (deg + 2) * (E_c2k(mm) - E_c2k(mm + 1))

        c_v1 = [(deg, mp.mpf(int(sp.Rational(c).p)) / mp.mpf(int(sp.Rational(c).q))) for (deg,), c in sp.Poly(sp.expand(h), r_sym).terms()]
        c_v2 = [(deg, mp.mpf(int(sp.Rational(c).p)) / mp.mpf(int(sp.Rational(c).q))) for (deg,), c in sp.Poly(sp.expand(v2_expr), r_sym).terms()]

        norm1 = mp.beta(mp.mpf("0.5"), mp.mpf(n - 1) / 2) / 2
        I1 = mp.quad(lambda phi: (eval_poly_r(c_v1, mp.sin(phi)) ** (-q_mp)) * (mp.cos(phi) ** (n - 2)), [0, mp.pi / 2]) / norm1
        I2 = (n - 2) * mp.quad(
            lambda phi: (eval_poly_r(c_v2, mp.sin(phi)) ** (-q_mp)) * mp.sin(phi) * (mp.cos(phi) ** (n - 3)),
            [0, mp.pi / 2],
        )
        return I1 ** (mp.mpf(-1) / q_mp), I2 ** (mp.mpf(-1) / (2 * q_mp)), I1, I2

    # 1) Theorem 5 witness: n=11, (b=1, a=2), p = -21/2 = -10.5 (strictly inside (-11, -611/61))
    M1, M2, _, _ = eval_primal_b1_a2(11, sp.Rational(1, 1000), mp.mpf(21) / 2)
    assert M2 > M1
    print(f"[HP PASS] Primal (n=11, b=1, a=2, p=-21/2, m=2, t=1e-3): M2 - M1 = {mp.nstr(M2 - M1, 12)} > 0")

    # 2) Theorem 5 boundary n=10: verify (1/2)log I2 - log I1 = (46621/12649824) t^4 + O(t^5)
    t_rat = sp.Rational(1, 10000)
    _, _, I1_10, I2_10 = eval_primal_b1_a2(10, t_rat, mp.mpf(10))
    val_10 = mp.mpf("0.5") * mp.log(I2_10) - mp.log(I1_10)
    exact_c4 = mp.mpf(46621) / mp.mpf(12649824)
    rel_err = abs(val_10 / (mp.mpf("1e-4") ** 4) - exact_c4) / exact_c4
    assert val_10 > 0 and rel_err < mp.mpf("1e-3")
    print(f"[HP PASS] Primal n=10 quartic stability: val/t^4 = {mp.nstr(val_10 / (mp.mpf('1e-4')**4), 12)} vs exact {mp.nstr(exact_c4, 12)}")


def check_star_body_n4_60digits() -> None:
    eps = mp.mpf(1) / 50
    L = mp.mpf(50)
    lb2_exact = 2 * L * (L - mp.atan(L)) / (L ** 2 + 1)
    ub3_exact = 2 + 16 * eps / (1 + eps ** 2) + 24 * (eps ** 2) * mp.log(L) / (1 - eps ** 4)
    lb2_rat = mp.mpf(4840) / 2501
    ub3_rat = mp.mpf(4913066) / 2083333
    assert lb2_exact > lb2_rat
    assert ub3_exact < ub3_rat
    assert ub3_exact ** 2 < ub3_rat ** 2 < lb2_rat ** 3 < lb2_exact ** 3
    ratio_ub = (ub3_exact ** (mp.mpf(1) / 12)) / (lb2_exact ** (mp.mpf(1) / 8))
    assert ratio_ub < mp.mpf("0.99")
    print(f"[HP PASS] Theorem 3 n=4, eps=1/50: certified M3/M2 <= {mp.nstr(ratio_ub, 15)} < 1 (limit 2^(-1/24) = {mp.nstr(mp.mpf(2)**(-mp.mpf(1)/24), 15)})")


def main() -> int:
    check_mu_quadrature()
    check_finite_t_dual_convex_bodies()
    check_finite_t_primal_convex_bodies()
    check_star_body_n4_60digits()
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
