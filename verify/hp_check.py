"""60-digit arbitrary-precision mpmath verifier for dual and primal Lp-moment
affine quermassintegral inequalities (including critical-boundary cubic refutations)."""

import mpmath as mp
import sympy as sp

mp.mp.dps = 60


def poch_mp(x, m):
    r = mp.mpf(1)
    for j in range(m):
        r *= x + j
    return r


def mu_mp(n, k, m):
    return (
        poch_mp(mp.mpf(n - k) / 2, m)
        * poch_mp(mp.mpf(1) / 2, m)
        / (poch_mp(mp.mpf(k) / 2, m) * poch_mp(mp.mpf(n - 1) / 2, m))
    )


def P_norm_sym(n, deg, x):
    lam = sp.Rational(n - 2, 2)
    poly = sp.gegenbauer(deg, lam, x)
    return sp.expand(poly / poly.subs(x, 1))


def verify_radon_quadrature():
    x = sp.Symbol("x")
    for (n, k, m) in [(3, 2, 2), (4, 2, 3), (5, 3, 2), (9, 2, 3), (9, 3, 3), (11, 2, 2)]:
        poly = P_norm_sym(n, 2 * m, x)
        coeffs = {deg: mp.mpf(c.p) / mp.mpf(c.q) for (deg,), c in sp.Poly(poly, x).terms()}
        def f_num(th):
            ct = mp.cos(th)
            val = sum(c * (ct**d) for d, c in coeffs.items())
            return val * (mp.sin(th) ** (k - 2))

        def f_den(th):
            return mp.sin(th) ** (k - 2)

        q_val = mp.quad(f_num, [0, mp.pi]) / mp.quad(f_den, [0, mp.pi])
        exact = mu_mp(n, k, m)
        assert abs(q_val - exact) < mp.mpf("1e-50"), f"Mismatch at {(n, k, m)}"
    print("[HP PASS] Direct 60-digit quadrature matches Pochhammer mu_{n,k,2m} (< 1e-50)")


def eval_M_dual(n, k, p_rat, deg, t_rat):
    r, w = sp.symbols("r w")
    Pm = P_norm_sym(n, deg, r)
    expr = sp.expand((1 + t_rat * Pm.subs(r, r * w)) ** k)

    def Ew(j):
        v = sp.Rational(1, 1)
        for s in range(j):
            v *= sp.Rational(1 + 2 * s, k + 2 * s)
        return v

    vk = sp.Integer(0)
    for (d,), c in sp.Poly(expr, w).terms():
        if d % 2 == 0:
            vk += c * Ew(d // 2)
    mp_coeffs = {d // 2: mp.mpf(c.p) / mp.mpf(c.q) for (d,), c in sp.Poly(sp.expand(vk), r).terms()}
    p_mp = mp.mpf(p_rat.p) / mp.mpf(p_rat.q)
    a_b = mp.mpf(k) / 2
    b_b = mp.mpf(n - k) / 2
    Bnorm = mp.beta(a_b, b_b)

    def integrand(u):
        val = sum(c * (u**j) for j, c in mp_coeffs.items())
        return (val**p_mp) * (u ** (a_b - 1)) * ((1 - u) ** (b_b - 1)) / Bnorm

    I_k = mp.quad(integrand, [0, 1])
    return I_k ** (1 / (k * p_mp))


def eval_M_primal(n, k, q_rat, h_expr_r):
    r, x = sp.symbols("r x")
    if k == 1:
        vk = sp.expand(h_expr_r)
    elif k == 2:
        dh = sp.diff(h_expr_r, r)

        def ac(j):
            v = sp.Rational(1, 1)
            for m_i in range(1, j + 1):
                v *= sp.Rational(2 * m_i - 1, 2 * m_i)
            return v

        vk = sp.Integer(0)
        for (d,), c in sp.Poly(sp.expand(h_expr_r**2), r).terms():
            vk += c * r**d * ac(d // 2)
        for (d,), c in sp.Poly(sp.expand(dh**2), r).terms():
            vk -= c * r ** (d + 2) * (ac(d // 2) - ac(d // 2 + 1))
    elif k == 3:
        H3 = h_expr_r.subs(r, r * x)
        Hx = sp.diff(H3, x)
        Hxx = sp.diff(H3, x, 2)
        R1 = H3 + (1 - x**2) * Hxx - x * Hx
        R2 = H3 - x * Hx
        vk = sp.Integer(0)
        for (d,), c in sp.Poly(sp.expand(H3 * R1 * R2), x).terms():
            if d % 2 == 0:
                vk += c * sp.Rational(1, d + 1)
    else:
        raise ValueError(k)

    mp_coeffs = {d // 2: mp.mpf(c.p) / mp.mpf(c.q) for (d,), c in sp.Poly(sp.expand(vk), r).terms()}
    q_mp = mp.mpf(q_rat.p) / mp.mpf(q_rat.q)
    a_b = mp.mpf(k) / 2
    b_b = mp.mpf(n - k) / 2
    Bnorm = mp.beta(a_b, b_b)

    def integrand(u):
        val = sum(c * (u**j) for j, c in mp_coeffs.items())
        return (val ** (-q_mp)) * (u ** (a_b - 1)) * ((1 - u) ** (b_b - 1)) / Bnorm

    I_k = mp.quad(integrand, [0, 1])
    return I_k ** (-1 / (k * q_mp))


def verify_finite_t_bodies():
    r = sp.Symbol("r")
    t3 = sp.Rational(1, 1000)

    for (n, b, a, p_rat, deg, label) in [
        (3, 1, 2, sp.Rational(5, 2), 4, "Dual (n=3, b=1, a=2, p=5/2, m=2, t=1e-3)"),
        (4, 1, 3, sp.Rational(7, 2), 4, "Dual (n=4, b=1, a=3, p=7/2, m=2, t=1e-3)"),
        (5, 2, 3, sp.Rational(5, 1), 4, "Dual (n=5, b=2, a=3, p=5, m=2, t=1e-3)"),
    ]:
        Mb = eval_M_dual(n, b, p_rat, deg, t3)
        Ma = eval_M_dual(n, a, p_rat, deg, t3)
        assert Ma < Mb, f"Failed {label}"
        print(f"[HP PASS] {label}: M{a} - M{b} = {mp.nstr(Ma - Mb, 12)} < 0")

    # Degree transition at n=9, (2,3), p=53/10
    p9 = sp.Rational(53, 10)
    d_m2 = eval_M_dual(9, 3, p9, 4, t3) - eval_M_dual(9, 2, p9, 4, t3)
    d_m3 = eval_M_dual(9, 3, p9, 6, t3) - eval_M_dual(9, 2, p9, 6, t3)
    assert d_m2 > 0 and d_m3 < 0
    print(f"[HP PASS] Dual degree transition n=9, (2,3), p=5.3: m=2 -> {mp.nstr(d_m2, 10)} > 0, m=3 -> {mp.nstr(d_m3, 10)} < 0")

    # Primal interior violation at n=11, (1,2), p=-21/2
    h11 = 1 + t3 * P_norm_sym(11, 4, r)
    M1_11 = eval_M_primal(11, 1, sp.Rational(21, 2), h11)
    M2_11 = eval_M_primal(11, 2, sp.Rational(21, 2), h11)
    assert M2_11 > M1_11
    print(f"[HP PASS] Primal (n=11, b=1, a=2, p=-21/2, m=2, t=1e-3): M2 - M1 = {mp.nstr(M2_11 - M1_11, 12)} > 0")

    # NEW: Critical-boundary cubic refutations at n=13 (1,3), n=18 (2,3), and Dual n=6 (2,4)!
    t4m = sp.Rational(-1, 10000)
    t4p = sp.Rational(1, 10000)

    def int_P4_cube(nv):
        return mp.mpf(1728 * (nv - 2) * (nv + 3)) / mp.mpf(
            (nv - 1) ** 2 * (nv + 1) ** 2 * (nv + 4) * (nv + 6) * (nv + 8) * (nv + 10)
        )

    for (nv, bv, av, coeff_rat, label) in [
        (13, 1, 3, mp.mpf(-4913) / 3432, "Primal critical boundary (n=13, b=1, a=3, p=-13, t=-1e-4)"),
        (18, 2, 3, mp.mpf(-5324) / 3213, "Primal critical boundary (n=18, b=2, a=3, p=-18, t=-1e-4)"),
    ]:
        h_crit = 1 + t4m * P_norm_sym(nv, 4, r)
        Mb = eval_M_primal(nv, bv, sp.Rational(nv, 1), h_crit)
        Ma = eval_M_primal(nv, av, sp.Rational(nv, 1), h_crit)
        dlog = mp.log(Ma) - mp.log(Mb)
        pred = coeff_rat * int_P4_cube(nv) * (mp.mpf("-1e-4") ** 3)
        assert dlog > 0 and abs(dlog / pred - 1) < mp.mpf("1e-3")
        print(f"[HP PASS] {label}: log(M{av}/M{bv}) = {mp.nstr(dlog, 10)} > 0 (ratio={mp.nstr(dlog/pred, 8)})")

    M2_6 = eval_M_dual(6, 2, sp.Rational(6, 1), 4, t4p)
    M4_6 = eval_M_dual(6, 4, sp.Rational(6, 1), 4, t4p)
    dlog6 = mp.log(M4_6) - mp.log(M2_6)
    pred6 = (mp.mpf(-500) / 1701) * int_P4_cube(6) * (mp.mpf("1e-4") ** 3)
    assert dlog6 < 0 and abs(dlog6 / pred6 - 1) < mp.mpf("1e-3")
    print(f"[HP PASS] Dual critical boundary (n=6, b=2, a=4, p=6, t=1e-4): log(M4/M2) = {mp.nstr(dlog6, 10)} < 0 (ratio={mp.nstr(dlog6/pred6, 8)})")

    # Primal n=10 quartic stability (pure P4 AND optimal (s6*, s8*) coupled mode!)
    t10 = sp.Rational(1, 1000)
    h10_pure = 1 + t10 * P_norm_sym(10, 4, r)
    M1_10 = eval_M_primal(10, 1, sp.Rational(10, 1), h10_pure)
    M2_10 = eval_M_primal(10, 2, sp.Rational(10, 1), h10_pure)
    val_pure = -10 * (mp.log(M2_10) - mp.log(M1_10)) / (mp.mpf("1e-3") ** 4)
    exact_pure = mp.mpf(46621) / 12649824
    assert abs(val_pure - exact_pure) < mp.mpf("1e-5")
    print(f"[HP PASS] Primal n=10 pure P4 quartic: {mp.nstr(val_pure, 12)} vs exact {mp.nstr(exact_pure, 12)}")

    h10_opt = (
        1
        + t10 * P_norm_sym(10, 4, r)
        + (t10**2) * (sp.Rational(-208, 363) * P_norm_sym(10, 6, r) + sp.Rational(-93639, 121000) * P_norm_sym(10, 8, r))
    )
    M1_opt = eval_M_primal(10, 1, sp.Rational(10, 1), h10_opt)
    M2_opt = eval_M_primal(10, 2, sp.Rational(10, 1), h10_opt)
    val_opt = -10 * (mp.log(M2_opt) - mp.log(M1_opt)) / (mp.mpf("1e-3") ** 4)
    exact_opt = mp.mpf(9604) / 5490375
    assert val_opt > 0 and abs(val_opt - exact_opt) < mp.mpf("1e-5")
    print(f"[HP PASS] Primal n=10 optimal (s6*,s8*) Schur minimum: {mp.nstr(val_opt, 12)} vs exact {mp.nstr(exact_opt, 12)}")

    # Theorem 3 closed-form certificate at n=4, eps=1/50
    L = mp.mpf(50)
    I2_lb = 2 * L * (L - mp.atan(L)) / (L * L + 1)
    I3_ub = 2 + (16 / L) / (1 + 1 / (L * L)) + 24 * mp.log(L) / (L * L * (1 - 1 / (L**4)))
    ratio_ub = (I3_ub ** (mp.mpf(1) / 12)) / (I2_lb ** (mp.mpf(1) / 8))
    assert ratio_ub < 1
    print(f"[HP PASS] Theorem 3 n=4, eps=1/50: certified M3/M2 <= {mp.nstr(ratio_ub, 15)} < 1")


if __name__ == "__main__":
    verify_radon_quadrature()
    verify_finite_t_bodies()
    print("HP_ALL_PASS")
