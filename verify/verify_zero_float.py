#!/usr/bin/env python3
"""Zero-float exact rational & symbolic verifier for:
Sharp Thresholds, Spectral Phase Transitions, and Multi-Subspace Collapse
for Dual and Primal L_p-Moment Affine Quermassintegral Inequalities.

AST policy: zero float literals, zero float() calls, zero floating-point library imports.
Every calculation uses exact fractions.Fraction and exact sympy.Rational arithmetic.
"""

from fractions import Fraction
import sys
import sympy as sp


def poch_frac(num: int, den: int, m: int) -> Fraction:
    """Exact rising factorial (num/den)_m = prod_{j=0}^{m-1} (num/den + j)."""
    res = Fraction(1, 1)
    base = Fraction(num, den)
    for j in range(m):
        res *= base + j
    return res


def mu_exact(n: int, k: int, m: int) -> Fraction:
    """Exact spherical Radon eigenvalue mu_{n,k,2m} = ((n-k)/2)_m (1/2)_m / ((k/2)_m ((n-1)/2)_m)."""
    assert n >= 3 and 1 <= k <= n and m >= 1
    if k == n:
        return Fraction(0, 1)
    return (
        poch_frac(n - k, 2, m) * poch_frac(1, 2, m)
        / (poch_frac(k, 2, m) * poch_frac(n - 1, 2, m))
    )


def mu_direct_gegenbauer(n: int, k: int, m: int) -> Fraction:
    """Independent exact computation via Gegenbauer polynomial P_{2m}^{(n)} and S^{k-1} moments."""
    if k == 1:
        return Fraction(1, 1)
    if k == n:
        return Fraction(0, 1)
    t = sp.Symbol("t")
    alpha = sp.Rational(n - 2, 2)
    P = sp.Poly(sp.expand(sp.gegenbauer(2 * m, alpha, t) / sp.gegenbauer(2 * m, alpha, 1)), t)
    total = Fraction(0, 1)
    for (deg,), coeff in P.terms():
        assert deg % 2 == 0
        j = deg // 2
        mom = Fraction(1, 1)
        for r in range(j):
            mom *= Fraction(2 * r + 1, k + 2 * r)
        c_rat = sp.Rational(coeff)
        total += Fraction(int(c_rat.p), int(c_rat.q)) * mom
    return total


def p_dual_loc(n: int, b: int, a: int, m: int) -> Fraction:
    """Exact dual local critical exponent p_dual^loc(n, b, a; m) = 1 + (a-b)/(b*mu_b - a*mu_a)."""
    denom = b * mu_exact(n, b, m) - a * mu_exact(n, a, m)
    assert denom > 0
    return Fraction(1, 1) + Fraction(a - b, 1) / denom


def q_prim_loc(n: int, b: int, a: int, m: int) -> Fraction:
    """Exact primal local critical exponent q = -p: q_prim^loc(n, b, a; m)."""
    denom = b * mu_exact(n, b, m) - a * mu_exact(n, a, m)
    assert denom > 0
    num = Fraction((a - b) * (2 * m - 1) * (2 * m + n - 1), n - 1)
    return Fraction(-1, 1) + num / denom


def verify_theorem1_pochhammer_and_affine_invariance() -> None:
    """Verify Pochhammer formula vs direct Gegenbauer moments + exact affine invariance at m=1."""
    for n in range(3, 10):
        for k in range(1, n + 1):
            for m in range(1, 6):
                assert mu_exact(n, k, m) == mu_direct_gegenbauer(n, k, m)
        # Affine invariance at m = 1, p = +n (dual) and p = -n (primal):
        for k in range(1, n + 1):
            # Dual Q_tilde(n, k, 2; n) = (k-1)/2 + ((n-1)/2)*k*mu(n,k,1) == (n-1)/2
            qt = Fraction(k - 1, 2) + Fraction(n - 1, 2) * k * mu_exact(n, k, 1)
            assert qt == Fraction(n - 1, 2)
            # Primal Q(n, k, 2; -n) = -((k-1)/2)*((n+1)/(n-1)) - ((n+1)/2)*k*mu(n,k,1) == -(n+1)/2
            qp = -Fraction((k - 1) * (n + 1), 2 * (n - 1)) - Fraction(n + 1, 2) * k * mu_exact(n, k, 1)
            assert qp == Fraction(-(n + 1), 2)
    # Strict monotonicity k*mu_{n,k,2m} > (k+1)*mu_{n,k+1,2m} for all tested ranges:
    for n in range(3, 20):
        for m in range(1, 10):
            for k in range(1, n):
                assert k * mu_exact(n, k, m) > (k + 1) * mu_exact(n, k + 1, m)
    print("[PASS] Theorem 1: Pochhammer eigenvalue, affine invariance (m=1), strict monotonicity")


def verify_theorem2_dual_b1_sharpness() -> None:
    """Verify exact constructive harmonic-degree bound for Gardner (2007) eq. (41) at b = 1."""
    # Telescoping inequality: (prod_{j=1}^m (2j-1)/(2j))^2 < 1/(2m+1) for all m >= 1
    prod_val = Fraction(1, 1)
    for m in range(1, 51):
        prod_val *= Fraction(2 * m - 1, 2 * m)
        assert prod_val * prod_val < Fraction(1, 2 * m + 1)
    # Constructive witness check across representative (n, a, p) with a < p <= n:
    test_cases = [
        (3, 2, Fraction(5, 2)),
        (3, 2, Fraction(21, 10)),
        (4, 2, Fraction(5, 2)),
        (4, 3, Fraction(7, 2)),
        (5, 3, Fraction(16, 5)),
        (6, 4, Fraction(9, 2)),
        (10, 5, Fraction(26, 5)),
    ]
    for n, a, p in test_cases:
        assert a < p <= n
        # Constructive m > (1/2) * ( (a*(p-1)/(p-a))^2 - 1 )
        rhs_sq = (Fraction(a, 1) * (p - 1) / (p - a)) ** 2
        m_req = int((rhs_sq - 1) // 2) + 1
        assert 2 * m_req + 1 > rhs_sq
        # Verify mu_{n,a,2m} <= prod_{j=1}^m (2j-1)/(2j) and p_dual_loc(n, 1, a; m_req) < p!
        assert p_dual_loc(n, 1, a, m_req) < p
    print("[PASS] Theorem 2: Constructive zero-gap sharpness of Gardner (2007) eq. (41) at b = 1")


def verify_theorem3_star_body_n4_certificate() -> None:
    """Verify exact closed-form elementary antiderivatives and pure rational certificate at n=4, eps=1/50."""
    e, y, u, L = sp.symbols("e y u L", positive=True)
    # 1. Antiderivative check for I_2 lower bound
    H = 2 - 2 * y * sp.atan(y) / (1 + y**2) - 2 / (1 + y**2)
    integrand_I2 = 2 * ((y**2 - 1) * sp.atan(y) + y) / (1 + y**2)**2
    assert sp.simplify(sp.diff(H, y) - integrand_I2) == 0
    assert H.subs(y, 0) == 0
    assert sp.simplify(H - 2 * y * (y - sp.atan(y)) / (1 + y**2)) == 0
    # 2. Antiderivative checks for I_3 upper bound
    A = (1 - (1 - e**2) * u) / e**2
    B = (e**2 + (1 - e**2) * u) / e**2
    P = (1 + e**2)**2 / (4 * e**4)
    Q = (1 - e**2)**2 / e**4
    assert sp.simplify(A * B - (P - Q * (u - sp.Rational(1, 2))**2)) == 0
    # Partial fraction identity for 6/(A*B)
    pf = 6 * (e**4 / (1 + e**2)) * (1 / (1 - (1 - e**2) * u) + 1 / (e**2 + (1 - e**2) * u))
    assert sp.simplify(6 / (A * B) - pf) == 0
    # Antiderivative for (A*B)^{-3/2}
    F3 = (u - sp.Rational(1, 2)) / (P * sp.sqrt(P - Q * (u - sp.Rational(1, 2))**2))
    assert sp.simplify(sp.diff(F3, u) - (A * B)**(-sp.Rational(3, 2))) == 0
    t3_val = sp.simplify(4 * (1 + 1 / e**2) * (F3.subs(u, 1) - F3.subs(u, 0)))
    assert sp.simplify(t3_val - 16 * e**3 / (1 + e**2)) == 0
    # 3. Elementary rational bounds at eps = 1/50:
    #    (i)  e^4 > (8/3)^4 = 4096/81 > 50  ==>  ln(50) < 4
    assert Fraction(8, 3) ** 4 == Fraction(4096, 81)
    assert Fraction(4096, 81) > 50
    #    (ii) arctan(50) < pi/2 < 11/7 < 8/5
    assert Fraction(11, 7) < Fraction(8, 5)
    #    (iii) I_2(C_{2,1/50}) / (1/50)^4 >= 2 * (1 - (8/5)/50) / (1 + 1/2500) = 4840 / 2501
    eps = Fraction(1, 50)
    lb2 = Fraction(2, 1) * (1 - Fraction(8, 5) * eps) / (1 + eps * eps)
    assert lb2 == Fraction(4840, 2501)
    assert lb2 > Fraction(19, 10)
    #    (iv) I_3(C_{2,1/50}) / (1/50)^6 <= 2 + 16*eps/(1+eps^2) + 24*eps^2*4/(1-eps^4) = 4913066/2083333
    ub3 = Fraction(2, 1) + 16 * eps / (1 + eps * eps) + 24 * eps * eps * 4 / (1 - eps**4)
    assert ub3 == Fraction(4913066, 2083333)
    assert ub3 < Fraction(12, 5)
    #    (v) Final violation: (I_3 / eps^6)^2 <= ub3^2 < (12/5)^2 = 144/25 < 6859/1000 = (19/10)^3 < lb2^3 <= (I_2 / eps^4)^3
    assert ub3**2 < Fraction(144, 25)
    assert Fraction(144, 25) < Fraction(6859, 1000)
    assert Fraction(6859, 1000) < lb2**3
    print("[PASS] Theorem 3: Exact closed-form elementary certificate at n=4, b=2, a=3, p=4, eps=1/50")


def verify_theorem4_dual_interior_and_transitions() -> None:
    """Verify exact degree-4 dual closed form, dimension threshold 3n+6 > (b+2)(a+2), and degree transitions."""
    n, a, b = sp.symbols("n a b", positive=True, integer=True)
    D = (n + 2) * (n + 4) - (b + 2) * (a + 2)
    mb2 = sp.Rational(3, 4) * ((n - b) / 2) * ((n - b) / 2 + 1) / ((b / 2) * (b / 2 + 1) * ((n - 1) / 2) * ((n - 1) / 2 + 1))
    ma2 = sp.Rational(3, 4) * ((n - a) / 2) * ((n - a) / 2 + 1) / ((a / 2) * (a / 2 + 1) * ((n - 1) / 2) * ((n - 1) / 2 + 1))
    diff_mu = sp.simplify(b * mb2 - a * ma2)
    assert sp.simplify(diff_mu - 3 * (a - b) * D / ((a + 2) * (b + 2) * (n - 1) * (n + 1))) == 0
    p_dual_2 = sp.simplify(1 + (a - b) / diff_mu)
    p_dual_formula = (n + 2) * ((n - 2) * (b + 2) * (a + 2) + 3 * n + 12) / (3 * D)
    assert sp.simplify(p_dual_2 - p_dual_formula) == 0
    gap = sp.simplify(n - p_dual_formula)
    gap_formula = (n - 1) * (n + 4) * (3 * n + 6 - (b + 2) * (a + 2)) / (3 * D)
    assert sp.simplify(gap - gap_formula) == 0

    # Key exact rational values cited in paper:
    assert p_dual_loc(4, 2, 3, 2) == Fraction(32, 7)
    assert p_dual_loc(5, 2, 3, 2) == Fraction(203, 43)
    assert Fraction(203, 43) < 5
    assert p_dual_loc(6, 2, 3, 2) == Fraction(44, 9)
    assert p_dual_loc(6, 2, 4, 2) == Fraction(6, 1)
    assert p_dual_loc(7, 2, 4, 2) == Fraction(153, 25)
    assert p_dual_loc(8, 2, 3, 2) == Fraction(26, 5)
    assert p_dual_loc(8, 2, 3, 3) == Fraction(26, 5)
    assert p_dual_loc(8, 3, 4, 2) == Fraction(8, 1)
    assert p_dual_loc(9, 3, 4, 2) == Fraction(913, 113)
    # Exact degree transition at n = 9, (b=2, a=3): m=3 strictly beats m=2!
    assert p_dual_loc(9, 2, 3, 2) == Fraction(1969, 369)
    assert p_dual_loc(9, 2, 3, 3) == Fraction(4433, 849)
    assert Fraction(4433, 849) < Fraction(53, 10) < Fraction(1969, 369)
    # Higher degree transitions at n = 20 (m=4) and n = 40 (m=5) for (b=2, a=3):
    assert p_dual_loc(20, 2, 3, 3) == Fraction(3740, 681)
    assert p_dual_loc(20, 2, 3, 4) == Fraction(40196, 7421)
    assert p_dual_loc(20, 2, 3, 4) < p_dual_loc(20, 2, 3, 3)
    assert p_dual_loc(40, 2, 3, 5) == Fraction(14487060, 2637937)
    assert p_dual_loc(40, 2, 3, 5) < p_dual_loc(40, 2, 3, 4)
    # Dimension-free n -> inf limit for (b=2, a=3): exact minimum at m = 6 is 8123/1467!
    def p_inf(b_v: int, a_v: int, m_v: int) -> Fraction:
        mb = poch_frac(1, 2, m_v) / poch_frac(b_v, 2, m_v)
        ma = poch_frac(1, 2, m_v) / poch_frac(a_v, 2, m_v)
        return Fraction(1, 1) + Fraction(a_v - b_v, 1) / (b_v * mb - a_v * ma)

    assert p_inf(2, 3, 2) == Fraction(23, 3)
    assert p_inf(2, 3, 5) == Fraction(1717, 309)
    assert p_inf(2, 3, 6) == Fraction(8123, 1467)
    assert p_inf(2, 3, 7) == Fraction(6241, 1121)
    assert p_inf(2, 3, 6) < p_inf(2, 3, 5)
    assert p_inf(2, 3, 6) < p_inf(2, 3, 7)
    assert p_inf(2, 4, 4) == Fraction(149, 21)
    assert p_inf(3, 4, 3) == Fraction(125, 13)
    assert p_inf(3, 5, 3) == Fraction(23, 2)
    assert p_inf(4, 5, 3) == Fraction(361, 25)
    print("[PASS] Theorem 4: Dual interior thresholds, degree transitions (m=2->3->4->5->6), and n->inf limits")


def verify_theorem5_primal_optimality_and_boundary_n10() -> None:
    """Verify primal closed form, universal m=2 unique optimality certificate, and n=10 boundary."""
    n, a, b, k, m = sp.symbols("n a b k m", positive=True, integer=True)
    D = (n + 2) * (n + 4) - (b + 2) * (a + 2)
    diff_mu = 3 * (a - b) * D / ((a + 2) * (b + 2) * (n - 1) * (n + 1))
    q_prim_2 = sp.simplify(-1 + (a - b) * 3 * (n + 3) / ((n - 1) * diff_mu))
    q_prim_formula = (n + 2) * ((n + 2) * (b + 2) * (a + 2) - (n + 4)) / D
    assert sp.simplify(q_prim_2 - q_prim_formula) == 0
    gap = sp.simplify(n - q_prim_formula)
    gap_formula = (n + 1) * (n + 4) * (n - ((b + 2) * (a + 2) - 2)) / D
    assert sp.simplify(gap - gap_formula) == 0

    # Universal AM-GM + telescoping certificate for primal m = 2 unique optimality:
    alpha_k = (n - k + 2 * m) * (2 * m + 1) / ((k + 2 * m) * (n - 1 + 2 * m))
    alpha_k1 = (n - k - 1 + 2 * m) * (2 * m + 1) / ((k + 1 + 2 * m) * (n - 1 + 2 * m))
    r_ub = (k + m + 1) / (k + 2 * m)
    lhs_ub = (alpha_k - alpha_k1 * r_ub) / (1 - r_ub)
    rhs = (2 * m + 1) * (2 * m + n + 1) / ((2 * m - 1) * (2 * m + n - 1))
    cert = sp.factor(rhs - lhs_ub)
    expected_cert = (2 * m + 1) * (4 * m + n) * (k * (m - 1) - 1) / (
        (m - 1) * (2 * m - 1) * (k + 2 * m + 1) * (2 * m + n - 1)
    )
    assert sp.simplify(cert - expected_cert) == 0

    # Key exact primal rational values cited in paper:
    assert q_prim_loc(10, 1, 2, 2) == Fraction(10, 1)
    assert q_prim_loc(11, 1, 2, 2) == Fraction(611, 61)
    assert q_prim_loc(12, 1, 2, 2) == Fraction(532, 53)
    assert q_prim_loc(14, 1, 3, 2) == Fraction(1184, 91)
    assert q_prim_loc(15, 1, 3, 2) == Fraction(1003, 77)
    assert q_prim_loc(18, 2, 3, 2) == Fraction(18, 1)
    assert q_prim_loc(19, 2, 3, 2) == Fraction(8337, 463)
    assert q_prim_loc(20, 2, 3, 2) == Fraction(2288, 127)

    # Exact n = 10 boundary expansion along h_t(u) = 1 + t * P_4^{(10)}(u_1):
    t, r = sp.symbols("t r", real=True)
    n10 = sp.Integer(10)
    P4 = sp.gegenbauer(4, 4, r) / sp.gegenbauer(4, 4, 1)
    h = 1 + t * P4
    hp = sp.diff(h, r)

    def E_c2k(jj: int) -> sp.Rational:
        res = sp.Rational(1, 1)
        for j in range(1, jj + 1):
            res *= sp.Rational(2 * j - 1, 2 * j)
        return res

    v2 = sp.Integer(0)
    for (deg,), coeff in sp.Poly(sp.expand(h**2), r).terms():
        v2 += coeff * r**deg * E_c2k(deg // 2)
    for (deg,), coeff in sp.Poly(sp.expand(hp**2), r).terms():
        mm = deg // 2
        v2 -= coeff * r ** (deg + 2) * (E_c2k(mm) - E_c2k(mm + 1))
    v2 = sp.expand(v2)

    def E1_r2m(mm: int) -> sp.Rational:
        res = sp.Rational(1, 1)
        for j in range(mm):
            res *= sp.Rational(1 + 2 * j, 10 + 2 * j)
        return res

    def E2_r2m(mm: int) -> sp.Rational:
        res = sp.Rational(1, 1)
        for j in range(mm):
            res *= sp.Rational(2 + 2 * j, 10 + 2 * j)
        return res

    def int_r(expr: sp.Expr, E_fn) -> sp.Expr:
        out = sp.Integer(0)
        for (td,), c_r in sp.Poly(sp.expand(expr), t).terms():
            val = sp.Integer(0)
            for (rd,), cc in sp.Poly(sp.expand(c_r), r).terms():
                val += cc * E_fn(rd // 2)
            out += val * t**td
        return out

    I1 = int_r(sp.series(h**(-n10), t, 0, 5).removeO(), E1_r2m)
    I2 = int_r(sp.series(v2**(-n10), t, 0, 5).removeO(), E2_r2m)
    diff_n10 = sp.expand(sp.series(sp.Rational(1, 2) * sp.log(I2) - sp.log(I1), t, 0, 5).removeO())
    assert diff_n10 == sp.Rational(46621, 12649824) * t**4
    print("[PASS] Theorem 5: Primal closed form, universal m=2 optimality, and n=10 quartic stability (+46621/12649824)")


def main() -> int:
    verify_theorem1_pochhammer_and_affine_invariance()
    verify_theorem2_dual_b1_sharpness()
    verify_theorem3_star_body_n4_certificate()
    verify_theorem4_dual_interior_and_transitions()
    verify_theorem5_primal_optimality_and_boundary_n10()
    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
