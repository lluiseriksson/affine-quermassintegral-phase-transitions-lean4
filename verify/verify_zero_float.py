"""Zero-float exact symbolic and rational verifier for:
'Sharp Thresholds, Spectral Phase Transitions, Cubic Boundary Instability,
and Multi-Subspace Collapse for Dual and Primal Lp-Moment Affine Quermassintegral Inequalities'

Strictly AST-audited: (0 float literals, 0 float() calls, 0 floating-point imports).
"""

import ast
from fractions import Fraction
import pathlib
import sympy as sp


def audit_zero_float_ast(filepath: pathlib.Path) -> tuple[int, int, int]:
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_literals = 0
    float_calls = 0
    bad_imports = 0
    forbidden_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "random", "statistics"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in ("evalf", "N"):
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_modules:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_modules:
                bad_imports += 1
    return (float_literals, float_calls, bad_imports)


def poch(x: Fraction, m: int) -> Fraction:
    res = Fraction(1, 1)
    for j in range(m):
        res *= x + j
    return res


def fact(m: int) -> int:
    res = 1
    for j in range(2, m + 1):
        res *= j
    return res


def mu_exact(n: int, k: int, m: int) -> Fraction:
    return (
        poch(Fraction(n - k, 2), m)
        * poch(Fraction(1, 2), m)
        / (poch(Fraction(k, 2), m) * poch(Fraction(n - 1, 2), m))
    )


def p_dual_loc(n: int, b: int, a: int, m: int) -> Fraction:
    diff = b * mu_exact(n, b, m) - a * mu_exact(n, a, m)
    assert diff > 0
    return Fraction(1, 1) + Fraction(a - b, 1) / diff


def q_prim_loc(n: int, b: int, a: int, m: int) -> Fraction:
    diff = b * mu_exact(n, b, m) - a * mu_exact(n, a, m)
    assert diff > 0
    num = Fraction((a - b) * (2 * m - 1) * (2 * m + n - 1), n - 1)
    return Fraction(-1, 1) + num / diff


def verify_theorem1() -> None:
    for n in range(3, 15):
        for m in range(1, 7):
            assert mu_exact(n, 1, m) == Fraction(1, 1)
            assert mu_exact(n, n, m) == Fraction(0, 1)
            prev = Fraction(1, 1)
            for k in range(2, n + 1):
                cur = k * mu_exact(n, k, m)
                assert cur < prev
                prev = cur
        for k in range(1, n + 1):
            m1 = mu_exact(n, k, 1)
            assert m1 == Fraction(n - k, k * (n - 1))
            q_dual_n = Fraction(k - 1, 2) + Fraction(n - 1, 2) * k * m1
            assert q_dual_n == Fraction(n - 1, 2)
            q_prim_mn = Fraction(-(k - 1) * (n + 1), 2 * (n - 1)) - Fraction(n + 1, 2) * k * m1
            assert q_prim_mn == Fraction(-(n + 1), 2)
    print("[PASS] Theorem 1 & Prop 2.1: Pochhammer eigenvalue, affine invariance (m=1), strict monotonicity")


def verify_theorem2() -> None:
    for n in range(3, 12):
        for a in range(2, n):
            for m in range(1, 15):
                val = mu_exact(n, a, m)
                assert val * val * (2 * m + 1) < 1
            for p_num, p_den in [(2 * a + 1, 2), (n, 1)]:
                p = Fraction(p_num, p_den)
                if not (a < p <= n):
                    continue
                rhs = (Fraction(a, 1) * (p - 1) / (p - a)) ** 2
                m_star = int((rhs - 1) // 2) + 1
                assert Fraction(2 * m_star + 1, 1) > rhs
                assert p_dual_loc(n, 1, a, m_star) < p
    assert p_dual_loc(3, 1, 2, 2) == Fraction(55, 23)
    assert p_dual_loc(4, 1, 3, 2) == Fraction(36, 11)
    print("[PASS] Theorem 2: Constructive zero-gap sharpness of Gardner (2007) eq. (41) at b = 1")


def verify_theorem3() -> None:
    y, u, eps = sp.symbols("y u eps", positive=True)
    F2 = 2 - 2 * y * sp.atan(y) / (1 + y**2) - 2 / (1 + y**2)
    dF2 = sp.simplify(sp.diff(F2, y) - 2 * ((y**2 - 1) * sp.atan(y) + y) / (1 + y**2) ** 2)
    assert dF2 == 0

    A = u + (1 - u) / eps**2
    B = (1 - u) + u / eps**2
    P = (1 + eps**2) ** 2 / (4 * eps**4)
    Q = (1 - eps**2) ** 2 / eps**4
    assert sp.simplify(A * B - (P - Q * (u - sp.Rational(1, 2)) ** 2)) == 0
    F3 = (u - sp.Rational(1, 2)) / (P * sp.sqrt(P - Q * (u - sp.Rational(1, 2)) ** 2))
    assert sp.simplify(sp.diff(F3, u) - (A * B) ** sp.Rational(-3, 2)) == 0
    I_cross_exact = sp.simplify(4 * (1 + eps ** (-2)) * (F3.subs(u, 1) - F3.subs(u, 0)))
    assert sp.simplify(I_cross_exact - 16 * eps**3 / (1 + eps**2)) == 0

    I2_lb = Fraction(2 * 50 * (50 - Fraction(8, 5)), 50 * 50 + 1)
    assert I2_lb == Fraction(4840, 2501)
    assert I2_lb > Fraction(19, 10)
    assert Fraction(8, 3) ** 4 == Fraction(4096, 81) > 50
    I3_ub = Fraction(2, 1) + Fraction(16 * 50, 2501) + Fraction(24 * 4 * 2500, 50**4 - 1)
    assert I3_ub == Fraction(4913066, 2083333)
    assert I3_ub < Fraction(12, 5)
    assert Fraction(12, 5) ** 2 < Fraction(19, 10) ** 3
    print("[PASS] Theorem 3: Exact closed-form elementary certificate at n=4, b=2, a=3, p=4, eps=1/50")


def verify_theorem4() -> None:
    n_s, b_s, a_s, m_s, u_s = sp.symbols("n b a m u")
    D = (n_s + 2) * (n_s + 4) - (b_s + 2) * (a_s + 2)
    p2 = (n_s + 2) * ((n_s - 2) * (b_s + 2) * (a_s + 2) + 3 * n_s + 12) / (3 * D)
    expected_gap = (n_s - 1) * (n_s + 4) * (3 * n_s + 6 - (b_s + 2) * (a_s + 2)) / (3 * D)
    assert sp.cancel((n_s - p2) - expected_gap) == 0

    for (nv, bv, av, exp_mstars, exp_p) in [
        (5, 2, 3, [2], Fraction(203, 43)),
        (8, 2, 3, [2, 3], Fraction(26, 5)),
        (9, 2, 3, [3], Fraction(4433, 849)),
        (20, 2, 3, [4], Fraction(40196, 7421)),
        (40, 2, 3, [5], Fraction(14487060, 2637937)),
    ]:
        m0 = exp_mstars[0]
        diff_best = bv * mu_exact(nv, bv, m0) - av * mu_exact(nv, av, m0)
        rhs_sq = (Fraction(bv, 1) / diff_best) ** 2
        M_cut = int(rhs_sq) // 2 + 1
        assert Fraction(2 * M_cut + 1, 1) > rhs_sq
        vals = {m: p_dual_loc(nv, bv, av, m) for m in range(2, M_cut + 1)}
        best_p = min(vals.values())
        attainers = [m for m, v in vals.items() if v == best_p]
        assert attainers == exp_mstars
        assert best_p == exp_p

    assert p_dual_loc(9, 2, 3, 2) == Fraction(1969, 369)
    assert p_dual_loc(9, 2, 3, 3) < Fraction(53, 10) < p_dual_loc(9, 2, 3, 2)
    assert p_dual_loc(20, 2, 3, 3) == Fraction(3740, 681)

    def c_m(m: int) -> Fraction:
        return poch(Fraction(1, 2), m) / fact(m)

    def delta_inf(b: int, a: int, m: int) -> Fraction:
        return (
            Fraction(b, 1) * poch(Fraction(1, 2), m) / poch(Fraction(b, 2), m)
            - Fraction(a, 1) * poch(Fraction(1, 2), m) / poch(Fraction(a, 2), m)
        )

    assert delta_inf(2, 3, 2) == Fraction(3, 20)
    assert delta_inf(2, 3, 3) == Fraction(11, 56)
    assert delta_inf(2, 3, 4) == Fraction(41, 192)
    assert delta_inf(2, 3, 5) == Fraction(309, 1408)
    assert delta_inf(2, 3, 6) == Fraction(1467, 6656)
    assert delta_inf(2, 3, 7) == Fraction(1121, 5120)
    assert Fraction(1, 1) + Fraction(1, 1) / delta_inf(2, 3, 6) == Fraction(8123, 1467)
    assert Fraction(1, 1) + Fraction(1, 1) / delta_inf(2, 3, 2) == Fraction(23, 3)
    assert Fraction(1, 1) + Fraction(1, 1) / delta_inf(2, 3, 7) == Fraction(6241, 1121)
    assert c_m(6) == Fraction(231, 1024) > Fraction(14, 65)
    num_23 = sp.expand((2 * m_s + 1) ** 2 * (2 * m_s + 3) ** 2 - 144 * m_s * (m_s + 1) ** 2)
    assert num_23 == 16 * m_s**4 - 80 * m_s**3 - 200 * m_s**2 - 96 * m_s + 9
    assert sp.expand(num_23.subs(m_s, 7 + u_s)) == 16 * u_s**4 + 368 * u_s**3 + 2824 * u_s**2 + 7296 * u_s + 513

    assert delta_inf(2, 4, 2) == Fraction(1, 4)
    assert delta_inf(2, 4, 3) == Fraction(5, 16)
    assert delta_inf(2, 4, 4) == Fraction(21, 64)
    assert delta_inf(2, 4, 5) == Fraction(21, 64)
    assert delta_inf(2, 4, 6) == Fraction(165, 512)
    assert Fraction(1, 1) + Fraction(2, 1) / delta_inf(2, 4, 4) == Fraction(149, 21)
    assert sp.expand(2 * (m_s - 1) * (m_s + 2) - m_s * (2 * m_s + 1)) == m_s - 4

    assert delta_inf(3, 4, 2) == Fraction(1, 10)
    assert delta_inf(3, 4, 3) == Fraction(13, 112)
    assert delta_inf(3, 4, 4) == Fraction(11, 96)
    assert delta_inf(3, 4, 5) == Fraction(153, 1408)
    assert Fraction(1, 1) + Fraction(1, 1) / delta_inf(3, 4, 3) == Fraction(125, 13)
    for mv in (3, 4, 5):
        assert c_m(mv) < Fraction((mv + 1) * (mv + 2), (2 * mv + 1) * (2 * mv + 3))
    num_34 = sp.expand((m_s + 1) ** 2 * (m_s + 2) ** 2 - (2 * m_s + 1) * (2 * m_s + 3) ** 2)
    assert sp.expand(num_34.subs(m_s, 6 + u_s)) == u_s**4 + 22*u_s**3 + 165*u_s**2 + 450*u_s + 211

    print("[PASS] Theorem 4: Dual interior thresholds, global finite-n optimality, and exact n->inf limits")


def verify_theorem5() -> None:
    n_s, k_s, m_s, b_s, a_s = sp.symbols("n k m b a")
    alpha_k = (n_s - k_s + 2 * m_s) * (2 * m_s + 1) / ((k_s + 2 * m_s) * (n_s - 1 + 2 * m_s))
    alpha_k1 = (n_s - k_s - 1 + 2 * m_s) * (2 * m_s + 1) / ((k_s + 1 + 2 * m_s) * (n_s - 1 + 2 * m_s))
    r_ub = (k_s + m_s + 1) / (k_s + 2 * m_s)
    lhs_ub = (alpha_k - alpha_k1 * r_ub) / (1 - r_ub)
    rhs = (2 * m_s + 1) * (2 * m_s + n_s + 1) / ((2 * m_s - 1) * (2 * m_s + n_s - 1))
    expected = (2 * m_s + 1) * (4 * m_s + n_s) * (k_s * (m_s - 1) - 1) / (
        (m_s - 1) * (2 * m_s - 1) * (k_s + 2 * m_s + 1) * (2 * m_s + n_s - 1)
    )
    assert sp.cancel((rhs - lhs_ub) - expected) == 0

    D = (n_s + 2) * (n_s + 4) - (b_s + 2) * (a_s + 2)
    q2 = (n_s + 2) * ((n_s + 2) * (b_s + 2) * (a_s + 2) - (n_s + 4)) / D
    expected_gap = (n_s + 1) * (n_s + 4) * (n_s - ((b_s + 2) * (a_s + 2) - 2)) / D
    assert sp.cancel((n_s - q2) - expected_gap) == 0

    assert q_prim_loc(10, 1, 2, 2) == Fraction(10, 1)
    assert q_prim_loc(11, 1, 2, 2) == Fraction(611, 61)
    assert q_prim_loc(12, 1, 2, 2) == Fraction(532, 53)
    assert q_prim_loc(14, 1, 3, 2) == Fraction(1184, 91)
    assert q_prim_loc(15, 1, 3, 2) == Fraction(1003, 77)
    assert q_prim_loc(18, 2, 3, 2) == Fraction(18, 1)
    assert q_prim_loc(19, 2, 3, 2) == Fraction(8337, 463)
    print("[PASS] Theorem 5: Primal closed form, universal m=2 optimality, and all-harmonic completeness")


def verify_theorem6() -> None:
    n, k, p, q, b, a, r, x, t = sp.symbols("n k p q b a r x t")
    Q4_coeffs = {0: sp.Integer(3), 2: -6 * (n + 2), 4: (n + 2) * (n + 4)}
    norm = n**2 - 1

    def poly_mul(d1: dict, d2: dict) -> dict:
        out: dict = {}
        for i, c1 in d1.items():
            for j, c2 in d2.items():
                out[i + j] = out.get(i + j, sp.Integer(0)) + c1 * c2
        return {deg: sp.cancel(c) for deg, c in out.items() if c != 0}

    def E_x2j(k_sym, j: int):
        val = sp.Rational(1, 1)
        for s_i in range(j):
            val *= sp.Rational(1 + 2 * s_i, 1) / (k_sym + 2 * s_i)
        return val

    def E_r2j(k_sym, j: int):
        val = sp.Rational(1, 1)
        for s_i in range(j):
            val *= (k_sym + 2 * s_i) / (n + 2 * s_i)
        return val

    def integrate_dict(d: dict, k_sym):
        res = sp.Integer(0)
        for deg, c in d.items():
            assert deg % 2 == 0
            res += c * E_r2j(k_sym, deg // 2)
        return sp.cancel(res)

    Q4_3 = poly_mul(poly_mul(Q4_coeffs, Q4_coeffs), Q4_coeffs)
    int_P4_3 = sp.cancel(integrate_dict(Q4_3, sp.Integer(1)) / norm**3)
    expected_int3 = 1728 * (n - 2) * (n + 3) / (
        (n - 1) ** 2 * (n + 1) ** 2 * (n + 4) * (n + 6) * (n + 8) * (n + 10)
    )
    assert sp.cancel(int_P4_3 - expected_int3) == 0
    assert int_P4_3.subs(n, 10) == sp.Rational(26, 114345)

    Rk_Q4 = {deg: sp.cancel(c * E_x2j(k, deg // 2)) for deg, c in Q4_coeffs.items()}
    Rk_Q4_3 = poly_mul(poly_mul(Rk_Q4, Rk_Q4), Rk_Q4)
    tau4 = sp.cancel(integrate_dict(Rk_Q4_3, k) / (norm**3 * int_P4_3))
    expected_tau4 = (
        (n - k)
        * (n - k + 2)
        * (k * (n - k) * (n**2 - 18 * n - 64) + 8 * n**3 + 28 * n**2 - 8 * n - 64)
        / (k**2 * n * (k + 2) ** 2 * (n - 2) * (n - 1) * (n + 1) * (n + 3))
    )
    assert sp.cancel(tau4 - expected_tau4) == 0

    mu4 = 3 * (n - k) * (n - k + 2) / (k * (k + 2) * (n - 1) * (n + 1))
    dual_c3_k = (
        sp.Rational(1, 6) * (k - 1) * (k - 2)
        + sp.Rational(1, 2) * (p - 1) * k * (k - 1) * mu4
        + sp.Rational(1, 6) * (p - 1) * (p - 2) * k**2 * tau4
    )
    diff_dual_pn = (dual_c3_k.subs(k, a) - dual_c3_k.subs(k, b)).subs(p, n)
    n_du = ((b + 2) * (a + 2) - 6) / sp.Integer(3)
    du_crit_lhs = sp.cancel(diff_dual_pn.subs(n, n_du))
    du_crit_rhs = sp.cancel(
        (-(a - 1) * (a - b) * (b - 1) * (n + 4) ** 3 / (54 * n * (n + 1) * (n + 3))).subs(n, n_du)
    )
    assert sp.cancel(du_crit_lhs - du_crit_rhs) == 0
    assert du_crit_lhs.subs({b: 2, a: 4}) == sp.Rational(-500, 1701)
    assert du_crit_lhs.subs({b: 3, a: 4}) == sp.Rational(-8, 33)
    assert du_crit_lhs.subs({b: 4, a: 5}) == sp.Rational(-2048, 5265)

    g = Q4_coeffs[4] * r**4 * x**4 + Q4_coeffs[2] * r**2 * x**2 + Q4_coeffs[0]
    gx = sp.diff(g, x)
    gxx = sp.diff(g, x, 2)
    L1 = sp.expand(g + (1 - x**2) * gxx - x * gx)
    L2 = sp.expand(g - x * gx)

    def to_r_dict_after_x(expr) -> dict:
        out: dict = {}
        for (rx_deg,), c_rx in sp.Poly(expr, r).terms():
            val = sp.Integer(0)
            for (x_deg,), c_x in sp.Poly(c_rx, x).terms():
                if x_deg % 2 == 0:
                    val += c_x * E_x2j(k, x_deg // 2)
            out[rx_deg] = sp.cancel(val)
        return out

    A1_d = to_r_dict_after_x(sp.expand(g + L1 + (k - 2) * L2))
    A2_d = to_r_dict_after_x(sp.expand(g * L1 + (k - 2) * (g + L1) * L2 + (k - 2) * (k - 3) * L2**2 / 2))
    A3_d = to_r_dict_after_x(
        sp.expand(
            (k - 2) * g * L1 * L2
            + (k - 2) * (k - 3) * (g + L1) * L2**2 / 2
            + (k - 2) * (k - 3) * (k - 4) * L2**3 / 6
        )
    )
    EA3_r = sp.cancel(integrate_dict(A3_d, k) / (norm**3 * int_P4_3))
    EA1A2_r = sp.cancel(integrate_dict(poly_mul(A1_d, A2_d), k) / (norm**3 * int_P4_3))
    for deg in set(A1_d) | set(Rk_Q4):
        assert sp.cancel(A1_d.get(deg, 0) - k * Rk_Q4.get(deg, 0)) == 0
    EA1_3_r = k**3 * tau4

    assert sp.cancel(EA3_r - k * (k - 1) * (k - 2) * (7 * n**2 + 45 * n + 74) / (6 * (n - 2) * (n - 1))) == 0
    assert sp.cancel(
        EA1A2_r
        + k * (k - 1) * (k - n) * (k - n - 2) * (7 * n**2 + 45 * n + 74)
        / (2 * (k + 2) * (n - 2) * (n - 1) * (n + 1) * (n + 3))
    ) == 0

    Mk_c3 = (EA3_r - (q + 1) * EA1A2_r + (q + 1) * (q + 2) * EA1_3_r / 6) / k
    n_pr = (b + 2) * (a + 2) - 2
    pr_crit_lhs = sp.cancel((Mk_c3.subs(k, a) - Mk_c3.subs(k, b)).subs(q, n).subs(n, n_pr))
    pr_crit_rhs = sp.cancel(
        (-(a + 1) * (a - b) * (b + 1) * (n - 10) * (n + 4) ** 3 / (6 * n * (n - 2) * (n - 1) * (n + 3))).subs(n, n_pr)
    )
    assert sp.cancel(pr_crit_lhs - pr_crit_rhs) == 0
    assert pr_crit_lhs.subs({b: 1, a: 2}) == 0
    assert pr_crit_lhs.subs({b: 1, a: 3}) == sp.Rational(-4913, 3432)
    assert pr_crit_lhs.subs({b: 1, a: 4}) == sp.Rational(-500, 133)
    assert pr_crit_lhs.subs({b: 2, a: 3}) == sp.Rational(-5324, 3213)

    q_loc_12 = (n + 2) * (11 * n + 20) / (n**2 + 6 * n - 4)
    c3_12_qloc = sp.cancel((Mk_c3.subs(k, 2) - Mk_c3.subs(k, 1)).subs(q, q_loc_12))
    assert sp.cancel(
        c3_12_qloc - (3 * (n - 10) * (n - 8) * (n + 2) ** 2 * (n + 4) / (4 * (n - 1) * (n**2 + 6 * n - 4) ** 2))
    ) == 0

    s2, s6, s8 = sp.symbols("s2 s6 s8")

    def P_norm_10(deg: int):
        poly = sp.gegenbauer(deg, sp.Integer(4), r)
        return sp.expand(poly / poly.subs(r, 1))

    P2_10 = P_norm_10(2)
    P4_10 = P_norm_10(4)
    P6_10 = P_norm_10(6)
    P8_10 = P_norm_10(8)
    h10 = 1 + t * P4_10 + t**2 * (s2 * P2_10 + s6 * P6_10 + s8 * P8_10)
    dh10 = sp.diff(h10, r)

    def trunc_t(expr, max_deg: int = 4):
        res = sp.Integer(0)
        for (deg,), c in sp.Poly(sp.expand(expr), t).terms():
            if deg <= max_deg:
                res += c * t**deg
        return res

    def pow_m10(expr):
        u_expr = sp.expand(expr - 1)
        res = sp.Integer(1)
        up = sp.Integer(1)
        for j in range(1, 5):
            up = trunc_t(up * u_expr, 4)
            res += sp.binomial(-10, j) * up
        return sp.expand(res)

    def log_1p(expr):
        u_expr = sp.expand(expr - 1)
        res = sp.Integer(0)
        up = sp.Integer(1)
        for j in range(1, 5):
            up = trunc_t(up * u_expr, 4)
            res += ((-1) ** (j + 1) * sp.Rational(1, j)) * up
        return sp.expand(res)

    def avg_cos2j(j: int):
        val = sp.Rational(1, 1)
        for m_i in range(1, j + 1):
            val *= sp.Rational(2 * m_i - 1, 2 * m_i)
        return val

    h2_t = trunc_t(h10**2, 4)
    dh2_t = trunc_t(dh10**2, 4)
    v2_10 = sp.Integer(0)
    for (deg,), c in sp.Poly(sp.expand(h2_t), r).terms():
        v2_10 += c * r**deg * avg_cos2j(deg // 2)
    for (deg,), c in sp.Poly(sp.expand(dh2_t), r).terms():
        v2_10 -= c * r ** (deg + 2) * (avg_cos2j(deg // 2) - avg_cos2j(deg // 2 + 1))

    def int_10(expr, kv: int):
        res = sp.Integer(0)
        for (deg,), c in sp.Poly(sp.expand(expr), r).terms():
            val = sp.Rational(1, 1)
            for s_i in range(deg // 2):
                val *= sp.Rational(kv + 2 * s_i, 10 + 2 * s_i)
            res += c * val
        return sp.expand(res)

    I1_10 = int_10(pow_m10(h10), 1)
    I2_10 = int_10(pow_m10(v2_10), 2)
    dlog = sp.expand(sp.Rational(1, 2) * log_1p(I2_10) - log_1p(I1_10))
    pt = sp.Poly(dlog, t)
    assert pt.coeff_monomial(t) == 0
    assert pt.coeff_monomial(t**2) == 0
    assert pt.coeff_monomial(t**3) == 0
    q4 = sp.expand(pt.coeff_monomial(t**4))
    expected_q4 = (
        sp.Rational(16, 5577) * s6**2
        + sp.Rational(512, 155727) * s6
        + sp.Rational(250, 150579) * s8**2
        + sp.Rational(2401, 934362) * s8
        + sp.Rational(46621, 12649824)
    )
    assert sp.cancel(q4 - expected_q4) == 0
    completed = (
        sp.Rational(16, 5577) * (s6 + sp.Rational(208, 363)) ** 2
        + sp.Rational(250, 150579) * (s8 + sp.Rational(93639, 121000)) ** 2
        + sp.Rational(9604, 5490375)
    )
    assert sp.cancel(q4 - completed) == 0
    print("[PASS] Theorem 6: Universal critical-boundary cubic instability (dual & primal) + n=10 all-mode Schur complement (9604/5490375)")


if __name__ == "__main__":
    counts = audit_zero_float_ast(pathlib.Path(__file__))
    assert counts == (0, 0, 0), f"AST audit failed: {counts}"
    verify_theorem1()
    verify_theorem2()
    verify_theorem3()
    verify_theorem4()
    verify_theorem5()
    verify_theorem6()
    print("ZERO_FLOAT_ALL_PASS")
