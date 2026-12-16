import ast
from fractions import Fraction
from pathlib import Path
import sys
import sympy as sp

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "verify"))
import verify_zero_float as vzf


def _ast_float_audit(source: str):
    tree = ast.parse(source)
    float_lits = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    float_calls = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
    ]
    bad_imports = []
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            for a in n.names:
                if a.name in ("numpy", "scipy", "mpmath", "math", "decimal"):
                    bad_imports.append(a.name)
        elif isinstance(n, ast.ImportFrom):
            if n.module in ("numpy", "scipy", "mpmath", "math", "decimal"):
                bad_imports.append(n.module)
    return (len(float_lits), len(float_calls), len(bad_imports))


def test_zero_float_ast_and_negative_control():
    src = (REPO / "verify" / "verify_zero_float.py").read_text(encoding="utf-8")
    assert _ast_float_audit(src) == (0, 0, 0)
    # Adversarial negative control: audit MUST detect injected float literal, float() call, and numpy import
    assert _ast_float_audit("x = 1.5\n") == (1, 0, 0)
    assert _ast_float_audit("x = float(1)\n") == (0, 1, 0)
    assert _ast_float_audit("import numpy\n") == (0, 0, 1)


def test_zero_float_verifier_full_run():
    assert vzf.main() == 0


def test_adversarial_negative_controls_mathematics():
    # 1. Negative control: m = 1 (ellipsoid) MUST have ZERO difference at p = +n (dual) and p = -n (primal)
    for n in range(3, 15):
        for b in range(1, n):
            for a in range(b + 1, n + 1):
                qt_b = Fraction(b - 1, 2) + Fraction(n - 1, 2) * b * vzf.mu_exact(n, b, 1)
                qt_a = Fraction(a - 1, 2) + Fraction(n - 1, 2) * a * vzf.mu_exact(n, a, 1)
                assert qt_a == qt_b
                qp_b = -Fraction((b - 1) * (n + 1), 2 * (n - 1)) - Fraction(n + 1, 2) * b * vzf.mu_exact(n, b, 1)
                qp_a = -Fraction((a - 1) * (n + 1), 2 * (n - 1)) - Fraction(n + 1, 2) * a * vzf.mu_exact(n, a, 1)
                assert qp_a == qp_b

    # 2. Negative control: Gardner (2007) Theorem 7.4 range p <= a MUST NEVER produce a dual local violation
    for n in range(3, 12):
        for b in range(1, n - 1):
            for a in range(b + 1, n):
                for m in range(2, 10):
                    assert vzf.p_dual_loc(n, b, a, m) > a

    # 3. Negative control: Primal local violation at p = -n MUST NEVER occur for n <= 10 (any b < a, any m >= 2)
    for n in range(3, 11):
        for b in range(1, n - 1):
            for a in range(b + 1, n):
                for m in range(2, 10):
                    assert vzf.q_prim_loc(n, b, a, m) >= n

    # 4. Negative control: Primal m = 2 strictly beats ALL m >= 3 (never reversed!)
    for n in range(3, 16):
        for b in range(1, n - 1):
            for a in range(b + 1, n):
                q2 = vzf.q_prim_loc(n, b, a, 2)
                for m in range(3, 10):
                    assert vzf.q_prim_loc(n, b, a, m) > q2

    # 5. Dual degree-transition boundary: at n = 8, (2,3), m=2 and m=3 tie; at n = 7, m=2 beats m=3; at n = 9, m=3 beats m=2!
    assert vzf.p_dual_loc(7, 2, 3, 2) < vzf.p_dual_loc(7, 2, 3, 3)
    assert vzf.p_dual_loc(8, 2, 3, 2) == vzf.p_dual_loc(8, 2, 3, 3) == Fraction(26, 5)
    assert vzf.p_dual_loc(9, 2, 3, 3) < vzf.p_dual_loc(9, 2, 3, 2)


def test_n10_coupled_p4_p6_positive_definite():
    """Verify exact discriminant of (16/5577) s^2 + (512/155727) s + 46621/12649824 < 0."""
    a_c = Fraction(16, 5577)
    b_c = Fraction(512, 155727)
    c_c = Fraction(46621, 12649824)
    disc = b_c * b_c - 4 * a_c * c_c
    assert disc < 0
    min_val = c_c - b_c * b_c / (4 * a_c)
    assert min_val > Fraction(274, 100000)


def test_paper_constants_and_style_integrity():
    """Cross-check every key exact rational constant in paper/main.tex against verify_zero_float.py + style checks."""
    tex = (REPO / "paper" / "main.tex").read_text(encoding="utf-8")
    # Branding & style gates:
    assert "Lluis Eriksson" in tex
    assert "\u00ed" not in tex and "\\'i" not in tex
    assert "--" not in tex and "\u2014" not in tex and "\u2013" not in tex

    # Exact rational constants cross-check:
    expected_tokens = [
        f"{vzf.p_dual_loc(3, 1, 2, 2).numerator}/{vzf.p_dual_loc(3, 1, 2, 2).denominator}",       # 55/23
        f"{vzf.p_dual_loc(4, 1, 3, 2).numerator}/{vzf.p_dual_loc(4, 1, 3, 2).denominator}",       # 36/11
        f"{vzf.p_dual_loc(5, 2, 3, 2).numerator}/{vzf.p_dual_loc(5, 2, 3, 2).denominator}",       # 203/43
        f"{vzf.p_dual_loc(8, 2, 3, 2).numerator}/{vzf.p_dual_loc(8, 2, 3, 2).denominator}",       # 26/5
        f"{vzf.p_dual_loc(9, 2, 3, 2).numerator}/{vzf.p_dual_loc(9, 2, 3, 2).denominator}",       # 1969/369
        f"{vzf.p_dual_loc(9, 2, 3, 3).numerator}/{vzf.p_dual_loc(9, 2, 3, 3).denominator}",       # 4433/849
        f"{vzf.p_dual_loc(20, 2, 3, 4).numerator}/{vzf.p_dual_loc(20, 2, 3, 4).denominator}",     # 40196/7421
        f"{vzf.p_dual_loc(40, 2, 3, 5).numerator}/{vzf.p_dual_loc(40, 2, 3, 5).denominator}",     # 14487060/2637937
        f"{vzf.q_prim_loc(11, 1, 2, 2).numerator}/{vzf.q_prim_loc(11, 1, 2, 2).denominator}",     # 611/61
        f"{vzf.q_prim_loc(12, 1, 2, 2).numerator}/{vzf.q_prim_loc(12, 1, 2, 2).denominator}",     # 532/53
        f"{vzf.q_prim_loc(14, 1, 3, 2).numerator}/{vzf.q_prim_loc(14, 1, 3, 2).denominator}",     # 1184/91
        f"{vzf.q_prim_loc(15, 1, 3, 2).numerator}/{vzf.q_prim_loc(15, 1, 3, 2).denominator}",     # 1003/77
        f"{vzf.q_prim_loc(19, 2, 3, 2).numerator}/{vzf.q_prim_loc(19, 2, 3, 2).denominator}",     # 8337/463
        "8123/1467",
        "149/21",
        "125/13",
        "4840",
        "2501",
        "4913066",
        "2083333",
        "46621",
        "12649824",
    ]
    for tok in expected_tokens:
        assert tok in tex, f"Missing exact verified constant {tok!r} in paper/main.tex"
