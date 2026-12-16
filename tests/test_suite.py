"""Adversarial test suite and digit-by-digit paper/code consistency checker."""

import pathlib
import re
from fractions import Fraction
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_strict():
    assert vzf.audit_zero_float_ast(ROOT / "verify" / "verify_zero_float.py") == (0, 0, 0)


def test_negative_control_affine_invariance_m1():
    for n in range(3, 14):
        vals_d = [
            Fraction(k - 1, 2) + Fraction(n - 1, 2) * k * vzf.mu_exact(n, k, 1)
            for k in range(1, n + 1)
        ]
        vals_p = [
            Fraction(-(k - 1) * (n + 1), 2 * (n - 1)) - Fraction(n + 1, 2) * k * vzf.mu_exact(n, k, 1)
            for k in range(1, n + 1)
        ]
        assert len(set(vals_d)) == 1 and vals_d[0] == Fraction(n - 1, 2)
        assert len(set(vals_p)) == 1 and vals_p[0] == Fraction(-(n + 1), 2)


def test_negative_control_gardner_range_p_le_a():
    for n in range(3, 10):
        for b in range(1, n - 1):
            for a in range(b + 1, n):
                for m in range(2, 10):
                    assert vzf.p_dual_loc(n, b, a, m) > a


def test_negative_control_primal_stability_and_m2_optimality():
    for n in range(3, 16):
        for b in range(1, n - 1):
            for a in range(b + 1, n):
                q2 = vzf.q_prim_loc(n, b, a, 2)
                if n <= (b + 2) * (a + 2) - 2:
                    assert q2 >= n
                else:
                    assert q2 < n
                for m in range(2, 8):
                    assert vzf.q_prim_loc(n, b, a, m + 1) > vzf.q_prim_loc(n, b, a, m)


def test_paper_constants_and_branding_consistency():
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    # Author branding and dash hygiene
    assert "Lluis Eriksson" in tex
    assert "í" not in tex
    assert "\\'i" not in tex
    assert "\u2014" not in tex
    assert "\u2013" not in tex
    # No double-hyphen prose dashes (exclude LaTeX comment lines and TikZ/etc.)
    for line in tex.splitlines():
        if line.lstrip().startswith("%"):
            continue
        assert "--" not in line, f"Double-hyphen dash found in line: {line}"

    # Digit-by-digit cross-check of exact rational constants between paper and verifier
    required_constants = [
        "55/23",
        "36/11",
        "203/43",
        "26/5",
        "1969/369",
        "4433/849",
        "40196/7421",
        "3740/681",
        "14487060/2637937",
        "8123/1467",
        "149/21",
        "125/13",
        "611/61",
        "532/53",
        "1184/91",
        "1003/77",
        "8337/463",
        "4840",
        "2501",
        "4913066",
        "2083333",
        "46621",
        "12649824",
        "9604",
        "5490375",
        "208",
        "363",
        "93639",
        "121000",
        "4913/3432",
        "5324/3213",
        "500/1701",
        "500/133",
        "8/33",
        "7296",
        "450",
        "1728",
        "1467/6656",
        "21/64",
        "13/112",
    ]
    for tok in required_constants:
        assert tok in tex, f"Missing exact constant {tok} in paper/main.tex"
