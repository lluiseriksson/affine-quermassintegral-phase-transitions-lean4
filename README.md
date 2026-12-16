# Sharp Thresholds, Spectral Phase Transitions, Critical-Boundary Cubic Instability, and Multi-Subspace Collapse for Dual and Primal $L_p$-Moment Affine Quermassintegral Inequalities

**Author:** Lluis Eriksson  
**License:** MIT

Formal and computational verification companion for the manuscript resolving open parameter regimes of:
- **Gardner (2007, *Adv. Math.* 216(1), eq. (41), p. 379):** Dual $L_p$-moment affine quermassintegral monotonicity ($0 < p \le n$, $1 \le b < a \le n-1$), highlighted in Gardner's *Geometric Tomography* Update v3.0 (2026, pp. 48-49).
- **Lutwak (1988) / Gardner (2006, Problem 9.5) / Schneider (2014, (9.56)) / Milman and Yehudayoff (2023, *J. Amer. Math. Soc.*, Conjecture 1.6):** Primal $L_p$-moment affine quermassintegral monotonicity ($-n \le p < 0$, $1 \le b < a \le n-1$).

## Verification Layers

1. **Zero-float exact symbolic verifier (`verify/verify_zero_float.py`)**: AST `(0, 0, 0)` (zero float literals, zero `float()` calls, zero floating-point imports).
2. **60-digit arbitrary-precision quadrature (`verify/hp_check.py`)**: direct integration of finite-$t$ smooth strictly convex bodies $C_t$ and $K_t$ (including critical-boundary cubic refutations at $n=13, 18$ and dual $n=6$, and the $n=10$ Schur minimum) and closed-form star-body bounds (`HP_ALL_PASS`).
3. **Adversarial test suite (`tests/test_suite.py`)**: `pytest -W error` with negative controls and digit-by-digit paper constant cross-checks.
4. **Pure-Init Lean 4.36.0 formalization (`lean/AffineQuermass/`)**: `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, axioms strictly in `{propext, Quot.sound}` across 20 algebraic/arithmetic theorems.
5. **Clean LaTeX manuscript (`paper/main.tex`, `paper/main.pdf`)**: zero warnings, zero overfull/underfull boxes.

## Reproducing Locally

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -W error tests/test_suite.py
cd lean && lake build && lake env lean AffineQuermass/AuditAxioms.lean
```
