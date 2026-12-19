# Schur-Maximality of Box Diagonal Diagrams in Equitable Ribbon Posets

**Author:** Lluis Eriksson (December 2026)
**License:** MIT (`LICENSE`)

This repository accompanies the manuscript *"Schur-Maximality of Box Diagonal Diagrams in Infinite and Bounded-Parameter Families of Equitable Ribbon Posets"* (`paper/main.tex`, `paper/main.pdf`).

## Overview

For integers `a' > a >= 1`, let `R((a')^n a^m)` be the poset of ribbon Schur functions indexed by compositions with `n` parts equal to `a'` and `m` parts equal to `a`, ordered by Schur-positivity. We prove unconditionally and purely analytically (given Billera, Thomas, and van Willigenburg 2006 Theorem 4.1, and Tom and van Willigenburg arXiv:1711.10000v2 Definition 9 and Theorem 33) that the box diagonal diagram word `w_max(n, m)` gives the unique greatest Schur-equivalence class (and unique greatest element up to reversal whenever `a' < 2a`, including all equitable ribbons `a' = a + 1`) in four infinite families:

1. `m = d(n + 1)` for all `n, d >= 0` (strengthening Corollary 80 of arXiv:1711.10000v2).
2. `n = q(m - 1)` for all `m >= 2` and `q >= 0`.
3. `n <= 3` for all `m >= 0`.
4. `m <= 5` for all `n >= 0`.

## Honest Verification Layers

1. **Analytical proofs (`paper/main.tex`, Sections 2 to 4):** Prove Theorems 1 to 4 for all `a' > a >= 1` with no computer assistance.
2. **Exact zero-float Python verification (`verify_zero_float.py`, `certificates/results.json`):** Exact integer implementation (auxiliary AST diagnostic reports `(0, 0, 0)` for float literals, direct `float` calls, and `numpy`/`scipy`/`mpmath` imports; zero numeric division; the 2 `ast.Div` nodes are `pathlib.Path` `/` joins). Proves Proposition 5 (finite census of 112 pairs, 41,628 reversal classes; sole exception `(6, 8)` with extra sinks `s1` and `s3`, both strictly dominated by `w_max(6, 8)` in exact integer Pieri expansion at `(a, a') = (1, 2)`, `N = 20`).
3. **High-precision numerical cross-check (`hp_check.py`):** 50-digit `mpmath` cross-check of the ceiling formula and SYT hook counts (numerical cross-check only; does not prove exactness).
4. **Regression tests (`tests/test_verification.py`):** 8 tests executed with `pytest -W error`.
5. **Pure-`Init` Lean 4.36.0 (`lean/`):** Zero Mathlib imports, `warningAsError := true`, 45 declarations audited via `AuditAxioms.lean` (all within `{propext, Classical.choice, Quot.sound}`) and checked with `leanchecker` in fresh mode. Formalizes the core discrete arithmetic lemmas, sign-invariance, leftmost extremizers, `l1Psi` drop, conditional arithmetic classifications of terminal profiles/gap vectors and potential drops for `n in {2, 3}` and `m in {3, 4, 5}`, and kernel-decided sink witnesses for `(6, 8)`. Does not formalize symmetric functions, Schur-positivity, Pieri's rule, or the full 112-pair census.

## Reproducing All Checks

```bash
python verify_zero_float.py
python hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean AuditAxioms.lean > /tmp/audit_axioms.out && cd ..
python scripts/check_tex_parity.py --axioms-log /tmp/audit_axioms.out
sha256sum -c SHA256SUMS
```