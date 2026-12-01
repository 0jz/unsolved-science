# MATH-10060 (Smale's mean value problem): spec audit + Lean 4 check of degrees 2 and 3

`MeanValueSmallDegree.lean` (Lean 4 v4.36.0 + Mathlib, checked with `tools/lean_check.py`) proves, for every
`f : Polynomial ℂ` and every `z : ℂ`:

| Lean theorem (namespace `MeanValueSmallDegree`) | Hypothesis | Conclusion |
|---|---|---|
| `quadratic` | `f.natDegree = 2` | ∃ c, f'(c) = 0 ∧ ‖f(z) − f(c)‖ ≤ (1/2)·‖f'(z)‖·‖z − c‖ |
| `cubic_sharp` | `f.natDegree = 3` | ∃ c, f'(c) = 0 ∧ ‖f(z) − f(c)‖ ≤ (2/3)·‖f'(z)‖·‖z − c‖ |
| `cubic` | `f.natDegree = 3` | same with constant 1 (the catalog's K = 1 statement) |

The constants 1/2 and 2/3 are the sharp values (d−1)/d. These cases are classical (Tischler 1989 proved
K(d) = (d−1)/d for d ≤ 4); the contribution here is a machine-checked formalization, not a new theorem.

## Proof idea
* Quadratic `f = a x² + b x + k`: take `c = −b/(2a)`; then `2(f(z) − f(c)) = f'(z)(z − c)`, so equality holds with K = 1/2.
* Cubic `f = a x³ + b x² + k x + l`: the two critical points `c, e` (with multiplicity, via a complex square root of
  `b² − 3ak`) are labelled so that `|z − c| ≤ |z − e|`. With `u = z − c`, `v = z − e`:
  `f'(z) = 3a·u·v` and `2(f(z) − f(c)) = a·u²·(3v − u)`. Since `|3v − u| ≤ 4|v|`,
  `|f(z) − f(c)| ≤ 2|a||u|²|v| = (2/3)|f'(z)||z − c|`. Also valid when `u` or `v` is 0.

## Reproduce
```
cd unsolved-science && python tools/lean_check.py submissions/solutions/MATH-10060/artifacts/timothykassis-mean-value-small-degree/MeanValueSmallDegree.lean
```
Local result (Nov 30 2026): `[PASS] ... axiom audit passed on 11 declarations: only propext, Classical.choice, Quot.sound`.

Produced with the Codex CLI (model gpt-6.2-astra); independently re-checked with `tools/lean_check.py`.
