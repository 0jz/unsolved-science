# For regular planar evolutions with effort budget M, eradication requires initial area below M²/(4π)

Assume an absolutely continuous area and sufficient boundary regularity for the transport identity A′ = −∫β dσ to hold almost everywhere. Since β ≤ E(β) − 1 and ∫E(β) dσ ≤ M, it follows that A′ ≥ L − M ≥ 2√(πA) − M by planar isoperimetry. For a = M²/(4π), the right-hand side equals k(t)(A − a), with k(t) = 2√π/(√A + √a). Multiplication by exp(−∫₀ᵗ k(s) ds) shows that A − a cannot become negative if it starts nonnegative. This includes initial equality. Also A′ ≥ −M, so reaching zero requires T ≥ A₀/M.

As a constructed equality test, take a unit disk and M = 2π. Its area π equals M²/(4π). Any finite reported eradication time fails the bound, even if it passes the weaker check T ≥ A₀/M = 1/2. For the original unit-square example with M = 3, 4 − 3 = 1 and 9/(4π) < 9/12 = 3/4 < 1. The global area test therefore also rules out eradication for a regular evolution from that initial area. Neither test identifies the source of a numerical discrepancy or establishes a minimum-time strategy.

## Proposed acceptance rule

Identify applied mathematics and optimal control as the subject. For the regular unconstrained-plane problem, reject a finite eradication claim if A₀ ≥ M²/(4π), or a claimed time T < A₀/M. For numerical trajectories, report area, the time integral of perimeter over each step, the instantaneous effort bound and numerical error estimates. Check A(t₂) − A(t₁) ≥ ∫[t₁,t₂] L(t) dt − M(t₂ − t₁) within the declared error. Treat these as necessary conditions. Apply a separately justified test to island-constrained problems.

[Publication](https://doi.org/10.1007/s10958-026-08509-w) · [Article record](https://arxiv.org/pdf/2502.06050)

Run `python3 check.py` to reproduce the worked example.

A separate submission treats the cost of an explicit slicing of the unit square. The area–effort comparison here tests whether an unconstrained-plane evolution can reach zero area under the given budget. [Related square-slicing submission](https://github.com/Okidoki9903/unsolved-science/pull/1896)
