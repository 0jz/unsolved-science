# The multireference alignment SDP is not tight at any constant noise level (L ≥ 3, n → ∞)

**Type: reduction, not a solution.** The source states two conjectures. Its MRA conjecture does not name an asymptotic
regime; the n → ∞ wording is verbatim only in *Ten Lectures*. Conjecture 1 is not addressed.

Proof: `MraSdpNotTight.lean` (Lean 4.36.0, Mathlib v4.36.0; `tools/lean_check.py` passes, axioms only
propext, Classical.choice, Quot.sound). Independent numerics: `finite_n_check.py` (illustration only).

## The question

Source of the catalog entry: A. S. Bandeira, Y. Khoo, A. Singer, *Open problem: Tightness of maximum
likelihood semidefinite relaxations*, COLT 2014, arXiv:1404.2655v1. Section 2, last paragraph (p. 3):

> The multireference alignment consists in estimating a d-dimensional signal by observing n shifted noisy
> copies of it. For the sake of brevity, we will not describe the problem or the SDP based relaxation here
> (and refer the reader to Bandeira et al. (2014)) but take the opportunity to conjecture that a similar
> phenomenon happens: Below a certain noise level the solution to SDP-based relaxation in Bandeira et al.
> (2014) has rank d, thus matching the quasi-MLE. [...] However, exact recovery can be shown to be only
> possible for asymptotically vanishing levels of noise and here we conjecture rank recovery happens for a
> constant level of noise.

The same question, by the same first author and citing this paper as its origin, is Open Problem 10.3 of
*Ten Lectures and Forty-Two Open Problems in the Mathematics of Data Science*, p. 139, about SDP (115):

> **Open Problem 10.3** For which values of noise do we expect that, with high probability, the semidefinite
> program (115) is tight? In particular, is it true that for any σ by taking arbitrarily large n the SDP is
> tight with high probability?

## The answer

Fix L ≥ 3, a signal x ∈ ℝ^L, shifts ℓ_1, ℓ_2, … and a noise level σ > 0. Let y_i = R_{ℓ_i} x + σ ξ_i with
independent standard Gaussian ξ_i. Then, almost surely, for all large n:

* the SDP value is strictly larger than the quasi-MLE value (`mra_sdp_gap`);
* no optimal solution of the SDP has rank ≤ L (`mra_sdp_not_tight`).

Hence P(SDP tight) → 0 for **every** constant σ > 0 (`mra_sdp_tight_prob`), and no constant threshold σ₀ > 0
gives tightness with probability → 1 (`no_constant_threshold`). So the answer to the "in particular" question
of Problem 10.3 is no, for no σ at all once L ≥ 3, and the constant-noise conjecture of arXiv:1404.2655 is
false in the regime L fixed, n → ∞. The same value gap holds for the original form (8) of the SDP in
arXiv:1308.5256 (`mra_sdpB_gap`).

```lean
theorem mra_sdp_not_tight (hL : 3 ≤ L) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → ZMod L → Ω → ℝ} (hξ : WhiteNoise P ξ)
    (x : Sig L) {σ : ℝ} (hσ : 0 < σ) (ℓ : ℕ → ZMod L) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ¬ Tight (data x σ ℓ ξ n ω)

theorem mra_sdp_tight_prob (hL : 3 ≤ L) ... :
    Tendsto (fun n => P {ω | Tight (data x σ ℓ ξ n ω)}) atTop (𝓝 0)
```

## Definitions against the paper

SDP (115) of *Ten Lectures* (p. 139): max Tr(CX) s.t. X_ii = I, X_ij 1 = 1, X_ij circulant, X ≥ 0, X ⪰ 0;
C is the rank-one matrix with blocks C_ij = y_i y_jᵀ, eq. (113).

| Paper | Lean |
|---|---|
| signals in ℝ^L, cyclic shift R_l | `Sig L = ZMod L → ℝ`, `shift g y k = y (k - g)` |
| y_i = R_{ℓ_i} u + σ ξ_i, eq. (108) | `obs x σ ℓ ξ i = shift (ℓ i) x + σ • ξ i`; `data` = first n of them |
| i.i.d. standard Gaussian noise entries | `WhiteNoise`: measurable, each law `gaussianReal 0 1`, all (i,k) independent |
| C (block C_ij = y_i y_jᵀ) | `cost y` |
| Tr(CX) | `obj y X = (cost y * X).trace` |
| feasible set of (115) | `Feasible`: `psd`, `diag` (X_ii = I), `row` (X_ij 1 = 1), `circ`, `nonneg` |
| quasi-MLE objective, eq. (110) | `mleVal y κ = ∑ i, ∑ j, ⟨R_{κ i} y_i, R_{κ j} y_j⟩` (κ ranges over all shifts) |
| "tight" / "the solution has rank L" | `Tight y`: some optimal solution has rank ≤ L. Its negation says every optimal solution has rank > L |
| SDP (8) of arXiv:1308.5256 | `FeasibleB`, `objB` |

Checks that the hypotheses and definitions are not vacuous, all proved in the file:
`whiteNoise_exists` (the noise model exists on an infinite product space), `exists_optimal` (the SDP optimum is
attained), `integral_feasible` (each shift assignment is a feasible point of rank ≤ L with its quasi-MLE value),
`tight_iff` (for n ≥ 1, tight ⇔ the SDP value equals a quasi-MLE value).

## Proof idea

1. *Population limit.* Let F(z) = E max_κ ⟨R_κ z, y⟩, maximised over the unit sphere at z*. A law of large
   numbers with a finite net gives limsup n⁻² · quasi-MLE ≤ F(z*)². Optimality forces every measurable selection of
   optimal labels to have mean F(z*) z*, and this forces z* to have trivial stabiliser.
2. *Ties.* Let s maximise ⟨z*, R_s z*⟩ over s ≠ 0. At z* + R_s z* labels 0 and s tie and all others are strictly
   worse. For L ≥ 3 one can move inside the tie hyperplane to a point p with R_s p ≠ p. Near p, the cells
   T_m = {ρ2^{-m-1} < ⟨z* − R_s z*, y⟩ ≤ ρ2^{-m}} have probability ≥ const·2^{-m} (Gaussian density plus a
   translation argument), so ties of every dyadic depth occur with the natural frequency.
3. *Explicit better point.* Put mass on shift s between cells, with weights 2^m and a dyadic-tree kernel
   2^{−level of lowest common ancestor}. The block-circulant matrix so obtained is exactly feasible for every
   data set (`exists_feasible_value`); positive semidefiniteness reduces by induction on the tree to
   L²‖D(Y−X)‖² + 2⟨Y, DX⟩ ≥ 0 with D = I − R_s, a Poincaré inequality on ℤ_L. Each tree level contributes
   the same positive amount to the objective, while the cost per cell stays bounded, so a deep enough tree
   gives a strict gain τ·const·n².

For L = 1, 2 the statement fails for an easy reason (L = 2: the nontrivial part of C has rank one and sign
alignment is optimal); this remark is not formalised.

## Prior art and searches (2026-11-30)

* S. Ling (arXiv:2106.15493, arXiv:2112.13725; the latter, p. 3) states that it resolves Conjecture 1 of the source (Procrustes), with a noise
  threshold of order 1/√(log n) for fixed dimensions. Not touched here.
* D. Cifuentes, Z. Li, *On the exactness of non-unique game SDP over finite groups*, arXiv:2611.36591
  (26 Nov 2026): for fixed L the SDP is tight w.h.p. when σ ≤ (1−δ)Δ_min/(2√(2 log n)), the exact-recovery
  regime. It contains no non-tightness statement and nothing at constant σ. It works in the same regime as
  here (L fixed, n → ∞), and its Theorem 4.2 shows that exact recovery needs σ → 0 like 1/√(log n), which is
  the source's "asymptotically vanishing levels of noise". The present result is complementary.
* Bandeira's thesis (2015, §7.2.1) lists rank recovery for this SDP as an open problem; the conclusion of the NUG
  paper (arXiv:1505.03840) reports the numerical tendency to be tight and cites the conjecture.
* Searched: all works citing 1404.2655 (23, Semantic Scholar) and the first 100 (of more) citing 1308.5256 by
  title; arXiv abstracts for "multireference/multi-reference alignment" (all listed), "non-unique games",
  "synchronization" + "semidefinite" + "tightness"; web searches for "Tightness of the Multireference Alignment
  SDP", "not tight", "fixed noise", "constant noise". unsolvedmath.com lists Problem 10.3 as "partially solved"
  from machine-generated notes, with no constant-noise result. No earlier answer found.

## Scope and what stays open

* L ≥ 3 is fixed and n → ∞ at constant σ. Nothing is claimed for fixed n, for L growing with n, or for σ = σ_n → 0.
* The size of n is not quantified. The proof needs tree depth of order (tie density)⁻¹, so for small σ the n it
  needs is astronomically large; this does not contradict the published simulations at moderate n.
* The first sentence of Problem 10.3 asked as a threshold σ_n (between c/√(log n), known, and o(1), shown here)
  stays open.
* The main conjecture of the source, Conjecture 1 (Procrustes), is not addressed.
* Shifts are an arbitrary fixed sequence; random shifts independent of the noise follow by conditioning (not
  formalised).
