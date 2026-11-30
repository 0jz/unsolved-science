# FORM-20663: Lean 4 formalization of Shi's solution of Feng Qi's open problem

This is a formalization of a **published** result. It claims nothing new; the answer and its credit
belong to Huan-Nan Shi (2007), and the problem to Feng Qi (2007).

## The problem (verbatim)

F. Qi, *Inequalities between the sum of squares and the exponential of sum of a nonnegative
sequence*, J. Inequal. Pure Appl. Math. 8(3) (2007), Art. 78, p. 5:

> **Open Problem 1.** For (x₁, x₂, …, xₙ) ∈ [0, ∞)ⁿ and n ≥ 2, determine the best possible
> constants αₙ, λₙ ∈ ℝ and 0 < βₙ, μₙ < ∞ such that
> (3.1)  βₙ ∑ᵢ₌₁ⁿ xᵢ^{αₙ} ≤ exp(∑ᵢ₌₁ⁿ xᵢ) ≤ μₙ ∑ᵢ₌₁ⁿ xᵢ^{λₙ}.

## The answer (Shi)

H.-N. Shi, *Solution of an open problem proposed by Feng Qi*, RGMIA Research Report Collection
10(4) (2007), Art. 9, https://rgmia.org/papers/v10n4/solFQi.pdf (OpenAlex W40226986):

- "the right inequality in (2) is generally untenable": with n = 2 and x₂ = 0 it reads
  e^{x₁}/x₁^λ ≤ µ, false for x₁ large when λ > 0 (pp. 1–2);
- **Theorem 1.** For x ∈ ℝⁿ₊, n ≥ 2 and α ≥ 1: (e^α/α^α) ∑ xᵢ^α ≤ exp(∑ xᵢ), with equality iff
  xᵢ = α for one i and xⱼ = 0 for j ≠ i (p. 2). So β = e^α/α^α is the best constant for each α ≥ 1;
- **Theorem 2.** The same inequality for nonnegative sequences with ∑ xᵢ < ∞ (p. 2);
- **Lemma 2.** e^α/α^α ≤ e^s/s^α for s, α > 0, with equality iff s = α (p. 2).

## What `Form20663.lean` proves (namespace `Form20663`, `import Mathlib` only)

A point of ℝⁿ₊ is `x : Fin n → ℝ` with `∀ i, 0 ≤ x i`; powers are `Real.rpow`.

| Lean theorem | Statement |
|---|---|
| `qi_open_problem_answer` | For every n ≥ 2: (a) for all λ, μ ∈ ℝ there is x with all xᵢ > 0 and μ ∑ xᵢ^λ < exp(∑ xᵢ); (b) for every α ≥ 1 and β ∈ ℝ, β ∑ xᵢ^α ≤ exp(∑ xᵢ) on all of ℝⁿ₊ **iff** β ≤ e^α/α^α. |
| `right_ineq_fails` | (a) for every n ≥ 1. |
| `paper_witness` | Shi's own witness: for λ > 0, any μ, some t > 0 with x = (t, 0) ∈ ℝ²₊ violating the right inequality. |
| `no_constants_for_double_inequality` | For n ≥ 2, no α, λ, β > 0, μ > 0 make the double inequality hold on ℝⁿ₊. |
| `theorem1` | Inequality (5), every n, every α ≥ 1. |
| `best_constant` | (b) for every n ≥ 1. |
| `theorem1_eq_iff` | Equality case of (5) for **α > 1**, exactly as Shi states it. |
| `theorem1_eq_iff_of_alpha_eq_one` | For α = 1, equality in (5) iff ∑ xᵢ = 1. |
| `equality_claim_fails_at_alpha_one` | x = (1/2, 1/2), α = 1: equality holds in (5) but no coordinate equals α. |
| `lemma2` | Lemma 2 with its equality case. |
| `qi_inequality` | Remark 1, α = 2: (e²/4) ∑ xᵢ² ≤ exp(∑ xᵢ) (Qi's inequality (1)). |
| `theorem2` | Theorem 2: x : ℕ → ℝ nonnegative and summable, α ≥ 1 ⇒ `Summable (x · ^ α)` and (e^α/α^α) ∑' xᵢ^α ≤ exp(∑' xᵢ). |

Helper results: `key_lt`, `key_le`, `key_eq_iff` (one-variable core), `rpow_eq_mul_rpow_sub_one`,
`sum_rpow_le_rpow_sum` (∑ xᵢ^α ≤ (∑ xᵢ)^α), `exists_pos_mul_rpow_lt_exp`, and `spike` (the point
α·eᵢ) with three small lemmas.

## Where this goes beyond or differs from the paper (stated so nobody mistakes it for the paper)

- The right-hand failure is proved for **every real λ and every μ**, not only λ > 0, with the witness
  x = (t, …, t), t large, whose coordinates are all positive, so Lean's value of `0 ^ λ` never matters.
  The paper's own witness (t, 0), λ > 0, is `paper_witness`.
- Theorems hold for every n (the paper assumes n ≥ 2); the bundled theorem keeps n ≥ 2.
- The proofs are elementary, not Shi's Schur-convexity argument: xᵢ^α ≤ xᵢ (∑ xⱼ)^{α−1} gives
  ∑ xᵢ^α ≤ (∑ xᵢ)^α, and y + 1 ≤ e^y gives (s/α)^α ≤ e^{s−α}. Theorem 2 is proved directly, not as a
  limit of Theorem 1.
- **Equality case at α = 1.** Shi states the equality case for all α ≥ 1, but the paper's proof covers only
  α > 1, and the "only if" part is false at α = 1 (`equality_claim_fails_at_alpha_one`). The correct
  condition ∑ xᵢ = 1 is the α = 1 case of T. F. Móri, *On an inequality of Feng Qi*, J. Inequal.
  Pure Appl. Math. 9(3) (2008), Art. 87, Remark 1. The slip does not affect the inequality or the
  best constant.

## Not formalized

- Shi's Lemma 1 (Schur–Ostrowski criterion) and the majorization proof itself.
- Remark 1, eq. (7) (xᵢ = 1/i in (6)): ∑ 1/i diverges, so Theorem 2 does not apply and (7) reads
  "… ≤ ζ(1) = ∞". Nothing to formalize.
- α < 1: the paper does not treat it (the best constant then depends on n; see spec audit PR #1006).

## Checks and limits

- Compiled with Lean 4.33.1 / Mathlib v4.33.1 (rev 0df444a): exit 0, no errors, no warnings.
  `#print axioms` on all 21 theorems (temporary copy): only `propext`, `Classical.choice`,
  `Quot.sound`; a copy of the site's `collectAxioms` audit also passed (25 declarations).
  No `sorry`, `admit`, `axiom`, `native_decide` or other banned tokens, even in comments.
- **Not compiled with the site's Lean 4.36.0 / Mathlib v4.36.0.** Proofs use `linarith`,
  `nlinarith`, `ring`, `norm_num`, `omega` and explicit lemma terms, no `simp`. The part most exposed
  to library changes is the last section (`theorem2`, infinite-sum API recently refactored around
  `SummationFilter`); it is self-contained and can be deleted without affecting anything else.
