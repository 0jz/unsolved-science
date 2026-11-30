# ARXP-30015: the "Price of Asynchrony" conjecture is false (both questions answered no)

Contributor: **raidwaleed**  
Formalization: **Lean 4.33.1**, **Mathlib v4.33.1** (developed and compiled locally; this repository's CI is the authority for its own toolchain)  
Assistance: **Claude Opus 5.5** and **Claude Fable 5.2** (Claude Code)

## Scope

The catalogue entry is S. G. Aksoy et al., *Seven open problems in applied combinatorics*
(arXiv:2303.11464; J. Combinatorics 14(4) (2023) 559–601, doi:10.4310/joc.2023.v14.n4.a8).
This submission settles **one** of its seven problems, "Price of Asynchrony"
(C. Ortiz Marrero and S. J. Young). The other six problems are not addressed.

## The problem, as the paper states it

> Let M be a n × n real matrix with p(M) = λ < 1 partitioned into an ℓ × ℓ array of blocks.
> Is it the case that for all elements δ of [k]^{ℓ×ℓ} with zero diagonals,
> ρ(M^{(δ)}) ≤ λ^{1/(k+1)}? If not, is there some function f : (0,1) × ℕ → (0,1) such that
> ρ(M^{(δ)}) ≤ f(λ,k)?

The delayed iteration is `x̃_i^{(t+1)} = Σ_j M_{ij} x̃_j^{(t-δ_{ji})}` with `δ_{ii} = 0`, and
`M^{(δ)}` is the matrix of this update acting on the last `κ + 1` iterates (`κ ≥ max δ`).
`p(M)` is read as the spectral radius `ρ(M)`.

## Result

**Both answers are no.** Already 2 × 2 matrices with 1 × 1 blocks give `ρ(M^{(δ)}) > 1`.

### Counterexample 1 (first question)

`M₀ = [[2, -5], [1/2, -1]]` has trace 1 and determinant 1/2, so its eigenvalues are
`(1 ± i)/2` and `ρ(M₀) = 1/√2 < 1`. Take `δ = [[0, 1], [1, 0]]` (so `k = 1`). A sequence
`x̃^{(t)} = μ^t w` solves the delayed iteration exactly when

    μ² (μ - 2)(μ + 1) = M₀₁ M₁₀ = -5/2.

The polynomial `p(μ) = μ² (μ - 2)(μ + 1) + 5/2` has `p(1) = 1/2 > 0` and
`p(6/5) = -0.0344 < 0`, so it has a real root `μ ∈ (1, 6/5)`, and that root is an eigenvalue of
`M₀^{(δ,κ)}` for every `κ ≥ 1`. Hence `ρ(M₀^{(δ)}) > 1 > (1/√2)^{1/2}`.

### Counterexample 2 (second question: every λ and every k)

For `λ ∈ (0,1)` let `M_λ = [[3, -(9 + λ²)], [1, -3]]`. It has trace 0 and determinant `λ²`, so
its eigenvalues are `± iλ` and `ρ(M_λ) = λ`. With delay `k ≥ 1` off the diagonal, `μ` is an
eigenvalue of the delayed matrix whenever

    μ^{2k} (μ² - 9) + 9 + λ² = 0.

The left side equals `1 + λ² > 0` at `μ = 1` and `9 + λ² - 5·4^k < 0` at `μ = 2`, so there is a
real eigenvalue in `(1, 2)`: `ρ(M_λ^{(δ)}) > 1` for every `λ ∈ (0,1)` and every `k ≥ 1`. No
function `f` with values in `(0,1)` can bound it.

Mechanism used for both (2 × 2, 1 × 1 blocks, off-diagonal delay `d ≤ κ`, `M₀₁ ≠ 0`): every real
root `μ` of `μ^{2d} (μ - M₀₀)(μ - M₁₁) = M₀₁ M₁₀` is an eigenvalue of `M^{(δ,κ)}`, with
eigenvector `v(r, ·) = μ^{κ-r} w`, `w = (M₀₁, μ^d (μ - M₀₀))`.

## What the Lean file proves

File: `PriceOfAsynchrony.lean`, namespace `ARXP30015`.

- `delayedMatrix M blk δ κ` is the paper's `M^{(δ,κ)}` for any real `n × n` matrix, any
  assignment `blk` of coordinates to blocks and any delay array. `delayedMatrix_mulVec_zero`
  and `delayedMatrix_mulVec_succ` show that it acts as the paper's update: the new head is
  `Σ_b M a b · x̃_b` at lag `δ`, and the rest of the history shifts by one step.
- `specRad A` is Mathlib's `spectralRadius ℂ` of the complexified matrix. It has to be taken
  over `ℂ`: these matrices have no real eigenvalues.
- `specRad_M₀`, `instance_spec`: `ρ(M₀) = √(1/2)` and `1 < ρ(M₀^{(δ,κ)})` for every `κ ≥ 1`.
- `specRad_Mfam`, `family_spec`, `delayed_unbounded`: for every `λ ∈ (0,1)` and every `k ≥ 1`
  there are `M` and `δ` (zero diagonal, off-diagonal entries equal to `k`) with `ρ(M) = λ` and
  `1 < ρ(M^{(δ,κ)})` for every `κ ≥ max δ`.
- `question1_false`: the bound `ρ(M^{(δ)}) ≤ λ^{1/(k+1)}` is false.
- `question2_false`: there is no `f : (0,1) → ℕ → (0,1)` with `ρ(M^{(δ)}) ≤ f(λ,k)`.

Both questions are refuted in their weakest reading, so that every other reading is refuted
too: the bound is only required for **one** `κ ≥ max δ`; blocks are contiguous and non-empty
(`blk` monotone and surjective); `0 < λ < 1`; `k ≥ 1`; off-diagonal delays lie in `{1, …, k}`
(which also covers the reading `{0, …, k}`). All reading choices are listed in the header of the
Lean file.

## Limits

- Both witnesses have a diagonal entry of modulus greater than 1, with zero self-delay. Nothing
  is claimed for matrices with zero diagonal blocks (block-Jacobi type iteration matrices),
  the case covered by the paper's Lemma 2.
- The paper's experiments paragraph restates the conjecture with exponent `1/max δ` instead of
  `1/(k+1)`. The witnesses have `ρ > 1`, which beats that version as well, but only the
  `1/(k+1)` version is formalized.
- Prior art. The examples agree with the classical theory of chaotic (asynchronous) iterations
  (Chazan–Miranker 1969; Bertsekas–Tsitsiklis), in which convergence under all admissible
  schedules requires `ρ(|M|) < 1`: here `ρ(|M₀|) = (3 + √11)/2 > 1`. That theory concerns
  time-varying delays, not the paper's fixed-delay matrix. We found no published statement
  answering this fixed-delay question, and we do not claim that none exists.

## How to check

    python tools/lean_check.py submissions/solutions/ARXP-30015/artifacts/raidwaleed-price-of-asynchrony/PriceOfAsynchrony.lean

Locally (Lean 4.33.1, Mathlib v4.33.1) the file compiles with exit code 0 and no `sorry`, and
`instance_spec`, `question1_false`, `family_spec`, `delayed_unbounded` and `question2_false`
depend only on `propext`, `Classical.choice` and `Quot.sound`.
