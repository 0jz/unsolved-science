import Mathlib

/-!
# ARXP-30015 — "Price of Asynchrony" (arXiv:2303.11464), both questions answered **no**

Source: S. G. Aksoy et al., *Seven open problems in applied combinatorics*, arXiv:2303.11464 (v1,
20 Mar 2023); J. Combinatorics 14(4) (2023) 559–601, doi:10.4310/joc.2023.v14.n4.a8.
Section "Price of Asynchrony" by C. Ortiz Marrero and S. J. Young.

## The problem, verbatim (LaTeX of the paper)

> Let $M$ be a $n \times n$ real matrix with $p(M)= \lambda < 1$ partitioned into an
> $\ell \times \ell$ array of blocks.  Is it the case that for all elements $\delta$ of
> $[k]^{\ell \times \ell}$ with zero diagonals, $\rho(M^{(\delta)}) \leq \lambda^{\nicefrac{1}{k+1}}?$
> If not, is there some function $f \colon (0,1) \times \N \rightarrow (0,1)$ such that
> $\rho(M^{(\delta)}) \leq f(\lambda,k)$?

## The paper's object

Blocks `i, j ∈ [ℓ]`; delayed update `x̃_i^{(t+1)} = ∑_j M_{ij} x̃_j^{(t-δ_{ji})}`, `δ_{ii} = 0`.
For `κ ≥ max δ`, `M^{(δ,κ)}` is the matrix of the linear map on `ℝ^{(κ+1)n}` sending
`(x̃^{(κ)}, …, x̃^{(0)})` to `(x̃^{(κ+1)}, …, x̃^{(1)})`, where
`x̃_i^{(κ+1)} = ∑_j M_{ij} x̃_j^{(κ-δ_{ji})}`.  `M^{(δ)}` denotes any of the `M^{(δ,κ)}`,
`κ ≥ max δ` (the paper's Lemma 1 says their spectral radii agree; we do NOT use that lemma:
every negative result below is proved for every `κ ≥ max δ`).

## Reading choices (all made explicit)

* `p(M)` is read as the spectral radius `ρ(M)` (evident typo).
* Spectral radius of a real square matrix `A` = `spectralRadius ℂ (A.map (algebraMap ℝ ℂ))`,
  i.e. Mathlib's spectral radius of the complexified matrix: the supremum of `‖z‖` over the
  complex spectrum (= complex eigenvalues), valued in `ℝ≥0∞`.  It must be taken over `ℂ`:
  our matrices `M` have no real eigenvalues.
* Coordinates are assigned to blocks by `blk : Fin n → Fin ℓ`.  In the conjecture statements we
  additionally require `blk` monotone and surjective (contiguous, non-empty blocks — an honest
  "partition into an `ℓ × ℓ` array of blocks"); this only weakens the statements we refute.
  The 1×1-block case is `n = ℓ`, `blk = id`.
* Index convention: coordinate `a` (block `blk a`) at the new time reads coordinate `b`
  (block `blk b`) with lag `δ (blk b) (blk a)` — the paper's `δ_{ji}` for `j = blk b`,
  `i = blk a`.  (The paper's proof of Lemma 2 writes `δ_{ij}` instead; this is immaterial:
  the conjectures quantify over a transposition-closed set of `δ`, and our counterexamples use
  a symmetric `δ`.)
* `δ ∈ [k]^{ℓ×ℓ}` with zero diagonal is read as `δ i i = 0`, `1 ≤ δ i j ≤ k` for `i ≠ j`
  (`[k] = {1,…,k}` off the diagonal).  Since the refuted statements carry the extra hypothesis
  `1 ≤ δ i j`, they also refute the `{0,…,k}` reading.  Under a `{0,…,k-1}` reading one uses
  `delayed_unbounded` / `family_spec` with delay `d = 1` and any `k ≥ 2` (they work for every
  delay `d ≥ 1`); this last variant is not packaged as a separate theorem.
* The conjecture's exponent: the problem says `1/(k+1)`; the paper's experiments paragraph
  restates it as `1/max δ`.  Our witnesses have `ρ(M^{(δ)}) > 1`, which beats either bound
  (both are `< 1` for `λ < 1`); only the `1/(k+1)` version is formalized.
* The conjectures are formalized in their weakest form: the bound is only required for SOME
  `κ ≥ max δ`, and only for `0 < λ < 1`, `k ≥ 1`.  The function `f` has type
  `(0,1) → ℕ → (0,1)` (subtypes).

## Results

* `instance_spec` : `M₀ = !![2, -5; 1/2, -1]` has `ρ(M₀) = √(1/2)`, and with delay 1 off the
  diagonal, `ρ(M₀^{(δ,κ)}) > 1` for every `κ ≥ 1`.
* `question1_false` : the bound `ρ(M^{(δ)}) ≤ λ^{1/(k+1)}` fails.
* `family_spec` / `delayed_unbounded` : for EVERY `λ ∈ (0,1)` and EVERY `k ≥ 1` there is a
  2×2 matrix (1×1 blocks) with `ρ(M) = λ` and delays `≤ k` (zero diagonal) with
  `ρ(M^{(δ,κ)}) > 1` for all `κ ≥ k`.
* `question2_false` : no `f : (0,1) × ℕ → (0,1)` bounds `ρ(M^{(δ)})`.

Mechanism (`two_eigen`, only the direction needed is proved): for 1×1 blocks, off-diagonal
delay `d ≤ κ` and `M₀₁ ≠ 0`, every real root `μ` of `μ^{2d} (μ - M₀₀)(μ - M₁₁) = M₀₁ M₁₀` is an
eigenvalue of `M^{(δ,κ)}`, with eigenvector `v(r,·) = μ^{κ-r} w`,
`w = (M₀₁, μ^d (μ - M₀₀))`; the intermediate value theorem gives such a root `μ > 1`.
`delayedMatrix_mulVec_zero` / `delayedMatrix_mulVec_succ` show that `delayedMatrix` acts as
the paper's operator.

Scope: both witnesses have a diagonal entry of modulus `> 1` (with zero self-delay).  Nothing
is claimed for matrices with zero diagonal blocks (e.g. block-Jacobi iteration matrices, where
the paper's Lemma 2 applies).
-/

open Matrix
open scoped ENNReal NNReal

namespace ARXP30015

/-! ### The paper's delayed matrix and the spectral radius -/

/-- The paper's `M^{(δ,κ)}`.  Rows/columns are indexed by `(r, a)` with `r : Fin (κ+1)` the lag
(`r = 0` holds the newest vector `x̃^{(κ)}`, `r` holds `x̃^{(κ-r)}`) and `a : Fin n` a coordinate.
Row `(0, a)` computes `x̃_a^{(κ+1)} = ∑_b M a b · x̃_b^{(κ - δ (blk b) (blk a))}`; row `(r+1, a)`
copies `x̃_a^{(κ-r)}` (shift of the history). -/
def delayedMatrix {n ℓ : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (blk : Fin n → Fin ℓ)
    (δ : Fin ℓ → Fin ℓ → ℕ) (κ : ℕ) :
    Matrix (Fin (κ + 1) × Fin n) (Fin (κ + 1) × Fin n) ℝ :=
  Matrix.of fun p q =>
    if (p.1 : ℕ) = 0 then (if (q.1 : ℕ) = δ (blk q.2) (blk p.2) then M p.2 q.2 else 0)
    else (if (q.1 : ℕ) + 1 = p.1 ∧ q.2 = p.2 then 1 else 0)

/-- Spectral radius of a real square matrix: Mathlib's `spectralRadius` over `ℂ` of the
complexified matrix (sup of `‖z‖` over complex eigenvalues `z`). -/
noncomputable def specRad {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (A.map (algebraMap ℝ ℂ))

section action
variable {n ℓ : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (blk : Fin n → Fin ℓ)
  (δ : Fin ℓ → Fin ℓ → ℕ) (κ : ℕ)

/-- The new head of the history is the delayed update of the paper. -/
theorem delayedMatrix_mulVec_zero (hκ : ∀ i j, δ i j ≤ κ) (v : Fin (κ + 1) × Fin n → ℝ)
    (a : Fin n) :
    (delayedMatrix M blk δ κ *ᵥ v) (0, a) =
      ∑ b, M a b * v (⟨δ (blk b) (blk a), Nat.lt_succ_of_le (hκ _ _)⟩, b) := by
  simp only [mulVec, dotProduct, delayedMatrix, of_apply, Fin.val_zero, if_true,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (⟨δ (blk b) (blk a), Nat.lt_succ_of_le (hκ _ _)⟩ : Fin (κ + 1))]
  · simp
  · intro s _ hs
    have : (s : ℕ) ≠ δ (blk b) (blk a) := fun h => hs (Fin.ext h)
    simp [this]
  · simp

/-- The rest of the history is shifted by one step. -/
theorem delayedMatrix_mulVec_succ (v : Fin (κ + 1) × Fin n → ℝ) (r : Fin κ) (a : Fin n) :
    (delayedMatrix M blk δ κ *ᵥ v) (r.succ, a) = v (r.castSucc, a) := by
  simp only [mulVec, dotProduct, delayedMatrix, of_apply, Fin.val_succ]
  rw [Finset.sum_eq_single (r.castSucc, a)]
  · simp
  · rintro ⟨s, b⟩ _ hsb
    have : ¬ ((s : ℕ) + 1 = (r : ℕ) + 1 ∧ b = a) := by
      rintro ⟨h1, rfl⟩
      exact hsb (by simp [Prod.ext_iff, Fin.ext_iff]; omega)
    simp only [Nat.add_one_ne_zero, if_false]
    rw [if_neg this, zero_mul]
  · simp

end action

/-! ### Spectrum facts -/

/-- A real eigenvalue of a real matrix is in the complex spectrum. -/
theorem mem_spectrum_of_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (μ : ℝ) (v : ι → ℝ) (hv : v ≠ 0) (h : A *ᵥ v = μ • v) :
    (μ : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hdet : (algebraMap ℝ (Matrix ι ι ℝ) μ - A).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, h, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_self]
  have hmap : algebraMap ℂ (Matrix ι ι ℂ) (μ : ℂ) - A.map (algebraMap ℝ ℂ) =
      (algebraMap ℝ ℂ).mapMatrix (algebraMap ℝ (Matrix ι ι ℝ) μ - A) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
  rw [hmap, ← RingHom.map_det, hdet, map_zero]

/-- `specRad` as a supremum over the complex spectrum.  In Mathlib v4.33 this is the definition of
`spectralRadius`; from the version that defines it through the quasispectrum on, it is
`spectralRadius_eq_of_unital`.  The proof accepts either, so the file compiles on both. -/
theorem specRad_eq_iSup {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    specRad A = ⨆ k ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ((‖k‖₊ : ℝ≥0) : ℝ≥0∞) := by
  unfold specRad
  first
    | exact spectralRadius_eq_of_unital _
    | rfl

/-- A real eigenvalue `μ > 1` forces the spectral radius above `1`. -/
theorem one_lt_specRad_of_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (μ : ℝ) (hμ : 1 < μ) (v : ι → ℝ) (hv : v ≠ 0) (h : A *ᵥ v = μ • v) :
    1 < specRad A := by
  have hmem := mem_spectrum_of_eigen A μ v hv h
  have hle : ((‖(μ : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) ≤ specRad A := by
    rw [specRad_eq_iSup]
    exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) =>
      ((‖k‖₊ : ℝ≥0) : ℝ≥0∞)) (μ : ℂ) hmem
  refine lt_of_lt_of_le ?_ hle
  rw [ENNReal.one_lt_coe_iff, ← NNReal.coe_lt_coe, coe_nnnorm, Complex.norm_real,
    Real.norm_eq_abs, NNReal.coe_one, abs_of_pos (by linarith)]
  exact hμ

/-- Spectral radius equals `r` if the spectrum is non-empty and all its points have norm `r`. -/
theorem specRad_eq_of {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (r : ℝ)
    (_hr : 0 ≤ r) (z₀ : ℂ) (hz₀ : z₀ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)))
    (h : ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖z‖ = r) :
    specRad A = ENNReal.ofReal r := by
  have key : ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)),
      ((‖z‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal r := by
    intro z hz
    rw [ENNReal.ofReal, ← h z hz]
    congr 1
    ext
    simp
  rw [specRad_eq_iSup]
  apply le_antisymm
  · exact iSup₂_le fun z hz => (key z hz).le
  · rw [← key z₀ hz₀]
    exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) =>
      ((‖k‖₊ : ℝ≥0) : ℝ≥0∞)) z₀ hz₀

/-- Complex spectrum of a real 2×2 matrix. -/
theorem mem_spectrum_two (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      (z - A 0 0) * (z - A 1 1) - (A 0 1 : ℂ) * A 1 0 = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_two]
  simp [Matrix.algebraMap_matrix_apply]

/-! ### 2×2 matrices with 1×1 blocks and symmetric off-diagonal delay `d` -/

/-- Delay array on two blocks: `0` on the diagonal, `d` off the diagonal. -/
def twoDelay (d : ℕ) : Fin 2 → Fin 2 → ℕ := fun i j => if i = j then 0 else d

/-- Eigenvector construction: a root `μ` of `μ^{2d}(μ-M₀₀)(μ-M₁₁) = M₀₁M₁₀` is an eigenvalue of
`M^{(δ,κ)}` for 1×1 blocks, off-diagonal delay `d ≤ κ`. -/
theorem two_eigen (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M 0 1 ≠ 0) (d κ : ℕ) (hd : d ≤ κ)
    (μ : ℝ) (hμ : μ ^ (2 * d) * ((μ - M 0 0) * (μ - M 1 1)) = M 0 1 * M 1 0) :
    ∃ v : Fin (κ + 1) × Fin 2 → ℝ, v ≠ 0 ∧
      delayedMatrix M id (twoDelay d) κ *ᵥ v = μ • v := by
  let w : Fin 2 → ℝ := ![M 0 1, μ ^ d * (μ - M 0 0)]
  let v : Fin (κ + 1) × Fin 2 → ℝ := fun p => μ ^ (κ - (p.1 : ℕ)) * w p.2
  have hκ : ∀ i j, twoDelay d i j ≤ κ := by
    intro i j; unfold twoDelay; split_ifs <;> omega
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have := congr_fun hv (Fin.last κ, 0)
    simp [v, w] at this
    exact hM this
  · funext p
    obtain ⟨r, a⟩ := p
    obtain ⟨e, he⟩ : ∃ e, κ = e + d := ⟨κ - d, by omega⟩
    cases r using Fin.cases with
    | zero =>
      rw [delayedMatrix_mulVec_zero M id (twoDelay d) κ hκ v a]
      fin_cases a
      · simp [Fin.sum_univ_two, v, w, twoDelay, he]
        ring
      · simp [Fin.sum_univ_two, v, w, twoDelay, he]
        linear_combination (-(μ ^ e)) * hμ
    | succ r =>
      rw [delayedMatrix_mulVec_succ M id (twoDelay d) κ v r a]
      simp only [v, Pi.smul_apply, smul_eq_mul, Fin.val_castSucc, Fin.val_succ]
      have : κ - (r : ℕ) = (κ - ((r : ℕ) + 1)) + 1 := by omega
      rw [this, pow_succ]
      ring

/-! ### The concrete instance -/

/-- `M₀ = [[2, -5], [1/2, -1]]`: trace `1`, determinant `1/2`, eigenvalues `(1 ± i)/2`. -/
noncomputable def M₀ : Matrix (Fin 2) (Fin 2) ℝ := !![2, -5; 1 / 2, -1]

theorem specRad_M₀ : specRad M₀ = ENNReal.ofReal (Real.sqrt (1 / 2)) := by
  have hspec : ∀ z : ℂ, z ∈ spectrum ℂ (M₀.map (algebraMap ℝ ℂ)) ↔ z ^ 2 - z + 1 / 2 = 0 := by
    intro z
    rw [mem_spectrum_two]
    simp [M₀]
    constructor <;> intro h <;> linear_combination h
  refine specRad_eq_of M₀ _ (Real.sqrt_nonneg _) ((1 + Complex.I) / 2) ?_ ?_
  · rw [hspec]
    apply Complex.ext <;> simp [sq] <;> norm_num
  · intro z hz
    rw [hspec] at hz
    have hre := congr_arg Complex.re hz
    have him := congr_arg Complex.im hz
    simp [sq] at hre him
    have hn : ‖z‖ ^ 2 = 1 / 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      rcases mul_eq_zero.mp (show z.im * (2 * z.re - 1) = 0 by linarith) with h | h
      · rw [h] at hre
        nlinarith [sq_nonneg (z.re - 1 / 2)]
      · have : z.re = 1 / 2 := by linarith
        rw [this] at hre ⊢
        nlinarith
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]

theorem instance_spec (κ : ℕ) (hκ : 1 ≤ κ) :
    1 < specRad (delayedMatrix M₀ id (twoDelay 1) κ) := by
  let p : ℝ → ℝ := fun μ => μ ^ 2 * ((μ - 2) * (μ + 1)) + 5 / 2
  have hc : ContinuousOn p (Set.Icc 1 (6 / 5)) := by
    apply Continuous.continuousOn; fun_prop
  have h0 : (0 : ℝ) ∈ Set.Ioo (p (6 / 5)) (p 1) := by
    simp only [p, Set.mem_Ioo]; norm_num
  obtain ⟨μ, ⟨hμ1, -⟩, hμ⟩ := intermediate_value_Ioo' (by norm_num) hc h0
  have hroot : μ ^ (2 * 1) * ((μ - M₀ 0 0) * (μ - M₀ 1 1)) = M₀ 0 1 * M₀ 1 0 := by
    simp only [p] at hμ
    simp [M₀]
    linear_combination hμ
  obtain ⟨v, hv, hev⟩ := two_eigen M₀ (by simp [M₀]) 1 κ hκ μ hroot
  exact one_lt_specRad_of_eigen _ μ hμ1 v hv hev

/-! ### The family `M_λ = [[3, -(9+λ²)], [1, -3]]` -/

/-- Trace `0`, determinant `λ²`: eigenvalues `± iλ`. -/
noncomputable def Mfam (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![3, -(9 + lam ^ 2); 1, -3]

theorem specRad_Mfam (lam : ℝ) (hlam : 0 < lam) : specRad (Mfam lam) = ENNReal.ofReal lam := by
  have hspec : ∀ z : ℂ, z ∈ spectrum ℂ ((Mfam lam).map (algebraMap ℝ ℂ)) ↔
      z ^ 2 + (lam : ℂ) ^ 2 = 0 := by
    intro z
    rw [mem_spectrum_two]
    simp [Mfam]
    constructor <;> intro h <;> linear_combination h
  refine specRad_eq_of _ _ hlam.le ((lam : ℂ) * Complex.I) ?_ ?_
  · rw [hspec]
    apply Complex.ext <;> simp [sq]
  · intro z hz
    rw [hspec] at hz
    have hre := congr_arg Complex.re hz
    have him := congr_arg Complex.im hz
    simp [sq] at hre him
    have hn : ‖z‖ ^ 2 = lam ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      rcases mul_eq_zero.mp (show z.re * z.im = 0 by linarith) with h | h
      · rw [h] at hre ⊢; nlinarith
      · rw [h] at hre; nlinarith
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - lam), sq_nonneg (‖z‖ + lam)]

theorem family_spec (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1) (d κ : ℕ) (hd : 1 ≤ d)
    (hdκ : d ≤ κ) : 1 < specRad (delayedMatrix (Mfam lam) id (twoDelay d) κ) := by
  let p : ℝ → ℝ := fun μ => μ ^ (2 * d) * (μ ^ 2 - 9) + 9 + lam ^ 2
  have hc : ContinuousOn p (Set.Icc 1 2) := by
    apply Continuous.continuousOn; fun_prop
  have h4 : (4 : ℝ) ≤ 2 ^ (2 * d) := by
    calc (4 : ℝ) = 2 ^ (2 * 1) := by norm_num
      _ ≤ 2 ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h0 : (0 : ℝ) ∈ Set.Ioo (p 2) (p 1) := by
    simp only [p, Set.mem_Ioo, one_pow]
    constructor <;> nlinarith
  obtain ⟨μ, ⟨hμ1, -⟩, hμ⟩ := intermediate_value_Ioo' (by norm_num) hc h0
  have hroot : μ ^ (2 * d) * ((μ - Mfam lam 0 0) * (μ - Mfam lam 1 1)) =
      Mfam lam 0 1 * Mfam lam 1 0 := by
    simp only [p] at hμ
    simp [Mfam]
    linear_combination hμ
  have h01 : Mfam lam 0 1 ≠ 0 := by
    have h9 : (0 : ℝ) < 9 + lam ^ 2 := by positivity
    have : Mfam lam 0 1 = -(9 + lam ^ 2) := by simp [Mfam]
    rw [this]; linarith
  obtain ⟨v, hv, hev⟩ := two_eigen (Mfam lam) h01 d κ hdκ μ hroot
  exact one_lt_specRad_of_eigen _ μ hμ1 v hv hev

/-- For every `λ ∈ (0,1)` and `k ≥ 1`: a 2×2 matrix (1×1 blocks) with `ρ(M) = λ` and a delay
array with zero diagonal and entries `≤ k` such that `ρ(M^{(δ,κ)}) > 1` for all `κ ≥ k`. -/
theorem delayed_unbounded (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (δ : Fin 2 → Fin 2 → ℕ),
      specRad M = ENNReal.ofReal lam ∧ (∀ i, δ i i = 0) ∧ (∀ i j, i ≠ j → δ i j = k) ∧
      (∀ i j, δ i j ≤ k) ∧
      ∀ κ, (∀ i j, δ i j ≤ κ) → 1 < specRad (delayedMatrix M id δ κ) := by
  refine ⟨Mfam lam, twoDelay k, specRad_Mfam lam hlam0, fun i => by simp [twoDelay],
    fun i j hij => by simp [twoDelay, hij],
    fun i j => by unfold twoDelay; split_ifs <;> omega, fun κ hκ => ?_⟩
  exact family_spec lam hlam0 hlam1 k κ hk (by simpa [twoDelay] using hκ 0 1)

/-! ### The two questions -/

/-- **Question 1 is answered no.**  Even in its weakest form (bound required for only one
representative `κ ≥ max δ`, contiguous non-empty blocks, `0 < λ < 1`, `k ≥ 1`) the conjectured
inequality `ρ(M^{(δ)}) ≤ λ^{1/(k+1)}` is false. -/
theorem question1_false :
    ¬ ∀ (n ℓ : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (blk : Fin n → Fin ℓ) (lam : ℝ) (k : ℕ)
        (δ : Fin ℓ → Fin ℓ → ℕ),
        Monotone blk → Function.Surjective blk →
        specRad M = ENNReal.ofReal lam → 0 < lam → lam < 1 → 1 ≤ k →
        (∀ i, δ i i = 0) → (∀ i j, i ≠ j → 1 ≤ δ i j) → (∀ i j, δ i j ≤ k) →
        ∃ κ, (∀ i j, δ i j ≤ κ) ∧
          specRad (delayedMatrix M blk δ κ) ≤ ENNReal.ofReal (lam ^ ((1 : ℝ) / (k + 1))) := by
  intro H
  have hs : (0 : ℝ) < Real.sqrt (1 / 2) := by positivity
  have hs1 : Real.sqrt (1 / 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num
  obtain ⟨κ, hκ, hle⟩ := H 2 2 M₀ id (Real.sqrt (1 / 2)) 1 (twoDelay 1) monotone_id
    Function.surjective_id specRad_M₀ hs hs1 le_rfl (fun i => by simp [twoDelay])
    (fun i j hij => by simp [twoDelay, hij]) (fun i j => by unfold twoDelay; split_ifs <;> omega)
  have hgt := instance_spec κ (by simpa [twoDelay] using hκ 0 1)
  have hlt : ENNReal.ofReal (Real.sqrt (1 / 2) ^ ((1 : ℝ) / (((1 : ℕ) : ℝ) + 1))) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one hs.le hs1 (by norm_num)
  exact absurd (lt_of_lt_of_le hgt hle) (not_lt.mpr hlt.le)

/-- **Question 2 is answered no.**  There is no `f : (0,1) × ℕ → (0,1)` with
`ρ(M^{(δ)}) ≤ f(λ,k)`; in fact (`delayed_unbounded`) it fails at every `(λ, k)` with `k ≥ 1`. -/
theorem question2_false :
    ¬ ∃ f : Set.Ioo (0 : ℝ) 1 → ℕ → Set.Ioo (0 : ℝ) 1,
      ∀ (n ℓ : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (blk : Fin n → Fin ℓ)
        (lam : Set.Ioo (0 : ℝ) 1) (k : ℕ) (δ : Fin ℓ → Fin ℓ → ℕ),
        Monotone blk → Function.Surjective blk →
        specRad M = ENNReal.ofReal lam → 1 ≤ k →
        (∀ i, δ i i = 0) → (∀ i j, i ≠ j → 1 ≤ δ i j) → (∀ i j, δ i j ≤ k) →
        ∃ κ, (∀ i j, δ i j ≤ κ) ∧
          specRad (delayedMatrix M blk δ κ) ≤ ENNReal.ofReal (f lam k) := by
  rintro ⟨f, hf⟩
  let lam : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨M, δ, hM, hdiag, hoff, hk, hbig⟩ :=
    delayed_unbounded (1 / 2) (by norm_num) (by norm_num) 1 le_rfl
  obtain ⟨κ, hκ, hle⟩ := hf 2 2 M id lam 1 δ monotone_id Function.surjective_id hM le_rfl
    hdiag (fun i j hij => (hoff i j hij).ge) hk
  have hgt := hbig κ hκ
  have hlt : ENNReal.ofReal (f lam 1) < 1 := by
    rw [ENNReal.ofReal_lt_one]; exact (f lam 1).2.2
  exact absurd (lt_of_lt_of_le hgt hle) (not_lt.mpr hlt.le)

end ARXP30015
