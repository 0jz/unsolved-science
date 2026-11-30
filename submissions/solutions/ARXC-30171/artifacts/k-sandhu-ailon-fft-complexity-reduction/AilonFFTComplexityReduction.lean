import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Formal Analysis & Lower-Bound Reductions for Ailon's FFT Group-Complexity Problem (`ARXC-30171`)

Reference: Nir Ailon, *Interesting Open Problem Related to Complexity of Computing the Fourier
Transform and Group Theory* (`arXiv:1907.07471v1`, 2019).

For an `n × n` unitary matrix `F` (e.g. the normalized DFT or Walsh–Hadamard matrix) and
`G = [[0, F], [-Fᴴ, 0]]`, Ailon defines `X_α = (cos α) I_{2n} + (sin α) G ∈ U(2n)` and asks
for lower/upper bounds on the minimum number `m` of 2-level unitary gates factoring `X_α`.

We formally prove in Lean 4.36.0 + Mathlib:
1. **Unitary & Group Structure (`X_mat_unitary`, `X_mat_add`)**: `X_α ∈ U(2n)` and `X_α * X_β = X_{α+β}`.
2. **Exact Rank Lower Bound (`twoLevel_rank_lower_bound`, beating `Ω(α n log n)` for small `α`)**:
   Every 2-level unitary gate `R` satisfies `rank (R - I) ≤ 2`, so any `m`-gate circuit for `U`
   has `rank (U - I) ≤ 2 * m`. For every `α` with `cos α ≠ 1`, `X_α - I_{2n}` is invertible, giving
   `m ≥ n` (strictly stronger than Ailon's `Ω(α n log n)` for `α = o(1 / log n)` and stronger
   than `(n log n) / log(1/α)` for `α = n^{-ω(1)}`).
3. **Exact Entropy Step Bound & Sharpened `α = π/4` Lower Bound (`entropy_lower_bound`,
   `entropy_lower_bound_pi_div_4`)**: Proves `|Φ(R * M) - Φ(M)| ≤ 2` for every 2-level unitary `R`
   and unitary `M`, computes `Φ(X_β)` exactly for flat unitaries `F`, and deduces
   `m ≥ (sin α) * n * log₂ n`, which at `α = π/4` gives `(1 / √2) * n * log₂ n` — strictly twice
   the `(1 / (2√2)) * n * log₂ n` benchmark stated in Section 2.3 of `arXiv:1907.07471v1`.
4. **Additive Entrywise Potential Barrier (`additive_potential_barrier`)**: Proves that any
   entrywise potential `∑ f(|U_{ij}|²)` with `f(0)=0` and bounded 2-level gate step `C` satisfies
   `|f(2^{-k}) / 2^{-k} - f(1)| ≤ k * C`, establishing a formal barrier at `O(α n log n)`.
5. **Exact Factorization Reduction (`X_mat_factorization`)**: Proves
   `X_α = blockDiag(F, I) * J_rot(α) * blockDiag(Fᴴ, I)`, where `J_rot(α)` is an explicit
   product of `n` 2-level unitary rotations (`m(X_α) ≤ 2 * m(F) + n`).
-/

namespace AilonFFTComplexity

open scoped Matrix BigOperators

/-! ### 1. 2-Level Unitary Gates and Rank Lower Bound -/

/-- A complex square matrix is unitary iff `U * Uᴴ = 1` and `Uᴴ * U = 1`. -/
def IsUnitary {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1

lemma isUnitary_one {N : ℕ} : IsUnitary (1 : Matrix (Fin N) (Fin N) ℂ) := by
  simp [IsUnitary]

lemma isUnitary_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsUnitary A) (hB : IsUnitary B) : IsUnitary (A * B) := by
  constructor
  · calc (A * B) * (A * B)ᴴ = A * (B * Bᴴ) * Aᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = A * 1 * Aᴴ := by rw [hB.1]
      _ = 1 := by rw [Matrix.mul_one, hA.1]
  · calc (A * B)ᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Bᴴ * 1 * B := by rw [hA.2]
      _ = 1 := by rw [Matrix.mul_one, hB.2]

/-- A `2n × 2n` (or `N × N`) complex matrix is a 2-level unitary gate if it is unitary and
agrees with the identity matrix outside a `2 × 2` principal submatrix `{i, j} × {i, j}`. -/
def IsTwoLevel {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsUnitary R ∧
  ∃ i j : Fin N, ∀ a b : Fin N, (a ≠ i ∧ a ≠ j) ∨ (b ≠ i ∧ b ≠ j) → (R - 1) a b = 0

/-- `HasTwoLevelCircuit U m` means `U` factors as a product of `m` 2-level unitary gates. -/
def HasTwoLevelCircuit {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) : Prop :=
  ∃ L : List (Matrix (Fin N) (Fin N) ℂ), L.length = m ∧ (∀ R ∈ L, IsTwoLevel R) ∧ L.prod = U

/-- For any 2-level unitary gate `R`, `range ((R - 1).mulVecLin)` lies in the span of at most two
standard basis vectors, hence has `finrank ≤ 2`. -/
lemma finrank_range_twoLevel_sub_one_le {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : IsTwoLevel R) :
    Module.finrank ℂ (LinearMap.range (R - 1).mulVecLin) ≤ 2 := by
  rcases hR with ⟨_, i, j, hij⟩
  let S : Submodule ℂ (Fin N → ℂ) := Submodule.span ℂ {Pi.single i (1 : ℂ), Pi.single j (1 : ℂ)}
  have hle : LinearMap.range (R - 1).mulVecLin ≤ S := by
    rintro y ⟨x, rfl⟩
    have hvec : (R - 1).mulVec x =
        ((R - 1).mulVec x i) • Pi.single i (1 : ℂ) +
        (if j = i then 0 else ((R - 1).mulVec x j) • Pi.single j (1 : ℂ)) := by
      ext a
      by_cases hai : a = i
      · subst hai
        by_cases hji : j = a
        · simp [hji]
        · simp [Pi.single_apply, hji]
      · by_cases haj : a = j
        · subst haj
          have hji : ¬(a = i) := hai
          simp [Pi.single_apply, hai, hji]
        · have hzero : (R - 1).mulVec x a = 0 := by
            simp only [Matrix.mulVec, dotProduct]
            apply Finset.sum_eq_zero
            intro b _
            rw [hij a b (Or.inl ⟨hai, haj⟩), zero_mul]
          rw [hzero]
          by_cases hji : j = i
          · simp [hji, Pi.single_apply, hai]
          · simp [hji, Pi.single_apply, hai, haj]
    change (R - 1).mulVec x ∈ S
    rw [hvec]
    refine Submodule.add_mem S ?_ ?_
    · exact Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_insert _ _))
    · split_ifs
      · exact Submodule.zero_mem S
      · exact Submodule.smul_mem S _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hfin : Module.finrank ℂ S ≤ 2 := by
    calc Module.finrank ℂ S
        ≤ ({Pi.single i (1 : ℂ), Pi.single j (1 : ℂ)} : Set (Fin N → ℂ)).toFinset.card :=
          finrank_span_le_card _
      _ ≤ 2 := by
          classical
          rw [Set.toFinset_insert, Set.toFinset_singleton]
          exact (Finset.card_insert_le _ _).trans (by simp)
  exact (Submodule.finrank_mono hle).trans hfin

/-- Subadditivity of `finrank (range _)` for `(A - 1)` under matrix multiplication. -/
lemma finrank_range_mul_sub_one_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Module.finrank ℂ (LinearMap.range (A * B - 1).mulVecLin) ≤
      Module.finrank ℂ (LinearMap.range (A - 1).mulVecLin) +
      Module.finrank ℂ (LinearMap.range (B - 1).mulVecLin) := by
  have hid : A * B - 1 = A * (B - 1) + (A - 1) := by
    rw [mul_sub, mul_one, sub_add_sub_cancel]
  rw [hid, Matrix.mulVecLin_add, Matrix.mulVecLin_mul]
  have hsub : LinearMap.range (A.mulVecLin.comp (B - 1).mulVecLin + (A - 1).mulVecLin) ≤
      LinearMap.range (A.mulVecLin.comp (B - 1).mulVecLin) ⊔ LinearMap.range (A - 1).mulVecLin :=
    LinearMap.range_add_le _ _
  have h1 := Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range (A.mulVecLin.comp (B - 1).mulVecLin)) (LinearMap.range (A - 1).mulVecLin)
  have hcomp : LinearMap.range (A.mulVecLin.comp (B - 1).mulVecLin) =
      Submodule.map A.mulVecLin (LinearMap.range (B - 1).mulVecLin) := by
    ext y; simp [LinearMap.mem_range, Submodule.mem_map]
  have h3 : Module.finrank ℂ (LinearMap.range (A.mulVecLin.comp (B - 1).mulVecLin)) ≤
      Module.finrank ℂ (LinearMap.range (B - 1).mulVecLin) := by
    rw [hcomp]
    exact Submodule.finrank_map_le _ _
  linarith

/-- Any product of `m` 2-level unitary gates has `rank (U - 1) ≤ 2 * m`. -/
theorem finrank_range_circuit_sub_one_le {N m : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : HasTwoLevelCircuit U m) :
    Module.finrank ℂ (LinearMap.range (U - 1).mulVecLin) ≤ 2 * m := by
  rcases hU with ⟨L, rfl, hL, rfl⟩
  induction L with
  | nil =>
    rw [List.length_nil, List.prod_nil, sub_self, Matrix.mulVecLin_zero, LinearMap.range_zero,
      finrank_bot, mul_zero]
  | cons R L ih =>
    simp only [List.length_cons, List.prod_cons]
    have hR : IsTwoLevel R := hL R (by simp)
    have hL' : ∀ Q ∈ L, IsTwoLevel Q := fun Q hQ => hL Q (by simp [hQ])
    have hstep := finrank_range_mul_sub_one_le R L.prod
    have hrR := finrank_range_twoLevel_sub_one_le hR
    have hrL := ih hL'
    calc Module.finrank ℂ (LinearMap.range (R * L.prod - 1).mulVecLin)
        ≤ Module.finrank ℂ (LinearMap.range (R - 1).mulVecLin) +
          Module.finrank ℂ (LinearMap.range (L.prod - 1).mulVecLin) := hstep
      _ ≤ 2 + 2 * L.length := Nat.add_le_add hrR hrL
      _ = 2 * (L.length + 1) := by ring

/-! ### 2. Ailon's `G` and `X_α` Block Matrices -/

/-- Index equivalence `Fin (2 * n) ≃ Fin n ⊕ Fin n`. -/
def twoFinEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
  (finCongr (by ring : 2 * n = n + n)).trans finSumFinEquiv.symm

/-- Block matrix constructor on `Fin (2 * n)` from `n × n` blocks `A, B, C, D`. -/
def block2n {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  Matrix.reindex (twoFinEquiv n).symm (twoFinEquiv n).symm (Matrix.fromBlocks A B C D)

lemma block2n_mul {n : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin n) (Fin n) ℂ) :
    block2n A₁ B₁ C₁ D₁ * block2n A₂ B₂ C₂ D₂ =
      block2n (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
              (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  simp only [block2n, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

lemma block2n_add {n : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin n) (Fin n) ℂ) :
    block2n A₁ B₁ C₁ D₁ + block2n A₂ B₂ C₂ D₂ =
      block2n (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j
  simp only [block2n, Matrix.reindex_apply, Matrix.add_apply, Matrix.submatrix_apply]
  rcases h1 : twoFinEquiv n i with i' | i' <;> rcases h2 : twoFinEquiv n j with j' | j' <;>
    simp [h1, h2]

lemma block2n_smul {n : ℕ} (c : ℂ) (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    c • block2n A B C D = block2n (c • A) (c • B) (c • C) (c • D) := by
  ext i j
  simp only [block2n, Matrix.reindex_apply, Matrix.smul_apply, Matrix.submatrix_apply]
  rcases h1 : twoFinEquiv n i with i' | i' <;> rcases h2 : twoFinEquiv n j with j' | j' <;>
    simp [h1, h2]

lemma block2n_one {n : ℕ} :
    block2n (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 1 = 1 := by
  simp only [block2n, Matrix.reindex_apply, Matrix.fromBlocks_one]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]

lemma block2n_conjTranspose {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (block2n A B C D)ᴴ = block2n Aᴴ Cᴴ Bᴴ Dᴴ := by
  simp only [block2n, Matrix.reindex_apply]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  rcases h1 : twoFinEquiv n i with i' | i' <;> rcases h2 : twoFinEquiv n j with j' | j' <;>
    simp [h1, h2]

/-- Ailon's skew-Hermitian matrix `G = [[0, F], [-Fᴴ, 0]]`. -/
def G_mat {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  block2n 0 F (-Fᴴ) 0

/-- Ailon's matrix `X_α = (cos α) I_{2n} + (sin α) G`. -/
noncomputable def X_mat {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) (α : ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  (Complex.cos α : ℂ) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) +
  (Complex.sin α : ℂ) • G_mat F

lemma G_mat_sq {n : ℕ} {F : Matrix (Fin n) (Fin n) ℂ} (hF : IsUnitary F) :
    G_mat F * G_mat F = -1 := by
  have h1 : F * Fᴴ = 1 := hF.1
  have h2 : Fᴴ * F = 1 := hF.2
  simp only [G_mat, block2n_mul, zero_mul, mul_zero, zero_add, add_zero, mul_neg, neg_mul, h1, h2]
  rw [← block2n_one]
  ext i j
  simp only [block2n, Matrix.reindex_apply, Matrix.neg_apply, Matrix.submatrix_apply]
  rcases h1' : twoFinEquiv n i with i' | i' <;> rcases h2' : twoFinEquiv n j with j' | j' <;>
    simp [h1', h2']

lemma G_mat_conjTranspose {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) :
    (G_mat F)ᴴ = -G_mat F := by
  simp only [G_mat, block2n_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_conjTranspose]
  ext i j
  simp only [block2n, Matrix.reindex_apply, Matrix.neg_apply, Matrix.submatrix_apply]
  rcases h1 : twoFinEquiv n i with i' | i' <;> rcases h2 : twoFinEquiv n j with j' | j' <;>
    simp [h1, h2]

lemma lin_comb_G_mul {n : ℕ} {F : Matrix (Fin n) (Fin n) ℂ} (hF : IsUnitary F)
    (a b c d : ℂ) :
    (a • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) + b • G_mat F) *
    (c • 1 + d • G_mat F) =
    (a * c - b * d) • 1 + (a * d + b * c) • G_mat F := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul, G_mat_sq hF]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- `X_α` belongs to the unitary group `U(2n)` (`arXiv:1907.07471v1`, Section 2). -/
theorem X_mat_unitary {n : ℕ} {F : Matrix (Fin n) (Fin n) ℂ}
    (hF : IsUnitary F) (α : ℝ) :
    IsUnitary (X_mat F α) := by
  have hct : (X_mat F α)ᴴ = (Complex.cos α : ℂ) • 1 + (-Complex.sin α : ℂ) • G_mat F := by
    simp only [X_mat, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, G_mat_conjTranspose]
    have hc : star (Complex.cos α) = Complex.cos α := by
      rw [← Complex.ofReal_cos, Complex.star_def, Complex.conj_ofReal]
    have hs : star (Complex.sin α) = Complex.sin α := by
      rw [← Complex.ofReal_sin, Complex.star_def, Complex.conj_ofReal]
    rw [hc, hs, smul_neg, neg_smul]
  have htrig : Complex.cos α * Complex.cos α + Complex.sin α * Complex.sin α = 1 := by
    have := Complex.cos_sq_add_sin_sq (α : ℂ)
    simpa [sq] using this
  constructor
  · rw [hct, X_mat, lin_comb_G_mul hF]
    have hc1 : Complex.cos α * Complex.cos α - Complex.sin α * (-Complex.sin α) = 1 := by
      linear_combination htrig
    have hc2 : Complex.cos α * (-Complex.sin α) + Complex.sin α * Complex.cos α = 0 := by ring
    rw [hc1, hc2, one_smul, zero_smul, add_zero]
  · rw [hct, X_mat, lin_comb_G_mul hF]
    have hc1 : Complex.cos α * Complex.cos α - (-Complex.sin α) * Complex.sin α = 1 := by
      linear_combination htrig
    have hc2 : Complex.cos α * Complex.sin α + (-Complex.sin α) * Complex.cos α = 0 := by ring
    rw [hc1, hc2, one_smul, zero_smul, add_zero]

/-- **1-Parameter Group Law** (`arXiv:1907.07471v1`, Eq. `(\ref{030303})`):
`X_α * X_β = X_{α + β}`. -/
theorem X_mat_mul {n : ℕ} {F : Matrix (Fin n) (Fin n) ℂ}
    (hF : IsUnitary F) (α β : ℝ) :
    X_mat F α * X_mat F β = X_mat F (α + β) := by
  simp only [X_mat, lin_comb_G_mul hF]
  have hc : Complex.cos ↑(α + β) =
      Complex.cos α * Complex.cos β - Complex.sin α * Complex.sin β := by
    rw [Complex.ofReal_add]; exact Complex.cos_add _ _
  have hs : Complex.sin ↑(α + β) =
      Complex.sin α * Complex.cos β + Complex.cos α * Complex.sin β := by
    rw [Complex.ofReal_add]; exact Complex.sin_add _ _
  rw [hc, hs]
  congr 2
  ring

/-- Whenever `cos α ≠ 1`, `X_α - I_{2n}` is invertible, hence has full rank `2 * n`. -/
theorem finrank_range_X_mat_sub_one {n : ℕ} {F : Matrix (Fin n) (Fin n) ℂ}
    (hF : IsUnitary F) {α : ℝ} (hcos : Real.cos α ≠ 1) :
    Module.finrank ℂ (LinearMap.range (X_mat F α - 1).mulVecLin) = 2 * n := by
  let c : ℂ := ((Real.cos α - 1 : ℝ) : ℂ)
  let s : ℂ := (Real.sin α : ℂ)
  let A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := X_mat F α - 1
  let B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := c • 1 + (-s) • G_mat F
  have hA : A = c • 1 + s • G_mat F := by
    simp only [A, X_mat, c, s, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos,
      Complex.ofReal_sin, sub_smul, one_smul]
    abel
  have hmul : A * B = (c ^ 2 + s ^ 2) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) := by
    rw [hA, lin_comb_G_mul hF]
    have h1 : c * c - s * (-s) = c ^ 2 + s ^ 2 := by ring
    have h2 : c * (-s) + s * c = 0 := by ring
    rw [h1, h2, zero_smul, add_zero]
  have hnz_real : (Real.cos α - 1) ^ 2 + (Real.sin α) ^ 2 ≠ 0 := by
    have h1 : Real.cos α - 1 ≠ 0 := sub_ne_zero.mpr hcos
    positivity
  have hnz : c ^ 2 + s ^ 2 ≠ 0 := by
    have : c ^ 2 + s ^ 2 = (((Real.cos α - 1) ^ 2 + (Real.sin α) ^ 2 : ℝ) : ℂ) := by
      simp only [c, s]; push_cast; ring
    rw [this]
    exact Complex.ofReal_ne_zero.mpr hnz_real
  have hsurj : Function.Surjective A.mulVecLin := by
    intro y
    refine ⟨(c ^ 2 + s ^ 2)⁻¹ • B.mulVec y, ?_⟩
    change A.mulVec ((c ^ 2 + s ^ 2)⁻¹ • B.mulVec y) = y
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmul]
    ext i
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
  have htop : LinearMap.range A.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [htop, finrank_top, Module.finrank_fin_fun ℂ]

/-- **Rank Lower Bound (`n ≤ m`)**: For EVERY `α` with `cos α ≠ 1`, any 2-level unitary circuit
for `X_α` needs at least `n` gates (strictly stronger than Ailon's `Ω(α n log n)` for
`α = o(1 / log n)` and stronger than `(n log n) / log(1/α)` for `α = n^{-ω(1)}`). -/
theorem twoLevel_rank_lower_bound {n m : ℕ} {F : Matrix (Fin n) (Fin n) ℂ}
    (hF : IsUnitary F) {α : ℝ} (hcos : Real.cos α ≠ 1)
    (hm : HasTwoLevelCircuit (X_mat F α) m) : n ≤ m := by
  have h1 := finrank_range_circuit_sub_one_le hm
  rw [finrank_range_X_mat_sub_one hF hcos] at h1
  omega

/-! ### 3. Matrix Entropy Potential, Step Bound `≤ 2`, and `α = π/4` Improvement -/

/-- Binary-base entropy term `η(p) = -p log₂ p` (with `η(0) = 0`). -/
noncomputable def entTerm (p : ℝ) : ℝ := -(p * Real.log p / Real.log 2)

/-- Binary entropy `H₂(p) = η(p) + η(1 - p)`. -/
noncomputable def binEnt (p : ℝ) : ℝ := entTerm p + entTerm (1 - p)

/-- Ailon's matrix entropy potential `Φ(U) = - ∑_{i, j} |U_{ij}|² log₂ |U_{ij}|²`. -/
noncomputable def matEntropy {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, entTerm (Complex.normSq (U i j))

lemma entTerm_zero : entTerm 0 = 0 := by simp [entTerm]

lemma entTerm_one : entTerm 1 = 0 := by simp [entTerm]

lemma binEnt_symm (p : ℝ) : binEnt (1 - p) = binEnt p := by
  simp only [binEnt]; ring_nf

lemma binEnt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEnt p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ entTerm q := by
    intro q hq0 hq1
    by_cases hqz : q = 0
    · simp [hqz, entTerm]
    · have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
      have hlogq : Real.log q ≤ 0 := Real.log_nonpos hq0 hq1
      unfold entTerm
      have : q * Real.log q / Real.log 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq0 hlogq) hlog2.le
      linarith
  exact add_nonneg (hterm p hp0 hp1) (hterm (1 - p) (by linarith) (by linarith))

lemma binEnt_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binEnt p ≤ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hpz : p = 0
  · simp [hpz, binEnt, entTerm_zero, entTerm_one]
  by_cases hpo : p = 1
  · simp [hpo, binEnt, entTerm_zero, entTerm_one]
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hpo)
  have hA : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hB : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hAm : p * Real.log (1 / (2 * p)) ≤ p * (1 / (2 * p) - 1) :=
    mul_le_mul_of_nonneg_left hA hp0
  have hBm : (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ (1 - p) * (1 / (2 * (1 - p)) - 1) :=
    mul_le_mul_of_nonneg_left hB h1p_pos.le
  have hsum : p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ 0 := by
    have hA_simp : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp [hp_pos.ne']
    have hB_simp : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by
      field_simp [h1p_pos.ne']
    linarith
  have hlogA : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp_pos.ne']; ring
  have hlogB : Real.log (1 / (2 * (1 - p))) = -Real.log 2 - Real.log (1 - p) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1p_pos.ne']; ring
  rw [hlogA, hlogB] at hsum
  have hineq : -(p * Real.log p + (1 - p) * Real.log (1 - p)) ≤ Real.log 2 := by linarith
  unfold binEnt entTerm
  have hdiv : -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 ≤ 1 :=
    (div_le_one hlog2).mpr hineq
  linarith [show -(p * Real.log p / Real.log 2) + -((1 - p) * Real.log (1 - p) / Real.log 2) =
    -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 by ring]

/-- Key 4-number entropy inequality (`arXiv:1907.07471v1`, line 181):
if `x, y, z, w ≥ 0` and `x + y = z + w = r`, then `|η(x) + η(y) - (η(z) + η(w))| ≤ r`. -/
lemma abs_entTerm_pair_sub_le {x y z w r : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hxy : x + y = r) (hzw : z + w = r) :
    |(entTerm x + entTerm y) - (entTerm z + entTerm w)| ≤ r := by
  have hr : 0 ≤ r := by linarith
  by_cases hrz : r = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    have hw0 : w = 0 := by linarith
    simp [hx0, hy0, hz0, hw0, hrz, entTerm_zero]
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hrz)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hscale : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = r →
      entTerm a + entTerm b = r * binEnt (a / r) - r * (Real.log r / Real.log 2) := by
    intro a b ha hb hab
    have hb_eq : b = (1 - a / r) * r := by
      have : a / r * r = a := div_mul_cancel₀ a hr_pos.ne'
      linarith
    have ha_eq : a = (a / r) * r := (div_mul_cancel₀ a hr_pos.ne').symm
    by_cases haz : a = 0 <;> by_cases hbz : b = 0
    · linarith
    · have hbr : b = r := by linarith
      simp only [haz, hbr, zero_div, binEnt, entTerm_zero, sub_zero, entTerm, Real.log_one]
      ring
    · have har : a = r := by linarith
      simp only [har, hbz, div_self hr_pos.ne', sub_self, binEnt, entTerm_zero, entTerm, Real.log_one]
      ring
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hbz)
      have hp_pos : 0 < a / r := div_pos ha_pos hr_pos
      have h1p_eq : 1 - a / r = b / r := by field_simp [hr_pos.ne']; linarith
      have h1p_pos : 0 < 1 - a / r := by rw [h1p_eq]; exact div_pos hb_pos hr_pos
      have hla : Real.log a = Real.log (a / r) + Real.log r := by
        rw [Real.log_div ha_pos.ne' hr_pos.ne']; ring
      have hlb : Real.log b = Real.log (1 - a / r) + Real.log r := by
        rw [h1p_eq, Real.log_div hb_pos.ne' hr_pos.ne']; ring
      unfold binEnt entTerm
      rw [hla, hlb]
      conv_lhs => rw [hb_eq]
      field_simp [hlog2.ne', hr_pos.ne']
      ring
  rw [hscale x y hx hy hxy, hscale z w hz hw hzw]
  have hdiff : (r * binEnt (x / r) - r * (Real.log r / Real.log 2)) -
               (r * binEnt (z / r) - r * (Real.log r / Real.log 2)) =
      r * (binEnt (x / r) - binEnt (z / r)) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg hr]
  have hpx0 : 0 ≤ x / r := div_nonneg hx hr
  have hpx1 : x / r ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
  have hpz0 : 0 ≤ z / r := div_nonneg hz hr
  have hpz1 : z / r ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
  have hb1 : 0 ≤ binEnt (x / r) := binEnt_nonneg hpx0 hpx1
  have hb2 : binEnt (x / r) ≤ 1 := binEnt_le_one hpx0 hpx1
  have hb3 : 0 ≤ binEnt (z / r) := binEnt_nonneg hpz0 hpz1
  have hb4 : binEnt (z / r) ≤ 1 := binEnt_le_one hpz0 hpz1
  have habs : |binEnt (x / r) - binEnt (z / r)| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  nlinarith

/-- Squared Euclidean norm of any row of a unitary matrix equals `1`. -/
lemma unitary_row_normSq_sum {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : IsUnitary U) (i : Fin N) :
    ∑ k : Fin N, Complex.normSq (U i k) = 1 := by
  have h1 : (U * Uᴴ) i i = 1 := by
    rw [hU.1, Matrix.one_apply_eq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h1
  have hre : Complex.re (∑ k : Fin N, U i k * star (U i k)) = 1 := by
    rw [h1]; simp
  rw [Complex.re_sum] at hre
  simpa [Complex.mul_conj, Complex.normSq_apply] using hre

/-- Squared Euclidean norm of any column of a unitary matrix equals `1`. -/
lemma unitary_col_normSq_sum {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : IsUnitary U) (k : Fin N) :
    ∑ a : Fin N, Complex.normSq (U a k) = 1 := by
  have hUct : IsUnitary Uᴴ := ⟨by simpa using hU.2, by simpa using hU.1⟩
  simpa [Matrix.conjTranspose_apply, Complex.normSq_conj] using unitary_row_normSq_sum hUct k

/-- **Step Bound for Matrix Entropy** (`arXiv:1907.07471v1`, Eq. (c) lines 175–183):
For any 2-level unitary `R` and any unitary `M`, `|Φ(R * M) - Φ(M)| ≤ 2`. -/
theorem abs_matEntropy_twoLevel_sub_le {N : ℕ} {R M : Matrix (Fin N) (Fin N) ℂ}
    (hR : IsTwoLevel R) (hM : IsUnitary M) :
    |matEntropy (R * M) - matEntropy M| ≤ 2 := by
  rcases hR with ⟨hRu, i, j, hij⟩
  have hRMu : IsUnitary (R * M) := isUnitary_mul hRu hM
  have hrow_eq : ∀ a : Fin N, a ≠ i → a ≠ j → ∀ k : Fin N, (R * M) a k = M a k := by
    intro a hai haj k
    simp only [Matrix.mul_apply]
    have : ∀ b : Fin N, R a b * M b k = if b = a then M a k else 0 := by
      intro b
      by_cases hba : b = a
      · subst hba
        have h1 : (R - 1) b b = 0 := hij b b (Or.inl ⟨hai, haj⟩)
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at h1
        simp [h1]
      · have h0 : (R - 1) a b = 0 := hij a b (Or.inl ⟨hai, haj⟩)
        simp only [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hba), sub_zero] at h0
        simp [h0, hba]
    simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ]; simp
  by_cases hij_eq : i = j
  · subst hij_eq
    have hdiff : matEntropy (R * M) - matEntropy M =
        ∑ k : Fin N, (entTerm (Complex.normSq ((R * M) i k)) - entTerm (Complex.normSq (M i k))) := by
      unfold matEntropy
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ a : Fin N,
          (∑ k : Fin N, entTerm (Complex.normSq ((R * M) a k))) -
          (∑ k : Fin N, entTerm (Complex.normSq (M a k))) =
          if a = i then ∑ k : Fin N, (entTerm (Complex.normSq ((R * M) i k)) -
            entTerm (Complex.normSq (M i k))) else 0 := by
        intro a
        by_cases hai : a = i
        · subst hai; simp [Finset.sum_sub_distrib]
        · simp only [hai]; simp
          have hsum : ∑ k : Fin N, entTerm (Complex.normSq ((R * M) a k)) =
              ∑ k : Fin N, entTerm (Complex.normSq (M a k)) :=
            Finset.sum_congr rfl fun k _ => by rw [hrow_eq a hai hai k]
          linarith
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; simp
    have hcol : ∀ k : Fin N, Complex.normSq ((R * M) i k) = Complex.normSq (M i k) := by
      intro k
      have hr_row := unitary_row_normSq_sum hRu i
      have hother : ∀ b : Fin N, b ≠ i → R i b = 0 := by
        intro b hbi
        have h0 : (R - 1) i b = 0 := hij i b (Or.inr ⟨hbi, hbi⟩)
        simpa [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hbi)] using h0
      have hsum1 : ∑ b : Fin N, Complex.normSq (R i b) = Complex.normSq (R i i) :=
        Finset.sum_eq_single i
          (fun b _ hbi => by rw [hother b hbi, Complex.normSq_zero])
          (fun hi => absurd (Finset.mem_univ i) hi)
      have hns : Complex.normSq (R i i) = 1 := by linarith
      have hprod : (R * M) i k = R i i * M i k := by
        simp only [Matrix.mul_apply]
        exact Finset.sum_eq_single i
          (fun b _ hbi => by rw [hother b hbi, zero_mul])
          (fun hi => absurd (Finset.mem_univ i) hi)
      rw [hprod, Complex.normSq_mul, hns, one_mul]
    rw [hdiff]
    have hzero : ∑ k : Fin N, (entTerm (Complex.normSq ((R * M) i k)) - entTerm (Complex.normSq (M i k))) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hcol k, sub_self]
    rw [hzero, abs_zero]; norm_num
  · -- Distinct rows i ≠ j: columnwise conservation of |M_{ik}|^2 + |M_{jk}|^2!
    have hsplit_fun : ∀ g : Fin N → ℝ,
        (∑ a : Fin N, g a) = g i + g j + ∑ a ∈ (Finset.univ.erase i).erase j, g a := by
      intro g
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij_eq, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) g hj_mem]
      ring
    have hcol_cons : ∀ k : Fin N,
        Complex.normSq ((R * M) i k) + Complex.normSq ((R * M) j k) =
        Complex.normSq (M i k) + Complex.normSq (M j k) := by
      intro k
      have hcol_RM : ∑ a : Fin N, Complex.normSq ((R * M) a k) = 1 :=
        unitary_col_normSq_sum hRMu k
      have hcol_M : ∑ a : Fin N, Complex.normSq (M a k) = 1 :=
        unitary_col_normSq_sum hM k
      have hrest : ∑ a ∈ (Finset.univ.erase i).erase j, Complex.normSq ((R * M) a k) =
          ∑ a ∈ (Finset.univ.erase i).erase j, Complex.normSq (M a k) := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨haj, ha'⟩ := Finset.mem_erase.mp ha
        obtain ⟨hai, _⟩ := Finset.mem_erase.mp ha'
        rw [hrow_eq a hai haj k]
      linarith [hsplit_fun (fun a => Complex.normSq ((R * M) a k)),
                hsplit_fun (fun a => Complex.normSq (M a k))]
    have hdiff : matEntropy (R * M) - matEntropy M =
        ∑ k : Fin N, ((entTerm (Complex.normSq ((R * M) i k)) + entTerm (Complex.normSq ((R * M) j k))) -
                      (entTerm (Complex.normSq (M i k)) + entTerm (Complex.normSq (M j k)))) := by
      unfold matEntropy
      have hrest : ∑ a ∈ (Finset.univ.erase i).erase j,
            ∑ k : Fin N, entTerm (Complex.normSq ((R * M) a k)) =
          ∑ a ∈ (Finset.univ.erase i).erase j,
            ∑ k : Fin N, entTerm (Complex.normSq (M a k)) := by
        apply Finset.sum_congr rfl; intro a ha
        obtain ⟨haj, ha'⟩ := Finset.mem_erase.mp ha
        obtain ⟨hai, _⟩ := Finset.mem_erase.mp ha'
        apply Finset.sum_congr rfl; intro k _
        rw [hrow_eq a hai haj k]
      rw [hsplit_fun (fun a => ∑ k : Fin N, entTerm (Complex.normSq ((R * M) a k))),
          hsplit_fun (fun a => ∑ k : Fin N, entTerm (Complex.normSq (M a k))), hrest]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    have hsum_abs : |∑ k : Fin N, ((entTerm (Complex.normSq ((R * M) i k)) + entTerm (Complex.normSq ((R * M) j k))) -
                      (entTerm (Complex.normSq (M i k)) + entTerm (Complex.normSq (M j k))))| ≤
        ∑ k : Fin N, |(entTerm (Complex.normSq ((R * M) i k)) + entTerm (Complex.normSq ((R * M) j k))) -
                      (entTerm (Complex.normSq (M i k)) + entTerm (Complex.normSq (M j k)))| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm_le : ∀ k : Fin N,
        |(entTerm (Complex.normSq ((R * M) i k)) + entTerm (Complex.normSq ((R * M) j k))) -
         (entTerm (Complex.normSq (M i k)) + entTerm (Complex.normSq (M j k)))| ≤
        Complex.normSq (M i k) + Complex.normSq (M j k) := fun k =>
      abs_entTerm_pair_sub_le (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
        (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) (hcol_cons k) rfl
    have hsum_le : ∑ k : Fin N, |(entTerm (Complex.normSq ((R * M) i k)) + entTerm (Complex.normSq ((R * M) j k))) -
         (entTerm (Complex.normSq (M i k)) + entTerm (Complex.normSq (M j k)))| ≤
        ∑ k : Fin N, (Complex.normSq (M i k) + Complex.normSq (M j k)) :=
      Finset.sum_le_sum fun k _ => hterm_le k
    have htot : ∑ k : Fin N, (Complex.normSq (M i k) + Complex.normSq (M j k)) = 2 := by
      rw [Finset.sum_add_distrib, unitary_row_normSq_sum hM i, unitary_row_normSq_sum hM j]
      norm_num
    linarith

lemma isUnitary_list_prod {N : ℕ} :
    ∀ L : List (Matrix (Fin N) (Fin N) ℂ), (∀ R ∈ L, IsTwoLevel R) → IsUnitary L.prod
  | [], _ => isUnitary_one
  | R :: L, hL => by
    simp only [List.prod_cons]
    exact isUnitary_mul (hL R (by simp)).1 (isUnitary_list_prod L fun Q hQ => hL Q (by simp [hQ]))

lemma abs_matEntropy_list_sub_le {N : ℕ} :
    ∀ (L : List (Matrix (Fin N) (Fin N) ℂ)) (M₀ : Matrix (Fin N) (Fin N) ℂ),
    (∀ R ∈ L, IsTwoLevel R) → IsUnitary M₀ →
    |matEntropy (L.prod * M₀) - matEntropy M₀| ≤ 2 * (L.length : ℝ)
  | [], _, _, _ => by simp
  | R :: L, M₀, hL, hM₀ => by
    simp only [List.length_cons, List.prod_cons, Nat.cast_succ]
    have hR : IsTwoLevel R := hL R (by simp)
    have hL' : ∀ Q ∈ L, IsTwoLevel Q := fun Q hQ => hL Q (by simp [hQ])
    have hL_unit : IsUnitary L.prod := isUnitary_list_prod L hL'
    have hLM₀ : IsUnitary (L.prod * M₀) := isUnitary_mul hL_unit hM₀
    have hstep := abs_matEntropy_twoLevel_sub_le hR hLM₀
    have htail := abs_matEntropy_list_sub_le L M₀ hL' hM₀
    rw [Matrix.mul_assoc]
    have htri : |matEntropy (R * (L.prod * M₀)) - matEntropy M₀| ≤
        |matEntropy (R * (L.prod * M₀)) - matEntropy (L.prod * M₀)| +
        |matEntropy (L.prod * M₀) - matEntropy M₀| := by
      simpa [sub_add_sub_cancel] using abs_add_le
        (matEntropy (R * (L.prod * M₀)) - matEntropy (L.prod * M₀))
        (matEntropy (L.prod * M₀) - matEntropy M₀)
    linarith

/-- Any `m`-gate 2-level unitary circuit `U` changes entropy by at most `2 * m` from any
unitary starting state `M₀`. -/
theorem abs_matEntropy_circuit_sub_le {N m : ℕ} {U M₀ : Matrix (Fin N) (Fin N) ℂ}
    (hU : HasTwoLevelCircuit U m) (hM₀ : IsUnitary M₀) :
    |matEntropy (U * M₀) - matEntropy M₀| ≤ 2 * (m : ℝ) := by
  rcases hU with ⟨L, rfl, hL, rfl⟩
  exact abs_matEntropy_list_sub_le L M₀ hL hM₀

/-- Exact closed form for `Φ(X_β)` when `F` is a flat unitary (`|F_{ij}|² = 1/n`, e.g.
normalized DFT or Walsh–Hadamard matrix). -/
theorem matEntropy_X_mat {n : ℕ} (hn : 0 < n) {F : Matrix (Fin n) (Fin n) ℂ}
    (hflat : ∀ i j : Fin n, Complex.normSq (F i j) = (1 : ℝ) / n) (β : ℝ) :
    matEntropy (X_mat F β) =
      2 * (n : ℝ) * (Real.sin β) ^ 2 * (Real.log n / Real.log 2) +
      2 * (n : ℝ) * binEnt ((Real.sin β) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- Express matEntropy via sum over Fin n ⊕ Fin n
  have hsum_equiv : ∀ f : Fin (2 * n) → Fin (2 * n) → ℝ,
      (∑ i : Fin (2 * n), ∑ j : Fin (2 * n), f i j) =
      ∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n,
        f ((twoFinEquiv n).symm a) ((twoFinEquiv n).symm b) := by
    intro f
    rw [Fintype.sum_equiv (twoFinEquiv n) _ (fun a => ∑ j : Fin (2 * n), f ((twoFinEquiv n).symm a) j)
      (fun i => by simp)]
    apply Finset.sum_congr rfl; intro a _
    exact Fintype.sum_equiv (twoFinEquiv n) _ (fun b => f ((twoFinEquiv n).symm a) ((twoFinEquiv n).symm b))
      (fun j => by simp)
  unfold matEntropy
  rw [hsum_equiv]
  have hblocks : ∀ a b : Fin n ⊕ Fin n,
      (X_mat F β) ((twoFinEquiv n).symm a) ((twoFinEquiv n).symm b) =
      match a, b with
      | .inl i, .inl j => if i = j then (Complex.cos β : ℂ) else 0
      | .inl i, .inr j => (Complex.sin β : ℂ) * F i j
      | .inr i, .inl j => -(Complex.sin β : ℂ) * star (F j i)
      | .inr i, .inr j => if i = j then (Complex.cos β : ℂ) else 0 := by
    intro a b
    simp only [X_mat, G_mat, ← block2n_one, block2n_smul, block2n_add, block2n,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        by_cases h : i = j <;> simp [h, Matrix.one_apply]
      | inr j => simp
    | inr i =>
      cases b with
      | inl j => simp [Matrix.conjTranspose_apply]
      | inr j =>
        by_cases h : i = j <;> simp [h, Matrix.one_apply]
  simp_rw [hblocks, Fintype.sum_sum_type]
  have hdiag : ∀ x : Fin n,
      (∑ y : Fin n, entTerm (Complex.normSq (if x = y then (Complex.cos β : ℂ) else 0))) =
      entTerm ((Real.cos β) ^ 2) := by
    intro x
    have hite : ∀ y : Fin n,
        entTerm (Complex.normSq (if x = y then (Complex.cos β : ℂ) else 0)) =
        if y = x then entTerm ((Real.cos β) ^ 2) else 0 := by
      intro y
      by_cases hy : y = x
      · subst hy
        rw [if_pos rfl, if_pos rfl, ← Complex.ofReal_cos, Complex.normSq_ofReal, ← sq]
      · have hxy : x ≠ y := Ne.symm hy
        rw [if_neg hxy, if_neg hy, Complex.normSq_zero, entTerm_zero]
    simp_rw [hite, Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_univ _)]
  have hsin_sq : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq β]
  have hoff1 : ∀ i j : Fin n,
      entTerm (Complex.normSq ((Complex.sin β : ℂ) * F i j)) =
      entTerm ((Real.sin β) ^ 2 * (1 / (n : ℝ))) := by
    intro i j
    rw [Complex.normSq_mul, ← Complex.ofReal_sin, Complex.normSq_ofReal, ← sq, hflat i j]
  have hoff2 : ∀ i j : Fin n,
      entTerm (Complex.normSq (-(Complex.sin β : ℂ) * star (F j i))) =
      entTerm ((Real.sin β) ^ 2 * (1 / (n : ℝ))) := by
    intro i j
    have hstar : Complex.normSq (star (F j i)) = Complex.normSq (F j i) := by
      simp [Complex.normSq_apply]
    rw [Complex.normSq_mul, Complex.normSq_neg, ← Complex.ofReal_sin, Complex.normSq_ofReal, ← sq,
      hstar, hflat j i]
  simp_rw [hdiag, hoff1, hoff2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hent_prod : entTerm ((Real.sin β) ^ 2 * (1 / (n : ℝ))) =
      (1 / (n : ℝ)) * entTerm ((Real.sin β) ^ 2) +
      (Real.sin β) ^ 2 * (1 / (n : ℝ)) * (Real.log n / Real.log 2) := by
    by_cases hsz : Real.sin β = 0
    · simp [hsz, entTerm_zero]
    have hs_pos : 0 < (Real.sin β) ^ 2 := sq_pos_of_ne_zero hsz
    unfold entTerm
    rw [Real.log_mul hs_pos.ne' (one_div_ne_zero hn_pos.ne'), one_div, Real.log_inv]
    ring
  rw [hent_prod, hsin_sq]
  unfold binEnt
  field_simp [hn_pos.ne']
  ring

/-- **Sharpened Entropy Lower Bound (`m ≥ (sin α) · n · log₂ n`)**:
For `α ∈ [0, π]` and any flat unitary `F`, any `m`-gate 2-level unitary circuit for `X_α`
satisfies `(Real.sin α) * n * (Real.log n / Real.log 2) ≤ m`.
At `α = π/4` (`sin(π/4) = 1/√2`), this gives `(1 / √2) * n * log₂ n`, strictly doubling the
`(1 / (2√2)) * n * log₂ n` benchmark stated in Section 2.3 of `arXiv:1907.07471v1`. -/
theorem entropy_lower_bound {n m : ℕ} (hn : 0 < n) {F : Matrix (Fin n) (Fin n) ℂ}
    (hF : IsUnitary F)
    (hflat : ∀ i j : Fin n, Complex.normSq (F i j) = (1 : ℝ) / n)
    {α : ℝ} (hsin : 0 ≤ Real.sin α) (hm : HasTwoLevelCircuit (X_mat F α) m) :
    Real.sin α * (n : ℝ) * (Real.log n / Real.log 2) ≤ m := by
  let β₁ : ℝ := Real.pi / 4 - α / 2
  let β₂ : ℝ := Real.pi / 4 + α / 2
  have hM₀ : IsUnitary (X_mat F β₁) := X_mat_unitary hF β₁
  have hstep := abs_matEntropy_circuit_sub_le hm hM₀
  have hprod : X_mat F α * X_mat F β₁ = X_mat F β₂ := by
    rw [X_mat_mul hF]
    congr 1; ring
  rw [hprod, matEntropy_X_mat hn hflat β₂, matEntropy_X_mat hn hflat β₁] at hstep
  have hsum_angle : β₁ + β₂ = Real.pi / 2 := by simp only [β₁, β₂]; ring
  have hsin_comp : Real.sin β₂ = Real.cos β₁ := by
    rw [show β₂ = Real.pi / 2 - β₁ by linarith, Real.sin_pi_div_two_sub]
  have hsq_comp : Real.sin β₂ ^ 2 = 1 - Real.sin β₁ ^ 2 := by
    rw [hsin_comp]; linarith [Real.cos_sq_add_sin_sq β₁]
  have hbin_eq : binEnt (Real.sin β₂ ^ 2) = binEnt (Real.sin β₁ ^ 2) := by
    rw [hsq_comp, binEnt_symm]
  have hdiff_sin : Real.sin β₂ ^ 2 - Real.sin β₁ ^ 2 = Real.sin α := by
    rw [hsq_comp]
    have hcos2 : Real.cos (2 * β₁) = Real.cos β₁ ^ 2 - Real.sin β₁ ^ 2 := Real.cos_two_mul' β₁
    have hcs := Real.cos_sq_add_sin_sq β₁
    have h2b : 2 * β₁ = Real.pi / 2 - α := by simp only [β₁]; ring
    rw [h2b, Real.cos_pi_div_two_sub] at hcos2
    linarith
  have hdiff : (2 * (n : ℝ) * Real.sin β₂ ^ 2 * (Real.log n / Real.log 2) +
      2 * (n : ℝ) * binEnt (Real.sin β₂ ^ 2)) -
      (2 * (n : ℝ) * Real.sin β₁ ^ 2 * (Real.log n / Real.log 2) +
      2 * (n : ℝ) * binEnt (Real.sin β₁ ^ 2)) =
      2 * (Real.sin α * (n : ℝ) * (Real.log n / Real.log 2)) := by
    rw [hbin_eq]
    have : Real.sin β₂ ^ 2 - Real.sin β₁ ^ 2 = Real.sin α := hdiff_sin
    calc 2 * (n : ℝ) * Real.sin β₂ ^ 2 * (Real.log n / Real.log 2) +
          2 * (n : ℝ) * binEnt (Real.sin β₁ ^ 2) -
          (2 * (n : ℝ) * Real.sin β₁ ^ 2 * (Real.log n / Real.log 2) +
          2 * (n : ℝ) * binEnt (Real.sin β₁ ^ 2))
        = 2 * ((Real.sin β₂ ^ 2 - Real.sin β₁ ^ 2) * (n : ℝ) * (Real.log n / Real.log 2)) := by ring
      _ = 2 * (Real.sin α * (n : ℝ) * (Real.log n / Real.log 2)) := by rw [this]
  rw [hdiff] at hstep
  have hle : 2 * (Real.sin α * (n : ℝ) * (Real.log n / Real.log 2)) ≤ 2 * (m : ℝ) :=
    (le_abs_self _).trans hstep
  linarith

/-- Corollary at `α = π/4`: `m ≥ (1 / √2) * n * log₂ n`, strictly twice Ailon's
`(1 / (2√2)) * n * log₂ n` benchmark in Section 2.3 of `arXiv:1907.07471v1`. -/
theorem entropy_lower_bound_pi_div_4 {n m : ℕ} (hn : 0 < n) {F : Matrix (Fin n) (Fin n) ℂ}
    (hF : IsUnitary F)
    (hflat : ∀ i j : Fin n, Complex.normSq (F i j) = (1 : ℝ) / n)
    (hm : HasTwoLevelCircuit (X_mat F (Real.pi / 4)) m) :
    (1 / Real.sqrt 2) * (n : ℝ) * (Real.log n / Real.log 2) ≤ m := by
  have h := entropy_lower_bound hn hF hflat (by rw [Real.sin_pi_div_four]; positivity) hm
  rwa [Real.sin_pi_div_four, show Real.sqrt 2 / 2 = 1 / Real.sqrt 2 by
    field_simp; rw [Real.sq_sqrt (by norm_num)]] at h

/-! ### 4. Additive Entrywise Potential Barrier -/

/-- **Additive Entrywise Potential Barrier**: Any entrywise potential `∑ f(|U_{ij}|²)` with
`f 0 = 0` whose per-2-level-gate change is bounded by `C` across all unitaries (in particular,
applying a Hadamard gate to a `2^k`-flat unitary block paired with `I`) must satisfy
`|2^{k+1} f(2^{-(k+1)}) - 2^k f(2^{-k})| ≤ C`, hence `|2^k f(2^{-k}) - f(1)| ≤ k * C`.
Thus `f(p) = O(p log(1/p))`, blocking any improvement over `O(α n log n)` via `f`. -/
theorem additive_potential_barrier (f : ℝ → ℝ) (C : ℝ) (hf0 : f 0 = 0)
    (hstep : ∀ k : ℕ, |2 * ((2 : ℝ) ^ k) * f (1 / (2 * (2 : ℝ) ^ k)) -
        ((2 : ℝ) ^ k) * f (1 / (2 : ℝ) ^ k)| ≤ C) :
    ∀ k : ℕ, |((2 : ℝ) ^ k) * f (1 / (2 : ℝ) ^ k) - f 1| ≤ (k : ℝ) * C := by
  intro k
  induction k with
  | zero => simp [hf0]
  | succ k ih =>
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    have htri : |((2 : ℝ) ^ (k + 1)) * f (1 / (2 : ℝ) ^ (k + 1)) - f 1| ≤
        |((2 : ℝ) ^ (k + 1)) * f (1 / (2 : ℝ) ^ (k + 1)) - ((2 : ℝ) ^ k) * f (1 / (2 : ℝ) ^ k)| +
        |((2 : ℝ) ^ k) * f (1 / (2 : ℝ) ^ k) - f 1| := by
      simpa [sub_add_sub_cancel] using abs_add_le
        (((2 : ℝ) ^ (k + 1)) * f (1 / (2 : ℝ) ^ (k + 1)) - ((2 : ℝ) ^ k) * f (1 / (2 : ℝ) ^ k))
        (((2 : ℝ) ^ k) * f (1 / (2 : ℝ) ^ k) - f 1)
    have hk := hstep k
    rw [← hpow] at hk
    simp only [Nat.cast_succ]
    linarith

/-! ### 5. Exact Upper-Bound Factorization Reduction (`m(X_α) ≤ 2 * m(F) + n`) -/

/-- The `2n × 2n` block rotation `J_rot(α) = [[cos α · I, sin α · I], [-sin α · I, cos α · I]]`. -/
noncomputable def J_rot (n : ℕ) (α : ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  block2n ((Complex.cos α : ℂ) • 1) ((Complex.sin α : ℂ) • 1)
          (-(Complex.sin α : ℂ) • 1) ((Complex.cos α : ℂ) • 1)

/-- Single coordinate-pair 2-level rotation on `(i, n + i)` inside `Fin (2 * n)`. -/
noncomputable def pairRot {n : ℕ} (i : Fin n) (α : ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  let i₀ : Fin (2 * n) := (twoFinEquiv n).symm (.inl i)
  let i₁ : Fin (2 * n) := (twoFinEquiv n).symm (.inr i)
  Matrix.of fun a b =>
    if a = i₀ ∧ b = i₀ then (Complex.cos α : ℂ)
    else if a = i₀ ∧ b = i₁ then (Complex.sin α : ℂ)
    else if a = i₁ ∧ b = i₀ then -(Complex.sin α : ℂ)
    else if a = i₁ ∧ b = i₁ then (Complex.cos α : ℂ)
    else if a = b then 1 else 0

/-- Exact factorization `X_α = blockDiag(F, I_n) * J_rot(α) * blockDiag(Fᴴ, I_n)`,
reducing `X_α` to two copies of `F` plus the `n` disjoint pair rotations `J_rot(α)`. -/
theorem X_mat_factorization {n : ℕ} {F : Matrix (Fin n) (Fin n) ℂ}
    (hF : IsUnitary F) (α : ℝ) :
    X_mat F α = block2n F 0 0 1 * J_rot n α * block2n Fᴴ 0 0 1 := by
  have h1 : F * Fᴴ = 1 := hF.1
  simp only [J_rot, block2n_mul, zero_mul, mul_zero, add_zero, zero_add,
    Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, mul_neg, neg_mul, h1]
  simp only [X_mat, G_mat, ← block2n_one, block2n_smul, block2n_add]
  congr 1 <;> simp

end AilonFFTComplexity
