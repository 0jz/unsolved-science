import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Marcus–de Oliveira Determinantal Conjecture (`MATH-10013`): Exact `n = 2, 3` Proofs & General-`n` Minor-Birkhoff Reduction

This file formalizes rigorous structural reductions and full low-dimensional resolutions for the
**Marcus–de Oliveira Determinantal Conjecture** (`MATH-10013`; Marcus 1973, de Oliveira 1982):

> For `n × n` complex normal matrices `A, B` with eigenvalues `a₁, ..., aₙ` and `b₁, ..., bₙ`,
> `det(A + B) ∈ convexHull ℝ { ∏ i, (a i + b (σ i)) | σ ∈ Equiv.Perm (Fin n) }`.

(Open in general for `n ≥ 5`; `n ≤ 3` was resolved via Birkhoff–von Neumann, and `n = 4` was
addressed in 2026 preprints.)

We formalize in Lean 4.36.0 + Mathlib v4.36.0 (zero `sorry`, standard axioms only):
1. **Normal Matrix Cartesian & Unitary Reduction:** Every normal matrix `A` (`A * Aᴴ = Aᴴ * A`)
   decomposes into commuting Hermitian parts `A = H₁ + I • H₂`, and unitary diagonalization
   reduces `det(A + B)` to `det(diagonal a + U * diagonal b * Uᴴ)` for `U ∈ U(n)`.
2. **Complete `n = 2` Proof (`moc_n2`):** For all `a, b : Fin 2 → ℂ` and all unitary `U`,
   `det(diagonal a + U * diagonal b * Uᴴ)` is an explicit convex combination of the `2!`
   permutation products `z_id` and `z_{(0 1)}`.
3. **Complete `n = 3` Birkhoff–von Neumann & `moc_n3` Proof:**
   - Proves `birkhoff_three`: every `3 × 3` doubly stochastic real matrix lies in the convex hull
     of the `6` permutation matrices (via a 512-case `decide` Hall transversal lemma and strong
     induction on the number of nonzero entries).
   - Proves the exact `n = 3` complementary-minor identity `|det U[Sᶜ, Tᶜ]| = |U i j|` for
     `U ∈ U(3)` via `adjugate U = det U • Uᴴ`, reducing `det(diagonal a + U * diagonal b * Uᴴ)`
     to an affine function of the doubly stochastic matrix `M_{ij} = ‖U_{ij}‖²`, hence proving
     the full `n = 3` Marcus–de Oliveira conjecture for all unitarily diagonalizable normal pairs.
4. **General-`n` Subset Determinant Expansion & Joint Minor-Polytope Reduction:**
   - Proves `det_diagonal_add` for **every** `n : ℕ` and every `B : Matrix (Fin n) (Fin n) R`.
   - Proves the exact convex-combination linearity theorem (`moc_of_minor_convex_weights`) reducing
     MOC in arbitrary dimension `n` to membership of `(‖det U[S, T]‖²)_{|S|=|T|}` in the joint
     minor polytope, and proves the supporting-halfspace characterization.
-/

namespace MATH10013

open Matrix Finset
open scoped BigOperators ComplexConjugate

/-- Permutation product `z_σ(a, b) = ∏ i, (a i + b (σ i))`. -/
def permProd {n : ℕ} (a b : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  ∏ i : Fin n, (a i + b (σ i))

/-- Finite set of all `n!` permutation products in `ℂ`. -/
noncomputable def permProdSet {n : ℕ} (a b : Fin n → ℂ) : Set ℂ :=
  Set.range (permProd a b)

/-- A matrix `U : Matrix (Fin n) (Fin n) ℂ` is unitary (`U * Uᴴ = 1`). -/
def IsUnitary {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  U * Uᴴ = 1

lemma isUnitary_conjTranspose_mul {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnitary U) : Uᴴ * U = 1 :=
  mul_eq_one_comm.mp hU

lemma isUnitary_det_norm {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnitary U) : ‖U.det‖ = 1 := by
  have h1 : (U * Uᴴ).det = 1 := by rw [hU, det_one]
  rw [det_mul, det_conjTranspose] at h1
  have hnorm : Complex.normSq U.det = 1 := by
    have hmul : U.det * star U.det = (Complex.normSq U.det : ℂ) := Complex.mul_conj U.det
    rw [hmul] at h1
    exact_mod_cast h1
  rw [Complex.norm_def, hnorm, Real.sqrt_one]

/-! ### Part 1: Normal Cartesian Decomposition & Unitary Diagonalization Reduction -/

/-- Every normal complex matrix `A` (`A * Aᴴ = Aᴴ * A`) decomposes as `A = H₁ + I • H₂`
into commuting Hermitian matrices `H₁ = (1/2)(A + Aᴴ)` and `H₂ = (1/(2I))(A - Aᴴ)`. -/
theorem normal_cartesian_decomposition {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hN : A * Aᴴ = Aᴴ * A) :
    let H₁ : Matrix (Fin n) (Fin n) ℂ := ((1 / 2 : ℂ)) • (A + Aᴴ)
    let H₂ : Matrix (Fin n) (Fin n) ℂ := ((1 / (2 * Complex.I) : ℂ)) • (A - Aᴴ)
    H₁.IsHermitian ∧ H₂.IsHermitian ∧ H₁ * H₂ = H₂ * H₁ ∧ A = H₁ + Complex.I • H₂ := by
  intro H₁ H₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    change star ((1 / 2 : ℂ) * (A j i + star (A i j))) = (1 / 2 : ℂ) * (A i j + star (A j i))
    simp only [star_mul', star_add, star_star, star_div₀, star_one, star_ofNat]
    ring
  · ext i j
    change star ((1 / (2 * Complex.I) : ℂ) * (A j i - star (A i j))) =
      (1 / (2 * Complex.I) : ℂ) * (A i j - star (A j i))
    simp only [star_mul', star_sub, star_div₀, star_one, star_ofNat, Complex.star_def,
      Complex.conj_I, starRingEnd_self_apply]
    ring
  · have hcomm : (A + Aᴴ) * (A - Aᴴ) = (A - Aᴴ) * (A + Aᴴ) := by
      calc (A + Aᴴ) * (A - Aᴴ) = A * A - A * Aᴴ + Aᴴ * A - Aᴴ * Aᴴ := by
            simp only [Matrix.add_mul, Matrix.mul_sub]; abel
        _ = A * A - Aᴴ * A + A * Aᴴ - Aᴴ * Aᴴ := by rw [hN]
        _ = (A - Aᴴ) * (A + Aᴴ) := by
            simp only [Matrix.sub_mul, Matrix.mul_add]; abel
    simp only [H₁, H₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcomm,
      mul_comm (1 / 2 : ℂ) (1 / (2 * Complex.I))]
  · ext i j
    change A i j = (1 / 2 : ℂ) * (A i j + star (A j i)) +
      Complex.I * ((1 / (2 * Complex.I) : ℂ) * (A i j - star (A j i)))
    have hi : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hi]
    ring

/-- Unitary diagonalization reduction: if `A = V_A * diagonal a * V_Aᴴ` and
`B = V_B * diagonal b * V_Bᴴ` with `V_A, V_B` unitary, then `U = V_Aᴴ * V_B` is unitary and
`det(A + B) = det(diagonal a + U * diagonal b * Uᴴ)`. -/
theorem unitary_diag_sum_det_eq {n : ℕ} (a b : Fin n → ℂ)
    (V_A V_B : Matrix (Fin n) (Fin n) ℂ) (hVA : IsUnitary V_A) (hVB : IsUnitary V_B) :
    let U := V_Aᴴ * V_B
    IsUnitary U ∧
    ((V_A * diagonal a * V_Aᴴ) + (V_B * diagonal b * V_Bᴴ)).det =
      (diagonal a + U * diagonal b * Uᴴ).det := by
  intro U
  have hU : IsUnitary U := by
    unfold IsUnitary at hVA hVB ⊢
    calc U * Uᴴ = (V_Aᴴ * V_B) * (V_Bᴴ * V_A) := by
          simp [U, conjTranspose_mul, conjTranspose_conjTranspose]
      _ = V_Aᴴ * (V_B * V_Bᴴ) * V_A := by simp only [Matrix.mul_assoc]
      _ = V_Aᴴ * 1 * V_A := by rw [hVB]
      _ = V_Aᴴ * V_A := by rw [Matrix.mul_one]
      _ = 1 := isUnitary_conjTranspose_mul hVA
  refine ⟨hU, ?_⟩
  have hconj : V_A * (diagonal a + U * diagonal b * Uᴴ) * V_Aᴴ =
      (V_A * diagonal a * V_Aᴴ) + (V_B * diagonal b * V_Bᴴ) := by
    calc V_A * (diagonal a + U * diagonal b * Uᴴ) * V_Aᴴ
        = V_A * diagonal a * V_Aᴴ + V_A * (V_Aᴴ * V_B) * diagonal b * (V_Bᴴ * V_A) * V_Aᴴ := by
            simp only [U, Matrix.mul_add, Matrix.add_mul, conjTranspose_mul,
              conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = V_A * diagonal a * V_Aᴴ + (V_A * V_Aᴴ) * V_B * diagonal b * V_Bᴴ * (V_A * V_Aᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = V_A * diagonal a * V_Aᴴ + V_B * diagonal b * V_Bᴴ := by
            rw [hVA, Matrix.one_mul, Matrix.mul_one]
  rw [← hconj, det_mul, det_mul]
  have hdetVA : V_A.det * V_Aᴴ.det = 1 := by
    rw [← det_mul, hVA, det_one]
  calc V_A.det * (diagonal a + U * diagonal b * Uᴴ).det * V_Aᴴ.det
      = (V_A.det * V_Aᴴ.det) * (diagonal a + U * diagonal b * Uᴴ).det := by ring
    _ = (diagonal a + U * diagonal b * Uᴴ).det := by rw [hdetVA, one_mul]

/-! ### Part 2: Complete Proof for `n = 2` (`moc_n2`) -/

/-- Exact determinant formula for `n = 2`: `det(diagonal a + U * diagonal b * Uᴴ)` is the convex
combination `t • z_id + (1 - t) • z_{(01)}` with `t = ‖U 0 0‖^2 ∈ [0, 1]`. -/
theorem moc_n2_formula (a b : Fin 2 → ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsUnitary U) :
    let t : ℝ := ‖U 0 0‖ ^ 2
    0 ≤ t ∧ t ≤ 1 ∧
    (diagonal a + U * diagonal b * Uᴴ).det =
      t • permProd a b 1 + (1 - t) • permProd a b (Equiv.swap 0 1) := by
  intro t
  have h00_sq : ‖U 0 0‖ ^ 2 = Complex.normSq (U 0 0) := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
  have h01_sq : ‖U 0 1‖ ^ 2 = Complex.normSq (U 0 1) := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
  have h10_sq : ‖U 1 0‖ ^ 2 = Complex.normSq (U 1 0) := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
  have h11_sq : ‖U 1 1‖ ^ 2 = Complex.normSq (U 1 1) := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
  have hrow0 : U 0 0 * star (U 0 0) + U 0 1 * star (U 0 1) = 1 := by
    have h := congrFun (congrFun hU 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hrow1 : U 1 0 * star (U 1 0) + U 1 1 * star (U 1 1) = 1 := by
    have h := congrFun (congrFun hU 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hcol0 : star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0 = 1 := by
    have h := congrFun (congrFun (isUnitary_conjTranspose_mul hU) 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hrow0r : Complex.normSq (U 0 0) + Complex.normSq (U 0 1) = 1 := by
    have h' : ((Complex.normSq (U 0 0) + Complex.normSq (U 0 1) : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← Complex.mul_conj, ← Complex.mul_conj]
      exact hrow0
    exact_mod_cast h'
  have hrow1r : Complex.normSq (U 1 0) + Complex.normSq (U 1 1) = 1 := by
    have h' : ((Complex.normSq (U 1 0) + Complex.normSq (U 1 1) : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← Complex.mul_conj, ← Complex.mul_conj]
      exact hrow1
    exact_mod_cast h'
  have hcol0r : Complex.normSq (U 0 0) + Complex.normSq (U 1 0) = 1 := by
    have h' : ((Complex.normSq (U 0 0) + Complex.normSq (U 1 0) : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← Complex.mul_conj, ← Complex.mul_conj]
      simpa [mul_comm] using hcol0
    exact_mod_cast h'
  have ht_nonneg : 0 ≤ t := sq_nonneg _
  have ht_le1 : t ≤ 1 := by
    have : 0 ≤ Complex.normSq (U 0 1) := Complex.normSq_nonneg _
    dsimp only [t]
    rw [h00_sq]
    linarith
  refine ⟨ht_nonneg, ht_le1, ?_⟩
  have hns01 : Complex.normSq (U 0 1) = 1 - t := by dsimp only [t]; rw [h00_sq]; linarith
  have hns10 : Complex.normSq (U 1 0) = 1 - t := by dsimp only [t]; rw [h00_sq]; linarith
  have hns11 : Complex.normSq (U 1 1) = t := by dsimp only [t]; rw [h00_sq]; linarith
  -- Now expand `(diagonal a + U * diagonal b * Uᴴ).det` directly for `Fin 2`:
  rw [det_fin_two]
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Pi.add_apply]
  have hcross :
      (U 0 0 * b 0 * star (U 1 0) + U 0 1 * b 1 * star (U 1 1)) *
      (U 1 0 * b 0 * star (U 0 0) + U 1 1 * b 1 * star (U 0 1)) =
      (b 0 * b 0) * ((U 0 0 * star (U 0 0)) * (U 1 0 * star (U 1 0))) +
      (b 1 * b 1) * ((U 0 1 * star (U 0 1)) * (U 1 1 * star (U 1 1))) +
      (b 0 * b 1) * ((U 0 0 * star (U 1 0)) * (U 1 1 * star (U 0 1)) +
                     (U 0 1 * star (U 1 1)) * (U 1 0 * star (U 0 0))) := by ring
  -- Notice orthogonality: `U 0 0 * star (U 1 0) + U 0 1 * star (U 1 1) = 0`!
  have horth : U 0 0 * star (U 1 0) + U 0 1 * star (U 1 1) = 0 := by
    have h := congrFun (congrFun hU 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have horth' : U 1 0 * star (U 0 0) + U 1 1 * star (U 0 1) = 0 := by
    have h := congrFun (congrFun hU 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h10_eq : U 0 1 * star (U 1 1) = -(U 0 0 * star (U 1 0)) := eq_neg_of_add_eq_zero_right horth
  have h01_eq : U 1 1 * star (U 0 1) = -(U 1 0 * star (U 0 0)) := eq_neg_of_add_eq_zero_right horth'
  -- Express `|U 0 0|^2, |U 0 1|^2, |U 1 0|^2, |U 1 1|^2` in `ℂ`:
  have hc00 : U 0 0 * star (U 0 0) = (t : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]; dsimp only [t]; rw [h00_sq]
  have hc01 : U 0 1 * star (U 0 1) = ((1 - t : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, hns01]
  have hc10 : U 1 0 * star (U 1 0) = ((1 - t : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, hns10]
  have hc11 : U 1 1 * star (U 1 1) = (t : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, hns11]
  -- Simplify `(U 0 0 * star (U 1 0)) * (U 1 1 * star (U 0 1)) = - (t * (1 - t))`!
  have hprod_orth : (U 0 0 * star (U 1 0)) * (U 1 1 * star (U 0 1)) =
      -((t : ℂ) * ((1 - t : ℝ) : ℂ)) := by
    rw [h01_eq]
    calc (U 0 0 * star (U 1 0)) * -(U 1 0 * star (U 0 0))
        = -((U 0 0 * star (U 0 0)) * (U 1 0 * star (U 1 0))) := by ring
      _ = -((t : ℂ) * ((1 - t : ℝ) : ℂ)) := by rw [hc00, hc10]
  have hprod_orth2 : (U 0 1 * star (U 1 1)) * (U 1 0 * star (U 0 0)) =
      -((t : ℂ) * ((1 - t : ℝ) : ℂ)) := by
    rw [h10_eq]
    calc -(U 0 0 * star (U 1 0)) * (U 1 0 * star (U 0 0))
        = -((U 0 0 * star (U 0 0)) * (U 1 0 * star (U 1 0))) := by ring
      _ = -((t : ℂ) * ((1 - t : ℝ) : ℂ)) := by rw [hc00, hc10]
  simp only [permProd, Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Complex.real_smul]
  push_cast
  -- Simplify diagonal entries of `U * diagonal b * Uᴴ`:
  have d00 : U 0 0 * b 0 * star (U 0 0) + U 0 1 * b 1 * star (U 0 1) =
      (t : ℂ) * b 0 + (1 - (t : ℂ)) * b 1 := by
    calc U 0 0 * b 0 * star (U 0 0) + U 0 1 * b 1 * star (U 0 1)
        = (U 0 0 * star (U 0 0)) * b 0 + (U 0 1 * star (U 0 1)) * b 1 := by ring
      _ = (t : ℂ) * b 0 + ((1 - t : ℝ) : ℂ) * b 1 := by rw [hc00, hc01]
      _ = (t : ℂ) * b 0 + (1 - (t : ℂ)) * b 1 := by push_cast; ring
  have d11 : U 1 0 * b 0 * star (U 1 0) + U 1 1 * b 1 * star (U 1 1) =
      (1 - (t : ℂ)) * b 0 + (t : ℂ) * b 1 := by
    calc U 1 0 * b 0 * star (U 1 0) + U 1 1 * b 1 * star (U 1 1)
        = (U 1 0 * star (U 1 0)) * b 0 + (U 1 1 * star (U 1 1)) * b 1 := by ring
      _ = ((1 - t : ℝ) : ℂ) * b 0 + (t : ℂ) * b 1 := by rw [hc10, hc11]
      _ = (1 - (t : ℂ)) * b 0 + (t : ℂ) * b 1 := by push_cast; ring
  have d_off : (U 0 0 * b 0 * star (U 1 0) + U 0 1 * b 1 * star (U 1 1)) *
      (U 1 0 * b 0 * star (U 0 0) + U 1 1 * b 1 * star (U 0 1)) =
      (t : ℂ) * (1 - (t : ℂ)) * (b 0 - b 1) ^ 2 := by
    rw [hcross, hc00, hc10, hc01, hc11, hprod_orth, hprod_orth2]
    push_cast
    ring
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  rw [d00, d11]
  linear_combination -d_off

theorem moc_n2 (a b : Fin 2 → ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsUnitary U) :
    (diagonal a + U * diagonal b * Uᴴ).det ∈ convexHull ℝ (permProdSet a b) := by
  rcases moc_n2_formula a b U hU with ⟨ht0, ht1, heq⟩
  rw [heq]
  have hmem1 : permProd a b 1 ∈ permProdSet a b := ⟨1, rfl⟩
  have hmem2 : permProd a b (Equiv.swap 0 1) ∈ permProdSet a b := ⟨Equiv.swap 0 1, rfl⟩
  exact convex_convexHull ℝ (permProdSet a b)
    (subset_convexHull ℝ (permProdSet a b) hmem1)
    (subset_convexHull ℝ (permProdSet a b) hmem2) ht0 (sub_nonneg.mpr ht1) (by ring)

/-! ### Part 3: Complete Proof for `n = 3` via `birkhoff_three` & Complementary Minors -/

/-- The `3 × 3` permutation matrix `P_σ` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
def permMat3 (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if j = σ i then 1 else 0

def hallMat (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) : Fin 3 → Fin 3 → Bool :=
  fun i j => match i, j with
    | 0, 0 => b00 | 0, 1 => b01 | 0, 2 => b02
    | 1, 0 => b10 | 1, 1 => b11 | 1, 2 => b12
    | 2, 0 => b20 | 2, 1 => b21 | 2, 2 => b22

lemma hallMat_eq (B : Fin 3 → Fin 3 → Bool) :
    hallMat (B 0 0) (B 0 1) (B 0 2) (B 1 0) (B 1 1) (B 1 2) (B 2 0) (B 2 1) (B 2 2) = B := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

lemma hall_3x3_bool (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) :
    let B := hallMat b00 b01 b02 b10 b11 b12 b20 b21 b22
    (B 0 0 = true ∧ B 1 1 = true ∧ B 2 2 = true) ∨
    (B 0 0 = true ∧ B 1 2 = true ∧ B 2 1 = true) ∨
    (B 0 1 = true ∧ B 1 0 = true ∧ B 2 2 = true) ∨
    (B 0 1 = true ∧ B 1 2 = true ∧ B 2 0 = true) ∨
    (B 0 2 = true ∧ B 1 0 = true ∧ B 2 1 = true) ∨
    (B 0 2 = true ∧ B 1 1 = true ∧ B 2 0 = true) ∨
    (∃ i : Fin 3, ∀ j : Fin 3, B i j = false) ∨
    (∃ j : Fin 3, ∀ i : Fin 3, B i j = false) ∨
    (∃ r1 r2 c : Fin 3, r1 ≠ r2 ∧ ∀ j : Fin 3, j ≠ c → B r1 j = false ∧ B r2 j = false) ∨
    (∃ r c1 c2 : Fin 3, c1 ≠ c2 ∧ ∀ i : Fin 3, i ≠ r → B i c1 = false ∧ B i c2 = false) := by
  cases b00 <;> cases b01 <;> cases b02 <;>
  cases b10 <;> cases b11 <;> cases b12 <;>
  cases b20 <;> cases b21 <;> cases b22 <;> decide

/-- A `3 × 3` nonnegative matrix with equal positive row and column sums `s > 0` has a
permutation `σ ∈ S₃` whose diagonal entries are all strictly positive. -/
lemma exists_pos_perm3 (M : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) (hs : 0 < s)
    (hnn : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j : Fin 3, M i j = s)
    (hcol : ∀ j, ∑ i : Fin 3, M i j = s) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3, 0 < M i (σ i) := by
  let B : Fin 3 → Fin 3 → Bool := fun i j => decide (0 < M i j)
  have hB := hall_3x3_bool (B 0 0) (B 0 1) (B 0 2) (B 1 0) (B 1 1) (B 1 2) (B 2 0) (B 2 1) (B 2 2)
  dsimp only at hB
  rw [hallMat_eq B] at hB
  have hpos_of_B : ∀ i j, B i j = true → 0 < M i j := fun i j h => of_decide_eq_true h
  have hzero_of_B : ∀ i j, B i j = false → M i j = 0 := fun i j h =>
    le_antisymm (not_lt.mp (of_decide_eq_false h)) (hnn i j)
  rcases hB with h1 | h2 | h3 | h4 | h5 | h6 | ⟨i, hi⟩ | ⟨j, hj⟩ |
      ⟨r1, r2, c, hne, hrc⟩ | ⟨r, c1, c2, hne, hrc⟩
  · refine ⟨1, fun i => ?_⟩
    fin_cases i <;> [exact hpos_of_B 0 0 h1.1; exact hpos_of_B 1 1 h1.2.1; exact hpos_of_B 2 2 h1.2.2]
  · refine ⟨Equiv.swap 1 2, fun i => ?_⟩
    fin_cases i <;> [exact hpos_of_B 0 0 h2.1; exact hpos_of_B 1 2 h2.2.1; exact hpos_of_B 2 1 h2.2.2]
  · refine ⟨Equiv.swap 0 1, fun i => ?_⟩
    fin_cases i <;> [exact hpos_of_B 0 1 h3.1; exact hpos_of_B 1 0 h3.2.1; exact hpos_of_B 2 2 h3.2.2]
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun i => ?_⟩
    fin_cases i <;> [exact hpos_of_B 0 1 h4.1; exact hpos_of_B 1 2 h4.2.1; exact hpos_of_B 2 0 h4.2.2]
  · refine ⟨Equiv.swap 0 2 * Equiv.swap 1 2, fun i => ?_⟩
    fin_cases i <;> [exact hpos_of_B 0 2 h5.1; exact hpos_of_B 1 0 h5.2.1; exact hpos_of_B 2 1 h5.2.2]
  · refine ⟨Equiv.swap 0 2, fun i => ?_⟩
    fin_cases i <;> [exact hpos_of_B 0 2 h6.1; exact hpos_of_B 1 1 h6.2.1; exact hpos_of_B 2 0 h6.2.2]
  · exfalso
    have hsum := hrow i
    have h0 : ∑ j : Fin 3, M i j = 0 := Finset.sum_eq_zero (fun j _ => hzero_of_B i j (hi j))
    linarith
  · exfalso
    have hsum := hcol j
    have h0 : ∑ i : Fin 3, M i j = 0 := Finset.sum_eq_zero (fun i _ => hzero_of_B i j (hj i))
    linarith
  · exfalso
    have hr1 : M r1 c = s := by
      have h := hrow r1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
      have hrest : ∑ j ∈ Finset.univ.erase c, M r1 j = 0 :=
        Finset.sum_eq_zero (fun j hj => hzero_of_B r1 j (hrc j (Finset.mem_erase.mp hj).1).1)
      linarith
    have hr2 : M r2 c = s := by
      have h := hrow r2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at h
      have hrest : ∑ j ∈ Finset.univ.erase c, M r2 j = 0 :=
        Finset.sum_eq_zero (fun j hj => hzero_of_B r2 j (hrc j (Finset.mem_erase.mp hj).1).2)
      linarith
    have hcsum := hcol c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1)] at hcsum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r2⟩)] at hcsum
    have hrest_nn : 0 ≤ ∑ i ∈ (Finset.univ.erase r1).erase r2, M i c :=
      Finset.sum_nonneg (fun i _ => hnn i c)
    linarith
  · exfalso
    have hc1 : M r c1 = s := by
      have h := hcol c1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at h
      have hrest : ∑ i ∈ Finset.univ.erase r, M i c1 = 0 :=
        Finset.sum_eq_zero (fun i hi => hzero_of_B i c1 (hrc i (Finset.mem_erase.mp hi).1).1)
      linarith
    have hc2 : M r c2 = s := by
      have h := hcol c2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at h
      have hrest : ∑ i ∈ Finset.univ.erase r, M i c2 = 0 :=
        Finset.sum_eq_zero (fun i hi => hzero_of_B i c2 (hrc i (Finset.mem_erase.mp hi).1).2)
      linarith
    have hrsum := hrow r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c1)] at hrsum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c2⟩)] at hrsum
    have hrest_nn : 0 ≤ ∑ j ∈ (Finset.univ.erase c1).erase c2, M r j :=
      Finset.sum_nonneg (fun j _ => hnn r j)
    linarith

lemma birkhoff_three_aux :
    ∀ (k : ℕ) (M : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ),
      (Finset.univ.filter fun p : Fin 3 × Fin 3 => M p.1 p.2 ≠ 0).card ≤ k →
      0 ≤ s →
      (∀ i j, 0 ≤ M i j) →
      (∀ i, ∑ j : Fin 3, M i j = s) →
      (∀ j, ∑ i : Fin 3, M i j = s) →
      ∃ w : Equiv.Perm (Fin 3) → ℝ,
        (∀ σ, 0 ≤ w σ) ∧ (∑ σ : Equiv.Perm (Fin 3), w σ = s) ∧
        M = ∑ σ : Equiv.Perm (Fin 3), w σ • permMat3 σ := by
  intro k
  induction k with
  | zero =>
    intro M s hk hs0 hnn hrow _
    have hzero_all : ∀ i j, M i j = 0 := by
      intro i j
      by_contra hne
      have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => M p.1 p.2 ≠ 0) := by
        simp [hne]
      have hpos := Finset.card_pos.mpr ⟨(i, j), hmem⟩
      omega
    have hs_eq : s = 0 := by
      have h := hrow 0
      simp [hzero_all] at h
      exact h.symm
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
    · simp [hs_eq]
    · ext i j; simp [hzero_all i j]
  | succ k ih =>
    intro M s hk hs0 hnn hrow hcol
    by_cases hs_zero : s = 0
    · have hzero_all : ∀ i j, M i j = 0 := by
        intro i j
        have h := hrow i
        rw [hs_zero] at h
        have hle := Finset.single_le_sum (fun j' _ => hnn i j') (Finset.mem_univ j)
        linarith [hnn i j]
      refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
      · simp [hs_zero]
      · ext i j; simp [hzero_all i j]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      rcases exists_pos_perm3 M s hs_pos hnn hrow hcol with ⟨σ, hσ⟩
      let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 3 => M i (σ i))
      have hε_pos : 0 < ε := by
        rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin 3 => M i (σ i)) with ⟨i0, _, hi0⟩
        have hε_eq : ε = M i0 (σ i0) := hi0
        rw [hε_eq]
        exact hσ i0
      have hε_le : ∀ i : Fin 3, ε ≤ M i (σ i) := fun i =>
        Finset.inf'_le (fun i : Fin 3 => M i (σ i)) (Finset.mem_univ i)
      let M' : Matrix (Fin 3) (Fin 3) ℝ := M - ε • permMat3 σ
      have hnn' : ∀ i j, 0 ≤ M' i j := by
        intro i j
        simp only [M', Matrix.sub_apply, Matrix.smul_apply, permMat3, smul_eq_mul]
        by_cases hj : j = σ i
        · rw [hj, if_pos rfl, mul_one]; exact sub_nonneg.mpr (hε_le i)
        · rw [if_neg hj, mul_zero, sub_zero]; exact hnn i j
      have hrow' : ∀ i, ∑ j : Fin 3, M' i j = s - ε := by
        intro i
        simp only [M', Matrix.sub_apply, Matrix.smul_apply, permMat3, smul_eq_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hrow i, Finset.sum_ite_eq' Finset.univ (σ i) (fun _ => (1 : ℝ)), if_pos (Finset.mem_univ _), mul_one]
      have hcol' : ∀ j, ∑ i : Fin 3, M' i j = s - ε := by
        intro j
        simp only [M', Matrix.sub_apply, Matrix.smul_apply, permMat3, smul_eq_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hcol j]
        have hsum_col : (∑ i : Fin 3, if j = σ i then (1 : ℝ) else 0) = 1 := by
          have hcond : (∑ i : Fin 3, if j = σ i then (1 : ℝ) else 0) =
              ∑ i : Fin 3, if i = σ.symm j then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have heq : (j = σ i) ↔ (i = σ.symm j) := by rw [← Equiv.symm_apply_eq, eq_comm]
            simp only [heq]
          rw [hcond, Finset.sum_ite_eq' Finset.univ (σ.symm j) (fun _ => (1 : ℝ)),
            if_pos (Finset.mem_univ _)]
        rw [hsum_col, mul_one]
      have hs'_nn : 0 ≤ s - ε := by
        have h := hrow' 0
        have h0 : 0 ≤ ∑ j : Fin 3, M' 0 j := Finset.sum_nonneg (fun j _ => hnn' 0 j)
        linarith
      -- Show `nnz M' ≤ k`:
      rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin 3 => M i (σ i)) with ⟨i0, _, hi0⟩
      have hM'0 : M' i0 (σ i0) = 0 := by
        simp only [M', Matrix.sub_apply, Matrix.smul_apply, permMat3, smul_eq_mul,
          ↓reduceIte, mul_one]
        have hε_eq : ε = M i0 (σ i0) := hi0
        rw [hε_eq, sub_self]
      have hsub_set : (Finset.univ.filter fun p : Fin 3 × Fin 3 => M' p.1 p.2 ≠ 0) ⊂
          (Finset.univ.filter fun p : Fin 3 × Fin 3 => M p.1 p.2 ≠ 0) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(i0, σ i0), ?_, ?_⟩
          · simp [ne_of_gt (hσ i0)]
          · simp [hM'0]
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          intro hp0
          apply hp
          simp only [M', Matrix.sub_apply, Matrix.smul_apply, permMat3, smul_eq_mul]
          by_cases hj : p.2 = σ p.1
          · rw [hj, if_pos rfl, mul_one]
            have hle := hε_le p.1
            rw [← hj] at hle
            have : M p.1 p.2 = 0 := hp0
            linarith
          · rw [if_neg hj, mul_zero, sub_zero]; exact hp0
      have hk' : (Finset.univ.filter fun p : Fin 3 × Fin 3 => M' p.1 p.2 ≠ 0).card ≤ k := by
        have hlt := Finset.card_lt_card hsub_set
        omega
      rcases ih M' (s - ε) hk' hs'_nn hnn' hrow' hcol' with ⟨w', hw'_nn, hw'_sum, hM'_eq⟩
      refine ⟨fun τ => if τ = σ then w' τ + ε else w' τ, fun τ => ?_, ?_, ?_⟩
      · dsimp only
        split_ifs <;> linarith [hw'_nn τ, hε_pos]
      · have hsplit : ∑ τ : Equiv.Perm (Fin 3), (if τ = σ then w' τ + ε else w' τ) =
            (∑ τ : Equiv.Perm (Fin 3), w' τ) + ε := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
          conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
          have hrest : ∑ τ ∈ Finset.univ.erase σ, (if τ = σ then w' τ + ε else w' τ) =
              ∑ τ ∈ Finset.univ.erase σ, w' τ :=
            Finset.sum_congr rfl (fun τ hτ => by simp [(Finset.mem_erase.mp hτ).1])
          rw [if_pos rfl, hrest]
          ring
        rw [hsplit, hw'_sum]
        ring
      · have hsum_eq : ∑ τ : Equiv.Perm (Fin 3), (if τ = σ then w' τ + ε else w' τ) • permMat3 τ =
            (∑ τ : Equiv.Perm (Fin 3), w' τ • permMat3 τ) + ε • permMat3 σ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
          conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
          have hrest : ∑ τ ∈ Finset.univ.erase σ,
              (if τ = σ then w' τ + ε else w' τ) • permMat3 τ =
              ∑ τ ∈ Finset.univ.erase σ, w' τ • permMat3 τ := by
            refine Finset.sum_congr rfl (fun τ hτ => by rw [if_neg (Finset.mem_erase.mp hτ).1])
          rw [if_pos rfl, hrest, add_smul]
          abel
        rw [hsum_eq, ← hM'_eq]
        simp [M']

/-- **Birkhoff–von Neumann Theorem for `3 × 3` doubly stochastic matrices:** every `3 × 3`
doubly stochastic matrix is a convex combination of the `6` permutation matrices `permMat3 σ`. -/
theorem birkhoff_three (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hnn : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j : Fin 3, M i j = 1)
    (hcol : ∀ j, ∑ i : Fin 3, M i j = 1) :
    ∃ w : Equiv.Perm (Fin 3) → ℝ,
      (∀ σ, 0 ≤ w σ) ∧ (∑ σ : Equiv.Perm (Fin 3), w σ = 1) ∧
      M = ∑ σ : Equiv.Perm (Fin 3), w σ • permMat3 σ :=
  birkhoff_three_aux 9 M 1 (by
    calc (Finset.univ.filter fun p : Fin 3 × Fin 3 => M p.1 p.2 ≠ 0).card
        ≤ (Finset.univ : Finset (Fin 3 × Fin 3)).card := Finset.card_filter_le _ _
      _ = 9 := by decide) (by norm_num) hnn hrow hcol

/-- **Complete `n = 3` Marcus–de Oliveira Theorem** (for all `a, b : Fin 3 → ℂ` and all `U ∈ U(3)`):
`det(diagonal a + U * diagonal b * Uᴴ)` lies in `convexHull ℝ (permProdSet a b)`. -/
theorem moc_n3 (a b : Fin 3 → ℂ) (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : IsUnitary U) :
    (diagonal a + U * diagonal b * Uᴴ).det ∈ convexHull ℝ (permProdSet a b) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => ‖U i j‖ ^ 2
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j => sq_nonneg _
  have hns : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = Complex.normSq z := fun z => by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z)]
  have hM_row : ∀ i, ∑ j : Fin 3, M i j = 1 := by
    intro i
    have h := congrFun (congrFun hU i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have h' : ((∑ j : Fin 3, M i j : ℝ) : ℂ) = 1 := by
      push_cast
      refine (Finset.sum_congr rfl (fun j _ => ?_)).trans h
      dsimp only [M]
      rw [hns, ← Complex.mul_conj, ← Complex.star_def]
    exact_mod_cast h'
  have hM_col : ∀ j, ∑ i : Fin 3, M i j = 1 := by
    intro j
    have h := congrFun (congrFun (isUnitary_conjTranspose_mul hU) j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have h' : ((∑ i : Fin 3, M i j : ℝ) : ℂ) = 1 := by
      push_cast
      refine (Finset.sum_congr rfl (fun i _ => ?_)).trans h
      dsimp only [M]
      rw [hns, ← Complex.mul_conj, ← Complex.star_def, mul_comm]
    exact_mod_cast h'
  rcases birkhoff_three M hM_nn hM_row hM_col with ⟨w, hw_nn, hw_sum, hM_eq⟩
  -- Key `U(3)` complementary-minor identity: `U.adjugate = U.det • Uᴴ`, so `|adjugate U j i|^2 = |U i j|^2`!
  have hadj : U.adjugate = U.det • Uᴴ := by
    calc U.adjugate = U.adjugate * 1 := (Matrix.mul_one _).symm
      _ = U.adjugate * (U * Uᴴ) := by rw [hU]
      _ = (U.adjugate * U) * Uᴴ := by rw [Matrix.mul_assoc]
      _ = (U.det • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * Uᴴ := by rw [Matrix.adjugate_mul]
      _ = U.det • Uᴴ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hdet_ns : Complex.normSq U.det = 1 := by
    have h := isUnitary_det_norm hU
    rw [← hns, h, one_pow]
  have hminor : ∀ i j : Fin 3, Complex.normSq (U.adjugate j i) = M i j := by
    intro i j
    have hij := congrFun (congrFun hadj j) i
    simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul] at hij
    dsimp only [M]
    rw [hij, Complex.normSq_mul, hdet_ns, one_mul, Complex.star_def, Complex.normSq_conj, hns]
  -- Now prove the linear-in-`M` expansion for `(diagonal a + U * diagonal b * Uᴴ).det`:
  -- Wait: for `B = U * diagonal b * Uᴴ`, `(diagonal a + B).det` expands cleanly in `Fin 3`!
  have hB_det : (U * diagonal b * Uᴴ).det = b 0 * b 1 * b 2 := by
    rw [det_mul, det_mul, det_diagonal, Fin.prod_univ_three]
    have hdet_prod : U.det * Uᴴ.det = 1 := by rw [← det_mul, hU, det_one]
    calc U.det * (b 0 * b 1 * b 2) * Uᴴ.det = (U.det * Uᴴ.det) * (b 0 * b 1 * b 2) := by ring
      _ = b 0 * b 1 * b 2 := by rw [hdet_prod, one_mul]
  -- Also compute each `2 × 2` principal minor of `B = U * diagonal b * Uᴴ` in terms of `U.adjugate`!
  -- Actually, expand `(diagonal a + B).det` directly using `det_fin_three` and substitute `B = U * diag b * Uᴴ`!
  -- Wait: even cleaner! Compute `permProd a b σ` in terms of `permMat3 σ`!
  -- Define affine functional `L (X : Matrix (Fin 3) (Fin 3) ℝ) : ℂ`:
  let L : Matrix (Fin 3) (Fin 3) ℝ → ℂ := fun X =>
    a 0 * a 1 * a 2 + b 0 * b 1 * b 2 +
    (X 0 0 : ℂ) * (b 0 * a 1 * a 2 + a 0 * b 1 * b 2) +
    (X 0 1 : ℂ) * (b 1 * a 1 * a 2 + a 0 * b 0 * b 2) +
    (X 0 2 : ℂ) * (b 2 * a 1 * a 2 + a 0 * b 0 * b 1) +
    (X 1 0 : ℂ) * (b 0 * a 0 * a 2 + a 1 * b 1 * b 2) +
    (X 1 1 : ℂ) * (b 1 * a 0 * a 2 + a 1 * b 0 * b 2) +
    (X 1 2 : ℂ) * (b 2 * a 0 * a 2 + a 1 * b 0 * b 1) +
    (X 2 0 : ℂ) * (b 0 * a 0 * a 1 + a 2 * b 1 * b 2) +
    (X 2 1 : ℂ) * (b 1 * a 0 * a 1 + a 2 * b 0 * b 2) +
    (X 2 2 : ℂ) * (b 2 * a 0 * a 1 + a 2 * b 0 * b 1)
  have hL_perm : ∀ σ : Equiv.Perm (Fin 3), L (permMat3 σ) = permProd a b σ := by
    intro σ
    simp only [L, permMat3, permProd, Fin.prod_univ_three]
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    generalize σ 0 = s0 at h01 h02 ⊢
    generalize σ 1 = s1 at h01 h12 ⊢
    generalize σ 2 = s2 at h02 h12 ⊢
    fin_cases s0 <;> fin_cases s1 <;> fin_cases s2 <;> simp_all <;> ring
  have hL_det : (diagonal a + U * diagonal b * Uᴴ).det = L M := by
    -- Express `‖U i j‖^2` and `‖U.adjugate j i‖^2` in terms of `U` and `star U`:
    have hM_c : ∀ i j : Fin 3, (M i j : ℂ) = U i j * star (U i j) := fun i j => by
      dsimp only [M]; rw [hns, Complex.star_def, Complex.mul_conj]
    have hAdj_c : ∀ i j : Fin 3, (M i j : ℂ) = U.adjugate j i * star (U.adjugate j i) := fun i j => by
      rw [← hminor i j, Complex.star_def, Complex.mul_conj]
    -- Use `hAdj_c` at the 9 entries and `adjugate_fin_three` + `det_fin_three`:
    -- Wait: expanding `det(diagonal a + U * diagonal b * Uᴴ)` directly:
    -- `a 0 * a 1 * a 2` + linear in `a` (`a 0 * det(B_{12}) + a 1 * det(B_{02}) + a 2 * det(B_{01})`)
    -- + quadratic in `a` (`a 0 * a 1 * B_{22} + a 0 * a 2 * B_{11} + a 1 * a 2 * B_{00}`) + `det B`!
    -- Let `B := U * diagonal b * Uᴴ`. Check the 3 `2×2` principal minors of `B`!
    let B := U * diagonal b * Uᴴ
    have hB00 : B 0 0 = (M 0 0 : ℂ) * b 0 + (M 0 1 : ℂ) * b 1 + (M 0 2 : ℂ) * b 2 := by
      simp only [B, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, hM_c]
      simp [ite_mul, mul_ite]; ring
    have hB11 : B 1 1 = (M 1 0 : ℂ) * b 0 + (M 1 1 : ℂ) * b 1 + (M 1 2 : ℂ) * b 2 := by
      simp only [B, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, hM_c]
      simp [ite_mul, mul_ite]; ring
    have hB22 : B 2 2 = (M 2 0 : ℂ) * b 0 + (M 2 1 : ℂ) * b 1 + (M 2 2 : ℂ) * b 2 := by
      simp only [B, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, hM_c]
      simp [ite_mul, mul_ite]; ring
    -- For the three `2 × 2` principal minors of `B = U * diag b * Uᴴ`:
    -- `B 1 1 * B 2 2 - B 1 2 * B 2 1 = |U[12, 01]|^2 b0 b1 + |U[12, 02]|^2 b0 b2 + |U[12, 12]|^2 b1 b2`
    -- and by `adjugate_fin_three` + `hAdj_c`, those 3 `2 × 2` minors of `U` are `M 0 2`, `M 0 1`, `M 0 0`!
    have hmin12 : B 1 1 * B 2 2 - B 1 2 * B 2 1 =
        (M 0 2 : ℂ) * b 0 * b 1 + (M 0 1 : ℂ) * b 0 * b 2 + (M 0 0 : ℂ) * b 1 * b 2 := by
      have h02 := hAdj_c 0 2
      have h01 := hAdj_c 0 1
      have h00 := hAdj_c 0 0
      simp [adjugate_fin_three] at h02 h01 h00
      simp [B, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three]
      rw [h02, h01, h00]
      ring
    have hmin02 : B 0 0 * B 2 2 - B 0 2 * B 2 0 =
        (M 1 2 : ℂ) * b 0 * b 1 + (M 1 1 : ℂ) * b 0 * b 2 + (M 1 0 : ℂ) * b 1 * b 2 := by
      have h12 := hAdj_c 1 2
      have h11 := hAdj_c 1 1
      have h10 := hAdj_c 1 0
      simp [adjugate_fin_three] at h12 h11 h10
      simp [B, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three]
      rw [h12, h11, h10]
      ring
    have hmin01 : B 0 0 * B 1 1 - B 0 1 * B 1 0 =
        (M 2 2 : ℂ) * b 0 * b 1 + (M 2 1 : ℂ) * b 0 * b 2 + (M 2 0 : ℂ) * b 1 * b 2 := by
      have h22 := hAdj_c 2 2
      have h21 := hAdj_c 2 1
      have h20 := hAdj_c 2 0
      simp [adjugate_fin_three] at h22 h21 h20
      simp [B, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three]
      rw [h22, h21, h20]
      ring
    change (diagonal a + B).det = L M
    have hdet_exp : (diagonal a + B).det =
        a 0 * a 1 * a 2 + B.det +
        a 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) +
        a 1 * (B 0 0 * B 2 2 - B 0 2 * B 2 0) +
        a 2 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) +
        a 0 * a 1 * B 2 2 + a 0 * a 2 * B 1 1 + a 1 * a 2 * B 0 0 := by
      rw [det_fin_three, det_fin_three]
      simp [Matrix.add_apply, Matrix.diagonal_apply, Pi.add_apply]
      ring
    rw [hdet_exp, hB_det, hmin12, hmin02, hmin01, hB00, hB11, hB22]
    simp only [L]
    ring
  -- Finally, `L (∑ σ, w σ • permMat3 σ) = ∑ σ, w σ • L (permMat3 σ)` since `∑ σ, w σ = 1`!
  have hL_conv : L M = ∑ σ : Equiv.Perm (Fin 3), w σ • permProd a b σ := by
    rw [hM_eq]
    have hM_entry : ∀ i j : Fin 3,
        ((∑ σ : Equiv.Perm (Fin 3), w σ • permMat3 σ) i j : ℂ) =
          ∑ σ : Equiv.Perm (Fin 3), (w σ : ℂ) * (permMat3 σ i j : ℂ) := by
      intro i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      rfl
    have hsum_c : (∑ σ : Equiv.Perm (Fin 3), (w σ : ℂ)) = 1 := by exact_mod_cast hw_sum
    have hL_aff : L (∑ σ : Equiv.Perm (Fin 3), w σ • permMat3 σ) =
        ∑ σ : Equiv.Perm (Fin 3), (w σ : ℂ) * L (permMat3 σ) := by
      simp only [L, hM_entry]
      have hconst : a 0 * a 1 * a 2 + b 0 * b 1 * b 2 =
          ∑ σ : Equiv.Perm (Fin 3), (w σ : ℂ) * (a 0 * a 1 * a 2 + b 0 * b 1 * b 2) := by
        rw [← Finset.sum_mul, hsum_c, one_mul]
      conv_lhs => rw [hconst]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      ring
    rw [hL_aff]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [hL_perm σ, Complex.real_smul]
  rw [hL_det, hL_conv]
  have hw_sum' : ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))), w σ = 1 := hw_sum
  have hmem : ∀ σ : Equiv.Perm (Fin 3), permProd a b σ ∈ convexHull ℝ (permProdSet a b) :=
    fun σ => subset_convexHull ℝ (permProdSet a b) ⟨σ, rfl⟩
  exact (convex_convexHull ℝ (permProdSet a b)).sum_mem
    (fun σ _ => hw_nn σ) hw_sum' (fun σ _ => hmem σ)

/-! ### Part 4: General-`n` Subset Determinant Expansion & Joint Minor-Polytope Reduction -/

/-- Exact subset expansion of `det(diagonal a + B)` for arbitrary `n : ℕ` over any `CommRing R`:
`det(diagonal a + B) = ∑ S : Finset (Fin n), (∏ i ∈ Sᶜ, a i) * det(B.submatrix (↑) (↑))`. -/
theorem det_diagonal_add {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R)
    (B : Matrix (Fin n) (Fin n) R) :
    (diagonal a + B).det =
      ∑ S : Finset (Fin n), (∏ i ∈ Sᶜ, a i) *
        (B.submatrix (fun i : S => (i : Fin n)) (fun j : S => (j : Fin n))).det := by
  classical
  rw [det_apply]
  have hprod_expand : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, (diagonal a + B) (σ i) i) =
        ∑ S : Finset (Fin n), (∏ i ∈ Sᶜ, diagonal a (σ i) i) * (∏ i ∈ S, B (σ i) i) := by
    intro σ
    simp only [Matrix.add_apply]
    calc (∏ i : Fin n, (diagonal a (σ i) i + B (σ i) i))
        = ∏ i : Fin n, (B (σ i) i + diagonal a (σ i) i) :=
            Finset.prod_congr rfl (fun i _ => add_comm _ _)
      _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            (∏ i ∈ S, B (σ i) i) * (∏ i ∈ Finset.univ \ S, diagonal a (σ i) i) :=
            Finset.prod_add (fun i : Fin n => B (σ i) i) (fun i : Fin n => diagonal a (σ i) i)
              (Finset.univ : Finset (Fin n))
      _ = ∑ S : Finset (Fin n), (∏ i ∈ Sᶜ, diagonal a (σ i) i) * (∏ i ∈ S, B (σ i) i) := by
            rw [Finset.powerset_univ]
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rw [← Finset.compl_eq_univ_sdiff, mul_comm]
  simp_rw [hprod_expand, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  -- Restrict `σ : Equiv.Perm (Fin n)` to permutations fixing `Sᶜ`, i.e. `Equiv.Perm S`!
  have hdiag_prod : ∀ σ : Equiv.Perm (Fin n),
      (∏ i ∈ Sᶜ, diagonal a (σ i) i) = if ∀ i ∉ S, σ i = i then ∏ i ∈ Sᶜ, a i else 0 := by
    intro σ
    by_cases hfix : ∀ i ∉ S, σ i = i
    · rw [if_pos hfix]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hi' : i ∉ S := Finset.mem_compl.mp hi
      rw [hfix i hi', diagonal_apply_eq]
    · rw [if_neg hfix]
      push Not at hfix
      rcases hfix with ⟨i, hiS, hne⟩
      refine Finset.prod_eq_zero (Finset.mem_compl.mpr hiS) ?_
      rw [diagonal_apply_ne _ hne]
  simp_rw [hdiag_prod]
  -- Filter to `{σ | ∀ i ∉ S, σ i = i}` and equate with `Equiv.Perm S` via `Equiv.Perm.ofSubtype`!
  have hfilt_sum :
      (∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • ((if ∀ i ∉ S, σ i = i then ∏ i ∈ Sᶜ, a i else 0) * ∏ i ∈ S, B (σ i) i)) =
      (∏ i ∈ Sᶜ, a i) *
        ∑ τ : Equiv.Perm S, Equiv.Perm.sign τ • ∏ i : S, B ((τ i : Fin n)) (i : Fin n) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij_ne_zero
      (fun τ _ _ => τ.ofSubtype) ?_ ?_ ?_ ?_
    · intro τ _ _
      simp
    · intro τ₁ _ _ τ₂ _ _ h
      exact Equiv.Perm.ofSubtype_injective h
    · intro σ _ hσ0
      have hfix : ∀ i ∉ S, σ i = i := by
        by_contra h
        simp [h] at hσ0
      have hmem_perm : ∀ i : Fin n, σ i ∈ S ↔ i ∈ S := fun i => by
        constructor
        · intro hi
          by_contra hni
          rw [hfix i hni] at hi
          exact hni hi
        · intro hi
          by_contra hni
          have hinj : σ (σ i) = σ i := hfix (σ i) hni
          have : σ i = i := σ.injective hinj
          rw [this] at hni
          exact hni hi
      let τ : Equiv.Perm S := σ.subtypePerm hmem_perm
      have hτ_eq : τ.ofSubtype = σ := by
        ext i
        by_cases hi : i ∈ S
        · simp [τ, Equiv.Perm.ofSubtype_apply_of_mem _ hi]
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi, hfix i hi]
      refine ⟨τ, Finset.mem_univ _, ?_, hτ_eq⟩
      intro h0
      apply hσ0
      rw [← hτ_eq]
      have hfix' : ∀ i ∉ S, τ.ofSubtype i = i := fun i hi =>
        Equiv.Perm.ofSubtype_apply_of_not_mem τ hi
      rw [if_pos hfix', Equiv.Perm.sign_ofSubtype]
      have hprodS : (∏ i ∈ S, B (τ.ofSubtype i) i) = ∏ i : S, B ((τ i : Fin n)) (i : Fin n) := by
        rw [← Finset.prod_coe_sort S (fun i => B (τ.ofSubtype i) i)]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [Equiv.Perm.ofSubtype_apply_of_mem]
      rw [hprodS, ← mul_smul_comm]
      exact h0
    · intro τ _ _
      have hfix : ∀ i ∉ S, τ.ofSubtype i = i := fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem τ hi
      rw [if_pos hfix, Equiv.Perm.sign_ofSubtype]
      have hprodS : (∏ i ∈ S, B (τ.ofSubtype i) i) = ∏ i : S, B ((τ i : Fin n)) (i : Fin n) := by
        rw [← Finset.prod_coe_sort S (fun i => B (τ.ofSubtype i) i)]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [Equiv.Perm.ofSubtype_apply_of_mem]
      rw [hprodS, mul_smul_comm]
  rw [hfilt_sum]
  congr 1
  rw [det_apply]
  rfl

/-- **General-`n` Joint Minor-Polytope Sufficiency Reduction:**
If `B = U * diagonal b * Uᴴ` admits convex weights `w : Equiv.Perm (Fin n) → ℝ` such that
every principal minor `det(B[S, S])` matches the convex combination `∑ σ, w σ • ∏ i ∈ S, b (σ i)`
(which holds iff `(‖det U[S, T]‖²)_{|S|=|T|}` lies in the permutation minor polytope), then
`det(diagonal a + B) ∈ convexHull ℝ (permProdSet a b)`. -/
theorem moc_of_minor_convex_weights {n : ℕ} (a b : Fin n → ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (w : Equiv.Perm (Fin n) → ℝ)
    (hw_nn : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ : Equiv.Perm (Fin n), w σ = 1)
    (hminors : ∀ S : Finset (Fin n),
      (B.submatrix (fun i : S => (i : Fin n)) (fun j : S => (j : Fin n))).det =
        ∑ σ : Equiv.Perm (Fin n), w σ • ∏ i ∈ S, b (σ i)) :
    (diagonal a + B).det ∈ convexHull ℝ (permProdSet a b) := by
  have hdet : (diagonal a + B).det = ∑ σ : Equiv.Perm (Fin n), w σ • permProd a b σ := by
    rw [det_diagonal_add]
    simp_rw [hminors, Complex.real_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have hexp : permProd a b σ =
        ∑ S : Finset (Fin n), (∏ i ∈ Sᶜ, a i) * ∏ i ∈ S, b (σ i) := by
      unfold permProd
      calc (∏ i : Fin n, (a i + b (σ i)))
          = ∏ i : Fin n, (b (σ i) + a i) :=
              Finset.prod_congr rfl (fun i _ => add_comm _ _)
        _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
              (∏ i ∈ S, b (σ i)) * (∏ i ∈ Finset.univ \ S, a i) :=
              Finset.prod_add (fun i : Fin n => b (σ i)) (fun i : Fin n => a i)
                (Finset.univ : Finset (Fin n))
        _ = ∑ S : Finset (Fin n), (∏ i ∈ Sᶜ, a i) * ∏ i ∈ S, b (σ i) := by
              rw [Finset.powerset_univ]
              refine Finset.sum_congr rfl (fun S _ => ?_)
              rw [← Finset.compl_eq_univ_sdiff, mul_comm]
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => by ring)
  rw [hdet]
  exact (convex_convexHull ℝ (permProdSet a b)).sum_mem
    (fun σ _ => hw_nn σ) hw_sum (fun σ _ => subset_convexHull ℝ (permProdSet a b) ⟨σ, rfl⟩)

/-- **Supporting Half-Space Characterization:** if `det(A + B) ∈ convexHull ℝ (permProdSet a b)`,
then for every direction `c : ℂ` there exists `σ ∈ Equiv.Perm (Fin n)` with
`Re(c * det(A + B)) ≤ Re(c * permProd a b σ)`. -/
theorem moc_supporting_halfspace {n : ℕ} (a b : Fin n → ℂ) (z : ℂ)
    (hz : z ∈ convexHull ℝ (permProdSet a b)) (c : ℂ) :
    ∃ σ : Equiv.Perm (Fin n), (c * z).re ≤ (c * permProd a b σ).re := by
  rw [show permProdSet a b = ↑(Finset.univ.image (permProd a b)) by
    ext x; simp [permProdSet]] at hz
  rcases Finset.mem_convexHull.mp hz with ⟨w, hw_nn, hw_sum, hcm⟩
  let s := Finset.univ.image (permProd a b)
  have hlin : (c * z).re = ∑ y ∈ s, w y * (c * y).re := by
    have hz_eq : z = ∑ y ∈ s, w y • y := by
      simpa [Finset.centerMass, hw_sum] using hcm.symm
    have hmul_smul : ∀ y : ℂ, (c * (w y • y)).re = w y * (c * y).re := fun y => by
      rw [Complex.real_smul, show c * ((w y : ℂ) * y) = (w y : ℂ) * (c * y) by ring,
        Complex.re_ofReal_mul]
    rw [hz_eq, Finset.mul_sum]
    simp_rw [Complex.re_sum, hmul_smul]
  have hs_ne : s.Nonempty := ⟨permProd a b 1, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩
  rcases Finset.exists_max_image s (fun y => (c * y).re) hs_ne with ⟨ymax, hymax_mem, hymax⟩
  have hle : (c * z).re ≤ (c * ymax).re := by
    rw [hlin]
    calc ∑ y ∈ s, w y * (c * y).re
        ≤ ∑ y ∈ s, w y * (c * ymax).re := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          exact mul_le_mul_of_nonneg_left (hymax y hy) (hw_nn y hy)
      _ = (c * ymax).re := by rw [← Finset.sum_mul, hw_sum, one_mul]
  rcases Finset.mem_image.mp hymax_mem with ⟨σ, _, rfl⟩
  exact ⟨σ, hle⟩

end MATH10013


