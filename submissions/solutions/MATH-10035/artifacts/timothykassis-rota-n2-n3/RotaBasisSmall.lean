import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Rota's Basis Conjecture for n = 2 and n = 3 (Arbitrary Fields and General Matroids)

Formalization for Unsolved Science catalog entry MATH-10035 ("Rota's basis conjecture").

## Mathematical Statements Formalized

1. **Rota's basis conjecture for `n = 2` over an arbitrary field `K`**:
   - `rota_basis_conjecture_n2_basis`: arbitrary vector space `V` over `K`, `B : Fin 2 → Module.Basis (Fin 2) K V`.
   - `rota_basis_conjecture_n2`: concrete `Fin 2 → K`, `B : Fin 2 → Fin 2 → (Fin 2 → K)` with
     `LinearIndependent K (B i)`, producing an arrangement whose row `i` is a permutation of `B i`
     and whose every column is linearly independent and spans `K²`.

2. **Rota's basis conjecture for `n = 3` over an arbitrary field `K`** (representable case of
   Wendy Chan, *Discrete Mathematics* 146 (1995), 299–302, over every field `K` of arbitrary
   characteristic):
   - `rota_basis_conjecture_n3_basis`: arbitrary vector space `V` over `K`, `B : Fin 3 → Module.Basis (Fin 3) K V`.
   - `rota_basis_conjecture_n3`: concrete `Fin 3 → K`, `B : Fin 3 → Fin 3 → (Fin 3 → K)` with
     `LinearIndependent K (B i)`, producing an arrangement whose row `i` is a permutation of `B i`
     and whose every column is linearly independent and spans `K³`.

3. **Rota's basis conjecture for arbitrary rank-2 and rank-3 matroids (Wendy Chan, 1995)**:
   - `rota_basis_conjecture_matroid_rank2`, `rota_basis_conjecture_matroid_rank2_sets`,
     `rota_basis_conjecture_matroid_rank2_disjoint`
   - `rota_basis_conjecture_matroid_rank3`, `rota_basis_conjecture_matroid_rank3_sets`,
     `rota_basis_conjecture_matroid_rank3_disjoint`
   Covers all matroids of rank 2 and rank 3 in Mathlib (`Mathlib.Combinatorics.Matroid`),
   including non-representable rank-3 matroids (e.g., the non-Pappus matroid) and matroids on
   infinite ground sets.

4. **Specification-audit obstruction on naive subset-disjointness over `𝔽₂`**:
   - `no_pairwise_disjoint_bases_ZMod2`, `no_two_disjoint_bases_ZMod2`, `no_three_disjoint_bases_ZMod2`:
     in `Fin 2 → ZMod 2` (3 nonzero vectors) and `Fin 3 → ZMod 2` (7 nonzero vectors), there do not
     exist `n` pairwise disjoint bases as subsets of `𝔽₂ⁿ`. Thus the vector-space formulation must
     allow bases to share vectors (indexed families `Fin n → Fin n → V`, corresponding to parallel
     elements in the matroid formulation).
-/

namespace RotaBasisConjecture

open Module
open scoped Matrix

section Helpers

/-- Matrix whose columns are the vectors of a family `f : Fin n → (Fin n → K)`. -/
def colMat {K : Type*} {n : ℕ} (f : Fin n → (Fin n → K)) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun r c => f c r)

@[simp]
lemma colMat_col {K : Type*} {n : ℕ} (f : Fin n → (Fin n → K)) : (colMat f).col = f := rfl

lemma linearIndependent_iff_colMat_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    (f : Fin n → (Fin n → K)) :
    LinearIndependent K f ↔ (colMat f).det ≠ 0 := by
  have h1 : LinearIndependent K (colMat f).col ↔ IsUnit (colMat f) :=
    Matrix.linearIndependent_col_iff_isUnit
  rw [colMat_col] at h1
  rw [h1, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- In a vector space `V` admitting a `Module.Basis (Fin n) K V`, any linearly independent family
    `Fin n → V` spans `V` and yields a `Module.Basis (Fin n) K V`. -/
noncomputable def basisOfLinearIndependentOfBasis {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n : ℕ} [NeZero n] (B0 : Basis (Fin n) K V) {f : Fin n → V}
    (hf : LinearIndependent K f) : Basis (Fin n) K V :=
  basisOfLinearIndependentOfCardEqFinrank hf (by
    rw [Module.finrank_eq_card_basis B0])

lemma coe_basisOfLinearIndependentOfBasis {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n : ℕ} [NeZero n] (B0 : Basis (Fin n) K V) {f : Fin n → V}
    (hf : LinearIndependent K f) :
    ⇑(basisOfLinearIndependentOfBasis B0 hf) = f := by
  simp [basisOfLinearIndependentOfBasis]

end Helpers

/-! ## Case n = 2 over an arbitrary field -/

section DimensionTwo

variable {K : Type*} [Field K]

private lemma rota_n2_matrix (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin 2), ∀ j : Fin 2,
      (colMat ![Pi.single j (1 : K), M.col (σ j)]).det ≠ 0 := by
  rw [Matrix.det_fin_two] at hM
  by_cases h : M 0 0 * M 1 1 ≠ 0
  · refine ⟨Equiv.swap 0 1, ?_⟩
    have h00 : M 0 0 ≠ 0 := left_ne_zero_of_mul h
    have h11 : M 1 1 ≠ 0 := right_ne_zero_of_mul h
    intro j
    fin_cases j
    · simp [colMat, Matrix.det_fin_two, h11]
    · simp [colMat, Matrix.det_fin_two, h00]
  · push Not at h
    have h' : M 0 1 * M 1 0 ≠ 0 := by
      intro h0
      apply hM
      rw [h, h0, sub_self]
    refine ⟨Equiv.refl (Fin 2), ?_⟩
    have h01 : M 0 1 ≠ 0 := left_ne_zero_of_mul h'
    have h10 : M 1 0 ≠ 0 := right_ne_zero_of_mul h'
    intro j
    fin_cases j
    · simp [colMat, Matrix.det_fin_two, h10]
    · simp [colMat, Matrix.det_fin_two, h01]

/-- **Rota's basis conjecture for `n = 2` (abstract `Basis` form, arbitrary field `K`)**.
    Given 2 bases `B : Fin 2 → Module.Basis (Fin 2) K V` of any vector space `V` over an arbitrary
    field `K`, there exist row permutations `σ : Fin 2 → Equiv.Perm (Fin 2)` and column bases
    `C : Fin 2 → Module.Basis (Fin 2) K V` such that `C j i = B i (σ i j)` for all `i, j : Fin 2`. -/
theorem rota_basis_conjecture_n2_basis {V : Type*} [AddCommGroup V] [Module K V]
    (B : Fin 2 → Basis (Fin 2) K V) :
    ∃ (σ : Fin 2 → Equiv.Perm (Fin 2)) (C : Fin 2 → Basis (Fin 2) K V),
      ∀ i j, C j i = B i (σ i j) := by
  let e : V ≃ₗ[K] (Fin 2 → K) := (B 0).equivFun
  let M : Matrix (Fin 2) (Fin 2) K := colMat (fun c => e (B 1 c))
  have hM : M.det ≠ 0 := by
    rw [← linearIndependent_iff_colMat_det_ne_zero]
    exact (B 1).linearIndependent.map' e.toLinearMap e.ker
  obtain ⟨σ1, hσ1⟩ := rota_n2_matrix M hM
  let σ : Fin 2 → Equiv.Perm (Fin 2) := ![Equiv.refl (Fin 2), σ1]
  have hcol : ∀ j : Fin 2, LinearIndependent K (fun i : Fin 2 => B i (σ i j)) := by
    intro j
    have hdet : (colMat (fun i : Fin 2 => e (B i (σ i j)))).det ≠ 0 := by
      have heq : (fun i : Fin 2 => e (B i (σ i j))) = ![Pi.single j (1 : K), M.col (σ1 j)] := by
        ext i r
        fin_cases i
        · simp [σ, e, Basis.equivFun_self, Pi.single_apply, eq_comm]
        · simp [σ, M, colMat]
      rw [heq]
      exact hσ1 j
    have hli : LinearIndependent K (fun i : Fin 2 => e (B i (σ i j))) :=
      (linearIndependent_iff_colMat_det_ne_zero _).mpr hdet
    exact hli.of_comp e.toLinearMap
  refine ⟨σ, fun j => basisOfLinearIndependentOfBasis (B 0) (hcol j), ?_⟩
  intro i j
  rw [coe_basisOfLinearIndependentOfBasis]

/-- **Rota's basis conjecture for `n = 2` on `Fin 2 → K` (arbitrary field `K`)**.
    Given 2 bases of `K²` as families `B : Fin 2 → Fin 2 → (Fin 2 → K)`, there exists a
    `2 × 2` arrangement `A` whose row `i` is a permutation `σ i` of `B i` and whose every
    column is a basis (both linearly independent and spanning `K²`). -/
theorem rota_basis_conjecture_n2 (K : Type*) [Field K]
    (B : Fin 2 → Fin 2 → (Fin 2 → K))
    (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ (A : Fin 2 → Fin 2 → (Fin 2 → K)) (σ : Fin 2 → Equiv.Perm (Fin 2)),
      (∀ i j, A i j = B i (σ i j)) ∧
      (∀ j, LinearIndependent K (fun i => A i j) ∧
            Submodule.span K (Set.range (fun i => A i j)) = ⊤) := by
  let B' : Fin 2 → Basis (Fin 2) K (Fin 2 → K) :=
    fun i => basisOfLinearIndependentOfCardEqFinrank (hB i) (by simp)
  obtain ⟨σ, C, hC⟩ := rota_basis_conjecture_n2_basis B'
  refine ⟨fun i j => B i (σ i j), σ, fun _ _ => rfl, ?_⟩
  intro j
  have hCj : (fun i => B i (σ i j)) = ⇑(C j) := by
    ext i r
    have := congrArg (fun v => v r) (hC i j)
    simpa [B'] using this.symm
  rw [hCj]
  exact ⟨(C j).linearIndependent, (C j).span_eq⟩

end DimensionTwo

/-! ## Case n = 3 over an arbitrary field (Chan 1995, vector-space case) -/

section DimensionThree

private lemma fin3_mem_of_ne (a b c x : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    x = a ∨ x = b ∨ x = c := by
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have : x.val = a.val ∨ x.val = b.val ∨ x.val = c.val := by omega
  rcases this with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-- Construct a permutation of `Fin 3` from three pairwise distinct images `(a, b, c)`. -/
private noncomputable def permOfThree (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![a, b, c] (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [hab.symm, hac.symm, hbc.symm])

private lemma permOfThree_apply (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    permOfThree a b c hab hac hbc 0 = a ∧
    permOfThree a b c hab hac hbc 1 = b ∧
    permOfThree a b c hab hac hbc 2 = c := by
  simp [permOfThree]

/-- Elementary `3 × 3` Hall / Frobenius–König lemma: a `3 × 3` relation with no empty row,
    no empty column, and no empty `2 × 2` submatrix admits a permutation transversal. -/
private lemma hall_fin3 (R : Fin 3 → Fin 3 → Prop)
    (hrow : ∀ i, ∃ j, R i j)
    (hcol : ∀ j, ∃ i, R i j)
    (h2x2 : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ → j₁ ≠ j₂ →
      R i₁ j₁ ∨ R i₁ j₂ ∨ R i₂ j₁ ∨ R i₂ j₂) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ i, R i (τ i) := by
  -- Helper: given a partial matching of size 2 on rows `r0, r1` to cols `c0, c1`,
  -- complete it to a permutation transversal on `Fin 3`.
  have extend : ∀ (r0 r1 r2 c0 c1 c2 : Fin 3),
      r0 ≠ r1 → r0 ≠ r2 → r1 ≠ r2 → c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      R r0 c0 → R r1 c1 → ∃ τ : Equiv.Perm (Fin 3), ∀ i, R i (τ i) := by
    intro r0 r1 r2 c0 c1 c2 hr01 hr02 hr12 hc01 hc02 hc12 h00 h11
    -- Helper to package an assignment `(r0 ↦ x0, r1 ↦ x1, r2 ↦ x2)` into a permutation.
    have mkPerm : ∀ x0 x1 x2 : Fin 3, x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
        R r0 x0 → R r1 x1 → R r2 x2 → ∃ τ : Equiv.Perm (Fin 3), ∀ i, R i (τ i) := by
      intro x0 x1 x2 hx01 hx02 hx12 h0 h1 h2
      let pr := permOfThree r0 r1 r2 hr01 hr02 hr12
      let pc := permOfThree x0 x1 x2 hx01 hx02 hx12
      have hpr := permOfThree_apply r0 r1 r2 hr01 hr02 hr12
      have hpc := permOfThree_apply x0 x1 x2 hx01 hx02 hx12
      refine ⟨pr.symm.trans pc, ?_⟩
      intro i
      rcases fin3_mem_of_ne r0 r1 r2 i hr01 hr02 hr12 with rfl | rfl | rfl
      · have hsym : pr.symm i = 0 := pr.symm_apply_eq.mpr hpr.1.symm
        rw [Equiv.trans_apply, hsym, hpc.1]
        exact h0
      · have hsym : pr.symm i = 1 := pr.symm_apply_eq.mpr hpr.2.1.symm
        rw [Equiv.trans_apply, hsym, hpc.2.1]
        exact h1
      · have hsym : pr.symm i = 2 := pr.symm_apply_eq.mpr hpr.2.2.symm
        rw [Equiv.trans_apply, hsym, hpc.2.2]
        exact h2
    by_cases h22 : R r2 c2
    · exact mkPerm c0 c1 c2 hc01 hc02 hc12 h00 h11 h22
    · obtain ⟨jc, hjc⟩ := hrow r2
      obtain ⟨ir, hir⟩ := hcol c2
      rcases fin3_mem_of_ne c0 c1 c2 jc hc01 hc02 hc12 with rfl | rfl | rfl
      · rcases fin3_mem_of_ne r0 r1 r2 ir hr01 hr02 hr12 with rfl | rfl | rfl
        · exact mkPerm c2 c1 jc hc12.symm hc02.symm hc01.symm hir h11 hjc
        · -- R r2 c0 and R r1 c2; apply h2x2 on rows {r0, r2} and cols {c1, c2}
          rcases h2x2 r0 r2 c1 c2 hr02 hc12 with h01 | h02 | h21 | h22'
          · exact mkPerm c1 c2 jc hc12 hc01.symm hc02.symm h01 hir hjc
          · exact mkPerm c2 c1 jc hc12.symm hc02.symm hc01.symm h02 h11 hjc
          · exact mkPerm jc c2 c1 hc02 hc01 hc12.symm h00 hir h21
          · exact absurd h22' h22
        · exact absurd hir h22
      · rcases fin3_mem_of_ne r0 r1 r2 ir hr01 hr02 hr12 with rfl | rfl | rfl
        · -- R r2 c1 and R r0 c2; apply h2x2 on rows {r1, r2} and cols {c0, c2}
          rcases h2x2 r1 r2 c0 c2 hr12 hc02 with h10 | h12 | h20 | h22'
          · exact mkPerm c2 c0 jc hc02.symm hc12.symm hc01 hir h10 hjc
          · exact mkPerm c0 c2 jc hc02 hc01 hc12.symm h00 h12 hjc
          · exact mkPerm c2 jc c0 hc12.symm hc02.symm hc01.symm hir h11 h20
          · exact absurd h22' h22
        · exact mkPerm c0 c2 jc hc02 hc01 hc12.symm h00 hir hjc
        · exact absurd hir h22
      · exact absurd hjc h22
  -- Start with any edge in row 0, then use h2x2 on rows {1, 2} and the other 2 columns.
  obtain ⟨c0, hc0⟩ := hrow 0
  have hother : ∃ c1 c2 : Fin 3, c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 := by
    fin_cases c0
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  obtain ⟨c1, c2, hc01, hc02, hc12⟩ := hother
  rcases h2x2 1 2 c1 c2 (by decide) hc12 with h11 | h12 | h21 | h22
  · exact extend 0 1 2 c0 c1 c2 (by decide) (by decide) (by decide) hc01 hc02 hc12 hc0 h11
  · exact extend 0 1 2 c0 c2 c1 (by decide) (by decide) (by decide) hc02 hc01 hc12.symm hc0 h12
  · exact extend 0 2 1 c0 c1 c2 (by decide) (by decide) (by decide) hc01 hc02 hc12 hc0 h21
  · exact extend 0 2 1 c0 c2 c1 (by decide) (by decide) (by decide) hc02 hc01 hc12.symm hc0 h22

variable {K : Type*} [Field K]

/-- For a `3 × 3` matrix `M` and permutation `σ ∈ S₃`, `NMat M σ` is the `3 × 3` matrix whose
    row `i` is the cross product `eᵢ × M_{•, σ(i)}`. -/
private def NMat (M : Matrix (Fin 3) (Fin 3) K) (σ : Equiv.Perm (Fin 3)) :
    Matrix (Fin 3) (Fin 3) K :=
  !![0, -M 2 (σ 0), M 1 (σ 0);
     M 2 (σ 1), 0, -M 0 (σ 1);
     -M 1 (σ 2), M 0 (σ 2), 0]

private lemma NMat_mul_apply (M D : Matrix (Fin 3) (Fin 3) K) (σ : Equiv.Perm (Fin 3))
    (i j : Fin 3) :
    (NMat M σ * D) i j = (colMat ![Pi.single i (1 : K), M.col (σ i), D.col j]).det := by
  fin_cases i
  · simp [NMat, colMat, Matrix.mul_apply, Matrix.det_fin_three, Fin.sum_univ_three]
    ring
  · simp [NMat, colMat, Matrix.mul_apply, Matrix.det_fin_three, Fin.sum_univ_three]
    ring
  · simp [NMat, colMat, Matrix.mul_apply, Matrix.det_fin_three, Fin.sum_univ_three]
    ring

private lemma NMat_det (M : Matrix (Fin 3) (Fin 3) K) (σ : Equiv.Perm (Fin 3)) :
    (NMat M σ).det =
      M 1 (σ 0) * M 2 (σ 1) * M 0 (σ 2) - M 2 (σ 0) * M 0 (σ 1) * M 1 (σ 2) := by
  simp [NMat, Matrix.det_fin_three]
  ring

private lemma rota_n3_matrix (M D : Matrix (Fin 3) (Fin 3) K) (hM : M.det ≠ 0) (hD : D.det ≠ 0) :
    ∃ (σ τ : Equiv.Perm (Fin 3)), ∀ i : Fin 3, (NMat M σ * D) i (τ i) ≠ 0 := by
  by_cases hN : ∃ σ : Equiv.Perm (Fin 3), (NMat M σ).det ≠ 0
  · -- Case 1: Some `NMat M σ` is invertible; then `det(NMat M σ * D) ≠ 0` gives a transversal `τ`.
    obtain ⟨σ, hσ⟩ := hN
    have hPdet : (NMat M σ * D).det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero hσ hD
    rw [Matrix.det_apply] at hPdet
    obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hPdet
    refine ⟨σ, τ.symm, ?_⟩
    intro i hi
    apply hτ
    have hprod : (∏ k : Fin 3, (NMat M σ * D) (τ k) k) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (τ.symm i)) ?_
      simpa using hi
    simp [hprod]
  · -- Case 2: Every `NMat M σ` has determinant 0.
    push Not at hN
    -- Evaluate `NMat_det` on four explicit permutations to equate the even and odd diagonal products.
    let p_id : Equiv.Perm (Fin 3) := permOfThree 0 1 2 (by decide) (by decide) (by decide)
    let p_cyc : Equiv.Perm (Fin 3) := permOfThree 1 2 0 (by decide) (by decide) (by decide)
    let p_s12 : Equiv.Perm (Fin 3) := permOfThree 0 2 1 (by decide) (by decide) (by decide)
    let p_s01 : Equiv.Perm (Fin 3) := permOfThree 1 0 2 (by decide) (by decide) (by decide)
    have h_id := hN p_id
    have h_cyc := hN p_cyc
    have h_s12 := hN p_s12
    have h_s01 := hN p_s01
    rw [NMat_det] at h_id h_cyc h_s12 h_s01
    simp only [p_id, p_cyc, p_s12, p_s01, permOfThree_apply] at h_id h_cyc h_s12 h_s01
    -- Set x = M 0 0 * M 1 1 * M 2 2 and y = M 0 0 * M 1 2 * M 2 1
    set x0 := M 0 0 * M 1 1 * M 2 2
    set x1 := M 0 1 * M 1 2 * M 2 0
    set x2 := M 0 2 * M 1 0 * M 2 1
    set y0 := M 0 0 * M 1 2 * M 2 1
    set y1 := M 0 1 * M 1 0 * M 2 2
    set y2 := M 0 2 * M 1 1 * M 2 0
    have hx21 : x2 = x1 := by
      have : x2 - x1 = 0 := by
        calc x2 - x1 = M 1 0 * M 2 1 * M 0 2 - M 2 0 * M 0 1 * M 1 2 := by ring
          _ = 0 := h_id
      exact sub_eq_zero.mp this
    have hx02 : x0 = x2 := by
      have : x0 - x2 = 0 := by
        calc x0 - x2 = M 1 1 * M 2 2 * M 0 0 - M 2 1 * M 0 2 * M 1 0 := by ring
          _ = 0 := h_cyc
      exact sub_eq_zero.mp this
    have hx01 : x0 = x1 := hx02.trans hx21
    have hy12 : y1 = y2 := by
      have : y1 - y2 = 0 := by
        calc y1 - y2 = M 1 0 * M 2 2 * M 0 1 - M 2 0 * M 0 2 * M 1 1 := by ring
          _ = 0 := h_s12
      exact sub_eq_zero.mp this
    have hy20 : y2 = y0 := by
      have : y2 - y0 = 0 := by
        calc y2 - y0 = M 1 1 * M 2 0 * M 0 2 - M 2 1 * M 0 0 * M 1 2 := by ring
          _ = 0 := h_s01
      exact sub_eq_zero.mp this
    have hy10 : y1 = y0 := hy12.trans hy20
    have hxy : x0 ≠ y0 := by
      intro heq
      apply hM
      rw [Matrix.det_fin_three]
      calc M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
            M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0
          = (x0 + x1 + x2) - (y0 + y1 + y2) := by ring
        _ = 0 := by rw [← hx01, ← hx02, hy10, hy20, heq]; ring
    have hcube : x0 ^ 3 = y0 ^ 3 := by
      calc x0 ^ 3 = x0 * x1 * x2 := by rw [← hx01, ← hx02]; ring
        _ = y0 * y1 * y2 := by ring
        _ = y0 ^ 3 := by rw [hy10, hy20]; ring
    have hx0_ne : x0 ≠ 0 := by
      intro hx
      apply hxy
      rw [hx] at hcube
      have hy3 : y0 ^ 3 = 0 := by simpa using hcube.symm
      have hy : y0 = 0 := eq_zero_of_pow_eq_zero hy3
      rw [hx, hy]
    -- Every entry of `M` is nonzero because `x0, x1, x2` cover all 9 entries of `M`.
    have hM_ne : ∀ r c : Fin 3, M r c ≠ 0 := by
      have hx1_ne : x1 ≠ 0 := hx01 ▸ hx0_ne
      have hx2_ne : x2 ≠ 0 := hx02 ▸ hx0_ne
      intro r c
      fin_cases r <;> fin_cases c
      · exact left_ne_zero_of_mul (left_ne_zero_of_mul hx0_ne)
      · exact left_ne_zero_of_mul (left_ne_zero_of_mul hx1_ne)
      · exact left_ne_zero_of_mul (left_ne_zero_of_mul hx2_ne)
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul hx2_ne)
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul hx0_ne)
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul hx1_ne)
      · exact right_ne_zero_of_mul hx1_ne
      · exact right_ne_zero_of_mul hx2_ne
      · exact right_ne_zero_of_mul hx0_ne
    -- Ratios α k = M 0 k / M 2 k and β k = M 1 k / M 2 k are injective.
    have hα_inj : Function.Injective (fun k : Fin 3 => M 0 k / M 2 k) := by
      intro j k hjk
      by_contra hne
      have hcross : M 0 j * M 2 k = M 0 k * M 2 j := by
        rwa [div_eq_div_iff (hM_ne 2 j) (hM_ne 2 k)] at hjk
      apply hxy
      fin_cases j <;> fin_cases k
      · exact absurd rfl hne
      · have hcross' : M 0 0 * M 2 1 = M 0 1 * M 2 0 := hcross
        have : y0 = x1 := by
          calc y0 = (M 0 0 * M 2 1) * M 1 2 := by ring
            _ = (M 0 1 * M 2 0) * M 1 2 := by rw [hcross']
            _ = x1 := by ring
        exact hx01.trans this.symm
      · have hcross' : M 0 0 * M 2 2 = M 0 2 * M 2 0 := hcross
        have : x0 = y2 := by
          calc x0 = (M 0 0 * M 2 2) * M 1 1 := by ring
            _ = (M 0 2 * M 2 0) * M 1 1 := by rw [hcross']
            _ = y2 := by ring
        exact this.trans hy20
      · have hcross' : M 0 1 * M 2 0 = M 0 0 * M 2 1 := hcross
        have : x1 = y0 := by
          calc x1 = (M 0 1 * M 2 0) * M 1 2 := by ring
            _ = (M 0 0 * M 2 1) * M 1 2 := by rw [hcross']
            _ = y0 := by ring
        exact hx01.trans this
      · exact absurd rfl hne
      · have hcross' : M 0 1 * M 2 2 = M 0 2 * M 2 1 := hcross
        have : y1 = x2 := by
          calc y1 = (M 0 1 * M 2 2) * M 1 0 := by ring
            _ = (M 0 2 * M 2 1) * M 1 0 := by rw [hcross']
            _ = x2 := by ring
        exact hx02.trans (this.symm.trans hy10)
      · have hcross' : M 0 2 * M 2 0 = M 0 0 * M 2 2 := hcross
        have : y2 = x0 := by
          calc y2 = (M 0 2 * M 2 0) * M 1 1 := by ring
            _ = (M 0 0 * M 2 2) * M 1 1 := by rw [hcross']
            _ = x0 := by ring
        exact this.symm.trans hy20
      · have hcross' : M 0 2 * M 2 1 = M 0 1 * M 2 2 := hcross
        have : x2 = y1 := by
          calc x2 = (M 0 2 * M 2 1) * M 1 0 := by ring
            _ = (M 0 1 * M 2 2) * M 1 0 := by rw [hcross']
            _ = y1 := by ring
        exact hx02.trans (this.trans hy10)
      · exact absurd rfl hne
    have hβ_inj : Function.Injective (fun k : Fin 3 => M 1 k / M 2 k) := by
      intro j k hjk
      by_contra hne
      have hcross : M 1 j * M 2 k = M 1 k * M 2 j := by
        rwa [div_eq_div_iff (hM_ne 2 j) (hM_ne 2 k)] at hjk
      apply hxy
      fin_cases j <;> fin_cases k
      · exact absurd rfl hne
      · have hcross' : M 1 0 * M 2 1 = M 1 1 * M 2 0 := hcross
        have : x2 = y2 := by
          calc x2 = (M 1 0 * M 2 1) * M 0 2 := by ring
            _ = (M 1 1 * M 2 0) * M 0 2 := by rw [hcross']
            _ = y2 := by ring
        exact hx02.trans (this.trans hy20)
      · have hcross' : M 1 0 * M 2 2 = M 1 2 * M 2 0 := hcross
        have : y1 = x1 := by
          calc y1 = (M 1 0 * M 2 2) * M 0 1 := by ring
            _ = (M 1 2 * M 2 0) * M 0 1 := by rw [hcross']
            _ = x1 := by ring
        exact hx01.trans (this.symm.trans hy10)
      · have hcross' : M 1 1 * M 2 0 = M 1 0 * M 2 1 := hcross
        have : y2 = x2 := by
          calc y2 = (M 1 1 * M 2 0) * M 0 2 := by ring
            _ = (M 1 0 * M 2 1) * M 0 2 := by rw [hcross']
            _ = x2 := by ring
        exact hx02.trans (this.symm.trans hy20)
      · exact absurd rfl hne
      · have hcross' : M 1 1 * M 2 2 = M 1 2 * M 2 1 := hcross
        calc x0 = (M 1 1 * M 2 2) * M 0 0 := by ring
          _ = (M 1 2 * M 2 1) * M 0 0 := by rw [hcross']
          _ = y0 := by ring
      · have hcross' : M 1 2 * M 2 0 = M 1 0 * M 2 2 := hcross
        have : x1 = y1 := by
          calc x1 = (M 1 2 * M 2 0) * M 0 1 := by ring
            _ = (M 1 0 * M 2 2) * M 0 1 := by rw [hcross']
            _ = y1 := by ring
        exact hx01.trans (this.trans hy10)
      · have hcross' : M 1 2 * M 2 1 = M 1 1 * M 2 2 := hcross
        have : y0 = x0 := by
          calc y0 = (M 1 2 * M 2 1) * M 0 0 := by ring
            _ = (M 1 1 * M 2 2) * M 0 0 := by rw [hcross']
            _ = x0 := by ring
        exact this.symm
      · exact absurd rfl hne
    -- Every nonzero right-kernel vector of `NMat M σ` uniquely determines `σ`.
    have hker_unique : ∀ (σ₁ σ₂ : Equiv.Perm (Fin 3)) (v : Fin 3 → K),
        v ≠ 0 → NMat M σ₁ *ᵥ v = 0 → NMat M σ₂ *ᵥ v = 0 → σ₁ = σ₂ := by
      intro σ₁ σ₂ v hv h1 h2
      have extract : ∀ (σ : Equiv.Perm (Fin 3)), NMat M σ *ᵥ v = 0 →
          v 2 ≠ 0 ∧ v 0 / v 2 = M 0 (σ 1) / M 2 (σ 1) ∧ v 1 / v 2 = M 1 (σ 0) / M 2 (σ 0) := by
        intro σ hσ
        have eq0 : -M 2 (σ 0) * v 1 + M 1 (σ 0) * v 2 = 0 := by
          have := congrFun hσ 0
          simpa [NMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
        have eq1 : M 2 (σ 1) * v 0 - M 0 (σ 1) * v 2 = 0 := by
          have := congrFun hσ 1
          have h' : M 2 (σ 1) * v 0 + -(M 0 (σ 1)) * v 2 = 0 := by
            simpa [NMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
          calc M 2 (σ 1) * v 0 - M 0 (σ 1) * v 2
              = M 2 (σ 1) * v 0 + -(M 0 (σ 1)) * v 2 := by ring
            _ = 0 := h'
        have hv2 : v 2 ≠ 0 := by
          intro h20
          rw [h20, mul_zero, add_zero] at eq0
          rw [h20, mul_zero, sub_zero] at eq1
          have hv1 : v 1 = 0 := by
            rcases mul_eq_zero.mp eq0 with h | h
            · exact absurd (neg_eq_zero.mp h) (hM_ne 2 (σ 0))
            · exact h
          have hv0 : v 0 = 0 := by
            rcases mul_eq_zero.mp eq1 with h | h
            · exact absurd h (hM_ne 2 (σ 1))
            · exact h
          apply hv
          ext k
          fin_cases k <;> simp [hv0, hv1, h20]
        refine ⟨hv2, ?_, ?_⟩
        · rw [div_eq_div_iff hv2 (hM_ne 2 (σ 1))]
          have : M 2 (σ 1) * v 0 = M 0 (σ 1) * v 2 := sub_eq_zero.mp eq1
          calc v 0 * M 2 (σ 1) = M 2 (σ 1) * v 0 := mul_comm _ _
            _ = M 0 (σ 1) * v 2 := this
        · rw [div_eq_div_iff hv2 (hM_ne 2 (σ 0))]
          have : M 1 (σ 0) * v 2 - M 2 (σ 0) * v 1 = 0 := by
            calc M 1 (σ 0) * v 2 - M 2 (σ 0) * v 1 = -M 2 (σ 0) * v 1 + M 1 (σ 0) * v 2 := by ring
              _ = 0 := eq0
          have heq' : M 1 (σ 0) * v 2 = M 2 (σ 0) * v 1 := sub_eq_zero.mp this
          calc v 1 * M 2 (σ 0) = M 2 (σ 0) * v 1 := mul_comm _ _
            _ = M 1 (σ 0) * v 2 := heq'.symm
      obtain ⟨_, hα1, hβ1⟩ := extract σ₁ h1
      obtain ⟨_, hα2, hβ2⟩ := extract σ₂ h2
      have hs1 : σ₁ 1 = σ₂ 1 := hα_inj (hα1.symm.trans hα2)
      have hs0 : σ₁ 0 = σ₂ 0 := hβ_inj (hβ1.symm.trans hβ2)
      refine Equiv.ext fun k => ?_
      match k with
      | 0 => exact hs0
      | 1 => exact hs1
      | 2 =>
        -- Two permutations of Fin 3 agreeing on 0 and 1 must agree on 2.
        have h02₁ : σ₁ 2 ≠ σ₁ 0 := σ₁.injective.ne (by decide)
        have h12₁ : σ₁ 2 ≠ σ₁ 1 := σ₁.injective.ne (by decide)
        have h02₂ : σ₂ 2 ≠ σ₂ 0 := σ₂.injective.ne (by decide)
        have h12₂ : σ₂ 2 ≠ σ₂ 1 := σ₂.injective.ne (by decide)
        rw [← hs0] at h02₂
        rw [← hs1] at h12₂
        have h01 : σ₁ 0 ≠ σ₁ 1 := σ₁.injective.ne (by decide)
        rcases fin3_mem_of_ne (σ₁ 0) (σ₁ 1) (σ₁ 2) (σ₂ 2) h01 h02₁.symm h12₁.symm with h | h | h
        · exact absurd h h02₂
        · exact absurd h h12₂
        · exact h.symm
    -- By pigeonhole (|S₃| = 6 > 3 = |Fin 3|), some σ has no column of D in ker(NMat M σ).
    have hD_col_ne : ∀ j : Fin 3, D.col j ≠ 0 := by
      intro j hj
      have hli : LinearIndependent K D.col :=
        (Matrix.linearIndependent_col_iff_isUnit).mpr
          ((Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hD))
      exact hli.ne_zero j hj
    have hexists_σ : ∃ σ : Equiv.Perm (Fin 3), ∀ j : Fin 3, ∃ i : Fin 3, (NMat M σ * D) i j ≠ 0 := by
      by_contra hall
      push Not at hall
      choose f hf using hall
      have hlt : Fintype.card (Fin 3) < Fintype.card (Equiv.Perm (Fin 3)) := by
        simp [Fintype.card_perm]
        decide
      obtain ⟨σ₁, σ₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
      apply hne
      refine hker_unique σ₁ σ₂ (D.col (f σ₁)) (hD_col_ne (f σ₁)) ?_ ?_
      · ext i
        simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col] using hf σ₁ i
      · ext i
        have := hf σ₂ i
        rw [← hfeq] at this
        simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col] using this
    obtain ⟨σ, hcolP⟩ := hexists_σ
    -- Apply `hall_fin3` to `P = NMat M σ * D`.
    let P := NMat M σ * D
    have hD_unit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hD)
    have hrow_inj : ∀ v : Fin 3 → K, v ᵥ* D = 0 → v = 0 := by
      intro v hv
      have hli : LinearIndependent K D.row :=
        (Matrix.linearIndependent_row_iff_isUnit).mpr hD_unit
      exact (Matrix.vecMul_injective_iff.mpr hli) (by simpa using hv)
    have hN_offdiag_ne : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → NMat M σ i₁ i₂ ≠ 0 := by
      intro i₁ i₂ hne
      fin_cases i₁ <;> fin_cases i₂
      · exact absurd rfl hne
      · simp [NMat, hM_ne]
      · simp [NMat, hM_ne]
      · simp [NMat, hM_ne]
      · exact absurd rfl hne
      · simp [NMat, hM_ne]
      · simp [NMat, hM_ne]
      · simp [NMat, hM_ne]
      · exact absurd rfl hne
    have hrowP : ∀ i : Fin 3, ∃ j : Fin 3, P i j ≠ 0 := by
      intro i
      by_contra hall
      push Not at hall
      have hv0 : (NMat M σ).row i ᵥ* D = 0 := by
        ext j
        simpa [P, Matrix.vecMul, Matrix.mul_apply, dotProduct, Matrix.row] using hall j
      have hri0 : (NMat M σ).row i = 0 := hrow_inj _ hv0
      have ⟨k, hik⟩ : ∃ k : Fin 3, i ≠ k := by
        fin_cases i
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      have := congrFun hri0 k
      exact hN_offdiag_ne i k hik this
    have h2x2P : ∀ i₁ i₂ j₁ j₂ : Fin 3, i₁ ≠ i₂ → j₁ ≠ j₂ →
        P i₁ j₁ ≠ 0 ∨ P i₁ j₂ ≠ 0 ∨ P i₂ j₁ ≠ 0 ∨ P i₂ j₂ ≠ 0 := by
      intro i₁ i₂ j₁ j₂ hi hj
      by_contra hzero
      push Not at hzero
      obtain ⟨h11, h12, h21, h22⟩ := hzero
      -- Find the third column j₃ distinct from j₁, j₂.
      have hj3 : ∃ j₃ : Fin 3, j₃ ≠ j₁ ∧ j₃ ≠ j₂ ∧ ∀ j : Fin 3, j = j₁ ∨ j = j₂ ∨ j = j₃ := by
        fin_cases j₁ <;> fin_cases j₂
        · exact absurd rfl hj
        · exact ⟨2, by decide, by decide, fun j => fin3_mem_of_ne 0 1 2 j (by decide) (by decide) (by decide)⟩
        · exact ⟨1, by decide, by decide, fun j => fin3_mem_of_ne 0 2 1 j (by decide) (by decide) (by decide)⟩
        · exact ⟨2, by decide, by decide, fun j => fin3_mem_of_ne 1 0 2 j (by decide) (by decide) (by decide)⟩
        · exact absurd rfl hj
        · exact ⟨0, by decide, by decide, fun j => fin3_mem_of_ne 1 2 0 j (by decide) (by decide) (by decide)⟩
        · exact ⟨1, by decide, by decide, fun j => fin3_mem_of_ne 2 0 1 j (by decide) (by decide) (by decide)⟩
        · exact ⟨0, by decide, by decide, fun j => fin3_mem_of_ne 2 1 0 j (by decide) (by decide) (by decide)⟩
        · exact absurd rfl hj
      obtain ⟨j₃, -, -, hcov⟩ := hj3
      -- The row combination `P i₂ j₃ • row i₁ (NMat) - P i₁ j₃ • row i₂ (NMat)` maps to 0 under D.
      let w : Fin 3 → K := fun k => P i₂ j₃ * NMat M σ i₁ k - P i₁ j₃ * NMat M σ i₂ k
      have hwD : w ᵥ* D = 0 := by
        ext j
        have hcalc : (w ᵥ* D) j = P i₂ j₃ * P i₁ j - P i₁ j₃ * P i₂ j := by
          simp [w, P, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
          ring
        rw [hcalc]
        rcases hcov j with rfl | rfl | rfl
        · simp [h11, h21]
        · simp [h12, h22]
        · simp only [Pi.zero_apply]; ring
      have hw0 : w = 0 := hrow_inj w hwD
      -- Evaluate `w` at coordinate `i₁`: since `NMat M σ i₁ i₁ = 0`, we get `P i₁ j₃ = 0`.
      have hdiag : NMat M σ i₁ i₁ = 0 := by fin_cases i₁ <;> simp [NMat]
      have hwi1 : -P i₁ j₃ * NMat M σ i₂ i₁ = 0 := by
        have := congrFun hw0 i₁
        simpa [w, hdiag] using this
      have h13 : P i₁ j₃ = 0 := by
        rcases mul_eq_zero.mp hwi1 with h | h
        · exact neg_eq_zero.mp h
        · exact absurd h (hN_offdiag_ne i₂ i₁ hi.symm)
      -- Now all three entries of row `i₁` of `P` are 0, contradicting `hrowP i₁`.
      obtain ⟨j, hjne⟩ := hrowP i₁
      rcases hcov j with rfl | rfl | rfl
      · exact hjne h11
      · exact hjne h12
      · exact hjne h13
    obtain ⟨τ, hτ⟩ := hall_fin3 (fun i j => P i j ≠ 0) hrowP hcolP h2x2P
    exact ⟨σ, τ, hτ⟩

/-- **Rota's basis conjecture for `n = 3` (abstract `Basis` form, arbitrary field `K`)**.
    Given 3 bases `B : Fin 3 → Module.Basis (Fin 3) K V` of any vector space `V` over an arbitrary
    field `K`, there exist row permutations `σ : Fin 3 → Equiv.Perm (Fin 3)` and column bases
    `C : Fin 3 → Module.Basis (Fin 3) K V` such that `C j i = B i (σ i j)` for all `i, j : Fin 3`. -/
theorem rota_basis_conjecture_n3_basis {V : Type*} [AddCommGroup V] [Module K V]
    (B : Fin 3 → Basis (Fin 3) K V) :
    ∃ (σ : Fin 3 → Equiv.Perm (Fin 3)) (C : Fin 3 → Basis (Fin 3) K V),
      ∀ i j, C j i = B i (σ i j) := by
  let e : V ≃ₗ[K] (Fin 3 → K) := (B 0).equivFun
  let M : Matrix (Fin 3) (Fin 3) K := colMat (fun c => e (B 1 c))
  let D : Matrix (Fin 3) (Fin 3) K := colMat (fun c => e (B 2 c))
  have hM : M.det ≠ 0 := by
    rw [← linearIndependent_iff_colMat_det_ne_zero]
    exact (B 1).linearIndependent.map' e.toLinearMap e.ker
  have hD : D.det ≠ 0 := by
    rw [← linearIndependent_iff_colMat_det_ne_zero]
    exact (B 2).linearIndependent.map' e.toLinearMap e.ker
  obtain ⟨σ1, σ2, hσ⟩ := rota_n3_matrix M D hM hD
  let σ : Fin 3 → Equiv.Perm (Fin 3) := ![Equiv.refl (Fin 3), σ1, σ2]
  have hcol : ∀ j : Fin 3, LinearIndependent K (fun i : Fin 3 => B i (σ i j)) := by
    intro j
    have hdet : (colMat (fun i : Fin 3 => e (B i (σ i j)))).det ≠ 0 := by
      have heq : (fun i : Fin 3 => e (B i (σ i j))) =
          ![Pi.single j (1 : K), M.col (σ1 j), D.col (σ2 j)] := by
        ext i r
        fin_cases i
        · simp [σ, e, Basis.equivFun_self, Pi.single_apply, eq_comm]
        · simp [σ, M, colMat]
        · simp [σ, D, colMat]
      rw [heq, ← NMat_mul_apply]
      exact hσ j
    have hli : LinearIndependent K (fun i : Fin 3 => e (B i (σ i j))) :=
      (linearIndependent_iff_colMat_det_ne_zero _).mpr hdet
    exact hli.of_comp e.toLinearMap
  refine ⟨σ, fun j => basisOfLinearIndependentOfBasis (B 0) (hcol j), ?_⟩
  intro i j
  rw [coe_basisOfLinearIndependentOfBasis]

/-- **Rota's basis conjecture for `n = 3` on `Fin 3 → K` (arbitrary field `K`)**.
    Given 3 bases of `K³` as families `B : Fin 3 → Fin 3 → (Fin 3 → K)`, there exists a
    `3 × 3` arrangement `A` whose row `i` is a permutation `σ i` of `B i` and whose every
    column is a basis (both linearly independent and spanning `K³`). -/
theorem rota_basis_conjecture_n3 (K : Type*) [Field K]
    (B : Fin 3 → Fin 3 → (Fin 3 → K))
    (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ (A : Fin 3 → Fin 3 → (Fin 3 → K)) (σ : Fin 3 → Equiv.Perm (Fin 3)),
      (∀ i j, A i j = B i (σ i j)) ∧
      (∀ j, LinearIndependent K (fun i => A i j) ∧
            Submodule.span K (Set.range (fun i => A i j)) = ⊤) := by
  let B' : Fin 3 → Basis (Fin 3) K (Fin 3 → K) :=
    fun i => basisOfLinearIndependentOfCardEqFinrank (hB i) (by simp)
  obtain ⟨σ, C, hC⟩ := rota_basis_conjecture_n3_basis B'
  refine ⟨fun i j => B i (σ i j), σ, fun _ _ => rfl, ?_⟩
  intro j
  have hCj : (fun i => B i (σ i j)) = ⇑(C j) := by
    ext i r
    have := congrArg (fun v => v r) (hC i j)
    simpa [B'] using this.symm
  rw [hCj]
  exact ⟨(C j).linearIndependent, (C j).span_eq⟩

end DimensionThree

/-! ## Specification-audit lemma: subset-disjointness is vacuous over `𝔽₂` for `n = 2, 3` -/

section DisjointnessAudit

/-- Over `𝔽₂ = ZMod 2`, any `n` pairwise-disjoint bases as subsets of `𝔽₂ⁿ` require `n²`
    distinct nonzero vectors, which is impossible when `n² > 2ⁿ - 1` (e.g., `n = 2, 3, 4`). -/
theorem no_pairwise_disjoint_bases_ZMod2 {n : ℕ} (hn : 2 ^ n - 1 < n * n)
    (B : Fin n → Fin n → (Fin n → ZMod 2))
    (hB : ∀ i, LinearIndependent (ZMod 2) (B i))
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (Set.range (B i₁)) (Set.range (B i₂))) :
    False := by
  -- Every entry B i j is nonzero, and the map (i, j) ↦ B i j is injective.
  have hinj : Function.Injective (fun p : Fin n × Fin n => B p.1 p.2) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁ = j₂ := (hB i₁).injective heq
      rw [hj]
    · exfalso
      have hmem1 : B i₁ j₁ ∈ Set.range (B i₁) := ⟨j₁, rfl⟩
      have hmem2 : B i₁ j₁ ∈ Set.range (B i₂) := ⟨j₂, heq.symm⟩
      exact Set.disjoint_left.mp (hdisj hi) hmem1 hmem2
  have hne0 : ∀ p : Fin n × Fin n, B p.1 p.2 ≠ 0 :=
    fun p => (hB p.1).ne_zero p.2
  -- Map into `{v : Fin n → ZMod 2 // v ≠ 0}` to get a cardinality contradiction.
  let f : Fin n × Fin n → {v : Fin n → ZMod 2 // v ≠ 0} := fun p => ⟨B p.1 p.2, hne0 p⟩
  have hfinj : Function.Injective f := fun p₁ p₂ h => hinj (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective f hfinj
  have hcard_dom : Fintype.card (Fin n × Fin n) = n * n := by simp
  have hcard_cod : Fintype.card {v : Fin n → ZMod 2 // v ≠ 0} = 2 ^ n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp
  omega

theorem no_two_disjoint_bases_ZMod2
    (B : Fin 2 → Fin 2 → (Fin 2 → ZMod 2))
    (hB : ∀ i, LinearIndependent (ZMod 2) (B i))
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (Set.range (B i₁)) (Set.range (B i₂))) :
    False :=
  no_pairwise_disjoint_bases_ZMod2 (by decide) B hB hdisj

theorem no_three_disjoint_bases_ZMod2
    (B : Fin 3 → Fin 3 → (Fin 3 → ZMod 2))
    (hB : ∀ i, LinearIndependent (ZMod 2) (B i))
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (Set.range (B i₁)) (Set.range (B i₂))) :
    False :=
  no_pairwise_disjoint_bases_ZMod2 (by decide) B hB hdisj

end DisjointnessAudit

/-! ## General Matroid Theorems: Rank 2 and Rank 3 (Wendy Chan, 1995)

In addition to the vector-space proofs over an arbitrary field `K` above, we formalize Rota's
basis conjecture for **arbitrary matroids** (including non-representable rank-3 matroids such as
the non-Pappus matroid) of rank 2 and rank 3 using Mathlib's `Matroid`.

The rank-3 proof is purely structural and works in two cases on the pair of bases `(A, B)`:
- **Case 1 (some `b ∈ B` lies on a side `cl{aᵢ, aⱼ}` of triangle `A`)**: By the *Unblockable
  Triple Lemma*, there exist permutations `(i, j, k)` and `(u, v, w)` of `Fin 3` with
  `b u ∈ cl{a i, a j} \ cl{a i}`, `b v ∉ cl{a i, a j}`, and `b w ∉ cl{a j, a k}`. Pairing
  `(a i ↔ b u, a j ↔ b v, a k ↔ b w)` yields three pairwise distinct rank-2 flats whose triple
  intersection contains no non-loop of `M` at all, so `hall_fin3` completes the arrangement for
  every third basis `C`.
- **Case 2 (no `b ∈ B` lies on any side of triangle `A`)**: Every permutation `σ ∈ S₃` yields
  three independent pairs with pairwise distinct rank-2 flats, and no element of `C` can lie in
  the triple intersection for two distinct permutations (by pigeonhole against `|S₃| = 6 > 3`),
  so some `σ ∈ S₃` is unblocked by all of `C`, and `hall_fin3` again completes the arrangement.
-/

section MatroidHelpers

variable {α : Type*} {M : Matroid α}

private lemma matroid_mem_ground_of_isBase {n : ℕ} {f : Fin n → α}
    (hf : M.IsBase (Set.range f)) (i : Fin n) : f i ∈ M.E :=
  hf.subset_ground ⟨i, rfl⟩

private lemma matroid_indep_singleton_of_isBase {n : ℕ} {f : Fin n → α}
    (hf : M.IsBase (Set.range f)) (i : Fin n) : M.Indep {f i} :=
  hf.indep.subset (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)

private lemma matroid_indep_pair_of_isBase {n : ℕ} {f : Fin n → α}
    (hf : M.IsBase (Set.range f)) (i j : Fin n) : M.Indep {f i, f j} :=
  hf.indep.subset (by
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩)

private lemma matroid_notMem_closure_singleton_of_isBase {n : ℕ} {f : Fin n → α}
    (hf : M.IsBase (Set.range f)) (hinj : Function.Injective f) {i j : Fin n} (hij : i ≠ j) :
    f j ∉ M.closure {f i} := by
  have hind : M.Indep (insert (f j) ({f i} : Set α)) :=
    matroid_indep_pair_of_isBase hf j i
  have hne : f j ∉ ({f i} : Set α) := by
    simp [hinj.ne hij.symm]
  exact ((Matroid.insert_indep_iff.mp hind).2 hne).2

private lemma matroid_closure_singleton_eq {x y : α}
    (hy : M.Indep {y}) (hyx : y ∈ M.closure {x}) :
    M.closure {y} = M.closure {x} := by
  have hy' : M.Indep (insert y (∅ : Set α)) := by simpa using hy
  have hnotloop : y ∉ M.closure ∅ :=
    ((Matroid.insert_indep_iff.mp hy').2 (by simp)).2
  have hmem : y ∈ M.closure (insert x (∅ : Set α)) \ M.closure ∅ := ⟨by simpa using hyx, hnotloop⟩
  simpa using M.closure_insert_congr hmem

private lemma matroid_indep_pair_of_notMem_closure {x y : α}
    (hx : M.Indep {x}) (hyE : y ∈ M.E) (hyx : y ∉ M.closure {x}) :
    M.Indep {x, y} := by
  rw [Set.pair_comm]
  exact Matroid.insert_indep_iff.mpr ⟨hx, fun _ => ⟨hyE, hyx⟩⟩

private lemma matroid_closure_pair_eq_of_mem {x y z : α}
    (hz : z ∈ M.closure {x, y}) (hzx : z ∉ M.closure {x}) :
    M.closure {x, z} = M.closure {x, y} := by
  rw [Set.pair_comm x z, Set.pair_comm x y]
  exact M.closure_insert_congr ⟨by rwa [Set.pair_comm], hzx⟩

private lemma matroid_closure_pair_eq_of_two_mem {x y u v : α}
    (hu_ind : M.Indep {u}) (huv : v ∉ M.closure {u})
    (hu : u ∈ M.closure {x, y}) (hv : v ∈ M.closure {x, y}) :
    M.closure {u, v} = M.closure {x, y} := by
  by_cases hux : u ∈ M.closure {x}
  · have hcu : M.closure {u} = M.closure {x} := matroid_closure_singleton_eq hu_ind hux
    have hvx : v ∉ M.closure {x} := by rwa [← hcu]
    have h1 : M.closure {u, v} = M.closure {x, v} := by
      rw [Set.pair_comm u v, Set.pair_comm x v]
      exact M.closure_insert_congr_right hcu
    rw [h1]
    exact matroid_closure_pair_eq_of_mem hv hvx
  · have hxu : M.closure {x, u} = M.closure {x, y} := matroid_closure_pair_eq_of_mem hu hux
    have hv' : v ∈ M.closure {u, x} := by rwa [Set.pair_comm, hxu]
    have h1 : M.closure {u, v} = M.closure {u, x} := matroid_closure_pair_eq_of_mem hv' huv
    rw [h1, Set.pair_comm, hxu]

private lemma matroid_eRank_of_inj_base {n : ℕ} {f : Fin n → α}
    (hf : M.IsBase (Set.range f)) (hinj : Function.Injective f) :
    M.eRank = n := by
  rw [← hf.encard_eq_eRank, ← Set.image_univ, hinj.injOn.encard_image, Set.encard_univ]
  simp

private lemma matroid_not_subset_closure_pair (hM : M.eRank = 3)
    {B : Set α} (hB : M.IsBase B) (x y : α) :
    ¬ (B ⊆ M.closure {x, y}) := by
  intro hsub
  have h1 : (3 : ℕ∞) = M.eRk B := by
    rw [← hM, ← hB.encard_eq_eRank, hB.indep.eRk_eq_encard]
  have h2 : M.eRk B ≤ M.eRk (M.closure {x, y}) := M.eRk_mono hsub
  have h3 : M.eRk (M.closure {x, y}) ≤ 2 := by
    rw [M.eRk_closure_eq]
    have hpair : ({x, y} : Set α).encard ≤ 2 := by
      calc ({x, y} : Set α).encard = (insert x ({y} : Set α)).encard := rfl
        _ ≤ ({y} : Set α).encard + 1 := Set.encard_insert_le {y} x
        _ = 2 := by rw [Set.encard_singleton]; norm_num
    exact (M.eRk_le_encard {x, y}).trans hpair
  have hle : (3 : ℕ∞) ≤ 2 := h1.le.trans (h2.trans h3)
  exact absurd hle (by decide)

private lemma matroid_not_subset_closure_singleton (hM : M.eRank = 3)
    {x y c : α} (hxy : M.Indep {x, y}) (hne : x ≠ y)
    (hx : x ∈ M.closure {c}) (hy : y ∈ M.closure {c}) : False := by
  have _ := hM
  have hsub : ({x, y} : Set α) ⊆ M.closure {c} := by
    intro z hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have h1 : (2 : ℕ∞) = M.eRk {x, y} := by
    rw [hxy.eRk_eq_encard, Set.encard_pair hne]
  have h2 : M.eRk {x, y} ≤ M.eRk (M.closure {c}) := M.eRk_mono hsub
  have h3 : M.eRk (M.closure {c}) ≤ 1 := by
    rw [M.eRk_closure_eq]
    exact M.eRk_singleton_le c
  have hle : (2 : ℕ∞) ≤ 1 := h1.le.trans (h2.trans h3)
  exact absurd hle (by decide)

private lemma matroid_isBase_pair_of_notMem_closure (hM : M.eRank = 2)
    {x y : α} (hx : M.Indep {x}) (hyE : y ∈ M.E) (hyx : y ∉ M.closure {x}) :
    M.IsBase {x, y} := by
  have hind : M.Indep {x, y} := matroid_indep_pair_of_notMem_closure hx hyE hyx
  have hne : x ≠ y := by
    intro hxy
    exact hyx (hxy ▸ M.mem_closure_self x (hx.subset_ground rfl))
  refine hind.isBase_of_eRk_ge (Set.toFinite _) ?_
  rw [hind.eRk_eq_encard, Set.encard_pair hne, hM]

private lemma matroid_isBase_triple_of_notMem_closure (hM : M.eRank = 3)
    {x y z : α} (hxy : M.Indep {x, y}) (hne : x ≠ y) (hzE : z ∈ M.E)
    (hz : z ∉ M.closure {x, y}) :
    M.IsBase {x, y, z} := by
  have hzx : z ≠ x := by
    intro h
    rw [h] at hz
    exact hz (M.subset_closure {x, y} hxy.subset_ground (by simp))
  have hzy : z ≠ y := by
    intro h
    rw [h] at hz
    exact hz (M.subset_closure {x, y} hxy.subset_ground (by simp))
  have hz_notMem : z ∉ ({x, y} : Set α) := by simp [hzx, hzy]
  have hind : M.Indep (insert z {x, y}) :=
    Matroid.insert_indep_iff.mpr ⟨hxy, fun _ => ⟨hzE, hz⟩⟩
  have hset : ({x, y, z} : Set α) = insert z {x, y} := by
    ext w; simp [or_comm, or_left_comm]
  rw [hset]
  refine hind.isBase_of_eRk_ge (Set.toFinite _) ?_
  rw [hind.eRk_eq_encard, Set.encard_insert_of_notMem hz_notMem, Set.encard_pair hne, hM]
  norm_num

/-- Convert a family of bases `B : Fin n → Set α` of a rank-`n` matroid into injective
    enumerations `B' : Fin n → Fin n → α` with `Set.range (B' i) = B i`. -/
private lemma exists_inj_enum_of_isBase {n : ℕ} (hM : M.eRank = n)
    (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i)) :
    ∃ f : Fin n → Fin n → α,
      (∀ i, Set.range (f i) = B i) ∧ (∀ i, Function.Injective (f i)) := by
  have hex : ∀ i : Fin n, ∃ g : Fin n → α, Set.range g = B i ∧ Function.Injective g := by
    intro i
    have henc : (B i).encard = n := by rw [(hB i).encard_eq_eRank, hM]
    have hfin : (B i).Finite := Set.encard_ne_top_iff.mp (by rw [henc]; simp)
    have hcard : hfin.toFinset.card = n := by
      have h1 : (hfin.toFinset : Set α).encard = hfin.toFinset.card :=
        Set.encard_coe_eq_coe_finsetCard hfin.toFinset
      rw [hfin.coe_toFinset, henc] at h1
      exact_mod_cast h1.symm
    let e : hfin.toFinset ≃ Fin n := hfin.toFinset.equivFinOfCardEq hcard
    refine ⟨fun j => (e.symm j).1, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact hfin.mem_toFinset.mp (e.symm j).2
      · intro hx
        refine ⟨e ⟨x, hfin.mem_toFinset.mpr hx⟩, ?_⟩
        simp
    · intro j₁ j₂ hj
      exact e.symm.injective (Subtype.ext hj)
  choose f hf_range hf_inj using hex
  exact ⟨f, hf_range, hf_inj⟩

end MatroidHelpers

/-! ### General Rank-2 Matroids -/

section MatroidRankTwo

variable {α : Type*}

/-- **Rota's basis conjecture for all rank-2 matroids (indexed-family form)**.
    Bases need not be disjoint. -/
theorem rota_basis_conjecture_matroid_rank2 (M : Matroid α)
    (B : Fin 2 → Fin 2 → α)
    (hB : ∀ i, M.IsBase (Set.range (B i)))
    (hinj : ∀ i, Function.Injective (B i)) :
    ∃ σ : Fin 2 → Equiv.Perm (Fin 2),
      ∀ j : Fin 2, M.IsBase (Set.range (fun i => B i (σ i j))) := by
  have hM : M.eRank = 2 := matroid_eRank_of_inj_base (hB 0) (hinj 0)
  have hrange : ∀ (σ1 : Equiv.Perm (Fin 2)) (j : Fin 2),
      Set.range (fun i : Fin 2 => B i ((![Equiv.refl (Fin 2), σ1] : Fin 2 → Equiv.Perm (Fin 2)) i j)) =
      {B 0 j, B 1 (σ1 j)} := by
    intro σ1 j
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  by_cases h00 : B 1 0 ∈ M.closure {B 0 0}
  · refine ⟨![Equiv.refl (Fin 2), Equiv.swap 0 1], ?_⟩
    intro j
    rw [hrange]
    have hcl : M.closure {B 1 0} = M.closure {B 0 0} :=
      matroid_closure_singleton_eq (matroid_indep_singleton_of_isBase (hB 1) 0) h00
    match j with
    | 0 =>
      simp only [Equiv.swap_apply_left]
      refine matroid_isBase_pair_of_notMem_closure hM
        (matroid_indep_singleton_of_isBase (hB 0) 0)
        (matroid_mem_ground_of_isBase (hB 1) 1) ?_
      rw [← hcl]
      exact matroid_notMem_closure_singleton_of_isBase (hB 1) (hinj 1) (by decide)
    | 1 =>
      simp only [Equiv.swap_apply_right]
      refine matroid_isBase_pair_of_notMem_closure hM
        (matroid_indep_singleton_of_isBase (hB 0) 1)
        (matroid_mem_ground_of_isBase (hB 1) 0) ?_
      intro hmem
      have hcl' : M.closure {B 1 0} = M.closure {B 0 1} :=
        matroid_closure_singleton_eq (matroid_indep_singleton_of_isBase (hB 1) 0) hmem
      have h01 : B 0 1 ∈ M.closure {B 0 0} := by
        rw [← hcl, hcl']
        exact M.mem_closure_self (B 0 1) (matroid_mem_ground_of_isBase (hB 0) 1)
      exact matroid_notMem_closure_singleton_of_isBase (hB 0) (hinj 0) (by decide) h01
  · by_cases h11 : B 1 1 ∈ M.closure {B 0 1}
    · refine ⟨![Equiv.refl (Fin 2), Equiv.swap 0 1], ?_⟩
      intro j
      rw [hrange]
      have hcl : M.closure {B 1 1} = M.closure {B 0 1} :=
        matroid_closure_singleton_eq (matroid_indep_singleton_of_isBase (hB 1) 1) h11
      match j with
      | 0 =>
        simp only [Equiv.swap_apply_left]
        refine matroid_isBase_pair_of_notMem_closure hM
          (matroid_indep_singleton_of_isBase (hB 0) 0)
          (matroid_mem_ground_of_isBase (hB 1) 1) ?_
        intro hmem
        have hcl' : M.closure {B 1 1} = M.closure {B 0 0} :=
          matroid_closure_singleton_eq (matroid_indep_singleton_of_isBase (hB 1) 1) hmem
        have h01 : B 0 1 ∈ M.closure {B 0 0} := by
          rw [← hcl', hcl]
          exact M.mem_closure_self (B 0 1) (matroid_mem_ground_of_isBase (hB 0) 1)
        exact matroid_notMem_closure_singleton_of_isBase (hB 0) (hinj 0) (by decide) h01
      | 1 =>
        simp only [Equiv.swap_apply_right]
        refine matroid_isBase_pair_of_notMem_closure hM
          (matroid_indep_singleton_of_isBase (hB 0) 1)
          (matroid_mem_ground_of_isBase (hB 1) 0) ?_
        rw [← hcl]
        exact matroid_notMem_closure_singleton_of_isBase (hB 1) (hinj 1) (by decide)
    · refine ⟨![Equiv.refl (Fin 2), Equiv.refl (Fin 2)], ?_⟩
      intro j
      rw [hrange]
      match j with
      | 0 =>
        exact matroid_isBase_pair_of_notMem_closure hM
          (matroid_indep_singleton_of_isBase (hB 0) 0)
          (matroid_mem_ground_of_isBase (hB 1) 0) h00
      | 1 =>
        exact matroid_isBase_pair_of_notMem_closure hM
          (matroid_indep_singleton_of_isBase (hB 0) 1)
          (matroid_mem_ground_of_isBase (hB 1) 1) h11

/-- **Rota's basis conjecture for all rank-2 matroids (catalog set form)**. -/
theorem rota_basis_conjecture_matroid_rank2_sets (M : Matroid α)
    (hM : M.eRank = 2) (B : Fin 2 → Set α) (hB : ∀ i, M.IsBase (B i)) :
    ∃ A : Fin 2 → Fin 2 → α,
      (∀ i, Set.range (A i) = B i ∧ Function.Injective (A i)) ∧
      (∀ j, M.IsBase (Set.range (fun i => A i j))) := by
  obtain ⟨f, hfrange, hfinj⟩ := exists_inj_enum_of_isBase hM B hB
  have hfB : ∀ i, M.IsBase (Set.range (f i)) := fun i => (hfrange i).symm ▸ hB i
  obtain ⟨σ, hσ⟩ := rota_basis_conjecture_matroid_rank2 M f hfB hfinj
  refine ⟨fun i j => f i (σ i j), ?_, hσ⟩
  intro i
  refine ⟨?_, (hfinj i).comp (σ i).injective⟩
  change Set.range (f i ∘ σ i) = B i
  rw [Set.range_comp, (σ i).surjective.range_eq, Set.image_univ, hfrange i]

/-- **Rota's basis conjecture for all rank-2 matroids with disjoint bases**. -/
theorem rota_basis_conjecture_matroid_rank2_disjoint (M : Matroid α)
    (hM : M.eRank = 2) (B : Fin 2 → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (B i₁) (B i₂)) :
    ∃ A : Fin 2 → Fin 2 → α,
      (∀ i, Set.range (A i) = B i ∧ Function.Injective (A i)) ∧
      (∀ j, M.IsBase (Set.range (fun i => A i j))) ∧
      (Pairwise fun j₁ j₂ => Disjoint (Set.range (fun i => A i j₁)) (Set.range (fun i => A i j₂))) ∧
      (⋃ j, Set.range (fun i => A i j)) = ⋃ i, B i := by
  obtain ⟨A, hrow, hcol⟩ := rota_basis_conjecture_matroid_rank2_sets M hM B hB
  refine ⟨A, hrow, hcol, ?_, ?_⟩
  · intro j₁ j₂ hj
    rw [Set.disjoint_left]
    rintro x ⟨i₁, rfl⟩ ⟨i₂, heq⟩
    by_cases hi : i₁ = i₂
    · subst hi
      exact hj ((hrow i₁).2 heq.symm)
    · have h1 : A i₁ j₁ ∈ B i₁ := (hrow i₁).1 ▸ ⟨j₁, rfl⟩
      have h2 : A i₁ j₁ ∈ B i₂ := (hrow i₂).1 ▸ ⟨j₂, heq⟩
      exact Set.disjoint_left.mp (hdisj hi) h1 h2
  · ext x
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨j, i, rfl⟩
      exact ⟨i, (hrow i).1 ▸ ⟨j, rfl⟩⟩
    · rintro ⟨i, hx⟩
      rw [← (hrow i).1] at hx
      rcases hx with ⟨j, rfl⟩
      exact ⟨j, i, rfl⟩

end MatroidRankTwo

/-! ### General Rank-3 Matroids (Wendy Chan, 1995) -/

section MatroidRankThree

variable {α : Type*}

/-- Stage 2 for rank-3 matroids: any pairing `σ` of bases `a, b` producing three independent
    pairs with pairwise distinct rank-2 closures whose triple intersection misses all of `c`
    extends via `hall_fin3` to a permutation `τ` of `c` making all three columns bases. -/
private lemma matroid_rank3_stage2 (M : Matroid α) (hM : M.eRank = 3)
    (a b c : Fin 3 → α)
    (ha : M.IsBase (Set.range a)) (hb : M.IsBase (Set.range b)) (hc : M.IsBase (Set.range c))
    (hc_inj : Function.Injective c)
    (σ : Equiv.Perm (Fin 3))
    (hind : ∀ i : Fin 3, b (σ i) ∉ M.closure {a i})
    (hdist : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ →
      M.closure {a i₁, b (σ i₁)} ≠ M.closure {a i₂, b (σ i₂)})
    (hunblk : ∀ k : Fin 3, ∃ i : Fin 3, c k ∉ M.closure {a i, b (σ i)}) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ i : Fin 3, M.IsBase {a i, b (σ i), c (τ i)} := by
  let R : Fin 3 → Fin 3 → Prop := fun i k => c k ∉ M.closure {a i, b (σ i)}
  have hrow : ∀ i : Fin 3, ∃ k : Fin 3, R i k := by
    intro i
    by_contra hall
    push Not at hall
    apply matroid_not_subset_closure_pair hM hc (a i) (b (σ i))
    rintro x ⟨k, rfl⟩
    exact not_not.mp (hall k)
  have h2x2 : ∀ i₁ i₂ k₁ k₂ : Fin 3, i₁ ≠ i₂ → k₁ ≠ k₂ →
      R i₁ k₁ ∨ R i₁ k₂ ∨ R i₂ k₁ ∨ R i₂ k₂ := by
    intro i₁ i₂ k₁ k₂ hi hk
    by_contra h
    push Not at h
    obtain ⟨h11, h12, h21, h22⟩ := h
    have h11' : c k₁ ∈ M.closure {a i₁, b (σ i₁)} := not_not.mp h11
    have h12' : c k₂ ∈ M.closure {a i₁, b (σ i₁)} := not_not.mp h12
    have h21' : c k₁ ∈ M.closure {a i₂, b (σ i₂)} := not_not.mp h21
    have h22' : c k₂ ∈ M.closure {a i₂, b (σ i₂)} := not_not.mp h22
    have hck1_ind : M.Indep {c k₁} := matroid_indep_singleton_of_isBase hc k₁
    have hck2_not : c k₂ ∉ M.closure {c k₁} :=
      matroid_notMem_closure_singleton_of_isBase hc hc_inj hk
    have hcl1 : M.closure {c k₁, c k₂} = M.closure {a i₁, b (σ i₁)} :=
      matroid_closure_pair_eq_of_two_mem hck1_ind hck2_not h11' h12'
    have hcl2 : M.closure {c k₁, c k₂} = M.closure {a i₂, b (σ i₂)} :=
      matroid_closure_pair_eq_of_two_mem hck1_ind hck2_not h21' h22'
    exact hdist i₁ i₂ hi (hcl1.symm.trans hcl2)
  obtain ⟨τ, hτ⟩ := hall_fin3 R hrow hunblk h2x2
  refine ⟨τ, fun i => ?_⟩
  have hpair : M.Indep {a i, b (σ i)} :=
    matroid_indep_pair_of_notMem_closure
      (matroid_indep_singleton_of_isBase ha i)
      (matroid_mem_ground_of_isBase hb (σ i))
      (hind i)
  have hne : a i ≠ b (σ i) := by
    rintro heq
    exact hind i (heq ▸ M.mem_closure_self (a i) (matroid_mem_ground_of_isBase ha i))
  exact matroid_isBase_triple_of_notMem_closure hM hpair hne
    (matroid_mem_ground_of_isBase hc (τ i)) (hτ i)

/-- **Unblockable Triple Lemma** for rank-3 matroids: if at least one element of base `b` lies
    on some side `cl{a i, a j}` of triangle `a`, then there exist permutations `(i, j, k)` and
    `(u, v, w)` of `Fin 3` such that `b u ∈ cl{a i, a j} \ cl{a i}`, `b v ∉ cl{a i, a j}`,
    and `b w ∉ cl{a j, a k}`. -/
private lemma matroid_rank3_unblockable_triple (M : Matroid α) (hM : M.eRank = 3)
    (a b : Fin 3 → α)
    (ha : M.IsBase (Set.range a)) (ha_inj : Function.Injective a)
    (hb : M.IsBase (Set.range b)) (hb_inj : Function.Injective b)
    (hside : ∃ (u i j : Fin 3), i ≠ j ∧ b u ∈ M.closure {a i, a j}) :
    ∃ (i j k u v w : Fin 3),
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      b u ∈ M.closure {a i, a j} ∧ b u ∉ M.closure {a i} ∧
      b v ∉ M.closure {a i, a j} ∧ b w ∉ M.closure {a j, a k} := by
  -- Helper: given distinct indices `x ≠ y` of `Fin 3`, find the third index `z`.
  have third : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3, x ≠ z ∧ y ≠ z := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact absurd rfl hxy
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact absurd rfl hxy
  -- Helper: `b` cannot have all three elements in `cl{a p, a q}`.
  have not_all_on_side : ∀ (p q u v w : Fin 3),
      u ≠ v → u ≠ w → v ≠ w →
      b u ∈ M.closure {a p, a q} → b v ∈ M.closure {a p, a q} →
      b w ∉ M.closure {a p, a q} := by
    intro p q u v w huv huw hvw hbu hbv hbw
    apply matroid_not_subset_closure_pair hM hb (a p) (a q)
    rintro x ⟨r, rfl⟩
    rcases fin3_mem_of_ne u v w r huv huw hvw with rfl | rfl | rfl
    · exact hbu
    · exact hbv
    · exact hbw
  -- Helper: intersection of two sides `cl{a p, a q} ∩ cl{a q, a r}` is `cl{a q}`.
  have side_inter : ∀ (p q r : Fin 3) (x : α),
      p ≠ q → p ≠ r → q ≠ r →
      x ∈ M.closure {a p, a q} → x ∈ M.closure {a q, a r} → x ∈ M.closure {a q} := by
    intro p q r x hpq hpr hqr hxpq hxqr
    by_contra hxq
    have h1 : M.closure {a q, x} = M.closure {a p, a q} := by
      rw [Set.pair_comm (a p) (a q)]
      exact matroid_closure_pair_eq_of_mem (by rwa [Set.pair_comm]) hxq
    have h2 : M.closure {a q, x} = M.closure {a q, a r} :=
      matroid_closure_pair_eq_of_mem hxqr hxq
    have hap : a p ∈ M.closure {a q, a r} := by
      rw [← h2, h1]
      exact M.subset_closure {a p, a q} (matroid_indep_pair_of_isBase ha p q).subset_ground (by simp)
    apply matroid_not_subset_closure_pair hM ha (a q) (a r)
    rintro y ⟨t, rfl⟩
    rcases fin3_mem_of_ne p q r t hpq hpr hqr with ht | ht | ht <;> rw [ht]
    · exact hap
    · exact M.subset_closure {a q, a r} (matroid_indep_pair_of_isBase ha q r).subset_ground (by simp)
    · exact M.subset_closure {a q, a r} (matroid_indep_pair_of_isBase ha q r).subset_ground (by simp)
  -- Helper: vertex `a q` is not on the opposite side `cl{a p, a r}`.
  have vertex_not_opp : ∀ (p q r : Fin 3) (x : α),
      p ≠ q → p ≠ r → q ≠ r → M.Indep {x} →
      x ∈ M.closure {a q} → x ∉ M.closure {a p, a r} := by
    intro p q r x hpq hpr hqr hx_ind hxq hxpr
    have hcl : M.closure {x} = M.closure {a q} := matroid_closure_singleton_eq hx_ind hxq
    have haq : a q ∈ M.closure {a p, a r} := by
      have : M.closure {a q} ⊆ M.closure {a p, a r} := by
        rw [← hcl]
        exact M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr hxpr)
      exact this (M.mem_closure_self (a q) (matroid_mem_ground_of_isBase ha q))
    apply matroid_not_subset_closure_pair hM ha (a p) (a r)
    rintro y ⟨t, rfl⟩
    rcases fin3_mem_of_ne p q r t hpq hpr hqr with ht | ht | ht <;> rw [ht]
    · exact M.subset_closure {a p, a r} (matroid_indep_pair_of_isBase ha p r).subset_ground (by simp)
    · exact haq
    · exact M.subset_closure {a p, a r} (matroid_indep_pair_of_isBase ha p r).subset_ground (by simp)
  -- Step 1: pick u and i ≠ j with b u ∈ cl{a i, a j} \ cl{a i}.
  obtain ⟨u, i₀, j₀, hij₀, hbu₀⟩ := hside
  have hstep1 : ∃ i j : Fin 3, i ≠ j ∧ b u ∈ M.closure {a i, a j} ∧ b u ∉ M.closure {a i} := by
    by_cases h1 : b u ∈ M.closure {a i₀}
    · refine ⟨j₀, i₀, hij₀.symm, by rwa [Set.pair_comm], ?_⟩
      intro h2
      have hcl1 := matroid_closure_singleton_eq (matroid_indep_singleton_of_isBase hb u) h1
      have hcl2 := matroid_closure_singleton_eq (matroid_indep_singleton_of_isBase hb u) h2
      have : a j₀ ∈ M.closure {a i₀} := by
        rw [← hcl1, hcl2]
        exact M.mem_closure_self (a j₀) (matroid_mem_ground_of_isBase ha j₀)
      exact matroid_notMem_closure_singleton_of_isBase ha ha_inj hij₀ this
    · exact ⟨i₀, j₀, hij₀, hbu₀, h1⟩
  obtain ⟨i, j, hij, hbu_ij, hbu_ni⟩ := hstep1
  obtain ⟨k, hik, hjk⟩ := third i j hij
  -- Step 2: pick v, w as the other two indices of `b` with b v ∉ cl{a i, a j}.
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin 3, u ≠ v₀ := by
    fin_cases u
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨w₀, huw₀, hvw₀⟩ := third u v₀ hv₀
  have hstep2 : ∃ v w : Fin 3, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ b v ∉ M.closure {a i, a j} := by
    by_cases hv : b v₀ ∈ M.closure {a i, a j}
    · exact ⟨w₀, v₀, huw₀, hv₀, hvw₀.symm, not_all_on_side i j u v₀ w₀ hv₀ huw₀ hvw₀ hbu_ij hv⟩
    · exact ⟨v₀, w₀, hv₀, huw₀, hvw₀, hv⟩
  obtain ⟨v, w, huv, huw, hvw, hbv_nij⟩ := hstep2
  -- Step 3: case split on b w ∈ cl{a j, a k}.
  by_cases hbw_jk : b w ∈ M.closure {a j, a k}
  · by_cases hbv_jk : b v ∈ M.closure {a j, a k}
    · -- Subcase B: both b v and b w lie in cl{a j, a k}, so b u ∉ cl{a j, a k}.
      have hbu_njk : b u ∉ M.closure {a j, a k} :=
        not_all_on_side j k v w u hvw huv.symm huw.symm hbv_jk hbw_jk
      have hbv_nj : b v ∉ M.closure {a j} := fun h =>
        hbv_nij (M.closure_subset_closure (by simp) h)
      by_cases hbw_ki : b w ∈ M.closure {a k, a i}
      · -- b w ∈ cl{a j, a k} ∩ cl{a k, a i} = cl{a k}
        have hbw_k : b w ∈ M.closure {a k} :=
          side_inter j k i (b w) hjk hij.symm hik.symm hbw_jk hbw_ki
        have hbv_nk : b v ∉ M.closure {a k} := by
          intro hbv_k
          exact matroid_not_subset_closure_singleton hM
            (matroid_indep_pair_of_isBase hb v w) (hb_inj.ne hvw) hbv_k hbw_k
        have hbw_nji : b w ∉ M.closure {a j, a i} :=
          vertex_not_opp j k i (b w) hjk hij.symm hik.symm
            (matroid_indep_singleton_of_isBase hb w) hbw_k
        exact ⟨k, j, i, v, u, w, hjk.symm, hik.symm, hij.symm, huv.symm, hvw, huw,
          by rwa [Set.pair_comm], hbv_nk, by rwa [Set.pair_comm], hbw_nji⟩
      · exact ⟨j, k, i, v, u, w, hjk, hij.symm, hik.symm, huv.symm, hvw, huw,
          hbv_jk, hbv_nj, hbu_njk, hbw_ki⟩
    · -- Subcase A: b v ∉ cl{a j, a k}.
      by_cases hbw_ij : b w ∈ M.closure {a i, a j}
      · -- b w ∈ cl{a i, a j} ∩ cl{a j, a k} = cl{a j}
        have hbw_j : b w ∈ M.closure {a j} :=
          side_inter i j k (b w) hij hik hjk hbw_ij hbw_jk
        have hbu_nj : b u ∉ M.closure {a j} := by
          intro hbu_j
          exact matroid_not_subset_closure_singleton hM
            (matroid_indep_pair_of_isBase hb u w) (hb_inj.ne huw) hbu_j hbw_j
        have hbw_nik : b w ∉ M.closure {a i, a k} :=
          vertex_not_opp i j k (b w) hij hik hjk
            (matroid_indep_singleton_of_isBase hb w) hbw_j
        exact ⟨j, i, k, u, v, w, hij.symm, hjk, hik, huv, huw, hvw,
          by rwa [Set.pair_comm], hbu_nj, by rwa [Set.pair_comm], hbw_nik⟩
      · exact ⟨i, j, k, u, w, v, hij, hik, hjk, huw, huv, hvw.symm,
          hbu_ij, hbu_ni, hbw_ij, hbv_jk⟩
  · exact ⟨i, j, k, u, v, w, hij, hik, hjk, huv, huw, hvw,
      hbu_ij, hbu_ni, hbv_nij, hbw_jk⟩

/-- **Rota's basis conjecture for all rank-3 matroids (Wendy Chan, 1995 — indexed-family form)**.
    Works for every rank-3 matroid (finite or infinite, representable or non-representable);
    bases need not be disjoint. -/
theorem rota_basis_conjecture_matroid_rank3 (M : Matroid α)
    (B : Fin 3 → Fin 3 → α)
    (hB : ∀ i, M.IsBase (Set.range (B i)))
    (hinj : ∀ i, Function.Injective (B i)) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin 3),
      ∀ j : Fin 3, M.IsBase (Set.range (fun i => B i (σ i j))) := by
  have hM : M.eRank = 3 := matroid_eRank_of_inj_base (hB 0) (hinj 0)
  let a := B 0
  let b := B 1
  let c := B 2
  have ha : M.IsBase (Set.range a) := hB 0
  have hb : M.IsBase (Set.range b) := hB 1
  have hc : M.IsBase (Set.range c) := hB 2
  have hrange : ∀ (σ1 σ2 : Equiv.Perm (Fin 3)) (j : Fin 3),
      Set.range (fun i : Fin 3 =>
        B i ((![Equiv.refl (Fin 3), σ1, σ2] : Fin 3 → Equiv.Perm (Fin 3)) i j)) =
      {a j, b (σ1 j), c (σ2 j)} := by
    intro σ1 σ2 j
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [a, b, c]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [a]⟩
      · exact ⟨1, by simp [b]⟩
      · exact ⟨2, by simp [c]⟩
  -- Split on whether any element of `b` lies on a side of triangle `a`.
  by_cases hside : ∃ (u i j : Fin 3), i ≠ j ∧ b u ∈ M.closure {a i, a j}
  · -- Case 1: apply the Unblockable Triple Lemma.
    obtain ⟨i, j, k, u, v, w, hij, hik, hjk, huv, huw, hvw,
      hbu_ij, hbu_ni, hbv_nij, hbw_njk⟩ :=
      matroid_rank3_unblockable_triple M hM a b ha (hinj 0) hb (hinj 1) hside
    let pa := permOfThree i j k hij hik hjk
    let pb := permOfThree u v w huv huw hvw
    let σ1 : Equiv.Perm (Fin 3) := pa.symm.trans pb
    have hpa := permOfThree_apply i j k hij hik hjk
    have hpb := permOfThree_apply u v w huv huw hvw
    have hσi : σ1 i = u := by
      have : pa.symm i = 0 := pa.symm_apply_eq.mpr hpa.1.symm
      rw [Equiv.trans_apply, this, hpb.1]
    have hσj : σ1 j = v := by
      have : pa.symm j = 1 := pa.symm_apply_eq.mpr hpa.2.1.symm
      rw [Equiv.trans_apply, this, hpb.2.1]
    have hσk : σ1 k = w := by
      have : pa.symm k = 2 := pa.symm_apply_eq.mpr hpa.2.2.symm
      rw [Equiv.trans_apply, this, hpb.2.2]
    have hFi : M.closure {a i, b (σ1 i)} = M.closure {a i, a j} := by
      rw [hσi]
      exact matroid_closure_pair_eq_of_mem hbu_ij hbu_ni
    have hbv_nj : b v ∉ M.closure {a j} := fun h =>
      hbv_nij (M.closure_subset_closure (by simp) h)
    have hbw_nk : b w ∉ M.closure {a k} := fun h =>
      hbw_njk (M.closure_subset_closure (by simp) h)
    have hind : ∀ r : Fin 3, b (σ1 r) ∉ M.closure {a r} := by
      intro r
      rcases fin3_mem_of_ne i j k r hij hik hjk with rfl | rfl | rfl
      · rwa [hσi]
      · rwa [hσj]
      · rwa [hσk]
    have hFij : M.closure {a i, b (σ1 i)} ≠ M.closure {a j, b (σ1 j)} := by
      intro heq
      apply hbv_nij
      rw [← hFi, heq, hσj]
      exact M.subset_closure {a j, b v}
        (matroid_indep_pair_of_notMem_closure (matroid_indep_singleton_of_isBase ha j)
          (matroid_mem_ground_of_isBase hb v) hbv_nj).subset_ground (by simp)
    have hFik : M.closure {a i, b (σ1 i)} ≠ M.closure {a k, b (σ1 k)} := by
      intro heq
      have hak : a k ∈ M.closure {a i, a j} := by
        rw [← hFi, heq]
        exact M.subset_closure {a k, b (σ1 k)}
          (matroid_indep_pair_of_notMem_closure (matroid_indep_singleton_of_isBase ha k)
            (matroid_mem_ground_of_isBase hb (σ1 k)) (hind k)).subset_ground (by simp)
      apply matroid_not_subset_closure_pair hM ha (a i) (a j)
      rintro x ⟨r, rfl⟩
      rcases fin3_mem_of_ne i j k r hij hik hjk with hr | hr | hr <;> rw [hr]
      · exact M.subset_closure {a i, a j} (matroid_indep_pair_of_isBase ha i j).subset_ground (by simp)
      · exact M.subset_closure {a i, a j} (matroid_indep_pair_of_isBase ha i j).subset_ground (by simp)
      · exact hak
    have hFjk : M.closure {a j, b (σ1 j)} ≠ M.closure {a k, b (σ1 k)} := by
      intro heq
      have haj_in : a j ∈ M.closure {a k, b w} := by
        rw [← hσk, ← heq]
        exact M.subset_closure {a j, b (σ1 j)}
          (matroid_indep_pair_of_notMem_closure (matroid_indep_singleton_of_isBase ha j)
            (matroid_mem_ground_of_isBase hb (σ1 j)) (hind j)).subset_ground (by simp)
      have hcl_k : M.closure {a k, a j} = M.closure {a k, b w} :=
        matroid_closure_pair_eq_of_mem haj_in
          (matroid_notMem_closure_singleton_of_isBase ha (hinj 0) hjk.symm)
      apply hbw_njk
      rw [Set.pair_comm, hcl_k]
      exact M.subset_closure {a k, b w}
        (matroid_indep_pair_of_notMem_closure (matroid_indep_singleton_of_isBase ha k)
          (matroid_mem_ground_of_isBase hb w) hbw_nk).subset_ground (by simp)
    have hdist : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ →
        M.closure {a i₁, b (σ1 i₁)} ≠ M.closure {a i₂, b (σ1 i₂)} := by
      intro i₁ i₂ hne
      rcases fin3_mem_of_ne i j k i₁ hij hik hjk with h1 | h1 | h1 <;>
        rcases fin3_mem_of_ne i j k i₂ hij hik hjk with h2 | h2 | h2 <;>
        rw [h1, h2] at hne ⊢
      · exact absurd rfl hne
      · exact hFij
      · exact hFik
      · exact hFij.symm
      · exact absurd rfl hne
      · exact hFjk
      · exact hFik.symm
      · exact hFjk.symm
      · exact absurd rfl hne
    -- Every non-loop `c m` misses `F_i ∩ F_j ∩ F_k`.
    have hunblk : ∀ m : Fin 3, ∃ r : Fin 3, c m ∉ M.closure {a r, b (σ1 r)} := by
      intro m
      by_contra hall
      push Not at hall
      have hmi : c m ∈ M.closure {a i, a j} := hFi ▸ hall i
      have hmj : c m ∈ M.closure {a j, b (σ1 j)} := hall j
      have hmk : c m ∈ M.closure {a k, b (σ1 k)} := hall k
      by_cases hcmj : c m ∈ M.closure {a j}
      · have hcl_cm : M.closure {c m} = M.closure {a j} :=
          matroid_closure_singleton_eq (matroid_indep_singleton_of_isBase hc m) hcmj
        have haj_in : a j ∈ M.closure {a k, b w} := by
          have hsub : M.closure {a j} ⊆ M.closure {a k, b w} := by
            rw [← hcl_cm]
            exact M.closure_subset_closure_of_subset_closure
              (Set.singleton_subset_iff.mpr (hσk ▸ hmk))
          exact hsub (M.mem_closure_self (a j) (matroid_mem_ground_of_isBase ha j))
        have hcl_k : M.closure {a k, a j} = M.closure {a k, b w} :=
          matroid_closure_pair_eq_of_mem haj_in
            (matroid_notMem_closure_singleton_of_isBase ha (hinj 0) hjk.symm)
        apply hbw_njk
        rw [Set.pair_comm, hcl_k]
        exact M.subset_closure {a k, b w}
          (matroid_indep_pair_of_notMem_closure (matroid_indep_singleton_of_isBase ha k)
            (matroid_mem_ground_of_isBase hb w) hbw_nk).subset_ground (by simp)
      · have h1 : M.closure {a j, c m} = M.closure {a i, a j} := by
          rw [Set.pair_comm (a i) (a j)]
          exact matroid_closure_pair_eq_of_mem (by rwa [Set.pair_comm]) hcmj
        have h2 : M.closure {a j, c m} = M.closure {a j, b (σ1 j)} :=
          matroid_closure_pair_eq_of_mem hmj hcmj
        exact hFij (hFi.trans (h1.symm.trans h2))
    obtain ⟨σ2, hσ2⟩ := matroid_rank3_stage2 M hM a b c ha hb hc (hinj 2) σ1 hind hdist hunblk
    refine ⟨![Equiv.refl (Fin 3), σ1, σ2], fun r => ?_⟩
    rw [hrange]
    exact hσ2 r
  · -- Case 2: no element of `b` lies on any side of triangle `a`.
    push Not at hside
    have hb_nside : ∀ (u i j : Fin 3), i ≠ j → b u ∉ M.closure {a i, a j} := hside
    have hb_nvert : ∀ (u i : Fin 3), b u ∉ M.closure {a i} := by
      intro u i hmem
      obtain ⟨j, hij⟩ : ∃ j : Fin 3, i ≠ j := by
        fin_cases i
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      exact hb_nside u i j hij (M.closure_subset_closure (by simp) hmem)
    have hdist_all : ∀ (σ : Equiv.Perm (Fin 3)) (i₁ i₂ : Fin 3), i₁ ≠ i₂ →
        M.closure {a i₁, b (σ i₁)} ≠ M.closure {a i₂, b (σ i₂)} := by
      intro σ i₁ i₂ hne heq
      have ha2 : a i₂ ∈ M.closure {a i₁, b (σ i₁)} := by
        rw [heq]
        exact M.subset_closure {a i₂, b (σ i₂)}
          (matroid_indep_pair_of_notMem_closure (matroid_indep_singleton_of_isBase ha i₂)
            (matroid_mem_ground_of_isBase hb (σ i₂)) (hb_nvert (σ i₂) i₂)).subset_ground (by simp)
      have hcl : M.closure {a i₁, a i₂} = M.closure {a i₁, b (σ i₁)} :=
        matroid_closure_pair_eq_of_mem ha2
          (matroid_notMem_closure_singleton_of_isBase ha (hinj 0) hne)
      apply hb_nside (σ i₁) i₁ i₂ hne
      rw [hcl]
      exact M.subset_closure {a i₁, b (σ i₁)}
        (matroid_indep_pair_of_notMem_closure (matroid_indep_singleton_of_isBase ha i₁)
          (matroid_mem_ground_of_isBase hb (σ i₁)) (hb_nvert (σ i₁) i₁)).subset_ground (by simp)
    -- By pigeonhole (|S₃| = 6 > 3), some `σ ∈ S₃` is unblocked by every `c k`.
    have hex_σ : ∃ σ : Equiv.Perm (Fin 3),
        ∀ k : Fin 3, ∃ i : Fin 3, c k ∉ M.closure {a i, b (σ i)} := by
      by_contra hall
      push Not at hall
      choose f hf using hall
      have hlt : Fintype.card (Fin 3) < Fintype.card (Equiv.Perm (Fin 3)) := by
        simp [Fintype.card_perm]
        decide
      obtain ⟨σ₁, σ₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
      let x := c (f σ₁)
      have hx_ind : M.Indep {x} := matroid_indep_singleton_of_isBase hc (f σ₁)
      have hx1 : ∀ i : Fin 3, x ∈ M.closure {a i, b (σ₁ i)} := hf σ₁
      have hx2 : ∀ i : Fin 3, x ∈ M.closure {a i, b (σ₂ i)} := fun i => by
        simpa [x, hfeq] using hf σ₂ i
      -- `x` cannot lie on any side `cl{a p, a q}` of triangle `a`.
      have hx_nside : ∀ p q : Fin 3, p ≠ q → x ∉ M.closure {a p, a q} := by
        intro p q hpq hx_pq
        by_cases hxp : x ∈ M.closure {a p}
        · have hcl_x : M.closure {x} = M.closure {a p} :=
            matroid_closure_singleton_eq hx_ind hxp
          have hap : a p ∈ M.closure {a q, b (σ₁ q)} := by
            have hsub : M.closure {a p} ⊆ M.closure {a q, b (σ₁ q)} := by
              rw [← hcl_x]
              exact M.closure_subset_closure_of_subset_closure
                (Set.singleton_subset_iff.mpr (hx1 q))
            exact hsub (M.mem_closure_self (a p) (matroid_mem_ground_of_isBase ha p))
          have hcl_q : M.closure {a q, a p} = M.closure {a q, b (σ₁ q)} :=
            matroid_closure_pair_eq_of_mem hap
              (matroid_notMem_closure_singleton_of_isBase ha (hinj 0) hpq.symm)
          apply hb_nside (σ₁ q) q p hpq.symm
          rw [hcl_q]
          exact M.subset_closure {a q, b (σ₁ q)}
            (matroid_indep_pair_of_notMem_closure (matroid_indep_singleton_of_isBase ha q)
              (matroid_mem_ground_of_isBase hb (σ₁ q)) (hb_nvert (σ₁ q) q)).subset_ground (by simp)
        · by_cases hxq : x ∈ M.closure {a q}
          · have hcl_x : M.closure {x} = M.closure {a q} :=
              matroid_closure_singleton_eq hx_ind hxq
            have haq : a q ∈ M.closure {a p, b (σ₁ p)} := by
              have hsub : M.closure {a q} ⊆ M.closure {a p, b (σ₁ p)} := by
                rw [← hcl_x]
                exact M.closure_subset_closure_of_subset_closure
                  (Set.singleton_subset_iff.mpr (hx1 p))
              exact hsub (M.mem_closure_self (a q) (matroid_mem_ground_of_isBase ha q))
            have hcl_p : M.closure {a p, a q} = M.closure {a p, b (σ₁ p)} :=
              matroid_closure_pair_eq_of_mem haq
                (matroid_notMem_closure_singleton_of_isBase ha (hinj 0) hpq)
            apply hb_nside (σ₁ p) p q hpq
            rw [hcl_p]
            exact M.subset_closure {a p, b (σ₁ p)}
              (matroid_indep_pair_of_notMem_closure (matroid_indep_singleton_of_isBase ha p)
                (matroid_mem_ground_of_isBase hb (σ₁ p)) (hb_nvert (σ₁ p) p)).subset_ground (by simp)
          · have hp_eq : M.closure {a p, b (σ₁ p)} = M.closure {a p, a q} :=
              (matroid_closure_pair_eq_of_mem (hx1 p) hxp).symm.trans
                (matroid_closure_pair_eq_of_mem hx_pq hxp)
            have hq_eq : M.closure {a q, b (σ₁ q)} = M.closure {a p, a q} := by
              rw [Set.pair_comm (a p) (a q)]
              exact (matroid_closure_pair_eq_of_mem (hx1 q) hxq).symm.trans
                (matroid_closure_pair_eq_of_mem (by rwa [Set.pair_comm]) hxq)
            exact hdist_all σ₁ p q hpq (hp_eq.trans hq_eq.symm)
      have hx_nvert : ∀ i : Fin 3, x ∉ M.closure {a i} := by
        intro i hmem
        obtain ⟨j, hij⟩ : ∃ j : Fin 3, i ≠ j := by
          fin_cases i
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        exact hx_nside i j hij (M.closure_subset_closure (by simp) hmem)
      -- For every `i`, `b (σ₁ i)` and `b (σ₂ i)` lie in `L_i := cl{a i, x}`.
      have hb_in_L : ∀ (σ : Equiv.Perm (Fin 3)) (hxs : ∀ i, x ∈ M.closure {a i, b (σ i)})
          (i : Fin 3), b (σ i) ∈ M.closure {a i, x} := by
        intro σ hxs i
        have hcl : M.closure {a i, x} = M.closure {a i, b (σ i)} :=
          matroid_closure_pair_eq_of_mem (hxs i) (hx_nvert i)
        rw [hcl]
        exact M.subset_closure {a i, b (σ i)}
          (matroid_indep_pair_of_notMem_closure (matroid_indep_singleton_of_isBase ha i)
            (matroid_mem_ground_of_isBase hb (σ i)) (hb_nvert (σ i) i)).subset_ground (by simp)
      -- For `r₁ ≠ r₂`, `cl{a r₁, x} ∩ cl{a r₂, x} = cl{x}`.
      have hL_inter : ∀ (r₁ r₂ : Fin 3) (y : α), r₁ ≠ r₂ →
          y ∈ M.closure {a r₁, x} → y ∈ M.closure {a r₂, x} → y ∈ M.closure {x} := by
        intro r₁ r₂ y hr hy1 hy2
        by_contra hyx
        have h1 : M.closure {x, y} = M.closure {x, a r₁} :=
          matroid_closure_pair_eq_of_mem (by rwa [Set.pair_comm]) hyx
        have h2 : M.closure {x, y} = M.closure {x, a r₂} :=
          matroid_closure_pair_eq_of_mem (by rwa [Set.pair_comm]) hyx
        have ha1 : a r₁ ∈ M.closure {x, a r₂} := by
          rw [← h2, h1]
          exact M.subset_closure {x, a r₁}
            (matroid_indep_pair_of_notMem_closure hx_ind (matroid_mem_ground_of_isBase ha r₁)
              (fun h => hx_nvert r₁ ((matroid_closure_singleton_eq
                (matroid_indep_singleton_of_isBase ha r₁) h).symm ▸
                  M.mem_closure_self x (hx_ind.subset_ground rfl)))).subset_ground (by simp)
        -- `x ∈ cl{a r₂, a r₁}` by exchange!
        have hcl_eq : M.closure {a r₂, a r₁} = M.closure {a r₂, x} := by
          have : a r₁ ∈ M.closure {a r₂, x} := by rwa [Set.pair_comm]
          exact matroid_closure_pair_eq_of_mem this
            (matroid_notMem_closure_singleton_of_isBase ha (hinj 0) hr.symm)
        apply hx_nside r₂ r₁ hr.symm
        rw [hcl_eq]
        exact M.subset_closure {a r₂, x}
          (matroid_indep_pair_of_notMem_closure (matroid_indep_singleton_of_isBase ha r₂)
            (hx_ind.subset_ground rfl) (hx_nvert r₂)).subset_ground (by simp)
      -- Since `σ₁⁻¹ ≠ σ₂⁻¹` are permutations of `Fin 3`, they differ on at least two indices `u₁ ≠ u₂`.
      have hdiff2 : ∃ u₁ u₂ : Fin 3, u₁ ≠ u₂ ∧
          σ₁.symm u₁ ≠ σ₂.symm u₁ ∧ σ₁.symm u₂ ≠ σ₂.symm u₂ := by
        have hsym_ne : σ₁.symm ≠ σ₂.symm := fun h => hne (Equiv.symm_bijective.injective h)
        have hex1 : ∃ u₁ : Fin 3, σ₁.symm u₁ ≠ σ₂.symm u₁ := by
          by_contra h
          push Not at h
          exact hsym_ne (Equiv.ext h)
        obtain ⟨u₁, hu₁⟩ := hex1
        -- Pick u₂ = σ₁ (σ₂.symm u₁), which is distinct from u₁ and also moved differently.
        let u₂ := σ₁ (σ₂.symm u₁)
        have hu12 : u₁ ≠ u₂ := by
          intro heq
          apply hu₁
          have : σ₁.symm u₁ = σ₁.symm u₂ := congrArg σ₁.symm heq
          simpa [u₂] using this
        have hu₂ : σ₁.symm u₂ ≠ σ₂.symm u₂ := by
          intro heq
          have h1 : σ₁.symm u₂ = σ₂.symm u₁ := by simp [u₂]
          rw [h1] at heq
          exact hu12 (σ₂.symm.injective heq)
        exact ⟨u₁, u₂, hu12, hu₁, hu₂⟩
      obtain ⟨u₁, u₂, hu12, hd1, hd2⟩ := hdiff2
      have hbu1 : b u₁ ∈ M.closure {x} := by
        have h1 : b u₁ ∈ M.closure {a (σ₁.symm u₁), x} := by
          simpa using hb_in_L σ₁ hx1 (σ₁.symm u₁)
        have h2 : b u₁ ∈ M.closure {a (σ₂.symm u₁), x} := by
          simpa using hb_in_L σ₂ hx2 (σ₂.symm u₁)
        exact hL_inter (σ₁.symm u₁) (σ₂.symm u₁) (b u₁) hd1 h1 h2
      have hbu2 : b u₂ ∈ M.closure {x} := by
        have h1 : b u₂ ∈ M.closure {a (σ₁.symm u₂), x} := by
          simpa using hb_in_L σ₁ hx1 (σ₁.symm u₂)
        have h2 : b u₂ ∈ M.closure {a (σ₂.symm u₂), x} := by
          simpa using hb_in_L σ₂ hx2 (σ₂.symm u₂)
        exact hL_inter (σ₁.symm u₂) (σ₂.symm u₂) (b u₂) hd2 h1 h2
      exact matroid_not_subset_closure_singleton hM
        (matroid_indep_pair_of_isBase hb u₁ u₂) ((hinj 1).ne hu12) hbu1 hbu2
    obtain ⟨σ1, hunblk⟩ := hex_σ
    obtain ⟨σ2, hσ2⟩ := matroid_rank3_stage2 M hM a b c ha hb hc (hinj 2) σ1
      (fun i => hb_nvert (σ1 i) i) (hdist_all σ1) hunblk
    refine ⟨![Equiv.refl (Fin 3), σ1, σ2], fun r => ?_⟩
    rw [hrange]
    exact hσ2 r

/-- **Rota's basis conjecture for all rank-3 matroids (Wendy Chan, 1995 — catalog set form)**. -/
theorem rota_basis_conjecture_matroid_rank3_sets (M : Matroid α)
    (hM : M.eRank = 3) (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i)) :
    ∃ A : Fin 3 → Fin 3 → α,
      (∀ i, Set.range (A i) = B i ∧ Function.Injective (A i)) ∧
      (∀ j, M.IsBase (Set.range (fun i => A i j))) := by
  obtain ⟨f, hfrange, hfinj⟩ := exists_inj_enum_of_isBase hM B hB
  have hfB : ∀ i, M.IsBase (Set.range (f i)) := fun i => (hfrange i).symm ▸ hB i
  obtain ⟨σ, hσ⟩ := rota_basis_conjecture_matroid_rank3 M f hfB hfinj
  refine ⟨fun i j => f i (σ i j), ?_, hσ⟩
  intro i
  refine ⟨?_, (hfinj i).comp (σ i).injective⟩
  change Set.range (f i ∘ σ i) = B i
  rw [Set.range_comp, (σ i).surjective.range_eq, Set.image_univ, hfrange i]

/-- **Rota's basis conjecture for all rank-3 matroids with disjoint bases (Wendy Chan, 1995)**.
    Matches the exact catalog wording of MATH-10035 for `n = 3`: given 3 disjoint bases `B₀, B₁, B₂`
    of a rank-3 matroid `M`, produces a `3 × 3` matrix `A` whose rows enumerate `B₀, B₁, B₂` and
    whose columns are 3 pairwise-disjoint bases partitioning `⋃ i, B i`. -/
theorem rota_basis_conjecture_matroid_rank3_disjoint (M : Matroid α)
    (hM : M.eRank = 3) (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise fun i₁ i₂ => Disjoint (B i₁) (B i₂)) :
    ∃ A : Fin 3 → Fin 3 → α,
      (∀ i, Set.range (A i) = B i ∧ Function.Injective (A i)) ∧
      (∀ j, M.IsBase (Set.range (fun i => A i j))) ∧
      (Pairwise fun j₁ j₂ => Disjoint (Set.range (fun i => A i j₁)) (Set.range (fun i => A i j₂))) ∧
      (⋃ j, Set.range (fun i => A i j)) = ⋃ i, B i := by
  obtain ⟨A, hrow, hcol⟩ := rota_basis_conjecture_matroid_rank3_sets M hM B hB
  refine ⟨A, hrow, hcol, ?_, ?_⟩
  · intro j₁ j₂ hj
    rw [Set.disjoint_left]
    rintro x ⟨i₁, rfl⟩ ⟨i₂, heq⟩
    by_cases hi : i₁ = i₂
    · subst hi
      exact hj ((hrow i₁).2 heq.symm)
    · have h1 : A i₁ j₁ ∈ B i₁ := (hrow i₁).1 ▸ ⟨j₁, rfl⟩
      have h2 : A i₁ j₁ ∈ B i₂ := (hrow i₂).1 ▸ ⟨j₂, heq⟩
      exact Set.disjoint_left.mp (hdisj hi) h1 h2
  · ext x
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨j, i, rfl⟩
      exact ⟨i, (hrow i).1 ▸ ⟨j, rfl⟩⟩
    · rintro ⟨i, hx⟩
      rw [← (hrow i).1] at hx
      rcases hx with ⟨j, rfl⟩
      exact ⟨j, i, rfl⟩

end MatroidRankThree

end RotaBasisConjecture
