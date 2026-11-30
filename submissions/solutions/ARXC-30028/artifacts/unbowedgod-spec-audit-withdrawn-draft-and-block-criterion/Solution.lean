import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! An incidence criterion for the adjacency determinant of a finite block graph.
The hypothesis on `blocks` says exactly that distinct vertices share one block
when adjacent and no block otherwise. The determinant identities apply to every
simple graph with such a clique decomposition. -/

open scoped BigOperators Matrix

namespace ARXC30028

variable {V B R : Type*} [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]

def commonBlocks (blocks : B → Finset V) (u v : V) : Finset B :=
  Finset.univ.filter fun b => u ∈ blocks b ∧ v ∈ blocks b

def blockDegree (blocks : B → Finset V) (v : V) : ℕ :=
  (commonBlocks blocks v v).card

def incidence [Zero R] [One R] (blocks : B → Finset V) : Matrix V B R :=
  fun v b => if v ∈ blocks b then 1 else 0

def degreeMatrix [AddMonoidWithOne R] (blocks : B → Finset V) : Matrix V V R :=
  Matrix.diagonal fun v => (blockDegree blocks v : R)

def incidenceMatrix [CommRing R] (blocks : B → Finset V) : Matrix (V ⊕ B) (V ⊕ B) R :=
  Matrix.fromBlocks (degreeMatrix blocks) (incidence blocks) (incidence blocks)ᵀ 1

omit [Fintype V] [DecidableEq B] in
theorem incidence_product_entry [CommRing R] (blocks : B → Finset V) (u v : V) :
    ((incidence blocks : Matrix V B R) * (incidence blocks)ᵀ : Matrix V V R) u v =
      ((commonBlocks blocks u v).card : R) := by
  rw [Matrix.mul_apply, commonBlocks, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hu : u ∈ blocks b <;> by_cases hv : v ∈ blocks b <;>
    simp [incidence, hu, hv]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (blocks : B → Finset V)

theorem adjacency_from_incidence [CommRing R]
    (h : ∀ u v, u ≠ v → (commonBlocks blocks u v).card = if G.Adj u v then 1 else 0) :
    (incidence blocks : Matrix V B R) * (incidence blocks)ᵀ - degreeMatrix blocks =
      G.adjMatrix R := by
  ext u v
  change ((incidence blocks : Matrix V B R) * (incidence blocks)ᵀ : Matrix V V R) u v -
    Matrix.diagonal (fun w => (blockDegree blocks w : R)) u v = _
  rw [incidence_product_entry]
  by_cases huv : u = v
  · subst v
    simp [blockDegree]
  · rw [Matrix.diagonal_apply_ne _ huv, sub_zero, h u v huv]
    split <;> simp_all

/-- The integral determinant transfer used in the signed matching formula. -/
theorem adjacency_det_incidence [CommRing R]
    (h : ∀ u v, u ≠ v → (commonBlocks blocks u v).card = if G.Adj u v then 1 else 0) :
    (incidenceMatrix blocks : Matrix (V ⊕ B) (V ⊕ B) R).det =
      (-1 : R) ^ Fintype.card V * (G.adjMatrix R).det := by
  unfold incidenceMatrix
  rw [Matrix.det_fromBlocks_one₂₂, ← neg_sub, adjacency_from_incidence G blocks h,
    Matrix.det_neg]

/-- Smaller rational matrix with rows and columns indexed by blocks. -/
noncomputable def blockTest (blocks : B → Finset V) : Matrix B B ℚ :=
  1 - (incidence blocks)ᵀ * (degreeMatrix blocks)⁻¹ * incidence blocks

/-- For a positive block degree at each vertex, singularity is decided by
the weighted overlap matrix on the blocks alone. -/
theorem adjacency_det_zero_iff_blockTest
    (h : ∀ u v, u ≠ v → (commonBlocks blocks u v).card = if G.Adj u v then 1 else 0)
    (hpositive : ∀ v, 0 < blockDegree blocks v) :
    (G.adjMatrix ℚ).det = 0 ↔ (blockTest blocks).det = 0 := by
  have hd : (degreeMatrix blocks : Matrix V V ℚ).det ≠ 0 := by
    rw [degreeMatrix, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => Nat.cast_ne_zero.mpr (ne_of_gt (hpositive v))
  let : Invertible (degreeMatrix blocks : Matrix V V ℚ) :=
    Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hd)
  have hleft := adjacency_det_incidence (R := ℚ) G blocks h
  have hright : (incidenceMatrix blocks : Matrix (V ⊕ B) (V ⊕ B) ℚ).det =
      (degreeMatrix blocks : Matrix V V ℚ).det * (blockTest blocks).det := by
    unfold incidenceMatrix blockTest
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  rw [hright] at hleft
  have hsign : (-1 : ℚ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  constructor
  · intro hz
    rw [hz, mul_zero] at hleft
    exact (mul_eq_zero.mp hleft).resolve_left hd
  · intro hz
    rw [hz, mul_zero] at hleft
    exact (mul_eq_zero.mp hleft.symm).resolve_left hsign

end ARXC30028
