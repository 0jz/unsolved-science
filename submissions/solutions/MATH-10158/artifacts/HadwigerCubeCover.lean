import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace HadwigerCubeCover

/-- Points of the closed unit cube in coordinate form. -/
def InCube {d : ℕ} (x : Fin d → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

/-- A translate of the cube scaled by `side`, given by its coordinate intervals. -/
def InCopy {d : ℕ} (base : Fin d → ℝ) (side : ℝ) (x : Fin d → ℝ) : Prop :=
  ∀ i, base i ≤ x i ∧ x i ≤ base i + side

def vertex {d : ℕ} (v : Fin d → Bool) (i : Fin d) : ℝ := if v i then 1 else 0

private theorem vertex_in_cube {d : ℕ} (v : Fin d → Bool) : InCube (vertex v) := by
  intro i
  cases h : v i <;> simp [vertex, h]

private theorem vertices_equal_in_copy {d : ℕ} {v w : Fin d → Bool}
    {base : Fin d → ℝ} {side : ℝ} (small : side < 1)
    (hv : InCopy base side (vertex v)) (hw : InCopy base side (vertex w)) : v = w := by
  funext i
  obtain ⟨hv₁, hv₂⟩ := hv i
  obtain ⟨hw₁, hw₂⟩ := hw i
  cases h₁ : v i <;> cases h₂ : w i <;> simp_all [vertex] <;> linarith

/-- Covering the real unit cube by positive homothets of side strictly below one
requires at least one copy for each of its Boolean vertices. -/
theorem cube_cover_lower_bound {d m : ℕ} (base : Fin m → Fin d → ℝ) (side : Fin m → ℝ)
    (scale : ∀ j, 0 < side j ∧ side j < 1)
    (cover : ∀ x, InCube x → ∃ j, InCopy (base j) (side j) x) : 2 ^ d ≤ m := by
  classical
  let owner (v : Fin d → Bool) : Fin m := (cover (vertex v) (vertex_in_cube v)).choose
  have inside (v : Fin d → Bool) : InCopy (base (owner v)) (side (owner v)) (vertex v) :=
    (cover (vertex v) (vertex_in_cube v)).choose_spec
  have inj : Function.Injective owner := by
    intro v w h
    apply vertices_equal_in_copy (scale (owner v)).2 (inside v)
    rw [h]
    exact inside w
  simpa [Fintype.card_pi_const] using Fintype.card_le_of_injective owner inj

/-- The 2^d half-size cubes attain the lower bound: choose the upper half of
coordinate i exactly when x i exceeds 1/2. -/
theorem half_size_cover {d : ℕ} (x : Fin d → ℝ) (hx : InCube x) :
    ∃ v : Fin d → Bool, InCopy (fun i => vertex v i / 2) (1 / 2) x := by
  classical
  let v (i : Fin d) : Bool := decide (1 / 2 < x i)
  refine ⟨v, ?_⟩
  intro i
  obtain ⟨h₀, h₁⟩ := hx i
  by_cases h : 1 / 2 < x i
  · have hv : v i = true := by exact decide_eq_true h
    simp only [vertex, hv, ite_true]
    constructor <;> linarith
  · have hv : v i = false := by exact decide_eq_false h
    simp only [vertex, hv, Bool.false_eq_true, ite_false]
    constructor <;> linarith

/-- The literal `2*d` bound in the catalog fails already at d=3. -/
theorem six_cannot_cover_three_cube (base : Fin 6 → Fin 3 → ℝ) (side : Fin 6 → ℝ)
    (scale : ∀ j, 0 < side j ∧ side j < 1) :
    ¬ (∀ x, InCube x → ∃ j, InCopy (base j) (side j) x) := by
  intro cover
  have bound := cube_cover_lower_bound base side scale cover
  norm_num at bound

end HadwigerCubeCover
