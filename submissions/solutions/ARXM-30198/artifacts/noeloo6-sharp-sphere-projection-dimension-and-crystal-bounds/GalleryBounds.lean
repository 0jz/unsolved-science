import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GalleryBounds

/-- At least one of the two neighboring caps gains the claimed margin. -/
theorem cap_margin (a c r u v : ℝ) (hc : 0 ≤ c) (ha : -1 / 2 ≤ a)
    (hchord : c = 1 - r ^ 2 / 2) (hs : u + v = 2 * c * a) :
    -1 / 2 + r ^ 2 / 4 ≤ u ∨ -1 / 2 + r ^ 2 / 4 ≤ v := by
  by_contra! h
  nlinarith [mul_nonneg hc (show 0 ≤ a + 1 / 2 by linarith)]

theorem chord_square (c s r : ℝ) (hs : s ^ 2 = 1 - c ^ 2)
    (hc : c = 1 - r ^ 2 / 2) : (c - 1) ^ 2 + s ^ 2 = r ^ 2 := by
  nlinarith

/-- The extra terms in the squared norm of the Householder image cancel. -/
theorem reflection_preserves_norm (a v : ℝ) (hv : v ≠ 0) :
    (2 * a / v) ^ 2 * v - 2 * (2 * a / v) * a = 0 := by
  field_simp
  <;> ring

theorem reflection_sends_pole (b : ℝ) (hb : 0 ≤ b) :
    2 * (1 + b) / (2 + 2 * b) = 1 := by
  apply (div_eq_iff (by linarith : 2 + 2 * b ≠ 0)).2
  ring

/-- Squared horizontal parameter displacement in the sharpness example. -/
theorem required_displacement (d u : ℝ) (hd : 0 < d) (hd' : d < 1 / 4)
    (h : (1 + 2 * d) ^ 2 * (1 - u) ≤ 1) : d ≤ u := by
  by_contra! hsmall
  have hd2 : d ^ 2 < 1 / 16 := by
    nlinarith [mul_pos (show 0 < 1 / 4 - d by linarith)
      (show 0 < 1 / 4 + d by linarith)]
  have he : 0 < d * (3 - 4 * d ^ 2) := mul_pos hd (by linarith)
  have he' : 0 ≤ (1 + 2 * d) ^ 2 * (d - u) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

variable {X Y : Type*}

theorem minimum_open_sublevel (f : X → Y) (height : X → ℝ) (s : Y → X)
    (section_eq : ∀ y, f (s y) = y) (minimum : ∀ x, height (s (f x)) ≤ height x)
    (a : ℝ) : {y | height (s y) < a} = f '' {x | height x < a} := by
  ext y
  constructor
  · intro hy
    exact ⟨s y, hy, section_eq y⟩
  · rintro ⟨x, hx, rfl⟩
    exact lt_of_le_of_lt (minimum x) hx

theorem minimum_closed_sublevel (f : X → Y) (height : X → ℝ) (s : Y → X)
    (section_eq : ∀ y, f (s y) = y) (minimum : ∀ x, height (s (f x)) ≤ height x)
    (a : ℝ) : {y | height (s y) ≤ a} = f '' {x | height x ≤ a} := by
  ext y
  constructor
  · intro hy
    exact ⟨s y, hy, section_eq y⟩
  · rintro ⟨x, hx, rfl⟩
    exact le_trans (minimum x) hx

/-- A terminal component, disjoint sibling forests, or a component with children. -/
inductive Forest where
  | terminal (weight : ℕ)
  | siblings (left right : Forest)
  | parent (weight : ℕ) (children : Forest)

def rootWeight : Forest → ℕ
  | .terminal w => w
  | .siblings a b => rootWeight a + rootWeight b
  | .parent w _ => w

def leafWeight : Forest → ℕ
  | .terminal w => w
  | .siblings a b => leafWeight a + leafWeight b
  | .parent _ c => leafWeight c

def valid : Forest → Prop
  | .terminal _ => True
  | .siblings a b => valid a ∧ valid b
  | .parent w c => rootWeight c ≤ w ∧ valid c

theorem count_terminal (t : Forest) (h : valid t) : leafWeight t ≤ rootWeight t := by
  induction t with
  | terminal w => exact le_rfl
  | siblings a b ha hb => exact Nat.add_le_add (ha h.1) (hb h.2)
  | parent w c hc => exact le_trans (hc h.2) h.1

theorem prime_step (p b e childCount : ℕ) (h : childCount ≤ p ^ b) :
    childCount * p ^ e ≤ p ^ (b + e) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ h

end GalleryBounds
