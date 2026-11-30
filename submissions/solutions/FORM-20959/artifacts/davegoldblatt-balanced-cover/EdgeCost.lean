import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Local edge-cost estimates used in the tree transformations of Problem 5.2. -/

namespace BalancedCover

noncomputable def weight (x y : ℝ) : ℝ := Real.sqrt (x^2 + x*y + y^2)

private theorem weight_nonneg (x y : ℝ) : 0 ≤ weight x y := Real.sqrt_nonneg _

private theorem weight_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    weight x y ^ 2 = x^2 + x*y + y^2 :=
  Real.sq_sqrt (by nlinarith [mul_nonneg hx hy, sq_nonneg x, sq_nonneg y])

private theorem lt_of_sq_lt {a b : ℝ} (hb : 0 ≤ b) (h : a^2 < b^2) : a < b := by
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ a+b by linarith)]

private theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < a+b by linarith)]

/-- Raising one endpoint degree by one costs strictly between one half and one. -/
theorem unit_increment {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    1 / 2 < weight x (y+1) - weight x y ∧ weight x (y+1) - weight x y < 1 := by
  have hs := weight_sq hx.le hy
  have ht := weight_sq hx.le (show 0 ≤ y+1 by linarith)
  have hxy : weight x y ≤ x+y := le_of_sq_le (by linarith) (by nlinarith [mul_nonneg hx.le hy])
  have hmid : x+2*y < 2*weight x y :=
    lt_of_sq_lt (by linarith [weight_nonneg x y]) (by nlinarith [sq_pos_of_pos hx])
  have lo : weight x y + 1/2 < weight x (y+1) :=
    lt_of_sq_lt (weight_nonneg _ _) (by nlinarith)
  have hi : weight x (y+1) < weight x y + 1 :=
    lt_of_sq_lt (by linarith [weight_nonneg x y]) (by nlinarith)
  constructor <;> linarith

/-- Subdividing an edge between two hubs costs less than the guaranteed saving
from deleting a leaf at a maximum-degree donor of degree at least three. -/
theorem subdivision_cost {x y D : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hxD : x ≤ D) (hyD : y ≤ D) (hD : 3 ≤ D) :
    weight x 2 + weight y 2 - weight x y < weight D 1 + 1/2 := by
  have hu (v : ℝ) (hv : 2 ≤ v) : weight v 2 < v + 3/2 :=
    lt_of_sq_lt (by linarith) (by nlinarith [weight_sq (show 0 ≤ v by linarith) (show (0:ℝ) ≤ 2 by norm_num)])
  have hlow : 5*(x+y)/6 ≤ weight x y :=
    le_of_sq_le (weight_nonneg _ _) (by
      nlinarith [weight_sq (show 0 ≤ x by linarith) (show 0 ≤ y by linarith),
        sq_nonneg (x-y), sq_nonneg x, sq_nonneg y])
  have hd : D+1/2 < weight D 1 :=
    lt_of_sq_lt (weight_nonneg _ _) (by
      nlinarith [weight_sq (show 0 ≤ D by linarith) (show (0:ℝ) ≤ 1 by norm_num)])
  linarith [hu x hx, hu y hy]

/-- Moving a free leaf to a larger hub by swapping branches costs at most half
the difference of their degrees. The swapped branch may itself be a leaf. -/
theorem leaf_exchange_cost (b j : ℝ) (hb : 0 ≤ b) (hj : 0 < j) (gap : ℕ) :
    weight j b + weight 1 (b+gap) - weight j (b+gap) - weight 1 b ≤ (gap : ℝ)/2 := by
  induction gap with
  | zero => simp
  | succ g ih =>
    have hg : 0 ≤ b + (g : ℝ) := add_nonneg hb (Nat.cast_nonneg _)
    have h₁ := (unit_increment (by norm_num : (0:ℝ) < 1) hg).2
    have h₂ := (unit_increment hj hg).1
    rw [Nat.cast_succ, ← add_assoc]
    linarith

end BalancedCover
