import Mathlib

namespace GoormaghtighDiscriminant
theorem three_digits_iff (x R : ℤ) : x^2+x+1=R ↔ (2*x+1)^2=4*R-3 := by
  constructor <;> intro h <;> nlinarith

theorem unique_base {x y : ℕ} (h : x^2+x+1=y^2+y+1) : x=y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · nlinarith [Nat.pow_le_pow_left hxy.le 2]
  · nlinarith [Nat.pow_le_pow_left hyx.le 2]
end GoormaghtighDiscriminant
