import Mathlib

namespace UnitFractionDivisors
theorem reduction (a b y z : ℤ) (ha : a ≠ 0) :
    a*y*z = b*(y+z) ↔ (a*y-b)*(a*z-b)=b^2 := by
  constructor
  · intro h
    linear_combination a*h
  · intro h
    have h' : a*(a*y*z-b*(y+z))=0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left ha)
end UnitFractionDivisors
