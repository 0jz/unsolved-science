import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EquipartitionRegion

/-- The family of positive second-harmonic perturbations keeps its first
phase moment zero and strictly reduces each Cartesian block determinant. -/
theorem strict_drop (e t : ℝ) (he : 0<e) (ht : t≠0) :
    (e*(1+t/2))*(e*(1-t/2)) < e^2 := by
  have h : 0 < (e*t)^2 := sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt he) ht)
  nlinarith

/-- Recover the determinant after centering from the first two weighted
angular harmonics. -/
theorem centered_determinant (e c s x y : ℝ) :
    (e+c-x^2)*(e-c-y^2)-(s-x*y)^2 =
      e^2-c^2-s^2-(e-c)*x^2-(e+c)*y^2+2*s*x*y := by ring

/-- The antipodal section has radius set by the weighted second harmonic. -/
theorem antipodal_section (e c s : ℝ) :
    (e+c)*(e-c)-s^2=e^2-(c^2+s^2) := by ring

end EquipartitionRegion
