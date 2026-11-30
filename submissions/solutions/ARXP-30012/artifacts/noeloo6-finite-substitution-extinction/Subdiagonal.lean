import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SubstitutionProbability

noncomputable def entry (a b t : ℝ) : ℝ := t*a+t*(t-1)*b/2

/-- Two entries determine the first free digit without the quadratic slope. -/
theorem eliminate_slope (a b t : ℝ) :
    2*t^2*a=2*(2*t-1)*entry a b t-(t-1)*entry a b (2*t) := by
  unfold entry
  ring

/-- Finite-box obstruction used for the zero probability theorem. -/
theorem box_obstruction (a b t r : ℝ) (ht : 1≤t) (hr : 0<r)
    (ha : 1≤a) (hlo : 0≤entry a b (2*t)) (hhi : entry a b t≤r) : t<2*r := by
  have h₁ := mul_nonneg (show 0≤t-1 by linarith) hlo
  have h₂ := mul_nonneg (show 0≤2*(2*t-1) by linarith) (sub_nonneg.mpr hhi)
  have h₃ := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ha)
  by_contra h
  have h₄ := mul_nonneg (show 0≤t by linarith) (show 0≤t-2*r by linarith)
  nlinarith [eliminate_slope a b t]

/-- The order-four experiment has only this one dependent entry. -/
theorem size_four (a d : ℝ) : entry a (d-2*a) 3=3*(d-a) := by
  unfold entry
  ring

end SubstitutionProbability
