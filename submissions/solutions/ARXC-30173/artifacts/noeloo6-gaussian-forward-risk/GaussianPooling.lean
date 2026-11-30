import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GaussianPooling

/-- In any one-dimensional projection, moment averaging produces within-group
scatter plus the nonnegative between-means term. -/
theorem pooled_scatter (n a x b c w : ℝ) (h : n+a ≠ 0) :
    (n+a) * ((w+n*x^2+a*(c+b^2))/(n+a) - ((n*x+a*b)/(n+a))^2) =
      w+a*c+(n*a/(n+a))*(x-b)^2 := by
  field_simp [h]
  ring

/-- A lower bound for the denominator of the inverse term gives an upper
bound for twice the forward Gaussian KL, using log v ≤ v−1. -/
theorem scalar_risk_majorant (v lower m : ℝ) (pos : 0 < lower) (hv : lower ≤ v) :
    (1+m^2)/v - 1 + Real.log v ≤ (1+m^2)/lower + v - 2 := by
  have numerator : 0 ≤ 1+m^2 := by positivity
  have inv := div_le_div_of_nonneg_left numerator pos hv
  have hlog := Real.log_le_sub_one_of_pos (lt_of_lt_of_le pos hv)
  linarith

/-- Barycentric precision regularization has a supporting tangent, supplying
the scalar Jensen step for the isotropic Wishart bound. -/
theorem ridge_tangent (x z c : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (hc : 0 ≤ c) :
    x/(1+c*x) ≤ z/(1+c*z) + (x-z)/(1+c*z)^2 := by
  have h1 : 0 < 1+c*x := by positivity
  have h2 : 0 < 1+c*z := by positivity
  have identity : (z/(1+c*z) + (x-z)/(1+c*z)^2 - x/(1+c*x)) *
      ((1+c*x)*(1+c*z)^2) = c*(x-z)^2 := by
    field_simp [ne_of_gt h1, ne_of_gt h2]
    <;> ring
  have hprod : 0 < (1+c*x)*(1+c*z)^2 := by positivity
  have hn : 0 ≤ c*(x-z)^2 := by positivity
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hprod).mp (identity.symm ▸ hn))

end GaussianPooling
