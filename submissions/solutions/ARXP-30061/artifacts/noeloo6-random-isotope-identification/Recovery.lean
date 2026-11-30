import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace IsotopeRecovery

/-- Quantitative repair of the three maps, after the majority correction
bound for the normalized multiplication test. -/
theorem near_support (e r a b c : ℝ) (he : 0 ≤ e) (hes : e ≤ 1/24)
    (hr : 0 ≤ r) (hm : r*(1-6*e) ≤ 3*e)
    (ha : a ≤ e+r) (hb : b ≤ e+r) (hc : c ≤ r) : a+b+c ≤ 14*e := by
  have hw : 0 ≤ r*(1/4-6*e) := mul_nonneg hr (by linarith)
  nlinarith

/-- Along a common scaling, the squared data loss vanishes to second
order at interpolation whereas a positive quartic penalty falls at first order. -/
theorem radial_identity (p h s : ℝ) :
    p*(1-s^3)^2+h*s^4-h =
    (1-s)*(p*(1-s)*(1+s+s^2)^2-h*(1+s+s^2+s^3)) := by ring

/-- For a small decrease of scale the exact fit cannot minimize the
positive-penalty objective. Here p is the number of observed ones. -/
theorem radial_decrease (p h s : ℝ) (hp : 0 ≤ p) (hh : 0 < h)
    (hs : 0 ≤ s) (hs' : s < 1) (hsmall : 9*p*(1-s)<h) :
    p*(1-s^3)^2+h*s^4 < h := by
  have h₀ : 0 ≤ p*(1-s) := mul_nonneg hp (by linarith)
  have h₁ : s*s ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-s by linarith) (show 0 ≤ 1+s by linarith)]
  have h₂ : 0 ≤ 1+s+s^2 := by positivity
  have h₃ : (1+s+s^2)^2 ≤ 9 := by
    nlinarith [mul_nonneg (show 0 ≤ 3-(1+s+s^2) by nlinarith) (show 0 ≤ 3+(1+s+s^2) by positivity)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ h₀
  have h₅ : 0 ≤ h*(s+s^2+s^3) := mul_nonneg (le_of_lt hh) (by positivity)
  have h₆ : p*(1-s)*(1+s+s^2)^2-h*(1+s+s^2+s^3)<0 := by linarith
  have h₇ := mul_neg_of_pos_of_neg (show 0<1-s by linarith) h₆
  linarith [radial_identity p h s]

end IsotopeRecovery
