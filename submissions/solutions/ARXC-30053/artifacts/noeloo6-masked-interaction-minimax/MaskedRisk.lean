import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MaskedInteractions

/-- Risk numerator of the symmetric pseudo-count rule at fixed count. -/
theorem centered_risk (n t p : ℝ) :
    n*p*(1-p) + t^2*(p-1/2)^2 =
      n/4 + (t^2-n)*(p-1/2)^2 := by ring

/-- The positive-count term of the equalizer equation strictly increases.
Denominators have been cleared. -/
theorem equalizer_strict {n a b : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (hab : a < b) :
    (a^2-n)*(n+b)^2 < (b^2-n)*(n+a)^2 := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hprod : 0 < n*(b-a)*(n*(a+b+2)+2*a*b+a+b) := by positivity
  nlinarith only [hprod]

/-- Moment identity giving the integrated risk under a symmetric beta prior.
The common count and prior denominators are cleared. -/
theorem beta_risk_numerator (n t : ℝ) :
    n*t + t^2 = t*(n+t) := by ring

/-- The Jensen lower bound for the expected count is largest at
pseudo-count equal to its square root. -/
theorem best_prior_bound (s t : ℝ) :
    (t+1)*(s^2+t) - t*(s+1)^2 = (s-t)^2 := by ring

end MaskedInteractions
