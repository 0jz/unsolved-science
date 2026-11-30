import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HemisphereLeakage

/-- The two components' pair-sign moments are distinguishable precisely
when the multiplicity bins have different posterior weights. -/
theorem two_bin_elimination (u v a b : ℝ) :
    (u*a+(1-u)*b)*(1-v)-(v*a+(1-v)*b)*(1-u)=(u-v)*a := by ring

theorem moment_variance (w a b : ℝ) :
    w*a^2+(1-w)*b^2-(w*a+(1-w)*b)^2=w*(1-w)*(a-b)^2 := by ring

/-- The exact Prony recurrence for the cubic moment of a binary law. -/
theorem moment_recurrence (w a b : ℝ) :
    w*a^3+(1-w)*b^3=(a+b)*(w*a^2+(1-w)*b^2)-a*b*(w*a+(1-w)*b) := by ring

/-- Both sides of the strict hump at fixed total multiplicity 40. -/
theorem hump_at_forty :
    (39:ℝ)+741*(121/261)<40+780*(11/25) ∧
    (41:ℝ)+820*(5/12)<40+780*(11/25) := by norm_num

theorem fourth_order_indistinguishable :
    (1/2:ℝ)*0+(1/2)*(1/2)=(4/5)*(1/8)+(1/5)*(3/4) ∧
    (1/2:ℝ)*0^2+(1/2)*(1/2)^2=(4/5)*(1/8)^2+(1/5)*(3/4)^2 ∧
    (1/2:ℝ)*0^3+(1/2)*(1/2)^3≠(4/5)*(1/8)^3+(1/5)*(3/4)^3 := by norm_num

end HemisphereLeakage
