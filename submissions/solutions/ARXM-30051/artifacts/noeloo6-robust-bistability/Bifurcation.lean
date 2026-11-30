import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RobustBistability

noncomputable def nextC (e c d : ℝ) : ℝ := (1-e)*((1-c)^2-d^2)/2+e/3
noncomputable def nextD (e c d : ℝ) : ℝ := (1-e)*(1+c)*d

theorem lump_difference (e a b c : ℝ) (h : a+b+c=1) :
    (1-e)*(a^2+2*a*c+c^2/2)+e/3 -
    ((1-e)*(b^2+2*b*c+c^2/2)+e/3) = nextD e c (a-b) := by
  unfold nextD
  linear_combination (1-e)*(a-b)*h

theorem lump_hybrid (e a b c : ℝ) (h : a+b+c=1) :
    (1-e)*2*a*b+e/3 = nextC e c (a-b) := by
  unfold nextC
  linear_combination ((1-e)*(a+b+1-c)/2)*h

theorem asymmetric_fixed_noise (e c d : ℝ) (hd : d ≠ 0)
    (h : nextD e c d = d) : (1-e)*c=e := by
  have hh : ((1-e)*c-e)*d=0 := by
    unfold nextD at h
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hd)

theorem asymmetric_amplitude (e c d : ℝ) (hc : (1-e)*c=e)
    (hf : nextC e c d=c) :
    3*((1-e)*d)^2 = 3-16*e+10*e^2 := by
  unfold nextC at hf
  have h1 : (1-e)*(1-c)=1-2*e := by linear_combination -hc
  have h2 : ((1-e)*(1-c))^2=(1-2*e)^2 := by rw [h1]
  linear_combination -6*(1-e)*hf + 3*h2 - 6*hc

theorem explicit_equilibria :
    nextC (2/17) (2/15) (11/15) = 2/15 ∧
    nextD (2/17) (2/15) (11/15) = 11/15 ∧
    nextC (2/17) (2/15) (-11/15) = 2/15 ∧
    nextD (2/17) (2/15) (-11/15) = -11/15 := by
  norm_num [nextC,nextD]

end RobustBistability
