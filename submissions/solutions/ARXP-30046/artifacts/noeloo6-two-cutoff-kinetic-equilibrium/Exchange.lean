import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace TwoCutoffExchange

/-- The sampled two-site share is an affine autoregression for the
single uniformly drawn partition variable of the homogeneous C-model. -/
theorem share_update (a b u w : ℝ) :
    (1-u)*w+(a+b-u)*(1-w)=(1-a-b)*w+(a+b-u) := by ring

/-- Conservation and pair second-moment balance give the exact finite
population coefficient of variation, without independence of pair holdings. -/
theorem finite_variance (n shape second cross meanSq : ℝ)
    (h₁ : shape*second=(shape+1)*cross)
    (h₂ : second+(n-1)*cross=n*meanSq) :
    (n*shape+1)*(second-meanSq)=(n-1)*meanSq := by
  linear_combination (n-1)*h₁ + (shape+1)*h₂

/-- A general symmetric coupling contributes precisely its squared
transfer difference to the stationary shape. -/
theorem coupling_variance (s second mixed : ℝ) :
    (s-mixed)-(s-second)=(second+second-2*mixed)/2 := by ring

/-- The C-model boundary reproduces its classical one-cutoff shape. -/
theorem one_cutoff (b : ℝ) (h : b≠0) :
    6*(b/2)*(1-b/2)/b^2-1/2=3/b-2 := by
  field_simp [h] <;> ring

end TwoCutoffExchange
