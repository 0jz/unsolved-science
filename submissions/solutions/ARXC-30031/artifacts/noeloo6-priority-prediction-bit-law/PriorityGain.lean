import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace PriorityQuantization

/-- Exact improvement from splitting one FCFS priority class into two.
r,s,t are spare capacities at its three successive boundaries. -/
theorem split_gain (u v r s t lam a b : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : r-s = lam*u*a) (hv : s-t = lam*v*b) :
    (u+v)/(r*t)-u/(r*s)-v/(s*t) = lam*u*v*(b-a)/(r*s*t) := by
  have h : (u+v)*s-u*t-v*r = lam*u*v*(b-a) := by
    calc
      _ = u*(s-t)-v*(r-s) := by ring
      _ = _ := by rw [hv,hu]; ring
  field_simp [hr,hs,ht]
  linear_combination h

/-- A covariance equals one half the expected pairwise increment product.
Pointwise bilinear expansion used for the local finite-bit penalty. -/
theorem covariance_pair (a b c d : ℝ) :
    (a-b)*(c-d) = a*c+b*d-a*d-b*c := by ring

end PriorityQuantization
