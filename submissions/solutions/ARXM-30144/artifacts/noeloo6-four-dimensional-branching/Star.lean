import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FourDimensionalBranching

/-- Axis balance for two heavy directions and n light directions. -/
theorem balance (parent x n axial : ℝ) (hx : 2*x=parent-n*axial) :
    2*x+n*axial=parent := by linarith

/-- Squared norm of a subset with one of the two heavy directions.
The light polygon lies in a plane orthogonal to its transverse coordinate. -/
theorem one_heavy (x v y s : ℝ) (hu : x^2+v^2=1) :
    (x+y)^2+v^2+s=1+2*x*y+y^2+s := by
  linear_combination hu

/-- Squared norm with both heavy directions, anchored by the full star. -/
theorem two_heavy (parent x n k axial s : ℝ)
    (h : 2*x=parent-n*axial) :
    (2*x+k*axial)^2+s=(parent-(n-k)*axial)^2+s := by
  rw [h]
  ring

/-- When a proper subset contains both heavy edges, the first-order
margin after removing (n-k) light edges is strictly positive. -/
theorem two_heavy_margin (a p n k : ℝ) (ha : 0<a) (hb : a<1)
    (hp : 0<p) (hk : k<n) :
    0 < 4*a*p*a*k - 4*a*p*(a*n-(n-k)) := by
  have h : 0 < (4*a*p)*(n-k)*(1-a) := by positivity
  linarith only [show 4*a*p*a*k - 4*a*p*(a*n-(n-k)) =
    (4*a*p)*(n-k)*(1-a) by ring, h]

theorem one_heavy_margin (p k a : ℝ) (hp : 0<p) (hk : 0<k) (ha : a<1) :
    0 < 2*p*k - 2*a*p*k := by
  have h := mul_pos (mul_pos (show (0:ℝ)<2 by norm_num) (mul_pos hp hk)) (sub_pos.mpr ha)
  nlinarith

/-- Lowering a unit vector's transverse fraction produces precisely
this decrease in the squared polygon margin. -/
theorem light_margin (k h u : ℝ) :
    k^2-(k^2*h^2+(1-h^2)*u) = (1-h^2)*(k^2-u) := by ring

end FourDimensionalBranching
