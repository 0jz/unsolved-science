import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace FixedMemoryAdam

/-- a=|gradient|, v=sgn(gradient)*update with |v|≤1, and d is the
root-mean-square history. vd is the signed first-moment history. -/
theorem alignment_loss (a v d e r : ℝ) (hv : |v|≤1)
    (hm : a-v*d≤e) (hd : |d-a|≤r) : a-a*v≤e+r := by
  have h₁ : v*(d-a) ≤ |v| * |d-a| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h₂ : |v| * |d-a| ≤ 1 * |d-a| :=
    mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  linarith only [hm, hd, h₁, h₂, show a-a*v=(a-v*d)+v*(d-a) by ring]

/-- Rationalized difference of the two reciprocal RMS denominators used in
the strictly negative current-sample covariance estimate. -/
theorem inverse_gap (x y e w : ℝ) (hx : x+e≠0) (hy : y+e≠0)
    (hs : x+y≠0) (h : y^2-x^2=8*w) :
    1/(x+e)-1/(y+e)=8*w/((x+y)*(x+e)*(y+e)) := by
  field_simp [hx,hy,hs]
  nlinarith

/-- Symmetric independent-copy form of the two-point covariance. -/
theorem pair_covariance (p q a b s t : ℝ) (h : p+q=1) :
    p*a*s+q*b*t-(p*a+q*b)*(p*s+q*t) = p*q*(a-b)*(s-t) := by
  calc
    _ = (p+q)*(p*a*s+q*b*t)-(p*a+q*b)*(p*s+q*t) := by rw [h,one_mul]
    _ = _ := by ring

/-- A negative uniform expected update yields a positive prefix margin
in the bounded-difference estimate. -/
theorem prefix_square (k d n : ℝ) (hk : 0 ≤ k) :
    4*k*d*n+2*(d*n)^2 ≤ 2*(k+d*n)^2 := by nlinarith [sq_nonneg k]

end FixedMemoryAdam
