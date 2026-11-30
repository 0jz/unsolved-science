import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace IntervalSymmetry

/-- Eliminate the first color bias from the central reflection bound. -/
theorem center_eliminate (x y z w : ℝ) (hw : |w| ≤ 1) :
    -(w*(y+z+w)) ≤ x*w + |x+y+z+w| := by
  have hp := abs_mul w (x+y+z+w)
  have hh := mul_le_mul_of_nonneg_right hw (abs_nonneg (x+y+z+w))
  have hl := neg_le_abs (w*(x+y+z+w))
  nlinarith

/-- The gap between the right off-center constraint and the reduced center constraint. -/
theorem gap_identity (y z w H t : ℝ) (hH : H=y+z) (ht : t=w+H) :
    (z^2+2*w*y+2*|t|)-(w*(w+H)-y*z) =
      H*(z-2*y)+(3*y+z)*t+2*|t|-t^2 := by
  rw [hH] at ht ⊢
  rw [ht]
  ring

/-- The negative-middle-bias case forces equality and identifies the extremizer. -/
theorem negative_middle (y z w H t : ℝ) (hy : y < 0)
    (wz : z ≤ 1) (hyz : y ≤ z) (hH : H=y+z) (hpos : 0 ≤ H) (ht : t=w+H)
    (hb : z^2+2*w*y+2*|t| ≤ 1/3)
    (hc : 1/3 ≤ w*(w+H)-y*z) : H=0 ∧ t=0 ∧ z^2=1/3 := by
  have hz : 0 ≤ z := by linarith
  have hyabs : |y| ≤ z := by rw [abs_of_neg hy]; linarith
  have hyt : -(z*|t|) ≤ y*t := by
    have hh := mul_le_mul_of_nonneg_right hyabs (abs_nonneg t)
    have hl := neg_le_abs (y*t)
    rw [abs_mul] at hl
    linarith
  have hbase : z^2+2*(1-z)*|t| ≤ 1/3 := by
    nlinarith [mul_nonneg hpos (le_of_lt (neg_pos.mpr hy)),
      show w*y=t*y-H*y by rw [ht]; ring]
  have zsq : z^2 ≤ 1/3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr wz) (abs_nonneg t)]
  have small : z ≤ 2/3 := by nlinarith [sq_nonneg (z-2/3)]
  have ts : |t| ≤ 1/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr small) (abs_nonneg t), sq_nonneg z]
  have coef : |3*y+z| ≤ 4/3 := by
    apply abs_le.mpr
    constructor <;> linarith
  have ht2 : t^2 ≤ (1/2)*|t| := by
    have h := mul_le_mul_of_nonneg_right ts (abs_nonneg t)
    nlinarith [sq_abs t]
  have hlin : -(4/3*|t|) ≤ (3*y+z)*t := by
    have h := mul_le_mul_of_nonneg_right coef (abs_nonneg t)
    have g := neg_le_abs ((3*y+z)*t)
    rw [abs_mul] at g
    linarith
  have id := gap_identity y z w H t hH ht
  have hh := mul_nonneg hpos (show 0 ≤ z-2*y by linarith)
  have tabs : |t|=0 := by linarith [abs_nonneg t]
  have t0 := abs_eq_zero.mp tabs
  have hzero : H=0 := by
    by_contra! h
    have pos := mul_pos (lt_of_le_of_ne hpos (Ne.symm h)) (show 0 < z-2*y by linarith)
    rw [t0, abs_zero] at id
    nlinarith
  refine ⟨hzero,t0,?_⟩
  have w0 : w=0 := by linarith
  have yz : y = -z := by linarith
  rw [w0,yz] at hc
  rw [w0,t0,abs_zero] at hb
  nlinarith

/-- Rational cutoff in the all-nonnegative pair case. -/
theorem positive_cutoff (y : ℝ) (hy : 0 ≤ y) (hy2 : 2*y+y^2 ≤ 2/3) :
    y ≤ 7/24 := by
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < y+7/24 by linarith)]

theorem positive_slack (y z : ℝ) (hy : 0 ≤ y) (hz : y ≤ z) (hs : y ≤ 7/24) :
    1/3 < 2/3-2*y/3+z^2-2*y^2-2*y^2*z := by
  have hy1 : y ≤ 1 := by linarith
  have low := mul_nonneg hy (sub_nonneg.mpr hy1)
  have h1 := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z+y-2*y^2 by nlinarith)
  have h2 := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 7/24+y by linarith)
  have h3 := mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ (7/24:ℝ)^2+(7/24)*y+y^2 by nlinarith [sq_nonneg y])
  nlinarith

/-- The nonnegative middle biases cannot attain the proposed threshold. -/
theorem nonnegative_middle (y z w H t : ℝ) (hy : 0 ≤ y) (hyz : y ≤ z)
    (hw : -1 ≤ w) (hH : H=y+z) (ht : t=w+H)
    (hb : z^2+2*w*y+2*|t| ≤ 1/3)
    (hc : 1/3 ≤ w*(w+H)-y*z) : False := by
  have hz : 0 ≤ z := le_trans hy hyz
  have hpos : 0 ≤ H := by linarith
  have yz := mul_nonneg hy hz
  by_cases hw0 : 0 ≤ w
  · have t0 : 0 ≤ t := by linarith
    rw [abs_of_nonneg t0] at hb
    have ts : t ≤ 1/6 := by nlinarith [sq_nonneg z, mul_nonneg hw0 hy]
    have ws : w ≤ 1/6 := by linarith
    have hh := mul_le_mul_of_nonneg_right ws t0
    rw [← ht] at hc
    nlinarith
  · have wn : w ≤ 0 := le_of_lt (lt_of_not_ge hw0)
    by_cases htp : 0 ≤ t
    · have h1 := mul_nonpos_of_nonpos_of_nonneg wn htp
      rw [← ht] at hc
      linarith
    · have tn : t ≤ 0 := le_of_lt (lt_of_not_ge htp)
      rw [abs_of_nonpos tn] at hb
      have hh := mul_nonneg (show 0 ≤ 1+w by linarith) (neg_nonneg.mpr tn)
      rw [← ht] at hc
      have need : 1/3+y*z ≤ -t := by nlinarith
      have yy : 2*y+y^2 ≤ 2/3 := by
        nlinarith [mul_nonneg hy (sub_nonneg.mpr hyz)]
      have ys := positive_cutoff y hy yy
      have ls := positive_slack y z hy hyz ys
      have prod := mul_le_mul_of_nonneg_left need (show 0 ≤ 2*(1-y) by linarith)
      have wt : w*y = t*y-H*y := by rw [ht]; ring
      rw [hH] at wt
      nlinarith

/-- All feasible normalized biases at or below 5/6 are the exact extremizer. -/
theorem four_bias_rigidity (x y z w : ℝ) (hw : |w| ≤ 1) (hz : z ≤ 1)
    (ord : y ≤ z) (hs : 0 ≤ y+z)
    (hside : z^2+2*w*y+2*|w+(y+z)| ≤ 1/3)
    (hcenter : 4+2*(x*w+y*z+|x+y+z+w|) ≤ 10/3) :
    x=0 ∧ w=0 ∧ y = -z ∧ z^2=1/3 := by
  have h := center_eliminate x y z w hw
  have hc : 1/3 ≤ w*(w+(y+z))-y*z := by nlinarith
  by_cases hy : y < 0
  · obtain ⟨h0,t0,zz⟩ := negative_middle y z w (y+z) (w+(y+z))
      hy hz ord rfl hs rfl hside hc
    have wz : w=0 := by linarith
    have yy : y = -z := by linarith
    have sum : x+y+z+w = x := by linarith
    rw [sum,wz,yy] at hcenter
    have xx : |x|=0 := by nlinarith [abs_nonneg x]
    exact ⟨abs_eq_zero.mp xx,wz,yy,zz⟩
  · exact False.elim (nonnegative_middle y z w (y+z) (w+(y+z))
      (le_of_not_gt hy) ord (abs_le.mp hw).1 rfl rfl hside hc)

/-- The parity penalty improves the two-color odd-order bound at every order 4t+1. -/
theorem odd_group_rounding (t M : Nat) (ht : 1 ≤ t)
    (h : (2*t+1)^2+2*t ≤ (4*t+1)*M) : t+2 ≤ M := by
  by_contra! hbad
  have hm : M ≤ t+1 := by omega
  have := Nat.mul_le_mul_left (4*t+1) hm
  nlinarith

end IntervalSymmetry
