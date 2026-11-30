import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PlanarDiskGrids

/-- At the contact, a third disk of radius at least the minimum leaves a clear ball. -/
theorem contact_gap (s r d : ℝ) (hr : 0 < r) (hs : r ≤ s) (hd : 0 ≤ d)
    (h : s^2 + 2*r*s ≤ d^2) : s + 2*r/3 ≤ d := by
  by_contra! hbad
  have hp := mul_pos (sub_pos.mpr hbad) (show 0 < s+2*r/3+d by linarith)
  nlinarith [mul_nonneg (le_of_lt hr) (sub_nonneg.mpr hs), sq_nonneg r]

/-- Every point of a tangent-center segment has clearance from a third disk. -/
theorem shield_segment (r t clearance : ℝ) (h1 : t ≤ clearance)
    (h2 : 2*r/3-t ≤ clearance) : r/3 ≤ clearance := by linarith

/-- Strictly overlapping intended edges remain separated from unintended neighbors. -/
theorem rounding_margins (r a b d : ℝ) (hr : 0 < r) :
    (d = a+b → d+2*(r/100) < a+b+2*(r/50)) ∧
    (a+b+2*r/3 ≤ d → a+b+2*(r/20) < d-2*(r/100)) := by
  constructor <;> intro h <;> linarith

/-- Inflation by one tenth of the least radius cannot create a triple point. -/
theorem no_triple_slack (a b r : ℝ) (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    (a+r/10)^2 + (b+r/10)^2 + (a+r/10)*(b+r/10) < (a+b)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
    mul_nonneg (le_of_lt hr) (sub_nonneg.mpr ha),
    mul_nonneg (le_of_lt hr) (sub_nonneg.mpr hb), mul_pos hr hr]

/-- Each layer uses a fixed positive fraction of its filled area. -/
theorem area_step (outer inner disk : ℝ) (h1 : inner+disk ≤ outer)
    (h2 : outer ≤ 256*disk) : 256*inner ≤ 255*outer := by linarith

/-- Iterate the area loss across any finite chain, from inside to outside. -/
theorem nested_area (a : Nat → ℝ) (h : ∀ i, 256*a i ≤ 255*a (i+1)) (j : Nat) :
    (256:ℝ)^j * a 0 ≤ 255^j * a j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      (256:ℝ)^(j+1)*a 0 = 256*(256^j*a 0) := by rw [pow_succ]; ring
      _ ≤ 256*(255^j*a j) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 255^j*(256*a j) := by ring
      _ ≤ 255^j*(255*a (j+1)) :=
        mul_le_mul_of_nonneg_left (h j) (pow_nonneg (by norm_num) _)
      _ = 255^(j+1)*a (j+1) := by rw [pow_succ]; ring

/-- Explicit integer coordinates at one layer, ordered as corners, sides, spokes. -/
def base : List (Int × Int × Int) := [
  (200,0,100), (0,200,100), (-200,0,100), (0,-200,100),
  (100,100,42), (-100,100,42), (-100,-100,42), (100,-100,42),
  (65,0,36), (0,65,36), (-65,0,36), (0,-65,36)]

def signCheck (scale : Int) (i j : Nat) (edge : Bool) : Bool :=
  let (x,y,a) := base.getD i (0,0,0)
  let (u,v,b) := base.getD j (0,0,0)
  let d := (scale*x-u)^2+(scale*y-v)^2
  let cutoff := (scale*a+b)^2
  decide (max ((scale*a)^2) (b^2) < d) &&
    (if edge then decide (d < cutoff) else decide (cutoff < d))

def sameLayerEdge (i j : Nat) : Bool :=
  decide (i < 4) && ((decide (4 ≤ j ∧ j < 8) &&
    (i == j%4 || i == (j+1)%4)) || (j == i+8))

/-- The two relevant relative scales exhaust the finite incidence types. -/
theorem cylinder_templates :
  (List.range 12).all (fun i => (List.range 12).all fun j =>
    (if i < j then signCheck 1 i j (sameLayerEdge i j) else true) &&
    signCheck 10 i j (decide (8 ≤ i) && j == i%4)) = true := by decide

end PlanarDiskGrids
