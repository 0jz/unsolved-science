import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MaximalDistance

/-- A unit vector's projection is bounded by Euclidean distance. -/
theorem unit_projection (u v x y d : ℝ) (hu : u^2 + v^2 = 1)
    (hd : 0 ≤ d) (hn : d^2 = x^2 + y^2) : u*x + v*y ≤ d := by
  have hid : (u*x+v*y)^2 + (u*y-v*x)^2 = d^2 := by
    calc
      _ = (u^2+v^2)*(x^2+y^2) := by ring
      _ = d^2 := by rw [hu, one_mul, hn]
  by_contra! h
  have hab := mul_pos (by linarith : 0 < u*x+v*y-d)
    (by linarith : 0 < u*x+v*y+d)
  nlinarith [sq_nonneg (u*y-v*x)]

/-- Add three support inequalities. Balance cancels the unknown junction. -/
theorem balanced_lower_bound (l₁ l₂ l₃ c₁ c₂ c₃ r x y : ℝ)
    (u₁ u₂ u₃ v₁ v₂ v₃ : ℝ) (hu : u₁+u₂+u₃=0) (hv : v₁+v₂+v₃=0)
    (h₁ : c₁-r+u₁*x+v₁*y ≤ l₁) (h₂ : c₂-r+u₂*x+v₂*y ≤ l₂)
    (h₃ : c₃-r+u₃*x+v₃*y ≤ l₃) : c₁+c₂+c₃-3*r ≤ l₁+l₂+l₃ := by
  nlinarith [congrArg (fun z : ℝ => z*x) hu, congrArg (fun z : ℝ => z*y) hv]

/-- The edge midpoint in unit-circumradius coordinates is (1/4,sqrt(3)/4).
This is its exact squared distance to an arbitrary point (z,0). -/
theorem midpoint_distance (s z : ℝ) (hs : s^2 = 3) :
    (1/4-z)^2 + (s/4)^2 = (z-1/4)^2 + 3/16 := by
  nlinarith

theorem midpoint_obstruction (s z r : ℝ) (hs : s^2 = 3)
    (h : r^2 < 3/16) : r^2 < (1/4-z)^2 + (s/4)^2 := by
  rw [midpoint_distance s z hs]
  linarith [sq_nonneg (z-1/4)]

end MaximalDistance
