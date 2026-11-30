import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangleNetworks

/-- Midpoint of a long side to a point s units back along a 60-degree leaf. -/
theorem midpoint_squared (a s z : ℝ) (hz : z^2=3) :
    (a-s/2)^2+(z*s/2)^2=a^2-a*s+s^2 := by
  calc
    _ = (a-s/2)^2+z^2*s^2/4 := by ring
    _ = _ := by rw [hz]; ring

theorem midpoint_uncovered (a r s : ℝ) (hr : 0 ≤ r) (hra : r<a) (hs : r≤s) :
    r^2 < a^2-a*s+s^2 := by
  by_cases h : a ≤ s
  · have h₁ := mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr h)
    have h₂ := mul_pos (sub_pos.mpr hra) (show 0 < a+r by linarith)
    nlinarith
  · have h₁ := mul_pos (show 0 < a by linarith) (show 0 < a-s by linarith)
    have h₂ := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s+r by linarith)
    nlinarith

/-- Horizontal and vertical segment lengths are strictly ordered below
the circumradius: t^2 = r^2-b^2 and u^2 = r^2-a^2. -/
theorem horizontal_shorter (a b t u : ℝ) (hab : b<a) (ht : 0≤t)
    (hu : 0≤u) (hs : t^2-u^2=a^2-b^2) (hc : t+u<a+b) :
    a-t < b-u := by
  by_contra! h
  have h₁ := mul_nonneg (show 0 ≤ a-b-(t-u) by linarith) (show 0≤t+u by linarith)
  have h₂ := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hc)
  nlinarith

end RectangleNetworks
