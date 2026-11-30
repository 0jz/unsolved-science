import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FeedbackRate

/-- The all-tilts path entropy bound implies a rate bound for any
nonnegative gain over the best information-free flux. -/
theorem square_flux (gain info proxy : ℝ) (hp : 0<proxy) (hg : 0<gain)
    (h : ∀ t : ℝ, 0<t → t*gain ≤ info+proxy*t^2/2) : gain^2 ≤ 2*info*proxy := by
  have h₀ := h (gain/proxy) (div_pos hg hp)
  have h₁ := mul_le_mul_of_nonneg_right h₀ (le_of_lt hp)
  have h₂ : (gain/proxy*gain)*proxy = gain^2 := by field_simp [ne_of_gt hp] <;> ring
  have h₃ : (info+proxy*(gain/proxy)^2/2)*proxy=info*proxy+gain^2/2 := by
    field_simp [ne_of_gt hp] <;> ring
  rw [h₂,h₃] at h₁
  linarith

/-- An opposing linear mobility and a square-root information gain give
an upper bound linear in the rate for power optimized over loads. -/
theorem power_envelope (force gain mobility : ℝ) (hm : 0<mobility) :
    4*mobility*(force*(gain-mobility*force)) ≤ gain^2 := by
  nlinarith [sq_nonneg (gain-2*mobility*force)]

/-- The future mean displacement oscillation is uniformly bounded at all
block counts once the transition contracts oscillations by 1-alpha. -/
theorem block_step (a b h q : ℝ) (ha : a≤1) (hbound : h≤q) (hq : a*q=2*b) :
    2*b+(1-a)*h≤q := by
  have hb := mul_nonneg (show 0≤1-a by linarith) (sub_nonneg.mpr hbound)
  nlinarith

end FeedbackRate
