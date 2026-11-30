import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhotonRecovery

/-- Any positivity-preserving decoder has single-photon overlap at most
one half on the half-transmitted mixture, and at most one on a photon. -/
theorem unrestricted_high_transmission (η half photon : ℝ)
    (hl : 1/2 ≤ η) (hu : η ≤ 1) (hh : half ≤ 1/2) (hp : photon ≤ 1) :
    (2*η-1)*photon+2*(1-η)*half ≤ η := by
  have h₁ := mul_nonneg (show 0 ≤ 2*η-1 by linarith) (show 0 ≤ 1-photon by linarith)
  have h₂ := mul_nonneg (show 0 ≤ 2*(1-η) by linarith) (show 0 ≤ 1/2-half by linarith)
  nlinarith

/-- Sharp phase-insensitive recovery inequality for weak transmission. -/
theorem square_certificate (η n : ℝ) :
    0 ≤ (1-η)^2*(1+n)^2-4*(1-2*η)*(η+(1-η)*n) := by
  have h : (1-η)^2*(1+n)^2-4*(1-2*η)*(η+(1-η)*n) =
    ((1-η)*n-(1-3*η))^2 := by ring
  rw [h]
  exact sq_nonneg _

theorem no_gain (η n : ℝ) (he : 1/3 ≤ η) (hn : 0 ≤ n) :
    η+(1-η)*n ≤ η*(1+n)^2 := by
  have h₁ : 0 ≤ n*((3*η-1)+η*n) := mul_nonneg hn
    (add_nonneg (by linarith) (mul_nonneg (by linarith) hn))
  nlinarith

theorem thermal_ceiling (n : ℝ) : 4*n ≤ (1+n)^2 := by nlinarith [sq_nonneg (1-n)]

/-- The low-transmission maximum exceeds the replacement thermal value
strictly at positive transmission (before division by 1-2η). -/
theorem exceeds_thermal (η : ℝ) (hp : 0<η) : 1-2*η < (1-η)^2 := by
  nlinarith [mul_pos hp hp]

end PhotonRecovery
