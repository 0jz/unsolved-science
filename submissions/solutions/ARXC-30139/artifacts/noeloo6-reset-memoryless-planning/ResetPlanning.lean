import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ResetPlanning

/-- The reward and stationary-distribution perturbations in the common
reset model together cost at most delta/kappa. -/
theorem policy_perturbation {k delta dist gap : ℝ} (hk : 0 < k)
    (stationary : dist ≤ (1-k)*dist + (1-k)*delta)
    (reward : gap ≤ delta+dist) : gap ≤ delta/k := by
  apply (le_div_iff₀ hk).2
  have h := mul_le_mul_of_nonneg_right reward (le_of_lt hk)
  nlinarith

/-- Stationary first-phase mass in the two-action cut construction. -/
theorem first_phase {mass : ℝ} (stationary : mass = (1-mass/2)/2) :
    mass = 2/5 := by linarith

/-- The independent Bernoulli rounding formula for an edge with distinct
endpoints. -/
theorem edge_expectation (u v : ℝ) :
    u*(1-v)+(1-u)*v = u+v-2*u*v := by ring

/-- A policy's additive reward guarantee rounds to a five-times-epsilon
guarantee on the normalized cut objective. -/
theorem rounding_guarantee {v star eps : ℝ}
    (h : (1+star)/5 - eps ≤ (1+v)/5) : star - 5*eps ≤ v := by linarith

end ResetPlanning
