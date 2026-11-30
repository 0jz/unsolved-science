import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace ReliabilityRenewal

/-- a and b are the transforms of the failure and repair densities.
m is the total injection at the corner (two in the paper's convention). -/
theorem boundary_sums (a b m : ℝ) (h : 1 - a*b ≠ 0) :
    m / (1-a*b) = m + b * (a*m / (1-a*b)) ∧
    a*m / (1-a*b) = a * (m / (1-a*b)) := by
  constructor <;> field_simp [h] <;> ring

theorem unique_sums (a b m u v : ℝ) (h : 1 - a*b ≠ 0)
    (hu : u = m + b*v) (hv : v = a*u) :
    u = m/(1-a*b) ∧ v = a*m/(1-a*b) := by
  have he : u*(1-a*b) = m := by rw [hv] at hu; linear_combination hu
  constructor
  · exact (eq_div_iff h).2 he
  · rw [hv, (eq_div_iff h).2 he]
    ring

/-- The coefficient printed in (3.14) lacks precisely one direct term. -/
theorem printed_difference (a b : ℝ) (h : 1 - a*b ≠ 0) :
    2 / (1-a*b) - (1 + b * (2*a/(1-a*b))) = 1 := by
  field_simp [h]
  ring

end ReliabilityRenewal
