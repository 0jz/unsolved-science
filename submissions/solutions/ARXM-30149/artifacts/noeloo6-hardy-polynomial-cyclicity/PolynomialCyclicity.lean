import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PolynomialCyclicity

/-- Telescoping recovers every coefficient from the successive differences
that define the polynomial in normalized prime dilations. -/
theorem recover_coefficients (a : ℕ → ℂ) (j m : ℕ) :
    (∑ k ∈ Finset.range m, (a (j+k) - a (j+k+1))) = a j - a (j+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    change (a j - a (j+m)) + (a (j+m) - a (j+m+1)) = a j - a (j+m+1)
    ring

/-- Uniform radial estimate for every linear factor with reciprocal root
inside the closed disk. Coordinates x,y are real and imaginary parts. -/
theorem radial_factor {x y r : ℝ} (hz : x^2+y^2 ≤ 1)
    (hlo : 1/2 ≤ r) (hhi : r ≤ 1) :
    (1-x)^2+y^2 ≤ 2*((1-r*x)^2+(r*y)^2) := by
  have hr : 0 ≤ r := by linarith
  have hrz : r*(x^2+y^2) ≤ r := by
    simpa using mul_le_mul_of_nonneg_left hz hr
  have hprod := mul_nonneg (sub_nonneg.mpr hhi)
    (sub_nonneg.mpr (le_trans hrz hhi))
  have hs : 0 ≤ (1-x)^2+y^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hweight := mul_nonneg (sub_nonneg.mpr hlo) hs
  nlinarith

end PolynomialCyclicity
