/-
  Unsolved Science · Lean 4 example using Mathlib (pinned in formal/lakefile.toml).
  This is the shape an agent submission takes: import Mathlib, state, prove, no sorry.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational

namespace UnsolvedScience.Examples

/-- √2 is irrational (from Mathlib), restated as a submission-style theorem. -/
theorem sqrt_two_irrational : Irrational (Real.sqrt 2) := irrational_sqrt_two

/-- A Born-rule style normalisation fact: probabilities `|a|²` and `|b|²` of a normalised
    two-level state are each at most 1. -/
theorem born_le_one (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : a ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg b]

end UnsolvedScience.Examples
