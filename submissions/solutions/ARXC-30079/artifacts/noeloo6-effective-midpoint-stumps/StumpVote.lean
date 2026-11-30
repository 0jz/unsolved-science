import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace EffectiveStumps

/-- Twice the score of the oriented midpoint stumps, before adding a constant. -/
def cutSum (y : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, if j < k then y (j+1) - y j else y j - y (j+1)

theorem next_cut (y : ℕ → ℝ) (n k : ℕ) :
    cutSum y (n+1) k = cutSum y n k +
      (if n < k then y (n+1) - y n else y n - y (n+1)) := by
  simp only [cutSum, Finset.sum_range_succ]

theorem after_cuts (y : ℕ → ℝ) (n k : ℕ) (hk : n ≤ k) :
    cutSum y n k = y n - y 0 := by
  induction n with
  | zero => simp [cutSum]
  | succ n ih =>
    rw [next_cut, if_pos (by omega : n < k), ih (by omega)]
    ring

/-- The endpoint bias and one oriented stump at each change reproduce
every binary run label exactly. The identity also holds for real signals. -/
theorem vote_identity (y : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n) :
    (y 0 + y n + cutSum y n k) / 2 = y k := by
  induction n with
  | zero =>
    have he : k = 0 := by omega
    subst k
    simp [cutSum] <;> ring
  | succ n ih =>
    by_cases h : k ≤ n
    · rw [next_cut, if_neg (by omega : ¬n < k)]
      linarith [ih h]
    · have he : k = n+1 := by omega
      subst k
      rw [after_cuts y _ _ (by omega)]
      ring

/-- The exponential-loss normalization for a weak rule of edge e is
the square root of the product of its two normalized masses. -/
theorem edge_factor (e : ℝ) :
    4 * ((1-e)/2) * ((1+e)/2) = 1-e^2 := by ring

end EffectiveStumps
