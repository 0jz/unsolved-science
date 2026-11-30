import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace GridMinimax

/-- The frequency constraints at the interior grid sizes and the shared
endpoint frequency force this finite minimax lower bound. -/
theorem lower_certificate {ι : Type*} (S : Finset ι) (p w : ι → ℝ)
    (left right endpoint t : ℝ)
    (total : (∑ i ∈ S, p i) + (left + right) = 1)
    (interior : ∀ i ∈ S, p i ≤ t * w i)
    (paired : left + right ≤ t * endpoint) :
    1 ≤ t * ((∑ i ∈ S, w i) + endpoint) := by
  have h := Finset.sum_le_sum interior
  rw [← Finset.mul_sum] at h
  rw [← total, mul_add]
  exact add_le_add h paired

/-- The high-frequency complementary divisors have total square-reciprocal
weight at most one, for every finite set of distinct integers ≥ 2. -/
theorem consecutive_tail (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ)+2)^2) ≤
      1 - 1 / ((n : ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 0 < (n : ℝ)+1 := by positivity
    have h' : 0 < (n : ℝ)+2 := by positivity
    have step : (1 : ℝ)/((n : ℝ)+2)^2 ≤ 1/((n : ℝ)+1) - 1/((n : ℝ)+2) := by
      field_simp [ne_of_gt h, ne_of_gt h']
      <;> nlinarith
    rw [Finset.sum_range_succ, Nat.cast_succ, show (n : ℝ)+1+1 = (n : ℝ)+2 by ring]
    linarith

theorem sparse_tail (n : ℕ) (a : ℕ → ℝ)
    (bound : ∀ k ∈ Finset.range n, a k ≤ 1 / ((k : ℝ)+2)^2) :
    (∑ k ∈ Finset.range n, a k) ≤ 1 := by
  have h := le_trans (Finset.sum_le_sum bound) (consecutive_tail n)
  have hpos : 0 ≤ (1 : ℝ)/((n : ℝ)+1) := by positivity
  linarith

end GridMinimax
