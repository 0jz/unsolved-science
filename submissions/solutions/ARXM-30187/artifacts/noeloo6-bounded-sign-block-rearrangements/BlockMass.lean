import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace BlockMass

/-- A cumulative mass array brackets a target below its last entry. Choosing
the last such bracket gives the ordered prefix in the straightening proof. -/
theorem prefix_bracket (s : ℕ → ℝ) (x : ℝ) (h0 : s 0 ≤ x) (n : ℕ)
    (hn : x < s n) : ∃ j < n, s j ≤ x ∧ x < s (j+1) := by
  induction n with
  | zero => exact False.elim ((not_lt_of_ge h0) hn)
  | succ n ih =>
    by_cases h : x < s n
    · obtain ⟨j, hj, hlow, hhigh⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, hlow, hhigh⟩
    · exact ⟨n, Nat.lt_succ_self n, le_of_not_gt h, hn⟩

/-- Signed rounding errors for the two ordered prefixes. -/
theorem straightening_error (p n orderedP orderedN ep en : ℝ)
    (hp : orderedP ≤ p) (hn : orderedN ≤ n)
    (hp' : p - orderedP ≤ ep) (hn' : n - orderedN ≤ en) :
    -ep ≤ (orderedP - orderedN) - (p - n) ∧
      (orderedP - orderedN) - (p - n) ≤ en := by
  constructor <;> linarith

/-- At every intermediate transfer, the outstanding mass above the base
sum is between the packet bounds up to a single rounding increment. -/
theorem packet_transfer (a b target err u added mesh : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ha : target ≤ a) (ha' : a ≤ target + err)
    (hb : target ≤ b) (hb' : b ≤ target + err)
    (hround : u*b - mesh ≤ added) (hfloor : added ≤ u*b) :
    target - mesh ≤ (1-u)*a + added ∧
      (1-u)*a + added ≤ target + err := by
  have hv : 0 ≤ 1-u := by linarith
  have loA := mul_le_mul_of_nonneg_left ha hv
  have loB := mul_le_mul_of_nonneg_left hb hu
  have hiA := mul_le_mul_of_nonneg_left ha' hv
  have hiB := mul_le_mul_of_nonneg_left hb' hu
  constructor <;> linarith

end BlockMass
