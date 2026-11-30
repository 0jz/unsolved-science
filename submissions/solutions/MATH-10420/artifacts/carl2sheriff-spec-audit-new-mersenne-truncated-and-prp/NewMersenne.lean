import Mathlib

/-! # MATH-10420 — New Mersenne conjecture (Bateman–Selfridge–Wagstaff): loophole-free statement

Self-contained (Mathlib only). Aligned with `FormalConjectures/Wikipedia/Mersenne.lean`
(google-deepmind/formal-conjectures). Only `NewMersenneConjecture` itself is open. -/

namespace UnsolvedScience.MATH10420

/-- Condition 1: `p = 2^k ± 1` or `p = 4^k ± 3` for some `k` (truncated subtraction only
affects `p = 0`, which the oddness hypothesis excludes). -/
def IsSpecialForm (p : ℕ) : Prop :=
  ∃ k : ℕ, p = 2 ^ k + 1 ∨ p = 2 ^ k - 1 ∨ p = 4 ^ k + 3 ∨ p = 4 ^ k - 3

/-- Condition 3: `(2^p + 1)/3` is prime (a Wagstaff prime). -/
def WagstaffPrime (p : ℕ) : Prop := ((2 ^ p + 1) / 3).Prime

/-- "If two of the three conditions hold, so does the third." -/
def TwoImpliesThird (p : ℕ) : Prop :=
  ((mersenne p).Prime ∧ WagstaffPrime p → IsSpecialForm p) ∧
  ((mersenne p).Prime ∧ IsSpecialForm p → WagstaffPrime p) ∧
  (WagstaffPrime p ∧ IsSpecialForm p → (mersenne p).Prime)

/-- The open statement, for every ODD natural number `p`. -/
def NewMersenneConjecture : Prop := ∀ p : ℕ, Odd p → TwoImpliesThird p

/-- Loophole guard: without "odd" the statement is false at `p = 2`
(`2² - 1 = 3` is prime, `2 = 2⁰ + 1`, but `(2² + 1)/3 = 1` is not prime).
Refuting that variant does not refute the conjecture. -/
theorem fails_at_two : ¬ TwoImpliesThird 2 := by
  intro h
  have := h.2.1 ⟨by norm_num [mersenne], ⟨0, by norm_num⟩⟩
  norm_num [WagstaffPrime] at this

/-- Sanity instance: at `p = 3` all three conditions hold. -/
theorem holds_at_three : TwoImpliesThird 3 :=
  ⟨fun _ => ⟨1, by norm_num⟩, fun _ => by norm_num [WagstaffPrime],
    fun _ => by norm_num [mersenne]⟩

end UnsolvedScience.MATH10420
