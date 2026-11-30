import Mathlib

/-! # MATH-10416 — Legendre's conjecture: loophole-free statement (spec audit)

Self-contained (Mathlib only). Matches `FormalConjectures/Wikipedia/LegendreConjecture.lean`
(google-deepmind/formal-conjectures). Only `LegendreConjecture` itself is open. -/

namespace UnsolvedScience.MATH10416

/-- The open statement: a prime strictly between `n²` and `(n+1)²` for every `n ≥ 1`. -/
def LegendreConjecture : Prop :=
  ∀ n ≥ 1, ∃ p, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- Loophole guard: dropping `n ≥ 1` gives a statement that is false at `n = 0`, so a
"disproof" of that variant is not a disproof of Legendre's conjecture. -/
theorem without_positivity_is_false :
    ¬ ∀ n : ℕ, ∃ p, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  intro h
  obtain ⟨p, hp, h1, h2⟩ := h 0
  have := hp.two_le
  norm_num at h2
  omega

/-- Open vs closed interval is immaterial: no square is prime, so the endpoints never matter. -/
theorem sq_not_prime (n : ℕ) : ¬ (n ^ 2).Prime := Nat.Prime.not_prime_pow le_rfl

/-- Loophole guard: finite checks only certify bounded instances such as these. -/
theorem first_instances :
    (∃ p, p.Prime ∧ 1 < p ∧ p < 4) ∧ (∃ p, p.Prime ∧ 4 < p ∧ p < 9) ∧
      (∃ p, p.Prime ∧ 9 < p ∧ p < 16) :=
  ⟨⟨2, by norm_num, by norm_num, by norm_num⟩, ⟨5, by norm_num, by norm_num, by norm_num⟩,
    ⟨11, by norm_num, by norm_num, by norm_num⟩⟩

end UnsolvedScience.MATH10416
