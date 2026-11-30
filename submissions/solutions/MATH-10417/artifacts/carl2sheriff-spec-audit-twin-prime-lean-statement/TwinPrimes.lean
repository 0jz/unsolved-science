import Mathlib

/-! # MATH-10417 — Twin prime conjecture: loophole-free statement (spec audit)

Self-contained (Mathlib only). Matches `FormalConjectures/Wikipedia/TwinPrimes.lean`
(google-deepmind/formal-conjectures). Only `TwinPrimeConjecture` itself is open; everything
proved below is a guard-rail for reviewers. -/

namespace UnsolvedScience.MATH10417

/-- The open statement: infinitely many primes `p` with `p + 2` prime. -/
def TwinPrimeConjecture : Prop :=
  {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite

/-- Equivalent "arbitrarily large" form. A submission must prove this for every `N`,
not for the `N` it happened to check. -/
theorem twinPrimeConjecture_iff :
    TwinPrimeConjecture ↔ ∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ (p + 2).Prime := by
  unfold TwinPrimeConjecture
  constructor
  · intro h N
    obtain ⟨p, hp, hNp⟩ := h.exists_gt N
    exact ⟨p, hNp.le, hp⟩
  · intro h
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨B, hB⟩
    obtain ⟨p, hpB, hp⟩ := h (B + 1)
    have := hB hp
    omega

/-- Loophole guard: any finite search only ever certifies statements of this bounded shape,
which are trivially true and say nothing about the conjecture. -/
theorem bounded_instance : ∀ N ≤ 1000, ∃ p ≥ N, p.Prime ∧ (p + 2).Prime :=
  fun _ hN => ⟨1019, by omega, by norm_num, by norm_num⟩

end UnsolvedScience.MATH10417
