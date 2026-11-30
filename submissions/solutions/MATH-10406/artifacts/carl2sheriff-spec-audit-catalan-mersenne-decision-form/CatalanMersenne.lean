import Mathlib

/-! # MATH-10406 — Catalan's Mersenne conjecture: loophole-free statement (spec audit)

Self-contained (Mathlib only). `c 0 = 2`, `c (n+1) = 2 ^ c n - 1`.
Proved here: `c 0, …, c 4` are prime (Lucas–Lehmer for `2¹²⁷ - 1`), and once some `c n`
is composite all later ones are, so the catalogue's "thus composite after some point" is a
theorem and the open question is exactly whether some `c n` with `n ≥ 5` is composite. -/

namespace UnsolvedScience.MATH10406

def c : ℕ → ℕ
  | 0 => 2
  | n + 1 => 2 ^ c n - 1

/-- Statement as catalogued: some Catalan–Mersenne number is composite. -/
def SomeComposite : Prop := ∃ n, ¬ (c n).Prime

/-- Catalan's original conjecture (the negation): all are prime. -/
def AllPrime : Prop := ∀ n, (c n).Prime

theorem allPrime_iff_not_someComposite : AllPrime ↔ ¬ SomeComposite := by
  simp [AllPrime, SomeComposite]

theorem two_le (n : ℕ) : 2 ≤ c n := by
  induction n with
  | zero => simp [c]
  | succ n ih =>
    have : 2 ^ 2 ≤ 2 ^ c n := Nat.pow_le_pow_right (by norm_num) ih
    simp only [c]
    omega

/-- A prime `c (n+1)` forces `c n` prime (Mersenne numbers with composite exponent are composite). -/
theorem prime_of_succ_prime {n : ℕ} (h : (c (n + 1)).Prime) : (c n).Prime := by
  have h1 : c n ≠ 1 := by have := two_le n; omega
  exact (Nat.prime_of_pow_sub_one_prime h1 h).2

/-- Composite propagates: the second half of the catalogued sentence is a theorem. -/
theorem composite_after {n : ℕ} (h : ¬ (c n).Prime) : ∀ m ≥ n, ¬ (c m).Prime := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact fun hp => ih (prime_of_succ_prime hp)

theorem c_four : c 4 = mersenne 127 := by norm_num [c, mersenne]

theorem first_five_prime : ∀ n ≤ 4, (c n).Prime := by
  intro n hn
  interval_cases n
  · norm_num [c]
  · norm_num [c]
  · norm_num [c]
  · norm_num [c]
  · rw [c_four]
    exact lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)

/-- The open question, exactly: is some `c n` with `n ≥ 5` composite?
A single certified prime factor `q` of `c 5 = 2^(2¹²⁷-1) - 1` with `1 < q < c 5` settles
`SomeComposite`; `AllPrime` needs a proof for every `n`. -/
theorem someComposite_iff : SomeComposite ↔ ∃ n ≥ 5, ¬ (c n).Prime := by
  constructor
  · rintro ⟨n, hn⟩
    by_cases h : 5 ≤ n
    · exact ⟨n, h, hn⟩
    · exact absurd (first_five_prime n (by omega)) hn
  · rintro ⟨n, -, hn⟩
    exact ⟨n, hn⟩

end UnsolvedScience.MATH10406
