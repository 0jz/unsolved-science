import Mathlib

namespace PalindromicPrimeBases

theorem own_base_digits (n : ℕ) (hn : 2 ≤ n) : Nat.digits n n = [0, 1] := by
  have h := Nat.digits_add n hn 0 1 (by omega) (Or.inr (by decide))
  simpa only [Nat.zero_add, Nat.mul_one, Nat.digits_of_lt n 1 (by decide) (by omega)] using h

theorem no_universal_base {n : ℕ} (hn : 2 ≤ n) :
    ¬ (∀ b ≥ 2, (Nat.digits b n).reverse = Nat.digits b n) := by
  intro h
  have hw := h n hn
  rw [own_base_digits n hn] at hw
  contradiction

theorem single_digit {n b : ℕ} (hn : n ≠ 0) (h : n < b) :
    Nat.digits b n = [n] := Nat.digits_of_lt b n hn h

theorem two_equal_digits {p d b : ℕ} (hp : p.Prime) (hb : 2 ≤ b)
    (h : p = d + b*d) : p = b+1 ∧ d = 1 := by
  have fac : p = (b+1)*d := by rw [h]; ring
  have he := (hp.eq_one_or_self_of_dvd (b+1) ⟨d,fac⟩).resolve_left (by omega)
  constructor
  · exact he.symm
  · have : (b+1)*d = (b+1)*1 := by rw [← fac, he]; simp
    exact Nat.eq_of_mul_eq_mul_left (by omega) this

end PalindromicPrimeBases
