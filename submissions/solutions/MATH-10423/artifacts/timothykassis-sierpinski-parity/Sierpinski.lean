import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic

namespace Cover10423

def Sierpinski (k : ℕ) : Prop :=
  0 < k ∧ Odd k ∧ ∀ n : ℕ, 1 ≤ n → ¬ Nat.Prime (k * 2^n + 1)

def cover : List ℕ := [3, 5, 7, 13, 19, 37, 73]

-- The certificate checks both the initial divisor and the period for that divisor.
private theorem certificate : ∀ r : Fin 36, ∃ p ∈ cover,
    2^36 ≡ 1 [MOD p] ∧ 78557 * 2^(r.val) + 1 ≡ 0 [MOD p] := by decide

theorem covering_divisor (n : ℕ) : ∃ p ∈ cover, p ∣ 78557 * 2^n + 1 := by
  obtain ⟨p, hp, period, base⟩ := certificate ⟨n % 36, Nat.mod_lt _ (by decide)⟩
  refine ⟨p, hp, Nat.modEq_zero_iff_dvd.mp (?_ : _ ≡ 0 [MOD p])⟩
  have shift := (period.pow (n / 36)).mul_right (2^(n % 36))
  simp only [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at shift
  exact ((shift.mul_left 78557).add_right 1).trans base

theorem all_composite (n : ℕ) : ¬ Nat.Prime (78557 * 2^n + 1) := by
  obtain ⟨p, hp, hd⟩ := covering_divisor n
  have bounds : ∀ p ∈ cover, 1 < p ∧ p ≤ 73 := by decide
  have := bounds p hp
  have : 0 < (2 : ℕ)^n := by positivity
  intro h
  rcases h.eq_one_or_self_of_dvd p hd with h | h <;> omega

theorem membership : Sierpinski 78557 :=
  ⟨by decide, ⟨39278, by decide⟩, fun n _ => all_composite n⟩

theorem even_example (n : ℕ) : ¬ Nat.Prime (157114 * 2^n + 1) := by
  have h := all_composite (n+1)
  rw [pow_succ] at h
  convert h using 2
  ring

theorem even_excluded : ¬ Sierpinski 157114 := by
  rintro ⟨_, ⟨a, ha⟩, _⟩
  omega

-- At exponent zero, k+1 is even. The exceptional odd coefficient 1
-- already has a prime at exponent one.
theorem exponent_conventions (k : ℕ) (hk : Odd k) :
    (∀ n : ℕ, 1 ≤ n → ¬ Nat.Prime (k * 2^n + 1)) ↔
      ∀ n : ℕ, ¬ Nat.Prime (k * 2^n + 1) := by
  refine ⟨?_, fun h n _ => h n⟩
  intro h n
  cases n with
  | succ m => exact h _ (by omega)
  | zero =>
    obtain ⟨a, ha⟩ := hk
    simp only [pow_zero, Nat.mul_one]
    have hd : 2 ∣ k+1 := ⟨a+1, by omega⟩
    intro prime
    have eq := prime.eq_one_or_self_of_dvd 2 hd
    have hk1 : k = 1 := by omega
    rw [hk1] at h
    exact h 1 (by decide) (by decide)

theorem small_prime_witness (k : ℕ) (hk : Odd k) (bound : k < 47) :
    ∃ n : ℕ, 1 ≤ n ∧ Nat.Prime (k * 2^n + 1) := by
  obtain ⟨a, rfl⟩ := hk
  have ha : a ≤ 22 := by omega
  interval_cases a
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨3, by decide, by norm_num⟩
  · exact ⟨6, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨8, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨1, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩
  · exact ⟨2, by decide, by norm_num⟩

def SierpinskiAny (k : ℕ) : Prop :=
  0 < k ∧ ∀ n : ℕ, 1 ≤ n → ¬ Nat.Prime (k * 2^n + 1)

theorem sixtyfivek_iff : SierpinskiAny 65536 ↔
    ∀ m : ℕ, 4 < m → ¬ Nat.Prime (2^(2^m) + 1) := by
  have shift (n : ℕ) : 65536 * 2^n = 2^(16+n) := by rw [pow_add]; rfl
  constructor
  · intro h m hm
    have hlt : 16 < 2^m := Nat.pow_lt_pow_right (by decide : 1 < 2) hm
    have hn := h.2 (2^m - 16) (by omega)
    rwa [shift, show 16 + (2^m - 16) = 2^m by omega] at hn
  · intro h
    refine ⟨by decide, ?_⟩
    intro n hn hp
    rw [shift] at hp
    obtain ⟨m, hm⟩ := Nat.pow_of_pow_add_prime (by decide) (by omega) hp
    have hlt : 4 < m := by
      by_contra! hle
      have bound : 2^m ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    exact h m hlt (hm ▸ hp)

theorem parity_free_min_tied (h : ∀ m : ℕ, 4 < m → ¬ Nat.Prime (2^(2^m) + 1)) :
    ∃ k < 78557, SierpinskiAny k :=
  ⟨65536, by decide, sixtyfivek_iff.mpr h⟩

theorem parity_free_min_requires_fermat_prime (h : ∀ k < 78557, ¬ SierpinskiAny k) :
    ∃ m > 4, Nat.Prime (2^(2^m) + 1) := by
  by_contra! noPrime
  obtain ⟨k, hk, hs⟩ := parity_free_min_tied noPrime
  exact h k hk hs

end Cover10423
