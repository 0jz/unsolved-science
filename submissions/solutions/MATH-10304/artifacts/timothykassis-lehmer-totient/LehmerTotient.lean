import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

namespace TotientAudit

theorem unit_witness :
    Nat.totient 1 = 1 ∧ Nat.totient 1 ∣ 1 - 1 ∧ ¬ Nat.Prime 1 := by decide

theorem literal_false :
    ¬ (∀ n : ℕ, 0 < n → n.totient ∣ n - 1 → n.Prime) := by
  intro h
  exact unit_witness.2.2 (h 1 (by decide) unit_witness.2.1)

theorem prime_case {n : ℕ} (h : n.Prime) : n.totient ∣ n - 1 := by
  rw [Nat.totient_prime h]

theorem corrected_forms :
    (∀ n : ℕ, 2 ≤ n → (n.totient ∣ n - 1 ↔ n.Prime)) ↔
      ¬ ∃ n : ℕ, 2 ≤ n ∧ ¬ n.Prime ∧ n.totient ∣ n - 1 := by
  constructor
  · rintro h ⟨n, hn, hc, hd⟩
    exact hc ((h n hn).mp hd)
  · intro h n hn
    exact ⟨fun hd => by by_contra hc; exact h ⟨n, hn, hc, hd⟩, prime_case⟩

theorem composite_constraints {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime)
    (hd : n.totient ∣ n - 1) :
    Odd n ∧ Squarefree n ∧ 3 ≤ n.primeFactors.card := by
  have hgt : 2 < n := by
    have : n ≠ 2 := fun e => hc (e ▸ Nat.prime_two)
    omega
  have oddN : Odd n := by
    have h := dvd_trans (even_iff_two_dvd.mp (Nat.totient_even hgt)) hd
    exact ⟨(n-1)/2, by omega⟩
  have sf : Squarefree n := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hs => ?_
    have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hs
    have ht := Nat.totient_dvd_of_dvd hs
    rw [← pow_two, show 2 = 1 + 1 by rfl, Nat.totient_prime_pow_succ hp, pow_one] at ht
    have hprev := dvd_trans (dvd_mul_right p (p-1)) (dvd_trans ht hd)
    have hone := Nat.dvd_sub hpn hprev
    rw [show n - (n - 1) = 1 by omega] at hone
    exact hp.not_dvd_one hone
  refine ⟨oddN, sf, ?_⟩
  have prodN := Nat.prod_primeFactors_of_squarefree sf
  by_contra h
  have casesN : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
      n.primeFactors.card = 2 := by omega
  rcases casesN with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0] at prodN
    simp at prodN
    omega
  · obtain ⟨p, e⟩ := Finset.card_eq_one.mp h1
    have hp := Nat.prime_of_mem_primeFactors (n := n) (p := p) (by simp [e])
    have ep : p = n := by simpa [e] using prodN
    exact hc (ep ▸ hp)
  · obtain ⟨p, q, hpq, hp, hq, rfl⟩ :=
      (Nat.squarefree_and_primeFactors_card_eq_two_iff n).mp ⟨sf, h2⟩
    have ht := Nat.totient_dvd_of_dvd (dvd_mul_left q p)
    rw [Nat.totient_prime hq] at ht
    have hsub := Nat.dvd_sub (dvd_trans ht hd) (dvd_mul_left (q-1) p)
    have eqn : p*q - 1 - p*(q-1) = p-1 := by
      rw [Nat.mul_sub, Nat.mul_one]
      have := Nat.le_mul_of_pos_right p hq.pos
      have := hp.pos
      omega
    rw [eqn] at hsub
    have hle := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hsub
    have hp2 := hp.two_le
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem below_105 {n : ℕ} (hn : 2 ≤ n) (hb : n < 105) :
    n.totient ∣ n - 1 ↔ n.Prime := by
  refine ⟨fun hd => ?_, prime_case⟩
  by_contra hc
  obtain ⟨ho, _, hcard⟩ := composite_constraints hn hc hd
  have small : n % 2 = 1 → n.primeFactors.card < 3 := by
    interval_cases n <;> simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] <;> decide
  exact (Nat.not_lt_of_ge hcard) (small (Nat.odd_iff.mp ho))

end TotientAudit
