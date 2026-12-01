import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic

namespace Catalog10401
open Finset

/-- The difference from -1, divided by the modulus, has denominator coprime to the modulus, hence is integral
at every prime dividing the modulus. -/
def Holds (n : ℕ) : Prop :=
  (bernoulli (n - 1) + 1 / (n : ℚ)).den.Coprime n

def Corrected : Prop := ∀ n : ℕ, 2 ≤ n → (n.Prime ↔ Holds n)

theorem literal_false : ¬ ∀ n : ℕ, 0 < n → (n.Prime ↔ Holds n) := by
  intro h
  exact Nat.not_prime_one ((h 1 (by decide)).2 (by simp [Holds]))

theorem two_conventions :
    (2 : ℚ) * bernoulli 1 + 1 = 0 ∧
    (2 : ℚ) * bernoulli' 1 + 1 = 2 := by
  norm_num [bernoulli_one, bernoulli'_one]

def primesFor (m : ℕ) := (range (m + 2)).filter (fun q => q.Prime ∧ q - 1 ∣ m)

def correction (m : ℕ) : ℚ := ∑ q ∈ primesFor m, 1 / (q : ℚ)

/-- Removing an integer leaves a reduced denominator unchanged. -/
theorem even_index_test {n k : ℕ} (hk : n - 1 = 2*k) :
    Holds n ↔ ((1 / (n : ℚ)) - correction (n-1)).den.Coprime n := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  change (z : ℚ) = bernoulli (2*k) + correction (2*k) at hz
  unfold Holds
  rw [hk, show bernoulli (2*k) + 1 / (n : ℚ) =
    (1 / (n : ℚ) - correction (2*k)) + z by rw [hz]; ring]
  simp

theorem prime_direction {p : ℕ} (hp : p.Prime) : Holds p := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · norm_num [Holds, bernoulli_one]
  obtain ⟨k, hk⟩ := (Nat.odd_iff.mpr hodd)
  have he : p - 1 = 2*k := by omega
  apply (even_index_test he).2
  have hmem : p ∈ primesFor (p-1) := by
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, dvd_refl _⟩
  unfold correction
  rw [← sum_erase_add _ _ hmem]
  rw [show (1 / (p : ℚ)) - ((∑ q ∈ (primesFor (p-1)).erase p, 1 / (q : ℚ)) + 1 / p) =
    -(∑ q ∈ (primesFor (p-1)).erase p, 1 / (q : ℚ)) by ring, Rat.neg_den]
  apply Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _)
  apply Nat.Coprime.prod_left
  intro q hq
  obtain ⟨hne, h⟩ := mem_erase.mp hq
  have hprime := (mem_filter.mp h).2.1
  simpa [hprime.ne_zero] using (Nat.coprime_primes hprime hp).mpr hne

theorem even_excluded {n : ℕ} (hn : 2 < n) (he : Even n) : ¬ Holds n := by
  obtain ⟨k, hk⟩ := he
  have ho : Odd (n-1) := ⟨k-1, by omega⟩
  simp [Holds, bernoulli_eq_zero_of_odd ho (by omega), show n ≠ 0 by omega,
    show n ≠ 1 by omega]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem finite_test : ∀ i : Fin 129,
    2 ≤ i.val → Odd i.val → ((1 / (i.val : ℚ)) - correction (i.val-1)).den.Coprime i.val → i.val.Prime := by
  decide +kernel

theorem bounded {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 128) : n.Prime ↔ Holds n := by
  refine ⟨prime_direction, fun h => ?_⟩
  by_cases ht : n = 2
  · simpa [ht] using Nat.prime_two
  rcases Nat.even_or_odd n with he | ho
  · exact (even_excluded (by omega) he h).elim
  obtain ⟨k, hk⟩ := ho
  exact finite_test ⟨n, by omega⟩ lo ⟨k, hk⟩ ((even_index_test (n := n) (k := k) (by omega)).1 h)

theorem prime_power_sum {p : ℕ} (hp : p.Prime) :
    (∑ k ∈ Ico 1 p, (k : ZMod p) ^ (p-1)) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hf (k : ℕ) (hk : k ∈ Ico 1 p) : (k : ZMod p) ^ (p-1) = 1 := by
    obtain ⟨h1, h2⟩ := mem_Ico.mp hk
    apply ZMod.pow_card_sub_one_eq_one
    exact mt (ZMod.natCast_eq_zero_iff k p).mp (Nat.not_dvd_of_pos_of_lt h1 h2)
  rw [sum_congr rfl hf]
  simp [Nat.cast_sub hp.one_le]

end Catalog10401
