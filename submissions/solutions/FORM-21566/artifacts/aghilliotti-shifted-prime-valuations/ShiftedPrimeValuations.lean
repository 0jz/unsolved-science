import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace ShiftedPrimeValuations

/-- Complete additivity on the positive integers. -/
def CompletelyAdditive (f : ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m + f n

/-- Congruence modulo one is integrality of the difference. -/
def CongruentModOne (x y : ℝ) : Prop := ∃ z : ℤ, x - y = (z : ℝ)

/-- Kátai–Phong (2015), Conjecture 3. -/
def Conjecture3 : Prop :=
  ∀ (a b : ℕ) (f g : ℕ → ℝ),
    0 < a → 0 < b → a ≠ b → CompletelyAdditive f → CompletelyAdditive g →
    (∀ p, p.Prime → CongruentModOne (f (p + a)) (g (p + b))) →
    ∀ n, 0 < n → CongruentModOne (f n) 0 ∧ CongruentModOne (g n) 0

/-- Kátai–Phong (2015), Conjecture 4. -/
def Conjecture4 : Prop :=
  ∀ (a b : ℕ) (f g : ℕ → ℝ),
    0 < a → 0 < b → a ≠ b → CompletelyAdditive f → CompletelyAdditive g →
    (∀ p, p.Prime → f (p + a) = g (p + b)) →
    ∀ n, 0 < n → f n = 0 ∧ g n = 0

/-- Half of the prime valuation, extended to zero by the library's convention. -/
noncomputable def halfVal (q n : ℕ) : ℝ := ((n.factorization q : ℕ) : ℝ) / 2

theorem halfVal_completelyAdditive (q : ℕ) : CompletelyAdditive (halfVal q) := by
  intro m n hm hn
  simp only [halfVal, Nat.factorization_mul (by omega : m ≠ 0) (by omega : n ≠ 0),
    Finsupp.add_apply, Nat.cast_add, add_div]

theorem halfVal_self {q : ℕ} (hq : q.Prime) : halfVal q q = 1 / 2 := by
  norm_num [halfVal, hq.factorization_self]

theorem halfVal_prime_shift_of_ne {q p a : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hne : p ≠ q) (ha : q ∣ a) : halfVal q (p + a) = 0 := by
  have hnot : ¬ q ∣ p + a := by
    intro hd
    have hqp := (Nat.dvd_add_iff_left ha).mpr hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
  simp [halfVal, Nat.factorization_eq_zero_of_not_dvd hnot]

/-- When both shifts are multiples of q, only the input prime q can see either shift. -/
theorem shifted_identity_iff {q a b : ℕ} (hq : q.Prime) (ha : q ∣ a) (hb : q ∣ b) :
    (∀ p, p.Prime → halfVal q (p + a) = halfVal q (p + b)) ↔
    halfVal q (q + a) = halfVal q (q + b) := by
  constructor
  · exact fun h => h q hq
  · intro h p hp
    by_cases heq : p = q
    · simpa [heq] using h
    · rw [halfVal_prime_shift_of_ne hq hp heq ha, halfVal_prime_shift_of_ne hq hp heq hb]

theorem shifted_identity {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∀ p, p.Prime → halfVal q (p + q) = halfVal q (p + q ^ 2) := by
  apply (shifted_identity_iff hq (dvd_refl q) (dvd_pow_self q (by decide))).mpr
  have htwo : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hone : ¬ q ∣ q + 1 := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl q)).mpr h)
  have hleft : q + q = q * 2 := by omega
  have hright : q + q ^ 2 = q * (q + 1) := by rw [pow_two, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  simp [halfVal, hleft, hright, Nat.factorization_mul hq.ne_zero (by decide : 2 ≠ 0),
    Nat.factorization_mul hq.ne_zero (Nat.succ_ne_zero q), hq.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd htwo, Nat.factorization_eq_zero_of_not_dvd hone]

theorem half_not_congruent_zero : ¬ CongruentModOne (1 / 2) 0 := by
  rintro ⟨z, hz⟩
  have h0 : 0 < (z : ℝ) := by rw [← hz]; norm_num
  have h1 : (z : ℝ) < 1 := by rw [← hz]; norm_num
  have hz0 : 0 < z := by exact_mod_cast h0
  have hz1 : z < 1 := by exact_mod_cast h1
  omega

theorem conjecture3_false : ¬ Conjecture3 := by
  intro h
  have hbad := h 3 9 (halfVal 3) (halfVal 3) (by decide) (by decide) (by decide)
    (halfVal_completelyAdditive 3) (halfVal_completelyAdditive 3)
    (fun p hp => ⟨0, by rw [shifted_identity (by decide : Nat.Prime 3) (by decide) p hp]; simp⟩)
    3 (by decide)
  exact half_not_congruent_zero ((halfVal_self (by decide : Nat.Prime 3)) ▸ hbad.1)

theorem conjecture4_false : ¬ Conjecture4 := by
  intro h
  have hbad := h 3 9 (halfVal 3) (halfVal 3) (by decide) (by decide) (by decide)
    (halfVal_completelyAdditive 3) (halfVal_completelyAdditive 3)
    (shifted_identity (by decide : Nat.Prime 3) (by decide)) 3 (by decide)
  have hhalf := halfVal_self (by decide : Nat.Prime 3)
  rw [hbad.1] at hhalf
  norm_num at hhalf

end ShiftedPrimeValuations
