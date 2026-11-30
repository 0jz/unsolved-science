import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ShiftedFermat

/-- The exponent-minus-one convention, which forces coprimality of the base. -/
def FermatPseudoprime (n : ℕ) (a : ℤ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ a ^ (n - 1) ≡ 1 [ZMOD n]

private theorem mul_composite {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    1 < p * q ∧ ¬ (p * q).Prime := by
  exact ⟨by nlinarith, Nat.not_prime_mul (by omega) (by omega)⟩

private theorem pow_mod_one_of_even {m a : ℤ} {N : ℕ}
    (h : a ^ 2 ≡ 1 [ZMOD m]) (hN : Even N) : a ^ N ≡ 1 [ZMOD m] := by
  obtain ⟨s, hs⟩ := hN
  have htwo : N = 2 * s := by omega
  rw [htwo, pow_mul]
  simpa using h.pow s

private theorem first_binomial (x : ℤ) (N : ℕ) :
    (1 + x) ^ N ≡ 1 + (N : ℤ) * x [ZMOD x ^ 2] := by
  induction N with
  | zero => simp [Int.ModEq]
  | succ N ih =>
    rw [pow_succ (1 + x) N]
    have hmul := ih.mul (Int.ModEq.refl (1 + x))
    have hpoly : (1 + (N : ℤ) * x) * (1 + x) =
        (1 + ((N + 1 : ℕ) : ℤ) * x) + (N : ℤ) * x ^ 2 := by push_cast; ring
    rw [hpoly] at hmul
    have hzero : ((N : ℤ) * x ^ 2) ≡ 0 [ZMOD x ^ 2] :=
      Int.modEq_zero_iff_dvd.mpr ⟨N, by ring⟩
    have hshift := hzero.add_left (1 + ((N + 1 : ℕ) : ℤ) * x)
    rw [add_zero] at hshift
    exact hmul.trans hshift

private theorem cast_product_dvd_square {p q : ℕ} (hpq : p ∣ q) :
    ((p * q : ℕ) : ℤ) ∣ (q : ℤ) ^ 2 := by
  obtain ⟨a, ha⟩ := hpq
  refine ⟨a, ?_⟩
  push_cast
  have hi : (q : ℤ) = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
  rw [pow_two]
  calc
    (q : ℤ) * q = ((p : ℤ) * a) * q := by rw [← hi]
    _ = (p : ℤ) * q * a := by ring

theorem share_factor_obstruction {p q : ℕ} (hp : 1 < p) (hq : 0 < q) (hpq : p ∣ q) :
    ¬ ((q : ℤ) + 1) ^ (p * q - 1) ≡ 1 [ZMOD ((p * q : ℕ) : ℤ)] := by
  intro h
  have hd := cast_product_dvd_square hpq
  have hlin := (first_binomial (q : ℤ) (p * q - 1)).of_dvd hd
  rw [add_comm (1 : ℤ) (q : ℤ)] at hlin
  have hcancel : 1 + ((p * q - 1 : ℕ) : ℤ) * q ≡ 1 + 0 [ZMOD ((p * q : ℕ) : ℤ)] := by
    rw [add_zero]
    exact hlin.symm.trans h
  have hz := hcancel.add_left_cancel' 1
  have hz' : ((p * q - 1 : ℕ) : ℤ) * q ≡ 0 * (q : ℤ) [ZMOD (p : ℤ) * q] := by
    simpa using hz
  have hz'' : ((p * q - 1 : ℕ) : ℤ) ≡ 0 [ZMOD (p : ℤ)] :=
    Int.ModEq.mul_right_cancel' (by exact_mod_cast (Nat.ne_of_gt hq)) hz'
  have hdiv : p ∣ p * q - 1 := by
    exact_mod_cast Int.modEq_zero_iff_dvd.mp hz''
  have hpred : p * q - 1 + 1 = p * q := by
    have : 0 < p * q := Nat.mul_pos (by omega) hq
    omega
  have h1 : p ∣ 1 := by
    have hsub := Nat.dvd_sub (show p ∣ p * q from dvd_mul_right p q) hdiv
    have hs : p * q - (p * q - 1) = 1 := by omega
    rwa [hs] at hsub
  have hbad := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) h1
  omega

private theorem candidate_exponent (p k : ℕ) (hp : 0 < p) :
    p * (k * (p - 1) + 1) - 1 = (p - 1) * (p * k + 1) := by
  have h : p * (k * (p - 1) + 1) = (p - 1) * (p * k + 1) + 1 := by
    calc
      p * (k * (p - 1) + 1) = (p - 1) * (p * k) + p := by ring
      _ = (p - 1) * (p * k) + ((p - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      _ = (p - 1) * (p * k + 1) + 1 := by ring
  omega

private theorem prime_not_dvd_base {p q a : ℕ} (hp : p.Prime)
    (hn : 1 < p * q) (h : FermatPseudoprime (p * q) (a : ℤ)) : ¬p ∣ a := by
  intro hd
  have hcast : (((a ^ (p * q - 1) : ℕ) : ℤ)) ≡ ((1 : ℕ) : ℤ) [ZMOD ((p * q : ℕ) : ℤ)] := by
    simpa only [Nat.cast_pow, Nat.cast_one] using h.2.2
  have hmod := (Int.natCast_modEq_iff.mp hcast).of_mul_right q
  have hdiv : p ∣ a ^ (p * q - 1) := dvd_pow hd (by omega)
  exact hp.not_dvd_one ((hmod.dvd_iff (dvd_refl p)).mp hdiv)

private theorem neighboring_bases_mod_factor (q N : ℕ) (hq : 1 ≤ q) (hN : Even N) :
    ((q - 1) ^ N ≡ 1 [MOD q]) ∧ ((q + 1) ^ N ≡ 1 [MOD q]) := by
  have hqz : (q : ℤ) ≡ 0 [ZMOD (q : ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hminus : (q : ℤ) - 1 ≡ -1 [ZMOD (q : ℤ)] := by
    simpa only [zero_sub] using hqz.sub_right (1 : ℤ)
  have hminusN : ((q : ℤ) - 1) ^ N ≡ 1 [ZMOD (q : ℤ)] := by
    simpa only [hN.neg_pow (1 : ℤ), one_pow] using hminus.pow N
  have hplus : (q : ℤ) + 1 ≡ 1 [ZMOD (q : ℤ)] := by
    simpa only [zero_add] using hqz.add_right (1 : ℤ)
  have hplusN : ((q : ℤ) + 1) ^ N ≡ 1 [ZMOD (q : ℤ)] := by
    simpa only [one_pow] using hplus.pow N
  constructor
  · apply Int.natCast_modEq_iff.mp
    simpa only [Nat.cast_pow, Nat.cast_sub hq, Nat.cast_one] using hminusN
  · apply Int.natCast_modEq_iff.mp
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hplusN

/-- Exact simultaneous classification in terms of the candidate's factors and bases. -/
theorem simultaneous_iff (p k : ℕ) (hp : p.Prime) (hp3 : 3 < p) (hk : 1 < k)
    (q : ℕ) (hq : q = k * (p - 1) + 1) :
    (FermatPseudoprime (p * q) ((q - 1 : ℕ) : ℤ) ∧
      FermatPseudoprime (p * q) ((q + 1 : ℕ) : ℤ)) ↔
        (¬ p ∣ q) ∧ (¬ p ∣ q - 1) ∧ (¬ p ∣ q + 1) := by
  have hq1 : 1 < q := by
    have hmul : 0 < k * (p - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hcomposite := mul_composite (by omega : 1 < p) hq1
  have hN : p * q - 1 = (p - 1) * (p * k + 1) := hq ▸ candidate_exponent p k (by omega)
  constructor
  · intro ⟨hminus, hplus⟩
    refine ⟨?_, prime_not_dvd_base hp hcomposite.1 hminus, prime_not_dvd_base hp hcomposite.1 hplus⟩
    intro hd
    have h := share_factor_obstruction (by omega : 1 < p) (by omega : 0 < q) hd
    exact h (by simpa only [Nat.cast_add, Nat.cast_one] using hplus.2.2)
  · rintro ⟨hnq, hnminus, hnplus⟩
    have hc := hp.coprime_iff_not_dvd.mpr hnq
    have heven : Even (p * q - 1) := hN ▸ (hp.even_sub_one (by omega)).mul_right _
    have hlocal := neighboring_bases_mod_factor q (p * q - 1) (by omega) heven
    have make (a : ℕ) (hna : ¬p ∣ a) (haq : a ^ (p * q - 1) ≡ 1 [MOD q]) :
        FermatPseudoprime (p * q) (a : ℤ) := by
      have hap := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hna).symm
      have hap' : a ^ (p * q - 1) ≡ 1 [MOD p] := by
        rw [hN, pow_mul]
        simpa only [one_pow] using hap.pow (p * k + 1)
      have hcrt := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hap', haq⟩
      refine ⟨hcomposite.1, hcomposite.2, ?_⟩
      simpa only [Nat.cast_pow, Nat.cast_one] using Int.natCast_modEq_iff.mpr hcrt
    exact ⟨make (q - 1) hnminus hlocal.1, make (q + 1) hnplus hlocal.2⟩

private theorem candidate_plus_composite (p : ℕ) (hp : 1 < p) (hodd : Odd p) :
    FermatPseudoprime (p * (p + 2)) ((p : ℤ) + 1) := by
  have hmul := mul_composite hp (by omega : 1 < p + 2)
  refine ⟨hmul.1, hmul.2, pow_mod_one_of_even ?_ ?_⟩
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-1, ?_⟩
    push_cast
    ring
  · have hodd2 : Odd (p + 2) := hodd.add_even (by decide : Even (2 : ℕ))
    obtain ⟨d, hd⟩ := hodd.mul hodd2
    exact ⟨d, by omega⟩

/-- Conjecture 21 holds for every odd input greater than one, without primality. -/
theorem conjecture21_odd (p : ℕ) (hp : 1 < p) (hodd : Odd p) :
    ∃ k : ℕ, 0 < k ∧ FermatPseudoprime (p * (2 * p + 1) - 2 * k * p) ((p : ℤ) + 1) := by
  obtain ⟨k, hk⟩ := hodd
  refine ⟨k, by omega, ?_⟩
  have hm := congrArg (fun x : ℕ => p * x) hk
  have hproduct : p * (2 * p + 1) = p * (p + 2) + 2 * k * p := by
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at hm
    nlinarith
  rw [hproduct, Nat.add_sub_cancel]
  exact candidate_plus_composite p hp ⟨k, hk⟩

/-- The even input p=2 never passes the exponent-minus-one Fermat test. -/
theorem conjecture21_two : ∀ k : ℕ, ¬ FermatPseudoprime (2 * (2 * 2 + 1) - 2 * k * 2) 3 := by
  intro k h
  by_cases hk : k = 0 ∨ k = 1 ∨ k = 2
  · rcases hk with rfl | rfl | rfl
    · exact (by decide : ¬ ((3 : ℤ) ^ (10 - 1 : ℕ) ≡ 1 [ZMOD 10])) h.2.2
    · exact (by decide : ¬ ((3 : ℤ) ^ (6 - 1 : ℕ) ≡ 1 [ZMOD 6])) h.2.2
    · exact h.2.1 Nat.prime_two
  · have hz : 2 * (2 * 2 + 1) - 2 * k * 2 = 0 := by omega
    rw [hz] at h
    exact (by decide : ¬ 1 < (0 : ℕ)) h.1

/-- Every admissible input in Conjecture 22 works, without requiring 2p−1 prime. -/
theorem conjecture22 (p : ℕ) (hp : 3 < p) (hodd : Odd p) :
    ∃ k : ℕ, 0 < k ∧ FermatPseudoprime (p * (2 * p - 1) - 2 * k * p) ((p : ℤ) - 1) := by
  obtain ⟨d, hd⟩ := hodd
  refine ⟨d + 1, by omega, ?_⟩
  have hsum : 2 * p - 1 = p - 2 + 2 * (d + 1) := by omega
  have hproduct : p * (2 * p - 1) = p * (p - 2) + 2 * (d + 1) * p := by
    rw [hsum, Nat.mul_add]
    ring
  rw [hproduct, Nat.add_sub_cancel]
  have hmul := mul_composite (by omega : 1 < p) (by omega : 1 < p - 2)
  refine ⟨hmul.1, hmul.2, pow_mod_one_of_even ?_ ?_⟩
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-1, ?_⟩
    push_cast [Nat.cast_sub (by omega : 2 ≤ p)]
    ring
  · have hoddp : Odd p := ⟨d, hd⟩
    have hoddq : Odd (p - 2) := ⟨d - 1, by omega⟩
    obtain ⟨s, hs⟩ := hoddp.mul hoddq
    exact ⟨s, by omega⟩

/-- One displayed example fails the exponent-minus-one Fermat test. -/
theorem example_45_not_base_10 : ¬ FermatPseudoprime 45 10 := by
  intro h
  have hm : (10 : ℤ) ^ (45 - 1 : ℕ) % 45 ≠ 1 % 45 := by decide
  exact hm h.2.2

/-- The pair p=5, q=3 fails the exponent-minus-one Fermat test. -/
theorem example_15_not_base_6 : ¬ FermatPseudoprime 15 6 := by
  intro h
  have hm : (6 : ℤ) ^ (15 - 1 : ℕ) % 15 ≠ 1 % 15 := by decide
  exact hm h.2.2

/-- Conjecture 23 has exactly one exceptional prime pair, p=5 and q=3. -/
theorem conjecture23_iff (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hrel : q ^ 2 + 1 = 2 * p) :
    FermatPseudoprime (p * q) ((p : ℤ) + 1) ↔ q ≠ 3 := by
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    norm_num at hrel
    omega
  have hpq : p ≠ q := by
    intro he
    subst p
    nlinarith
  have hcomposite := mul_composite hp1 hq1
  constructor
  · intro h hq3
    subst q
    norm_num at hrel
    have hp5 : p = 5 := by omega
    subst p
    exact example_15_not_base_6 h
  · intro hq3
    have hqbase : ¬q ∣ p + 1 := by
      intro hd
      have h2 : q ∣ 2 * (p + 1) := dvd_mul_of_dvd_right hd 2
      have hsum : 2 * (p + 1) = q ^ 2 + 3 := by omega
      rw [hsum] at h2
      have hsub := Nat.dvd_sub h2 (dvd_pow (dvd_refl q) (by decide : (2 : ℕ) ≠ 0))
      rw [Nat.add_sub_cancel_left] at hsub
      exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hsub)
    obtain ⟨d, hd⟩ := hq.odd_of_ne_two hq2
    have hhalf : p - 1 = (q - 1) * (d + 1) := by
      have hqeq : q = 2 * d + 1 := by omega
      have hqpred : q - 1 = 2 * d := by omega
      have hsum : q ^ 2 + 1 = 2 * ((q - 1) * (d + 1)) + 2 := by
        rw [hqpred, hqeq]
        ring
      omega
    have hN : p * q - 1 = (q - 1) * (d + 1 + p) := by
      have hqeq : q = q - 1 + 1 := by omega
      have hsplit : p * q = ((p - 1) + p * (q - 1)) + 1 := by
        calc
          p * q = p * (q - 1 + 1) := congrArg (p * ·) hqeq
          _ = p + p * (q - 1) := by ring
          _ = (p - 1 + 1) + p * (q - 1) :=
            congrArg (· + p * (q - 1)) (by omega)
          _ = ((p - 1) + p * (q - 1)) + 1 := by ring
      rw [hhalf] at hsplit
      have hfactor :
          (q - 1) * (d + 1) + p * (q - 1) = (q - 1) * (d + 1 + p) := by ring
      rw [hfactor] at hsplit
      omega
    have hpmod : p + 1 ≡ 1 [MOD p] := by
      simpa only [Nat.mul_one] using (Nat.ModEq.modulus_mul_add (m := p) (a := 1) (b := 1))
    have hpmodN : (p + 1) ^ (p * q - 1) ≡ 1 [MOD p] := by
      simpa only [one_pow] using hpmod.pow (p * q - 1)
    have hqmodN : (p + 1) ^ (p * q - 1) ≡ 1 [MOD q] := by
      have h := Nat.ModEq.pow_card_sub_one_eq_one hq (hq.coprime_iff_not_dvd.mpr hqbase).symm
      rw [hN, pow_mul]
      simpa only [one_pow] using h.pow (d + 1 + p)
    have hc := hp.coprime_iff_not_dvd.mpr
      (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
    have hcrt := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hpmodN, hqmodN⟩
    refine ⟨hcomposite.1, hcomposite.2, ?_⟩
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using Int.natCast_modEq_iff.mpr hcrt

/-- Exact range of Conjecture 21 for prime p. -/
theorem conjecture21_iff (p : ℕ) (hp : p.Prime) :
    (∃ k : ℕ, 0 < k ∧ FermatPseudoprime (p * (2 * p + 1) - 2 * k * p) ((p : ℤ) + 1)) ↔
      p ≠ 2 := by
  constructor
  · rintro ⟨k, _, h⟩ he
    subst p
    exact conjecture21_two k h
  · intro h
    exact conjecture21_odd p hp.one_lt (hp.odd_of_ne_two h)

/-- Both adjacent bases work in Conjecture 24 exactly outside residues 0, 1 and 2. -/
theorem conjecture24_iff (p k : ℕ) (hp : p.Prime) (hp3 : 3 < p) (hk : 1 < k) :
    let q := k * (p - 1) + 1
    (FermatPseudoprime (p * q) ((q - 1 : ℕ) : ℤ) ∧
      FermatPseudoprime (p * q) ((q + 1 : ℕ) : ℤ)) ↔
        k % p ≠ 0 ∧ k % p ≠ 1 ∧ k % p ≠ 2 := by
  dsimp only
  set q := k * (p - 1) + 1 with hq
  rw [simultaneous_iff p k hp hp3 hk q hq]
  have hq1 : 1 ≤ q := by rw [hq]; omega
  have hzq : (q : ZMod p) = 1 - (k : ZMod p) := by
    rw [hq, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_one, ZMod.natCast_self]
    ring
  have hres (j : ℕ) (hj : j < p) : (k : ZMod p) = (j : ZMod p) ↔ k % p = j := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hj]
  have h0 : p ∣ q - 1 ↔ k % p = 0 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq1, hzq, Nat.cast_one]
    have hcalc : 1 - (k : ZMod p) - 1 = -(k : ZMod p) := by ring
    rw [hcalc, neg_eq_zero]
    simpa only [Nat.cast_zero] using (hres 0 (by omega))
  have h1 : p ∣ q ↔ k % p = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, hzq, sub_eq_zero, eq_comm]
    simpa only [Nat.cast_one] using (hres 1 (by omega))
  have h2 : p ∣ q + 1 ↔ k % p = 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hzq]
    have hcalc : 1 - (k : ZMod p) + 1 = 2 - (k : ZMod p) := by ring
    rw [hcalc, sub_eq_zero, eq_comm]
    exact hres 2 (by omega)
  rw [h0, h1, h2]
  tauto

/-- A prime-pair counterexample on the exponent-minus-one reading of Conjecture 23. -/
theorem conjecture23_false :
    ¬ ∀ p q : ℕ, p.Prime → q.Prime → q ^ 2 + 1 = 2 * p →
      FermatPseudoprime (p * q) ((p : ℤ) + 1) := by
  intro h
  exact example_15_not_base_6 (h 5 3 (by decide) (by decide) (by decide))

/-- The p=5, k=2 example refutes the exponent-minus-one reading of Conjecture 24. -/
theorem conjecture24_false :
    ¬ ∀ p k : ℕ, p.Prime → 3 < p → 1 < k →
      let q := k * (p - 1) + 1
      FermatPseudoprime (p * q) ((q - 1 : ℕ) : ℤ) ∧
        FermatPseudoprime (p * q) ((q + 1 : ℕ) : ℤ) := by
  intro h
  exact example_45_not_base_10 (h 5 2 (by decide) (by decide) (by decide)).2

/-- The unshifted Fermat congruence, which also permits noncoprime bases. -/
def WeakFermatPseudoprime (n : ℕ) (a : ℤ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ a ^ n ≡ a [ZMOD n]

theorem strong_implies_weak {n : ℕ} {a : ℤ} (h : FermatPseudoprime n a) :
    WeakFermatPseudoprime n a := by
  refine ⟨h.1, h.2.1, ?_⟩
  have hmul := h.2.2.mul_right a
  rw [one_mul] at hmul
  rw [← pow_succ] at hmul
  have hsucc : n - 1 + 1 = n := by have := h.1; omega
  rwa [hsucc] at hmul

/-- Both the odd-prime cases and the printed even-prime case of Conjecture 21. -/
theorem conjecture21_weak (p : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ WeakFermatPseudoprime (p * (2 * p + 1) - 2 * k * p) ((p : ℤ) + 1) := by
  by_cases he : p = 2
  · subst p
    exact ⟨1, by decide, ⟨by decide, by decide, by decide⟩⟩
  · obtain ⟨k, hk, h⟩ := conjecture21_iff p hp |>.mpr he
    exact ⟨k, hk, strong_implies_weak h⟩

theorem conjecture22_weak (p : ℕ) (hp : 3 < p) (hodd : Odd p) :
    ∃ k : ℕ, 0 < k ∧ WeakFermatPseudoprime (p * (2 * p - 1) - 2 * k * p) ((p : ℤ) - 1) := by
  obtain ⟨k, hk, h⟩ := conjecture22 p hp hodd
  exact ⟨k, hk, strong_implies_weak h⟩

theorem conjecture23_weak (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hrel : q ^ 2 + 1 = 2 * p) : WeakFermatPseudoprime (p * q) ((p : ℤ) + 1) := by
  by_cases he : q = 3
  · subst q
    have hp5 : p = 5 := by norm_num at hrel; omega
    subst p
    exact ⟨by decide, by decide, by decide⟩
  · exact strong_implies_weak ((conjecture23_iff p q hp hq hrel).mpr he)

private theorem share_factor_weak_obstruction {p q : ℕ} (hp : 1 < p) (hq : 0 < q) (hpq : p ∣ q) :
    ¬ ((q : ℤ) + 1) ^ (p * q) ≡ (q : ℤ) + 1 [ZMOD ((p * q : ℕ) : ℤ)] := by
  intro h
  have hd := cast_product_dvd_square hpq
  have hlin := (first_binomial (q : ℤ) (p * q)).of_dvd hd
  rw [add_comm (1 : ℤ) (q : ℤ)] at hlin
  have hzero : (((p * q : ℕ) : ℤ) * q) ≡ 0 [ZMOD ((p * q : ℕ) : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hplus : 1 + ((p * q : ℕ) : ℤ) * q ≡ 1 [ZMOD ((p * q : ℕ) : ℤ)] := by
    simpa only [add_zero] using hzero.add_left 1
  have hz : 1 + 0 ≡ 1 + (q : ℤ) [ZMOD ((p * q : ℕ) : ℤ)] := by
    rw [add_zero, add_comm (1 : ℤ) (q : ℤ)]
    exact (hlin.trans hplus).symm.trans h
  have hz' := (hz.add_left_cancel' 1).symm
  have hdiv : p * q ∣ q := Int.ofNat_dvd.mp (Int.modEq_zero_iff_dvd.mp hz')
  have hle := Nat.le_of_dvd hq hdiv
  nlinarith

private theorem weak_mod_prime {a p N : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hdiv : p - 1 ∣ N - 1) : a ^ N ≡ a [MOD p] := by
  by_cases hd : p ∣ a
  · have hz : a ≡ 0 [MOD p] := hd.modEq_zero_nat
    have hz' : a ^ N ≡ 0 [MOD p] := by
      simpa only [zero_pow (Nat.ne_of_gt hN)] using hz.pow N
    exact hz'.trans hz.symm
  · have hcop := (hp.coprime_iff_not_dvd.mpr hd).symm
    obtain ⟨d, hd'⟩ := hdiv
    have h := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    have hpow : a ^ (N - 1) ≡ 1 [MOD p] := by
      rw [hd', pow_mul]
      simpa only [one_pow] using h.pow d
    have hc := hpow.mul_right a
    rw [one_mul, ← pow_succ] at hc
    have hsucc : N - 1 + 1 = N := by omega
    rwa [hsucc] at hc

/-- For the unshifted Fermat congruence both adjacent bases work exactly when
the extra factor is coprime to the prime factor. -/
theorem simultaneous_weak_iff (p k : ℕ) (hp : p.Prime) (hp3 : 3 < p) (hk : 1 < k)
    (q : ℕ) (hq : q = k * (p - 1) + 1) :
    (WeakFermatPseudoprime (p * q) ((q - 1 : ℕ) : ℤ) ∧
      WeakFermatPseudoprime (p * q) ((q + 1 : ℕ) : ℤ)) ↔ ¬ p ∣ q := by
  have hq1 : 1 < q := by
    have hm : 0 < k * (p - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hcomp := mul_composite (by omega : 1 < p) hq1
  have hN : p * q - 1 = (p - 1) * (p * k + 1) := hq ▸ candidate_exponent p k (by omega)
  constructor
  · intro h hd
    exact share_factor_weak_obstruction (by omega : 1 < p) (by omega : 0 < q) hd
      (by simpa only [Nat.cast_add, Nat.cast_one] using h.2.2.2)
  · intro hd
    have hc := hp.coprime_iff_not_dvd.mpr hd
    have heven : Even (p * q - 1) := hN ▸ (hp.even_sub_one (by omega)).mul_right _
    have hl := neighboring_bases_mod_factor q (p * q - 1) (by omega) heven
    have make (a : ℕ) (ha : a ^ (p * q - 1) ≡ 1 [MOD q]) :
        WeakFermatPseudoprime (p * q) (a : ℤ) := by
      have hloc := ha.mul_right a
      rw [one_mul, ← pow_succ] at hloc
      have hsucc : p * q - 1 + 1 = p * q := by have := hcomp.1; omega
      rw [hsucc] at hloc
      have hpmod := weak_mod_prime (a := a) hp (by have := hcomp.1; omega)
        (show p - 1 ∣ p * q - 1 from hN ▸ dvd_mul_right _ _)
      have hcrt := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hpmod, hloc⟩
      exact ⟨hcomp.1, hcomp.2, by simpa only [Nat.cast_pow] using Int.natCast_modEq_iff.mpr hcrt⟩
    exact ⟨make (q - 1) hl.1, make (q + 1) hl.2⟩

theorem conjecture24_weak_iff (p k : ℕ) (hp : p.Prime) (hp3 : 3 < p) (hk : 1 < k) :
    let q := k * (p - 1) + 1
    (WeakFermatPseudoprime (p * q) ((q - 1 : ℕ) : ℤ) ∧
      WeakFermatPseudoprime (p * q) ((q + 1 : ℕ) : ℤ)) ↔ k % p ≠ 1 := by
  dsimp only
  set q := k * (p - 1) + 1 with hq
  rw [simultaneous_weak_iff p k hp hp3 hk q hq]
  have hzq : (q : ZMod p) = 1 - (k : ZMod p) := by
    rw [hq, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_one, ZMod.natCast_self]
    ring
  have hres : (k : ZMod p) = 1 ↔ k % p = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < p)]
  rw [← ZMod.natCast_eq_zero_iff, hzq, sub_eq_zero, eq_comm, hres]

theorem conjecture24_weak_false :
    ¬ ∀ p k : ℕ, p.Prime → 3 < p → 1 < k →
      let q := k * (p - 1) + 1
      WeakFermatPseudoprime (p * q) ((q - 1 : ℕ) : ℤ) ∧
        WeakFermatPseudoprime (p * q) ((q + 1 : ℕ) : ℤ) := by
  intro h
  have hb := (conjecture24_weak_iff 5 6 (by decide) (by decide) (by decide)).mp
    (h 5 6 (by decide) (by decide) (by decide))
  exact hb (by decide)

/-- Examples that distinguish the two readings of the author's terminology. -/
theorem source_examples_distinguish :
    WeakFermatPseudoprime 21 6 ∧ ¬ FermatPseudoprime 21 6 ∧
    WeakFermatPseudoprime 45 10 ∧ ¬ FermatPseudoprime 45 10 ∧
    WeakFermatPseudoprime 91 14 ∧ ¬ FermatPseudoprime 91 14 := by
  exact ⟨⟨by decide, by decide, by decide⟩,
    fun h => (by decide : ¬ ((6 : ℤ) ^ (21 - 1 : ℕ) ≡ 1 [ZMOD 21])) h.2.2,
    ⟨by decide, by decide, by decide⟩, example_45_not_base_10,
    ⟨by decide, by decide, by decide⟩,
    fun h => (by decide : ¬ ((14 : ℤ) ^ (91 - 1 : ℕ) ≡ 1 [ZMOD 91])) h.2.2⟩

end ShiftedFermat
