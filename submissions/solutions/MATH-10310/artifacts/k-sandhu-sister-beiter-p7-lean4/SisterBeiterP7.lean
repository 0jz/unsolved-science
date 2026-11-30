import Mathlib

namespace SisterBeiter7

open Polynomial Finset

private lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]


-- ============================================================================
-- Section 1: Palindromicity of cyclotomic polynomials
-- ============================================================================

private lemma reverse_X_pow_sub_one (m : ℕ) (hm : 1 ≤ m) :
    ((X : ℤ[X]) ^ m - 1).reverse = -((X : ℤ[X]) ^ m - 1) := by
  have hdeg : ((X : ℤ[X]) ^ m - 1).natDegree = m := by
    have h1 : (1 : ℤ[X]).natDegree < ((X : ℤ[X]) ^ m).natDegree := by
      simp
      omega
    rw [natDegree_sub_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  ext k
  rw [coeff_reverse, hdeg, coeff_neg, coeff_sub, coeff_sub, coeff_X_pow, coeff_X_pow,
    coeff_one, coeff_one]
  by_cases hkm : k ≤ m
  · rw [revAt_le hkm]
    by_cases hk0 : k = 0
    · subst hk0; simp [show 0 ≠ m by omega, show m ≠ 0 by omega]
    · by_cases hkeq : k = m
      · subst hkeq; simp [show 0 ≠ k by omega, show k ≠ 0 by omega]
      · have h1 : m - k ≠ m := by omega
        have h2 : m - k ≠ 0 := by omega
        simp [hk0, hkeq, h1, h2]
  · have hlt : m < k := Nat.lt_of_not_le hkm
    rw [revAt_eq_self_of_lt hlt]
    have h1 : k ≠ m := by omega
    have h2 : k ≠ 0 := by omega
    simp [h1, h2]

private lemma reverse_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    ext k
    simp only [coeff_reverse, natDegree_one, coeff_one]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, revAt_eq_self_of_lt (Nat.pos_of_ne_zero hk)]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, reverse_mul_of_domain, ih]

private lemma reverse_cyclotomic (m : ℕ) (hm : 2 ≤ m) :
    (cyclotomic m ℤ).reverse = cyclotomic m ℤ := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hmpos : 0 < m := by omega
    have hprod := prod_cyclotomic_eq_X_pow_sub_one hmpos ℤ
    have hrev := congrArg Polynomial.reverse hprod
    rw [reverse_finset_prod, reverse_X_pow_sub_one m (by omega), ← hprod] at hrev
    have h1_mem : 1 ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd m, by omega⟩
    have hsplit : m.divisors = insert m m.properDivisors := by
      ext d
      simp only [Nat.mem_divisors, mem_insert, Nat.mem_properDivisors]
      constructor
      · rintro ⟨hd, _⟩
        rcases eq_or_lt_of_le (Nat.le_of_dvd hmpos hd) with hdm | hlt
        · left; exact hdm
        · right; exact ⟨hd, hlt⟩
      · rintro (hdm | ⟨hd, _⟩)
        · rw [hdm]; exact ⟨dvd_refl m, hmpos.ne'⟩
        · exact ⟨hd, hmpos.ne'⟩
    have hm_not : m ∉ m.properDivisors := by simp [Nat.mem_properDivisors]
    rw [hsplit, prod_insert hm_not, prod_insert hm_not] at hrev
    have hprop_eq : (∏ d ∈ m.properDivisors, (cyclotomic d ℤ).reverse) =
        -(∏ d ∈ m.properDivisors, cyclotomic d ℤ) := by
      rw [← mul_prod_erase _ _ h1_mem, ← mul_prod_erase _ _ h1_mem]
      have h1rev : (cyclotomic 1 ℤ).reverse = -(cyclotomic 1 ℤ) := by
        rw [cyclotomic_one]
        simpa using reverse_X_pow_sub_one 1 (le_refl 1)
      rw [h1rev, neg_mul]
      congr 2
      refine prod_congr rfl fun d hd => ?_
      have hd_ne1 : d ≠ 1 := (mem_erase.mp hd).1
      have hd_mem := Nat.mem_properDivisors.mp (mem_erase.mp hd).2
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_mem.1 hmpos
      exact ih d hd_mem.2 (by omega)
    rw [hprop_eq, mul_neg, neg_inj] at hrev
    have hne : (∏ d ∈ m.properDivisors, cyclotomic d ℤ) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro d _
      exact cyclotomic_ne_zero d ℤ
    exact mul_right_cancel₀ hne hrev

private lemma cyclotomic_coeff_symm (m : ℕ) (hm : 2 ≤ m) (i : ℕ) (hi : i ≤ m.totient) :
    (cyclotomic m ℤ).coeff (m.totient - i) = (cyclotomic m ℤ).coeff i := by
  have h1 := congrArg (fun P => P.coeff i) (reverse_cyclotomic m hm)
  rw [coeff_reverse, natDegree_cyclotomic, revAt_le hi] at h1
  exact h1

-- ============================================================================
-- Section 2: Explicit structure of binary cyclotomic polynomials Phi_{7*q}
-- ============================================================================

private lemma exists_uv (q : ℕ) (hq : q.Prime) (hq7 : 7 < q) :
    ∃ u v : ℕ, 1 ≤ u ∧ u < q ∧ 1 ≤ v ∧ v < 7 ∧ 7 * u + v * q = 7 * q + 1 := by
  have hcop : Nat.Coprime 7 q := by
    rw [Nat.coprime_comm]
    exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hq7)
  have : NeZero q := ⟨hq.ne_zero⟩
  let u : ℕ := ((7 : ZMod q)⁻¹).val
  have huq : u < q := ZMod.val_lt _
  have h7u_mod : (7 * u : ℕ) % q = 1 := by
    have hunit : IsUnit (7 : ZMod q) := (ZMod.isUnit_iff_coprime 7 q).mpr hcop
    have hmul : (7 : ZMod q) * (u : ZMod q) = 1 := by
      dsimp [u]
      rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hunit]
    have hcast : ((7 * u : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      push_cast; exact hmul
    have hme := (ZMod.natCast_eq_natCast_iff' (7 * u) 1 q).mp hcast
    rwa [Nat.mod_eq_of_lt hq.one_lt] at hme
  have hu1 : 1 ≤ u := by
    by_contra h
    have hu0 : u = 0 := by omega
    rw [hu0, mul_zero, Nat.zero_mod] at h7u_mod
    omega
  have hdiv : q ∣ (7 * u - 1) := by
    refine ⟨7 * u / q, ?_⟩
    have hdm := Nat.div_add_mod (7 * u) q
    rw [h7u_mod] at hdm
    omega
  obtain ⟨w, hw⟩ := hdiv
  have hw_pos : 1 ≤ w := by
    by_contra h
    have hw0 : w = 0 := by omega
    rw [hw0, mul_zero] at hw
    omega
  have hw_lt : w < 7 := by
    by_contra h
    have hw7 : 7 ≤ w := by omega
    have : 7 * q ≤ q * w := by nlinarith
    omega
  refine ⟨u, 7 - w, hu1, huq, by omega, by omega, ?_⟩
  have h7u : 7 * u = q * w + 1 := by omega
  zify [show w ≤ 7 by omega] at h7u ⊢
  linarith

private lemma geom_sum_mul_one_sub (m n : ℕ) :
    (∑ i ∈ Finset.range n, (X : ℤ[X]) ^ (i * m)) * (1 - X ^ m) = 1 - X ^ (n * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    rw [show (n + 1) * m = n * m + m by ring, pow_add]
    ring

private lemma Ico_sum_mul_one_sub (m a b : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (X : ℤ[X]) ^ (i * m)) * (1 - X ^ m) =
      X ^ (a * m) - X ^ (b * m) := by
  have hsplit := Finset.sum_range_add_sum_Ico (f := fun i => (X : ℤ[X]) ^ (i * m)) hab
  have h1 := congrArg (· * (1 - (X : ℤ[X]) ^ m)) hsplit
  rw [add_mul, geom_sum_mul_one_sub, geom_sum_mul_one_sub] at h1
  linear_combination h1

private lemma cyclotomic_prime_mul_one (p : ℕ) (hp : p.Prime) :
    cyclotomic p ℤ * cyclotomic 1 ℤ = X ^ p - 1 := by
  have hprod := prod_cyclotomic_eq_X_pow_sub_one hp.pos ℤ
  rw [hp.divisors, Finset.prod_pair hp.ne_one.symm] at hprod
  rwa [mul_comm] at hprod

private lemma cyclotomic_seven_mul_identity (q : ℕ) (hq : q.Prime) (hq7 : 7 < q) :
    cyclotomic (7 * q) ℤ * (1 - X ^ 7) * (1 - X ^ q) = (1 - X) * (1 - X ^ (7 * q)) := by
  have h7p : Nat.Prime 7 := by norm_num
  have hnotdvd : ¬ q ∣ 7 := Nat.not_dvd_of_pos_of_lt (by omega) hq7
  have hnotdvd1 : ¬ q ∣ 1 := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hexp7 : expand ℤ q (cyclotomic 7 ℤ) = cyclotomic (7 * q) ℤ * cyclotomic 7 ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul hq hnotdvd ℤ
  have hexp1 : expand ℤ q (cyclotomic 1 ℤ) = cyclotomic (1 * q) ℤ * cyclotomic 1 ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul hq hnotdvd1 ℤ
  rw [one_mul] at hexp1
  have hX7 : cyclotomic 7 ℤ * cyclotomic 1 ℤ = X ^ 7 - 1 :=
    cyclotomic_prime_mul_one 7 h7p
  have hXq : cyclotomic q ℤ * cyclotomic 1 ℤ = X ^ q - 1 :=
    cyclotomic_prime_mul_one q hq
  have hexpX7 : expand ℤ q ((X : ℤ[X]) ^ 7 - 1) = X ^ (7 * q) - 1 := by
    simp [← pow_mul, mul_comm]
  have hmain : X ^ (7 * q) - 1 =
      cyclotomic (7 * q) ℤ * cyclotomic 7 ℤ * (cyclotomic q ℤ * cyclotomic 1 ℤ) := by
    rw [← hexpX7, ← hX7, map_mul, hexp7, hexp1]
  have hkey : (X - 1) * (X ^ (7 * q) - 1) =
      cyclotomic (7 * q) ℤ * (X ^ 7 - 1) * (X ^ q - 1) := by
    rw [hmain, ← hX7, ← hXq, cyclotomic_one]
    ring
  calc cyclotomic (7 * q) ℤ * (1 - X ^ 7) * (1 - X ^ q)
      = cyclotomic (7 * q) ℤ * (X ^ 7 - 1) * (X ^ q - 1) := by ring
    _ = (X - 1) * (X ^ (7 * q) - 1) := hkey.symm
    _ = (1 - X) * (1 - X ^ (7 * q)) := by ring

private lemma cyclotomic_seven_mul_eq (q u v : ℕ) (hq : q.Prime) (hq7 : 7 < q)
    (hu1 : 1 ≤ u) (huq : u < q) (hv1 : 1 ≤ v) (hv7 : v < 7)
    (huv : 7 * u + v * q = 7 * q + 1) :
    cyclotomic (7 * q) ℤ =
      (∑ a ∈ Finset.range u, ∑ b ∈ Finset.range v, (X : ℤ[X]) ^ (7 * a + b * q)) -
      (∑ a ∈ Finset.Ico u q, ∑ b ∈ Finset.Ico v 7, (X : ℤ[X]) ^ (7 * a + b * q - 7 * q)) := by
  set P1 : ℤ[X] := ∑ a ∈ Finset.range u, ∑ b ∈ Finset.range v, (X : ℤ[X]) ^ (7 * a + b * q)
  set P2 : ℤ[X] := ∑ a ∈ Finset.Ico u q, ∑ b ∈ Finset.Ico v 7, (X : ℤ[X]) ^ (7 * a + b * q - 7 * q)
  have hP1 : P1 = (∑ a ∈ Finset.range u, (X : ℤ[X]) ^ (a * 7)) *
      (∑ b ∈ Finset.range v, (X : ℤ[X]) ^ (b * q)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← pow_add, mul_comm a 7]
  have hP1_mul : P1 * (1 - X ^ 7) * (1 - X ^ q) =
      (1 - X ^ (u * 7)) * (1 - X ^ (v * q)) := by
    rw [hP1]
    calc (∑ a ∈ range u, (X : ℤ[X]) ^ (a * 7)) * (∑ b ∈ range v, X ^ (b * q)) *
          (1 - X ^ 7) * (1 - X ^ q)
        = ((∑ a ∈ range u, (X : ℤ[X]) ^ (a * 7)) * (1 - X ^ 7)) *
          ((∑ b ∈ range v, (X : ℤ[X]) ^ (b * q)) * (1 - X ^ q)) := by ring
      _ = (1 - X ^ (u * 7)) * (1 - X ^ (v * q)) := by
          rw [geom_sum_mul_one_sub 7 u, geom_sum_mul_one_sub q v]
  have hP2_shift : (X : ℤ[X]) ^ (7 * q) * P2 =
      (∑ a ∈ Finset.Ico u q, (X : ℤ[X]) ^ (a * 7)) *
      (∑ b ∈ Finset.Ico v 7, (X : ℤ[X]) ^ (b * q)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hau : u ≤ a := (Finset.mem_Ico.mp ha).1
    have hbv : v ≤ b := (Finset.mem_Ico.mp hb).1
    have hge : 7 * q ≤ 7 * a + b * q := by nlinarith
    rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hge, mul_comm a 7]
  have hP2_mul_shift : (X : ℤ[X]) ^ (7 * q) * (P2 * (1 - X ^ 7) * (1 - X ^ q)) =
      (X : ℤ[X]) ^ (7 * q) * (X - X ^ (u * 7) - X ^ (v * q) + X ^ (7 * q)) := by
    have h1 : (X : ℤ[X]) ^ (7 * q) * (P2 * (1 - X ^ 7) * (1 - X ^ q)) =
        ((X : ℤ[X]) ^ (7 * q) * P2) * (1 - X ^ 7) * (1 - X ^ q) := by ring
    rw [h1, hP2_shift]
    have h2 : (∑ a ∈ Ico u q, (X : ℤ[X]) ^ (a * 7)) * (∑ b ∈ Ico v 7, X ^ (b * q)) *
          (1 - X ^ 7) * (1 - X ^ q) =
        ((∑ a ∈ Ico u q, (X : ℤ[X]) ^ (a * 7)) * (1 - X ^ 7)) *
          ((∑ b ∈ Ico v 7, (X : ℤ[X]) ^ (b * q)) * (1 - X ^ q)) := by ring
    rw [h2, Ico_sum_mul_one_sub 7 u q (le_of_lt huq), Ico_sum_mul_one_sub q v 7 (le_of_lt hv7)]
    have hpow1 : (X : ℤ[X]) ^ (u * 7) * X ^ (v * q) = X ^ (7 * q) * X := by
      rw [← pow_add, show u * 7 + v * q = 7 * q + 1 by linarith, pow_succ]
    have hpow2 : (X : ℤ[X]) ^ (q * 7) = X ^ (7 * q) := by rw [mul_comm]
    rw [hpow2]
    linear_combination hpow1
  have hXne : (X : ℤ[X]) ^ (7 * q) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hP2_mul : P2 * (1 - X ^ 7) * (1 - X ^ q) =
      X - X ^ (u * 7) - X ^ (v * q) + X ^ (7 * q) :=
    mul_left_cancel₀ hXne hP2_mul_shift
  have hP_mul : (P1 - P2) * (1 - X ^ 7) * (1 - X ^ q) = (1 - X) * (1 - X ^ (7 * q)) := by
    have hsub : (P1 - P2) * (1 - X ^ 7) * (1 - X ^ q) =
        P1 * (1 - X ^ 7) * (1 - X ^ q) - P2 * (1 - X ^ 7) * (1 - X ^ q) := by ring
    rw [hsub, hP1_mul, hP2_mul]
    have hpow1 : (X : ℤ[X]) ^ (u * 7) * X ^ (v * q) = X ^ (7 * q) * X := by
      rw [← pow_add, show u * 7 + v * q = 7 * q + 1 by linarith, pow_succ]
    linear_combination hpow1
  have hcyc := cyclotomic_seven_mul_identity q hq hq7
  have hne7 : (1 - (X : ℤ[X]) ^ 7) ≠ 0 := by
    intro h
    have := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp at this
  have hneq : (1 - (X : ℤ[X]) ^ q) ≠ 0 := by
    intro h
    have := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp [hq.ne_zero.symm] at this
  have heq : cyclotomic (7 * q) ℤ * ((1 - X ^ 7) * (1 - X ^ q)) =
      (P1 - P2) * ((1 - X ^ 7) * (1 - X ^ q)) := by
    rw [← mul_assoc, ← mul_assoc, hcyc, hP_mul]
  exact mul_right_cancel₀ (mul_ne_zero hne7 hneq) heq

private lemma unique_ab_mod (q : ℕ) (hq : q.Prime) (hq7 : 7 < q)
    {a1 a2 b1 b2 : ℕ} (ha1 : a1 < q) (ha2 : a2 < q) (hb1 : b1 < 7) (hb2 : b2 < 7)
    (hmod : (7 * a1 + b1 * q) % (7 * q) = (7 * a2 + b2 * q) % (7 * q)) :
    a1 = a2 ∧ b1 = b2 := by
  have hcop : Nat.Coprime 7 q := by
    rw [Nat.coprime_comm]
    exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hq7)
  have hmodq : (7 * a1) % q = (7 * a2) % q := by
    have h1 := congrArg (· % q) hmod
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left q 7), Nat.mod_mod_of_dvd _ (dvd_mul_left q 7)] at h1
    simpa [Nat.add_mod, Nat.mul_mod_left] using h1
  have hmod7 : (b1 * q) % 7 = (b2 * q) % 7 := by
    have h1 := congrArg (· % 7) hmod
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 7 q), Nat.mod_mod_of_dvd _ (dvd_mul_right 7 q)] at h1
    simpa [Nat.add_mod, Nat.mul_mod_right] using h1
  have ha : a1 = a2 := by
    have hcast : ((7 * a1 : ℕ) : ZMod q) = ((7 * a2 : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ q).mpr hmodq
    push_cast at hcast
    have hunit : IsUnit (7 : ZMod q) := (ZMod.isUnit_iff_coprime 7 q).mpr hcop
    have hca : (a1 : ZMod q) = (a2 : ZMod q) := hunit.mul_left_cancel hcast
    have := (ZMod.natCast_eq_natCast_iff' a1 a2 q).mp hca
    rwa [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at this
  have hb : b1 = b2 := by
    have hcast : ((b1 * q : ℕ) : ZMod 7) = ((b2 * q : ℕ) : ZMod 7) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 7).mpr hmod7
    push_cast at hcast
    have hunit : IsUnit (q : ZMod 7) := (ZMod.isUnit_iff_coprime q 7).mpr hcop.symm
    have hcb : (b1 : ZMod 7) = (b2 : ZMod 7) := hunit.mul_right_cancel hcast
    have := (ZMod.natCast_eq_natCast_iff' b1 b2 7).mp hcb
    rwa [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at this
  exact ⟨ha, hb⟩

private lemma exists_ab_of_lt (q : ℕ) (hq : q.Prime) (hq7 : 7 < q) (k : ℕ) (hk : k < 7 * q) :
    ∃ a b : ℕ, a < q ∧ b < 7 ∧ (7 * a + b * q) % (7 * q) = k := by
  have hcop : Nat.Coprime 7 q := by
    rw [Nat.coprime_comm]
    exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hq7)
  have : NeZero q := ⟨hq.ne_zero⟩
  let a : ℕ := ((k : ZMod q) * (7 : ZMod q)⁻¹).val
  let b : ℕ := ((k : ZMod 7) * (q : ZMod 7)⁻¹).val
  have ha : a < q := ZMod.val_lt _
  have hb : b < 7 := ZMod.val_lt _
  refine ⟨a, b, ha, hb, ?_⟩
  have hq_eq : (7 * a + b * q) % q = k % q := by
    have hu : IsUnit (7 : ZMod q) := (ZMod.isUnit_iff_coprime 7 q).mpr hcop
    have hcast : ((7 * a + b * q : ℕ) : ZMod q) = (k : ZMod q) := by
      push_cast
      rw [ZMod.natCast_self, mul_zero, add_zero]
      dsimp [a]
      rw [ZMod.natCast_zmod_val, mul_comm (7 : ZMod q), mul_assoc,
        ZMod.inv_mul_of_unit _ hu, mul_one]
    exact (ZMod.natCast_eq_natCast_iff' _ _ q).mp hcast
  have h7_eq : (7 * a + b * q) % 7 = k % 7 := by
    have hu : IsUnit (q : ZMod 7) := (ZMod.isUnit_iff_coprime q 7).mpr hcop.symm
    have h7z : (7 : ZMod 7) = 0 := by decide
    have hcast : ((7 * a + b * q : ℕ) : ZMod 7) = (k : ZMod 7) := by
      push_cast
      rw [h7z, zero_mul, zero_add]
      dsimp [b]
      rw [ZMod.natCast_zmod_val, mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one]
    exact (ZMod.natCast_eq_natCast_iff' _ _ 7).mp hcast
  have h7q : (7 * a + b * q) ≡ k [MOD 7 * q] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h7_eq, hq_eq⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt hk] at h7q
  exact h7q

private lemma cyclotomic_seven_mul_coeff_ab (q u v : ℕ) (hq : q.Prime) (hq7 : 7 < q)
    (hu1 : 1 ≤ u) (huq : u < q) (hv1 : 1 ≤ v) (hv7 : v < 7)
    (huv : 7 * u + v * q = 7 * q + 1)
    {k a b : ℕ} (hk : k < 7 * q) (ha : a < q) (hb : b < 7)
    (hmod : (7 * a + b * q) % (7 * q) = k) :
    (cyclotomic (7 * q) ℤ).coeff k =
      (if a < u ∧ b < v then (1 : ℤ) else 0) - (if u ≤ a ∧ v ≤ b then (1 : ℤ) else 0) := by
  rw [cyclotomic_seven_mul_eq q u v hq hq7 hu1 huq hv1 hv7 huv, coeff_sub]
  congr 1
  · rw [finset_sum_coeff]
    simp_rw [finset_sum_coeff, coeff_X_pow]
    by_cases h1 : a < u ∧ b < v
    · rw [if_pos h1]
      have hk_eq : 7 * a + b * q = k := by
        have hlt : 7 * a + b * q < 7 * q := by nlinarith
        rwa [Nat.mod_eq_of_lt hlt] at hmod
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [hk_eq]
        · intro b' hb' hne
          rw [if_neg]
          intro heq
          have hm : (7 * a + b' * q) % (7 * q) = k := by
            rw [← heq, Nat.mod_eq_of_lt hk]
          have := unique_ab_mod q hq hq7 ha ha (lt_trans (Finset.mem_range.mp hb') hv7) hb
            (hm.trans hmod.symm)
          exact hne this.2
        · intro h; exact absurd (Finset.mem_range.mpr h1.2) h
      · intro a' ha' hne
        refine Finset.sum_eq_zero fun b' hb' => ?_
        rw [if_neg]
        intro heq
        have hm : (7 * a' + b' * q) % (7 * q) = k := by
          rw [← heq, Nat.mod_eq_of_lt hk]
        have := unique_ab_mod q hq hq7 (lt_trans (Finset.mem_range.mp ha') huq) ha
          (lt_trans (Finset.mem_range.mp hb') hv7) hb (hm.trans hmod.symm)
        exact hne this.1
      · intro h; exact absurd (Finset.mem_range.mpr h1.1) h
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun a' ha' => Finset.sum_eq_zero fun b' hb' => ?_
      rw [if_neg]
      intro heq
      have ha'u : a' < u := Finset.mem_range.mp ha'
      have hb'v : b' < v := Finset.mem_range.mp hb'
      have hm : (7 * a' + b' * q) % (7 * q) = k := by
        rw [← heq, Nat.mod_eq_of_lt hk]
      have ⟨ea, eb⟩ := unique_ab_mod q hq hq7 (lt_trans ha'u huq) ha (lt_trans hb'v hv7) hb
        (hm.trans hmod.symm)
      subst ea; subst eb
      exact h1 ⟨ha'u, hb'v⟩
  · rw [finset_sum_coeff]
    simp_rw [finset_sum_coeff, coeff_X_pow]
    by_cases h2 : u ≤ a ∧ v ≤ b
    · rw [if_pos h2]
      have hge : 7 * q ≤ 7 * a + b * q := by nlinarith
      have hlt' : 7 * a + b * q < 14 * q := by nlinarith
      have hlt : 7 * a + b * q - 7 * q < 7 * q := by omega
      have hk_eq : 7 * a + b * q - 7 * q = k := by
        have hmod' : (7 * a + b * q - 7 * q) % (7 * q) = k := by
          have : (7 * a + b * q - 7 * q + 7 * q) % (7 * q) = (7 * a + b * q - 7 * q) % (7 * q) :=
            Nat.add_mod_right _ _
          rw [Nat.sub_add_cancel hge] at this
          exact this.symm.trans hmod
        rwa [Nat.mod_eq_of_lt hlt] at hmod'
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [hk_eq]
        · intro b' hb' hne
          rw [if_neg]
          intro heq
          have hb'I := Finset.mem_Ico.mp hb'
          have hge' : 7 * q ≤ 7 * a + b' * q := by nlinarith
          have hm : (7 * a + b' * q) % (7 * q) = k := by
            rw [← Nat.sub_add_cancel hge', Nat.add_mod_right, ← heq, Nat.mod_eq_of_lt hk]
          have := unique_ab_mod q hq hq7 ha ha hb'I.2 hb (hm.trans hmod.symm)
          exact hne this.2
        · intro h; exact absurd (Finset.mem_Ico.mpr ⟨h2.2, hb⟩) h
      · intro a' ha' hne
        refine Finset.sum_eq_zero fun b' hb' => ?_
        rw [if_neg]
        intro heq
        have ha'I := Finset.mem_Ico.mp ha'
        have hb'I := Finset.mem_Ico.mp hb'
        have hge' : 7 * q ≤ 7 * a' + b' * q := by nlinarith
        have hm : (7 * a' + b' * q) % (7 * q) = k := by
          rw [← Nat.sub_add_cancel hge', Nat.add_mod_right, ← heq, Nat.mod_eq_of_lt hk]
        have := unique_ab_mod q hq hq7 ha'I.2 ha hb'I.2 hb (hm.trans hmod.symm)
        exact hne this.1
      · intro h; exact absurd (Finset.mem_Ico.mpr ⟨h2.1, ha⟩) h
    · rw [if_neg h2]
      refine Finset.sum_eq_zero fun a' ha' => Finset.sum_eq_zero fun b' hb' => ?_
      rw [if_neg]
      intro heq
      have ha'I := Finset.mem_Ico.mp ha'
      have hb'I := Finset.mem_Ico.mp hb'
      have hge' : 7 * q ≤ 7 * a' + b' * q := by nlinarith
      have hm : (7 * a' + b' * q) % (7 * q) = k := by
        rw [← Nat.sub_add_cancel hge', Nat.add_mod_right, ← heq, Nat.mod_eq_of_lt hk]
      have ⟨ea, eb⟩ := unique_ab_mod q hq hq7 ha'I.2 ha hb'I.2 hb (hm.trans hmod.symm)
      subst ea; subst eb
      exact h2 ⟨ha'I.1, hb'I.1⟩

private lemma cyclotomic_seven_mul_coeff_eq_zero_of_ge (q : ℕ) (hq : q.Prime) (hq7 : 7 < q)
    {k : ℕ} (hk : 7 * q ≤ k) : (cyclotomic (7 * q) ℤ).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [natDegree_cyclotomic]
  have hcop : Nat.Coprime 7 q := by
    rw [Nat.coprime_comm]
    exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hq7)
  rw [Nat.totient_mul hcop, Nat.totient_prime (by norm_num), Nat.totient_prime hq]
  omega

private lemma cyclotomic_seven_mul_abs_le_one (q : ℕ) (hq : q.Prime) (hq7 : 7 < q) (k : ℕ) :
    |(cyclotomic (7 * q) ℤ).coeff k| ≤ 1 := by
  by_cases hk : k < 7 * q
  · obtain ⟨u, v, hu1, huq, hv1, hv7, huv⟩ := exists_uv q hq hq7
    obtain ⟨a, b, ha, hb, hmod⟩ := exists_ab_of_lt q hq hq7 k hk
    rw [cyclotomic_seven_mul_coeff_ab q u v hq hq7 hu1 huq hv1 hv7 huv hk ha hb hmod]
    split_ifs <;> norm_num
  · rw [cyclotomic_seven_mul_coeff_eq_zero_of_ge q hq hq7 (Nat.le_of_not_lt hk)]
    norm_num

-- ============================================================================
-- Section 3: Edge cases q = 7 and q = r
-- ============================================================================

private lemma coeff_expand_abs_le {p : ℕ} (hp : 0 < p) (f : ℤ[X]) (B : ℤ) (hB : 0 ≤ B)
    (hf : ∀ k, |f.coeff k| ≤ B) (i : ℕ) :
    |(expand ℤ p f).coeff i| ≤ B := by
  by_cases hd : p ∣ i
  · obtain ⟨k, rfl⟩ := hd
    rw [coeff_expand_mul' hp]
    exact hf k
  · have h0 : (expand ℤ p f).coeff i = 0 := by
      rw [coeff_expand hp]
      simp [hd]
    rw [h0, abs_zero]
    exact hB

private lemma case_q_eq_seven (r : ℕ) (hr : r.Prime) (h7r : 7 ≤ r) (i : ℕ) :
    |(cyclotomic (7 * 7 * r) ℤ).coeff i| ≤ 4 := by
  rcases eq_or_lt_of_le h7r with rfl | hlt
  · have h3 : 7 * 7 * 7 = 7 ^ (2 + 1) := by norm_num
    rw [h3, @cyclotomic_prime_pow_eq_geom_sum ℤ _ 7 2 (by norm_num)]
    rw [finset_sum_coeff]
    have hpow : ∀ k : ℕ, (((X : ℤ[X]) ^ 7 ^ 2) ^ k).coeff i = if i = 7 ^ 2 * k then (1 : ℤ) else 0 := by
      intro k
      rw [← pow_mul, coeff_X_pow]
    simp_rw [hpow]
    have hle : |(∑ k ∈ Finset.range 7, if i = 7 ^ 2 * k then (1 : ℤ) else 0)| ≤ 1 := by
      by_cases hex : ∃ k ∈ Finset.range 7, i = 7 ^ 2 * k
      · obtain ⟨k, hk, hki⟩ := hex
        rw [Finset.sum_eq_single k]
        · simp [hki]
        · intro k' _ hne
          rw [if_neg]
          intro h
          apply hne
          omega
        · intro h; exact absurd hk h
      · push Not at hex
        have h0 : (∑ k ∈ Finset.range 7, if i = 7 ^ 2 * k then (1 : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => if_neg (hex k hk)
        rw [h0]; norm_num
    linarith
  · have heq : 7 * 7 * r = 7 * r * 7 := by ring
    rw [heq, ← cyclotomic_expand_eq_cyclotomic (by norm_num : Nat.Prime 7) (dvd_mul_right 7 r) ℤ]
    have h1 := coeff_expand_abs_le (by omega : 0 < 7) (cyclotomic (7 * r) ℤ) 1 (by norm_num)
      (cyclotomic_seven_mul_abs_le_one r hr hlt) i
    linarith

private lemma case_q_eq_r (q : ℕ) (hq : q.Prime) (h7q : 7 < q) (i : ℕ) :
    |(cyclotomic (7 * q * q) ℤ).coeff i| ≤ 4 := by
  rw [← cyclotomic_expand_eq_cyclotomic hq (dvd_mul_left q 7) ℤ]
  have h1 := coeff_expand_abs_le hq.pos (cyclotomic (7 * q) ℤ) 1 (by norm_num)
    (cyclotomic_seven_mul_abs_le_one q hq h7q) i
  linarith

-- ============================================================================
-- Section 4: Kaplan's telescoping identity for Phi_{7*q*r}
-- ============================================================================

private lemma cyclotomic_7qr_mul_sub (q r : ℕ) (hq : q.Prime) (hr : r.Prime)
    (h7q : 7 < q) (hqr : q < r) :
    cyclotomic (7 * q * r) ℤ * (1 - X ^ (7 * q)) =
      (∑ j ∈ Finset.range 7, (X : ℤ[X]) ^ j) * (1 - X ^ q) *
        expand ℤ r (cyclotomic (7 * q) ℤ) := by
  have hnotdvd : ¬ r ∣ 7 * q := by
    intro hd
    rcases hr.dvd_mul.mp hd with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1; omega
    · have := Nat.le_of_dvd hq.pos h2; omega
  have hexp := cyclotomic_expand_eq_cyclotomic_mul hr hnotdvd ℤ
  have hbin := cyclotomic_seven_mul_identity q hq h7q
  have h1X7 : (∑ j ∈ Finset.range 7, (X : ℤ[X]) ^ j) * (1 - X) = 1 - X ^ 7 := by
    simpa using geom_sum_mul_one_sub 1 7
  have hmul : (1 - (X : ℤ[X])) * (cyclotomic (7 * q * r) ℤ * (1 - X ^ (7 * q))) =
      (1 - (X : ℤ[X])) * ((∑ j ∈ Finset.range 7, (X : ℤ[X]) ^ j) * (1 - X ^ q) *
        expand ℤ r (cyclotomic (7 * q) ℤ)) := by
    calc (1 - (X : ℤ[X])) * (cyclotomic (7 * q * r) ℤ * (1 - X ^ (7 * q)))
        = cyclotomic (7 * q * r) ℤ * ((1 - X) * (1 - X ^ (7 * q))) := by ring
      _ = cyclotomic (7 * q * r) ℤ * (cyclotomic (7 * q) ℤ * (1 - X ^ 7) * (1 - X ^ q)) := by
          rw [hbin]
      _ = (cyclotomic (7 * q * r) ℤ * cyclotomic (7 * q) ℤ) * (1 - X ^ 7) * (1 - X ^ q) := by ring
      _ = expand ℤ r (cyclotomic (7 * q) ℤ) * (1 - X ^ 7) * (1 - X ^ q) := by rw [← hexp]
      _ = expand ℤ r (cyclotomic (7 * q) ℤ) *
            ((∑ j ∈ Finset.range 7, (X : ℤ[X]) ^ j) * (1 - X)) * (1 - X ^ q) := by rw [← h1X7]
      _ = (1 - X) * ((∑ j ∈ Finset.range 7, (X : ℤ[X]) ^ j) * (1 - X ^ q) *
            expand ℤ r (cyclotomic (7 * q) ℤ)) := by ring
  have hne : (1 - (X : ℤ[X])) ≠ 0 := by
    intro h
    have := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp at this
  exact mul_left_cancel₀ hne hmul

private lemma coeff_mul_one_sub_X_pow (P : ℤ[X]) (m n : ℕ) :
    (P * (1 - X ^ m)).coeff n = P.coeff n - if m ≤ n then P.coeff (n - m) else 0 := by
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']

private lemma coeff_range7_mul_sub_mul (q : ℕ) (E : ℤ[X]) (n : ℕ) :
    ((∑ j ∈ Finset.range 7, (X : ℤ[X]) ^ j) * (1 - X ^ q) * E).coeff n =
      ∑ j ∈ Finset.range 7,
        ((if j ≤ n then E.coeff (n - j) else 0) -
         (if q + j ≤ n then E.coeff (n - (q + j)) else 0)) := by
  have h1 : (∑ j ∈ Finset.range 7, (X : ℤ[X]) ^ j) * (1 - X ^ q) * E =
      ∑ j ∈ Finset.range 7, (X ^ j * E - X ^ (q + j) * E) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sub, mul_one, sub_mul, ← pow_add, add_comm j q]
  rw [h1, finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']

private lemma coeff_expand_eq_ite {r : ℕ} (hr : 0 < r) (f : ℤ[X]) (m : ℕ) :
    (expand ℤ r f).coeff m = if r ∣ m then f.coeff (m / r) else 0 := by
  rw [coeff_expand hr]

private lemma kaplan_coeff_formula (q r : ℕ) (hq : q.Prime) (hr : r.Prime)
    (h7q : 7 < q) (hqr : q < r) :
    ∃ rinv : ℕ, (r * rinv) % (7 * q) = 1 ∧
      ∀ n : ℕ, (cyclotomic (7 * q * r) ℤ).coeff n =
        ∑ j ∈ Finset.range 7,
          let kj := ((n + 7 * q - j) * rinv) % (7 * q)
          let kpj := ((n + 7 * q - q - j) * rinv) % (7 * q)
          ((if r * kj + j ≤ n then (cyclotomic (7 * q) ℤ).coeff kj else 0) -
           (if r * kpj + q + j ≤ n then (cyclotomic (7 * q) ℤ).coeff kpj else 0)) := by
  have hcop : Nat.Coprime r (7 * q) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · exact hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    · exact hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos hqr)
  have h7q_pos : 0 < 7 * q := by omega
  have : NeZero (7 * q) := ⟨h7q_pos.ne'⟩
  let rinv : ℕ := ((r : ZMod (7 * q))⁻¹).val
  have hrinv : (r * rinv) % (7 * q) = 1 := by
    have hu : IsUnit (r : ZMod (7 * q)) := (ZMod.isUnit_iff_coprime r (7 * q)).mpr hcop
    have hmul : ((r * rinv : ℕ) : ZMod (7 * q)) = ((1 : ℕ) : ZMod (7 * q)) := by
      push_cast
      dsimp [rinv]
      rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hu]
    have hme := (ZMod.natCast_eq_natCast_iff' (r * rinv) 1 (7 * q)).mp hmul
    rwa [Nat.mod_eq_of_lt (by omega : 1 < 7 * q)] at hme
  refine ⟨rinv, hrinv, ?_⟩
  let c : ℕ → ℤ := fun k => (cyclotomic (7 * q) ℤ).coeff k
  let E : ℤ[X] := expand ℤ r (cyclotomic (7 * q) ℤ)
  have hstep_term : ∀ (n s : ℕ), s < 7 * q →
      let k := ((n + 7 * q - s) * rinv) % (7 * q)
      (if r * k + s ≤ n then c k else 0) -
        (if 7 * q ≤ n then
          (let k' := ((n - 7 * q + 7 * q - s) * rinv) % (7 * q)
           if r * k' + s ≤ n - 7 * q then c k' else 0)
        else 0) =
      (if s ≤ n then E.coeff (n - s) else 0) := by
    intro n s hs
    have hk_lt : ((n + 7 * q - s) * rinv) % (7 * q) < 7 * q := Nat.mod_lt _ h7q_pos
    have hk_mod : (r * (((n + 7 * q - s) * rinv) % (7 * q)) + s) % (7 * q) = n % (7 * q) := by
      have h1 : (r * (((n + 7 * q - s) * rinv) % (7 * q))) % (7 * q) =
          (n + 7 * q - s) % (7 * q) := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        calc (r * ((n + 7 * q - s) * rinv)) % (7 * q)
            = ((r * rinv) * (n + 7 * q - s)) % (7 * q) := by ring_nf
          _ = (((r * rinv) % (7 * q)) * ((n + 7 * q - s) % (7 * q))) % (7 * q) := Nat.mul_mod _ _ _
          _ = (n + 7 * q - s) % (7 * q) := by rw [hrinv, one_mul, Nat.mod_mod]
      rw [Nat.add_mod, h1, ← Nat.add_mod]
      have hge : s ≤ n + 7 * q := by omega
      rw [Nat.sub_add_cancel hge, Nat.add_mod_right]
    set k := ((n + 7 * q - s) * rinv) % (7 * q)
    have hkeq : ∀ (h7qn : 7 * q ≤ n),
        ((n - 7 * q + 7 * q - s) * rinv) % (7 * q) = k := by
      intro h7qn
      have h1 : n - 7 * q + 7 * q - s = n - s := by omega
      have h2 : n + 7 * q - s = (n - s) + 7 * q := by omega
      dsimp [k]
      rw [h1, h2, add_mul, Nat.add_mul_mod_self_left]
    have hE_eq : (if s ≤ n then E.coeff (n - s) else 0) =
        if s ≤ n ∧ r ∣ (n - s) ∧ (n - s) / r < 7 * q then c ((n - s) / r) else 0 := by
      by_cases hsn : s ≤ n
      · rw [if_pos hsn, coeff_expand_eq_ite hr.pos]
        by_cases hd : r ∣ (n - s)
        · rw [if_pos hd]
          by_cases hlt : (n - s) / r < 7 * q
          · rw [if_pos ⟨hsn, hd, hlt⟩]
          · rw [if_neg (by tauto)]
            exact cyclotomic_seven_mul_coeff_eq_zero_of_ge q hq h7q (Nat.le_of_not_lt hlt)
        · rw [if_neg hd, if_neg (by tauto)]
      · rw [if_neg hsn, if_neg (by tauto)]
    rw [hE_eq]
    dsimp only
    have huniq_m : ∀ (hsn : s ≤ n) (hd : r ∣ (n - s)) (hlt : (n - s) / r < 7 * q),
        r * k + s = n := by
      intro hsn hd hlt
      set m := (n - s) / r
      have hrm0 : r * m = n - s := Nat.mul_div_cancel' hd
      have hrm : r * m + s = n := by omega
      have hmk : m = k := by
        have h1 : (r * m + s) % (7 * q) = (r * k + s) % (7 * q) := by
          rw [hrm, hk_mod]
        have h2 : ((r * m + s : ℕ) : ZMod (7 * q)) = ((r * k + s : ℕ) : ZMod (7 * q)) :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1
        push_cast at h2
        have hu : IsUnit (r : ZMod (7 * q)) := (ZMod.isUnit_iff_coprime r (7 * q)).mpr hcop
        have h4 : (m : ZMod (7 * q)) = (k : ZMod (7 * q)) :=
          hu.mul_left_cancel (add_right_cancel h2)
        have h5 := (ZMod.natCast_eq_natCast_iff' m k (7 * q)).mp h4
        rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hk_lt] at h5
      rwa [hmk] at hrm
    have heq_of_gap : r * k + s ≤ n → n - (r * k + s) < 7 * q → r * k + s = n := by
      intro hle hdiff_lt
      have hcast : ((r * k + s : ℕ) : ZMod (7 * q)) = (n : ZMod (7 * q)) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hk_mod
      have hsub : ((n - (r * k + s) : ℕ) : ZMod (7 * q)) = 0 := by
        rw [Nat.cast_sub hle, hcast, sub_self]
      have hdiv : 7 * q ∣ (n - (r * k + s)) := (ZMod.natCast_eq_zero_iff _ _).mp hsub
      have hdiff_mod : (n - (r * k + s)) % (7 * q) = 0 := Nat.mod_eq_zero_of_dvd hdiv
      rw [Nat.mod_eq_of_lt hdiff_lt] at hdiff_mod
      omega
    by_cases h7qn : 7 * q ≤ n
    · rw [if_pos h7qn]
      rw [hkeq h7qn]
      by_cases hle1 : r * k + s ≤ n
      · by_cases hle2 : r * k + s ≤ n - 7 * q
        · rw [if_pos hle1, if_pos hle2, sub_self]
          symm; rw [if_neg]
          rintro ⟨hsn, hd, hlt⟩
          have := huniq_m hsn hd hlt
          omega
        · rw [if_pos hle1, if_neg hle2, sub_zero]
          have heq := heq_of_gap hle1 (by omega)
          have hsn : s ≤ n := by omega
          have hd : r ∣ (n - s) := ⟨k, by omega⟩
          have hdiv : (n - s) / r = k := by
            have : n - s = r * k := by omega
            rw [this, Nat.mul_div_right _ hr.pos]
          rw [if_pos ⟨hsn, hd, by rw [hdiv]; exact hk_lt⟩, hdiv]
      · have hle2 : ¬ (r * k + s ≤ n - 7 * q) := by omega
        rw [if_neg hle1, if_neg hle2, sub_zero]
        symm; rw [if_neg]
        rintro ⟨hsn, hd, hlt⟩
        have := huniq_m hsn hd hlt
        omega
    · rw [if_neg h7qn, sub_zero]
      by_cases hle1 : r * k + s ≤ n
      · rw [if_pos hle1]
        have heq := heq_of_gap hle1 (by omega)
        have hsn : s ≤ n := by omega
        have hd : r ∣ (n - s) := ⟨k, by omega⟩
        have hdiv : (n - s) / r = k := by
          have : n - s = r * k := by omega
          rw [this, Nat.mul_div_right _ hr.pos]
        rw [if_pos ⟨hsn, hd, by rw [hdiv]; exact hk_lt⟩, hdiv]
      · rw [if_neg hle1]
        symm; rw [if_neg]
        rintro ⟨hsn, hd, hlt⟩
        have := huniq_m hsn hd hlt
        omega
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcoeff := congrArg (fun P => P.coeff n) (cyclotomic_7qr_mul_sub q r hq hr h7q hqr)
    rw [coeff_mul_one_sub_X_pow, coeff_range7_mul_sub_mul] at hcoeff
    have hprev : (if 7 * q ≤ n then (cyclotomic (7 * q * r) ℤ).coeff (n - 7 * q) else 0) =
        ∑ j ∈ Finset.range 7,
          if 7 * q ≤ n then
            (let kj := ((n - 7 * q + 7 * q - j) * rinv) % (7 * q)
             let kpj := ((n - 7 * q + 7 * q - q - j) * rinv) % (7 * q)
             (if r * kj + j ≤ n - 7 * q then c kj else 0) -
             (if r * kpj + q + j ≤ n - 7 * q then c kpj else 0))
          else 0 := by
      by_cases h7qn : 7 * q ≤ n
      · rw [if_pos h7qn]
        simp_rw [if_pos h7qn]
        exact ih (n - 7 * q) (by omega)
      · rw [if_neg h7qn]
        simp [h7qn]
    have hdiff : (∑ j ∈ Finset.range 7,
          let kj := ((n + 7 * q - j) * rinv) % (7 * q)
          let kpj := ((n + 7 * q - q - j) * rinv) % (7 * q)
          ((if r * kj + j ≤ n then c kj else 0) -
           (if r * kpj + q + j ≤ n then c kpj else 0))) -
        (if 7 * q ≤ n then (cyclotomic (7 * q * r) ℤ).coeff (n - 7 * q) else 0) =
        ∑ j ∈ Finset.range 7,
          ((if j ≤ n then E.coeff (n - j) else 0) -
           (if q + j ≤ n then E.coeff (n - (q + j)) else 0)) := by
      rw [hprev, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj7 : j < 7 := Finset.mem_range.mp hj
      have hs1 := hstep_term n j (by omega)
      have hs2 := hstep_term n (q + j) (by omega)
      have hsub_eq : n + 7 * q - (q + j) = n + 7 * q - q - j := by omega
      have hsub_eq2 : n - 7 * q + 7 * q - (q + j) = n - 7 * q + 7 * q - q - j := by omega
      have hadd_eq : ∀ x : ℕ, r * x + (q + j) = r * x + q + j := fun x => by omega
      dsimp only at hs1 hs2 ⊢
      rw [hsub_eq, hsub_eq2] at hs2
      simp_rw [hadd_eq] at hs2
      by_cases h7qn : 7 * q ≤ n
      · simp only [if_pos h7qn] at hs1 hs2 ⊢
        linarith
      · simp only [if_neg h7qn, sub_zero] at hs1 hs2 ⊢
        linarith
    linarith

-- ============================================================================
-- Section 5: Combinatorial & arithmetic bound |A(n)| <= 4 for p = 7
-- ============================================================================

private def canBePos (v d b : Fin 7) : Bool :=
  let bp : ℕ := (b.val + 7 - d.val) % 7
  let posA : Bool := decide (b.val < v.val ∧ b.val ≤ 2 ∧ ¬ (d.val ≤ b.val))
  let posB : Bool := decide (v.val ≤ bp ∧ bp ≤ v.val + 2 ∧ ¬ (7 ≤ bp + d.val ∧ v.val ≤ b.val))
  posA || posB

private lemma canBePos_card_le_four :
    ∀ v d : Fin 7, 1 ≤ v.val → 1 ≤ d.val →
      (v.val ≠ 2 ∨ d.val ≠ 2) → (v.val ≠ 5 ∨ d.val ≠ 5) →
      (Finset.univ.filter (fun b : Fin 7 => canBePos v d b = true)).card ≤ 4 := by
  decide

private lemma canBePos_22_card :
    (Finset.univ.filter (fun b : Fin 7 => canBePos 2 2 b = true)).card = 5 := by
  decide

private lemma canBePos_55_card :
    (Finset.univ.filter (fun b : Fin 7 => canBePos 5 5 b = true)).card = 5 := by
  decide

private lemma sum_fin7_le_of_filter (T : Fin 7 → ℤ) (S : Finset (Fin 7))
    (hT1 : ∀ b, T b ≤ 1) (hT0 : ∀ b, b ∉ S → T b ≤ 0) :
    ∑ b : Fin 7, T b ≤ (S.card : ℤ) := by
  calc ∑ b : Fin 7, T b
      ≤ ∑ b : Fin 7, (if b ∈ S then (1 : ℤ) else 0) := by
        refine Finset.sum_le_sum fun b _ => ?_
        split_ifs with hb
        · exact hT1 b
        · exact hT0 b hb
    _ = (S.card : ℤ) := by simp

private lemma all_eq_one_of_sum_eq_card (T : Fin 7 → ℤ) (S : Finset (Fin 7))
    (hT1 : ∀ b, T b ≤ 1) (hT0 : ∀ b, b ∉ S → T b ≤ 0)
    (hsum : (S.card : ℤ) ≤ ∑ b : Fin 7, T b) :
    ∀ b ∈ S, T b = 1 := by
  intro b0 hb0
  by_contra hne
  have hlt : T b0 ≤ 0 := by
    have := hT1 b0
    omega
  have h1 : ∑ b : Fin 7, T b ≤
      ∑ b : Fin 7, (if b = b0 then (0 : ℤ) else if b ∈ S then 1 else 0) := by
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hbb : b = b0
    · subst hbb; simp [hlt]
    · simp only [if_neg hbb]
      split_ifs with hb
      · exact hT1 b
      · exact hT0 b hb
  have h2 : ∑ b : Fin 7, (if b = b0 then (0 : ℤ) else if b ∈ S then (1 : ℤ) else 0) =
      (S.card : ℤ) - 1 := by
    have htot : ∑ b : Fin 7, (if b ∈ S then (1 : ℤ) else 0) = (S.card : ℤ) := by simp
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun b : Fin 7 => if b ∈ S then (1 : ℤ) else 0) (Finset.mem_univ b0)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun b : Fin 7 => if b = b0 then (0 : ℤ) else if b ∈ S then (1 : ℤ) else 0)
      (Finset.mem_univ b0)
    have herase : ∑ b ∈ Finset.univ.erase b0,
        (if b = b0 then (0 : ℤ) else if b ∈ S then (1 : ℤ) else 0) =
        ∑ b ∈ Finset.univ.erase b0, (if b ∈ S then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [if_neg (Finset.mem_erase.mp hb).1]
    simp only [↓reduceIte, zero_add] at hsplit2
    simp only [if_pos hb0] at hsplit1
    linarith
  linarith

private lemma no_five_type1 (q P Q : ℕ) (hq : 7 < q)
    (hP : P ≤ 3 * q - 4) (hQ : Q ≤ 3 * q - 4)
    (y : Fin 7 → ℕ) (hy_lt : ∀ i, y i < 7 * q)
    (hcut : ∃ start : Fin 7, ∀ i1 i2 i3 : Fin 7,
      ((i1.val + 7 - start.val) % 7) + ((i3.val + 7 - start.val) % 7) =
        2 * ((i2.val + 7 - start.val) % 7) →
      ((y i1 : ℤ) + (y i3 : ℤ)) ≡ 2 * (y i2 : ℤ) [ZMOD (7 * q : ℤ)])
    (hy0 : y 0 ≤ P)
    (hy2_lo : 5 * q + 1 ≤ y 2)
    (hy2_hi : y 2 ≤ Q + 3 * q)
    (hy4_lo1 : 5 * q + 1 ≤ y 4)
    (hy4_lo2 : P + 2 * q + 1 ≤ y 4)
    (hy4_hi : y 4 ≤ Q + 4 * q)
    (hy5 : y 5 + q ≤ P)
    (hy6_lo : P + 3 * q + 1 ≤ y 6) : False := by
  obtain ⟨start, hmod⟩ := hcut
  have hcontra : ∀ (a c : ℤ), a ≡ c [ZMOD (7 * q : ℤ)] →
      c < a → a < c + 7 * q → False := by
    intro a c hac hlt1 hlt2
    rw [Int.ModEq] at hac
    have h1 : (a - c) % (7 * q : ℤ) = 0 := by
      rw [Int.sub_emod, hac, sub_self, Int.zero_emod]
    rw [Int.emod_eq_of_lt (by linarith) (by linarith)] at h1
    linarith
  have hshift : ∀ (a b : ℤ), a ≡ b [ZMOD (7 * q : ℤ)] →
      a ≡ b + 7 * q [ZMOD (7 * q : ℤ)] := by
    intro a b hab
    rw [Int.ModEq, Int.add_emod_right]
    exact hab
  fin_cases start
  · have hm := hshift _ _ (hmod 4 5 6 (by decide))
    have h4lt := hy_lt 4; have h6lt := hy_lt 6
    exact hcontra ((y 4 : ℤ) + y 6) (2 * (y 5 : ℤ) + 7 * q) hm (by omega) (by omega)
  · have hm := hshift _ _ (hmod 4 5 6 (by decide))
    have h4lt := hy_lt 4; have h6lt := hy_lt 6
    exact hcontra ((y 4 : ℤ) + y 6) (2 * (y 5 : ℤ) + 7 * q) hm (by omega) (by omega)
  · have hm := hshift _ _ (hmod 4 5 6 (by decide))
    have h4lt := hy_lt 4; have h6lt := hy_lt 6
    exact hcontra ((y 4 : ℤ) + y 6) (2 * (y 5 : ℤ) + 7 * q) hm (by omega) (by omega)
  · have hm := hshift _ _ (hmod 4 5 6 (by decide))
    have h4lt := hy_lt 4; have h6lt := hy_lt 6
    exact hcontra ((y 4 : ℤ) + y 6) (2 * (y 5 : ℤ) + 7 * q) hm (by omega) (by omega)
  · have hm := hshift _ _ (hmod 4 5 6 (by decide))
    have h4lt := hy_lt 4; have h6lt := hy_lt 6
    exact hcontra ((y 4 : ℤ) + y 6) (2 * (y 5 : ℤ) + 7 * q) hm (by omega) (by omega)
  · have hm := hshift _ _ (hmod 5 6 0 (by decide)).symm
    have h6lt := hy_lt 6
    exact hcontra (2 * (y 6 : ℤ)) ((y 5 : ℤ) + y 0 + 7 * q) hm (by omega) (by omega)
  · have hm := (hmod 0 2 4 (by decide)).symm
    exact hcontra (2 * (y 2 : ℤ)) ((y 0 : ℤ) + y 4) hm (by omega) (by omega)

private lemma no_five_type2 (q P Q : ℕ) (hq : 7 < q)
    (hP : P ≤ 3 * q - 4) (hQ : Q ≤ 3 * q - 4)
    (y : Fin 7 → ℕ)
    (hcut : ∃ start : Fin 7, ∀ i1 i2 i3 : Fin 7,
      ((i1.val + 7 - start.val) % 7) + ((i3.val + 7 - start.val) % 7) =
        2 * ((i2.val + 7 - start.val) % 7) →
      ((y i1 : ℤ) + (y i3 : ℤ)) ≡ 2 * (y i2 : ℤ) [ZMOD (7 * q : ℤ)])
    (hy0_lo : Q + 1 ≤ y 0 + 2 * q)
    (hy0_hi : y 0 ≤ 2 * q)
    (hy1_lo : 2 * q + 1 ≤ y 1)
    (hy1_hi : y 1 ≤ Q + 2 * q)
    (hy3_hi : y 3 + 2 * q ≤ P)
    (hy5_hi : y 5 + q ≤ P)
    (hy6_lo : 2 * q + 1 ≤ y 6)
    (hy6_hi : y 6 ≤ Q + q) : False := by
  obtain ⟨start, hmod⟩ := hcut
  have hcontra : ∀ (a b : ℤ), a ≡ b [ZMOD (7 * q : ℤ)] →
      b < a → a < b + 7 * q → False := by
    intro a b hab hlt1 hlt2
    rw [Int.ModEq] at hab
    have h1 : (a - b) % (7 * q : ℤ) = 0 := by
      rw [Int.sub_emod, hab, sub_self, Int.zero_emod]
    rw [Int.emod_eq_of_lt (by linarith) (by linarith)] at h1
    linarith
  fin_cases start
  · exact hcontra ((y 1 : ℤ) + y 5) (2 * (y 3 : ℤ)) (hmod 1 3 5 (by decide)) (by omega) (by omega)
  · exact hcontra ((y 1 : ℤ) + y 5) (2 * (y 3 : ℤ)) (hmod 1 3 5 (by decide)) (by omega) (by omega)
  · exact hcontra ((y 6 : ℤ) + y 1) (2 * (y 0 : ℤ)) (hmod 6 0 1 (by decide)) (by omega) (by omega)
  · exact hcontra ((y 6 : ℤ) + y 1) (2 * (y 0 : ℤ)) (hmod 6 0 1 (by decide)) (by omega) (by omega)
  · exact hcontra ((y 6 : ℤ) + y 1) (2 * (y 0 : ℤ)) (hmod 6 0 1 (by decide)) (by omega) (by omega)
  · exact hcontra ((y 6 : ℤ) + y 1) (2 * (y 0 : ℤ)) (hmod 6 0 1 (by decide)) (by omega) (by omega)
  · exact hcontra ((y 6 : ℤ) + y 1) (2 * (y 0 : ℤ)) (hmod 6 0 1 (by decide)) (by omega) (by omega)

-- ============================================================================
-- Section 6: Symmetric termVal bound and main distinct-primes proof 7 < q < r
-- ============================================================================

private def cVal (u v a b : ℕ) : ℤ :=
  (if a < u ∧ b < v then 1 else 0) - (if u ≤ a ∧ v ≤ b then 1 else 0)

private def kVal (q u v a b : ℕ) : ℕ :=
  if a < u ∧ b < v then 7 * a + b * q else 7 * a + b * q - 7 * q

private def termVal (q u v N M a b bp : ℕ) : ℤ :=
  (if kVal q u v a b ≤ N then cVal u v a b else 0) -
  (if kVal q u v a bp ≤ M then cVal u v a bp else 0)

private lemma termVal_le_one (q u v N M a b bp : ℕ) :
    termVal q u v N M a b bp ≤ 1 := by
  dsimp [termVal, cVal]
  by_cases ha : a < u
  · have hna : ¬ (u ≤ a) := by omega
    simp only [ha, hna, true_and, false_and, ↓reduceIte, sub_zero]
    split_ifs <;> omega
  · have hua : u ≤ a := by omega
    simp only [ha, hua, true_and, false_and, ↓reduceIte, zero_sub]
    split_ifs <;> omega

private lemma termVal_pos_imp_canBePos (q u v d N M a b bp : ℕ)
    (hq : 7 < q) (huq : u < q) (hv1 : 1 ≤ v) (hv7 : v < 7) (hd1 : 1 ≤ d) (hd7 : d < 7)
    (huv : 7 * u + v * q = 7 * q + 1)
    (hN : N ≤ 3 * q - 4) (hM : M ≤ 3 * q - 4) (hNM : N ≤ M + q) (hMN : M ≤ N + q)
    (haq : a < q) (hb7 : b < 7) (hbp : bp = (b + 7 - d) % 7)
    (hpos : 0 < termVal q u v N M a b bp) :
    canBePos ⟨v, hv7⟩ ⟨d, hd7⟩ ⟨b, hb7⟩ = true := by
  have hbp7 : bp < 7 := by rw [hbp]; exact Nat.mod_lt _ (by omega)
  dsimp [termVal, cVal, kVal] at hpos
  simp only [canBePos, Bool.or_eq_true, decide_eq_true_eq]
  by_cases ha : a < u
  · have hna : ¬ (u ≤ a) := by omega
    simp only [ha, hna, true_and, false_and, ↓reduceIte, sub_zero] at hpos
    left
    have hbv : b < v := by
      by_contra hc; simp only [hc, ↓reduceIte, ite_self] at hpos; split_ifs at hpos <;> omega
    have hkle : 7 * a + b * q ≤ N := by
      by_contra hc; simp only [hbv, hc, ↓reduceIte, ite_self] at hpos; split_ifs at hpos <;> omega
    have hb2 : b ≤ 2 := by
      by_contra hc
      have h3 : 3 * q ≤ b * q := Nat.mul_le_mul_right q (by omega)
      omega
    have hnd : ¬ (d ≤ b) := by
      intro hdle
      have hbp_eq : bp = b - d := by
        rw [hbp, show b + 7 - d = (b - d) + 7 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hbpv : bp < v := by omega
      have hkple : 7 * a + bp * q ≤ M := by
        have hstep : (bp + 1) * q ≤ b * q := Nat.mul_le_mul_right q (by omega)
        have hstep' : bp * q + q ≤ b * q := by linarith
        omega
      simp only [hbv, hkle, hbpv, hkple, ↓reduceIte] at hpos
      omega
    exact ⟨hbv, hb2, hnd⟩
  · have hua : u ≤ a := by omega
    simp only [ha, hua, true_and, false_and, ↓reduceIte, zero_sub] at hpos
    right
    have hbpv : v ≤ bp := by
      by_contra hc; simp only [hc, ↓reduceIte, ite_self] at hpos; split_ifs at hpos <;> omega
    have hkple : 7 * a + bp * q - 7 * q ≤ M := by
      by_contra hc; simp only [hbpv, hc, ↓reduceIte, ite_self] at hpos; split_ifs at hpos <;> omega
    have hge_p : 7 * q ≤ 7 * a + bp * q := by
      have : v * q ≤ bp * q := Nat.mul_le_mul_right q hbpv
      omega
    have hbp_le : bp ≤ v + 2 := by
      by_contra hc
      have h3 : (v + 3) * q ≤ bp * q := Nat.mul_le_mul_right q (by omega)
      have h3' : v * q + 3 * q ≤ bp * q := by linarith
      omega
    have hnc : ¬ (7 ≤ bp + d ∧ v ≤ b) := by
      rintro ⟨hge7, hbv⟩
      have hbltd : b < d := by
        by_contra hdb
        have hbp_eq : bp = b - d := by
          rw [hbp, show b + 7 - d = (b - d) + 7 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
      have hbp_eq : bp = b + 7 - d := by
        rw [hbp, Nat.mod_eq_of_lt (by omega)]
      have hb_lt_bp : b + 1 ≤ bp := by omega
      have hge_b : 7 * q ≤ 7 * a + b * q := by
        have : v * q ≤ b * q := Nat.mul_le_mul_right q hbv
        omega
      have hstep : b * q + q ≤ bp * q := by
        have := Nat.mul_le_mul_right q hb_lt_bp
        linarith
      have hkle : 7 * a + b * q - 7 * q ≤ N := by omega
      simp only [hbpv, hkple, hbv, hkle, ↓reduceIte] at hpos
      omega
    rw [← hbp]
    exact ⟨hbpv, hbp_le, hnc⟩

private lemma cut_from_ap (q : ℕ) (aj : Fin 7 → ℕ) (bEquiv : Fin 7 ≃ Fin 7)
    (hb_step : (∀ j : Fin 7, ((bEquiv j).val : ZMod 7) = ((bEquiv 0).val : ZMod 7) + 3 * (j.val : ZMod 7)) ∨
      (∀ j : Fin 7, ((bEquiv j).val : ZMod 7) = ((bEquiv 6).val : ZMod 7) + 3 * ((6 - j.val : ℕ) : ZMod 7)))
    (haj_ap : ∀ j1 j2 j3 : Fin 7, j1.val + j3.val = 2 * j2.val →
      ((7 * aj j1 : ℤ) + (7 * aj j3 : ℤ)) ≡ 2 * (7 * aj j2 : ℤ) [ZMOD (7 * q : ℤ)]) :
    let y : Fin 7 → ℕ := fun i => 7 * aj (bEquiv.symm ⟨(3 * i.val) % 7, Nat.mod_lt _ (by omega)⟩)
    ∃ start : Fin 7, ∀ i1 i2 i3 : Fin 7,
      ((i1.val + 7 - start.val) % 7) + ((i3.val + 7 - start.val) % 7) =
        2 * ((i2.val + 7 - start.val) % 7) →
      ((y i1 : ℤ) + (y i3 : ℤ)) ≡ 2 * (y i2 : ℤ) [ZMOD (7 * q : ℤ)] := by
  intro y
  have hu3 : IsUnit (3 : ZMod 7) := by decide
  have h7z : (7 : ZMod 7) = 0 := by decide
  have hrhs_cast : ∀ (i start : Fin 7),
      (((i.val + 7 - start.val) % 7 : ℕ) : ZMod 7) = (i.val : ZMod 7) - (start.val : ZMod 7) := by
    intro i start
    have hge : start.val ≤ i.val + 7 := by omega
    have h1 := (ZMod.natCast_eq_natCast_iff' ((i.val + 7 - start.val) % 7)
      (i.val + 7 - start.val) 7).mpr (Nat.mod_mod _ _)
    rw [h1, Nat.cast_sub hge]
    push_cast
    rw [h7z, add_zero]
  rcases hb_step with hfwd | hbwd
  · let start : Fin 7 := ⟨(5 * (bEquiv 0).val) % 7, Nat.mod_lt _ (by omega)⟩
    refine ⟨start, fun i1 i2 i3 heq => ?_⟩
    have hj_pos : ∀ i : Fin 7,
        (bEquiv.symm ⟨(3 * i.val) % 7, Nat.mod_lt _ (by omega)⟩).val =
          (i.val + 7 - start.val) % 7 := by
      intro i
      set j := bEquiv.symm ⟨(3 * i.val) % 7, Nat.mod_lt _ (by omega)⟩
      have hbj_eq : (bEquiv j).val = (3 * i.val) % 7 := congrArg Fin.val (bEquiv.apply_symm_apply _)
      have hbj_cast : ((bEquiv j).val : ZMod 7) = 3 * (i.val : ZMod 7) := by
        rw [hbj_eq]
        have := (ZMod.natCast_eq_natCast_iff' ((3 * i.val) % 7) (3 * i.val) 7).mpr (Nat.mod_mod _ _)
        push_cast at this; exact this
      have hst_cast : (3 : ZMod 7) * (start.val : ZMod 7) = ((bEquiv 0).val : ZMod 7) := by
        dsimp [start]
        have h1 : (3 * ((5 * (bEquiv 0).val) % 7)) % 7 = (bEquiv 0).val % 7 := by omega
        have := (ZMod.natCast_eq_natCast_iff' _ _ 7).mpr h1
        push_cast at this
        simpa [Nat.mod_eq_of_lt (bEquiv 0).isLt] using this
      have hjc : (3 : ZMod 7) * (j.val : ZMod 7) =
          3 * ((i.val : ZMod 7) - (start.val : ZMod 7)) := by
        linear_combination (hfwd j).symm + hbj_cast + hst_cast
      have hjc2 : (j.val : ZMod 7) = (i.val : ZMod 7) - (start.val : ZMod 7) :=
        hu3.mul_left_cancel hjc
      have hfin := (ZMod.natCast_eq_natCast_iff' j.val ((i.val + 7 - start.val) % 7) 7).mp
        (hjc2.trans (hrhs_cast i start).symm)
      rwa [Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at hfin
    apply haj_ap
    rw [hj_pos i1, hj_pos i2, hj_pos i3]
    exact heq
  · let start : Fin 7 := ⟨(5 * (bEquiv 6).val) % 7, Nat.mod_lt _ (by omega)⟩
    refine ⟨start, fun i1 i2 i3 heq => ?_⟩
    have hj_pos : ∀ i : Fin 7,
        6 - (bEquiv.symm ⟨(3 * i.val) % 7, Nat.mod_lt _ (by omega)⟩).val =
          (i.val + 7 - start.val) % 7 := by
      intro i
      set j := bEquiv.symm ⟨(3 * i.val) % 7, Nat.mod_lt _ (by omega)⟩
      have hbj_eq : (bEquiv j).val = (3 * i.val) % 7 := congrArg Fin.val (bEquiv.apply_symm_apply _)
      have hbj_cast : ((bEquiv j).val : ZMod 7) = 3 * (i.val : ZMod 7) := by
        rw [hbj_eq]
        have := (ZMod.natCast_eq_natCast_iff' ((3 * i.val) % 7) (3 * i.val) 7).mpr (Nat.mod_mod _ _)
        push_cast at this; exact this
      have hst_cast : (3 : ZMod 7) * (start.val : ZMod 7) = ((bEquiv 6).val : ZMod 7) := by
        dsimp [start]
        have h1 : (3 * ((5 * (bEquiv 6).val) % 7)) % 7 = (bEquiv 6).val % 7 := by omega
        have := (ZMod.natCast_eq_natCast_iff' _ _ 7).mpr h1
        push_cast at this
        simpa [Nat.mod_eq_of_lt (bEquiv 6).isLt] using this
      have hjc : (3 : ZMod 7) * ((6 - j.val : ℕ) : ZMod 7) =
          3 * ((i.val : ZMod 7) - (start.val : ZMod 7)) := by
        linear_combination (hbwd j).symm + hbj_cast + hst_cast
      have hjc2 : ((6 - j.val : ℕ) : ZMod 7) = (i.val : ZMod 7) - (start.val : ZMod 7) :=
        hu3.mul_left_cancel hjc
      have hfin := (ZMod.natCast_eq_natCast_iff' (6 - j.val) ((i.val + 7 - start.val) % 7) 7).mp
        (hjc2.trans (hrhs_cast i start).symm)
      rwa [Nat.mod_eq_of_lt (by omega : 6 - j.val < 7),
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at hfin
    apply haj_ap
    have p1 := hj_pos i1; have p2 := hj_pos i2; have p3 := hj_pos i3
    have l1 := (bEquiv.symm ⟨(3 * i1.val) % 7, Nat.mod_lt _ (by omega)⟩).isLt
    have l2 := (bEquiv.symm ⟨(3 * i2.val) % 7, Nat.mod_lt _ (by omega)⟩).isLt
    have l3 := (bEquiv.symm ⟨(3 * i3.val) % 7, Nat.mod_lt _ (by omega)⟩).isLt
    omega

private lemma contra_22 (q u N M : ℕ) (hq : 7 < q)
    (huv : 7 * u + 2 * q = 7 * q + 1) (hN : N ≤ 3 * q - 4) (hM : M ≤ 3 * q - 4)
    (aj : Fin 7 → ℕ) (haj : ∀ j, aj j < q) (bEquiv : Fin 7 ≃ Fin 7)
    (hcut : ∃ start : Fin 7, ∀ i1 i2 i3 : Fin 7,
      ((i1.val + 7 - start.val) % 7) + ((i3.val + 7 - start.val) % 7) =
        2 * ((i2.val + 7 - start.val) % 7) →
      ((7 * aj (bEquiv.symm ⟨(3 * i1.val) % 7, Nat.mod_lt _ (by omega)⟩) : ℤ) +
        (7 * aj (bEquiv.symm ⟨(3 * i3.val) % 7, Nat.mod_lt _ (by omega)⟩) : ℤ)) ≡
        2 * (7 * aj (bEquiv.symm ⟨(3 * i2.val) % 7, Nat.mod_lt _ (by omega)⟩) : ℤ) [ZMOD (7 * q : ℤ)])
    (hall : ∀ b : Fin 7, canBePos 2 2 b = true →
      termVal q u 2 N M (aj (bEquiv.symm b)) b.val ((b.val + 7 - 2) % 7) = 1) :
    False := by
  let f : Fin 7 → Fin 7 := fun i => bEquiv.symm ⟨(3 * i.val) % 7, Nat.mod_lt _ (by omega)⟩
  let y : Fin 7 → ℕ := fun i => 7 * aj (f i)
  have hT0 : termVal q u 2 N M (aj (f 0)) 0 5 = 1 := by
    simpa [f] using hall 0 (by decide)
  have hT2 : termVal q u 2 N M (aj (f 2)) 6 4 = 1 := by
    simpa [f] using hall 6 (by decide)
  have hT4 : termVal q u 2 N M (aj (f 4)) 5 3 = 1 := by
    simpa [f] using hall 5 (by decide)
  have hT5 : termVal q u 2 N M (aj (f 5)) 1 6 = 1 := by
    simpa [f] using hall 1 (by decide)
  have hT6 : termVal q u 2 N M (aj (f 6)) 4 2 = 1 := by
    simpa [f] using hall 4 (by decide)
  have hy0 : y 0 ≤ N := by
    dsimp [termVal, cVal, kVal] at hT0
    by_cases ha : aj (f 0) < u
    · simp only [ha, show ¬ (u ≤ aj (f 0)) by omega, show (0 : ℕ) < 2 by omega,
        show ¬ ((5 : ℕ) < 2) by omega, true_and, false_and, ↓reduceIte, sub_zero, ite_self] at hT0
      split_ifs at hT0 with hle
      · dsimp [y]; omega
      · omega
    · simp only [ha, show u ≤ aj (f 0) by omega, show ¬ ((2 : ℕ) ≤ 0) by omega,
        show (2 : ℕ) ≤ 5 by omega, true_and, false_and, ↓reduceIte, zero_sub, ite_self] at hT0
      split_ifs at hT0 with hle <;> omega
  have hy5 : y 5 + q ≤ N := by
    dsimp [termVal, cVal, kVal] at hT5
    by_cases ha : aj (f 5) < u
    · simp only [ha, show ¬ (u ≤ aj (f 5)) by omega, show (1 : ℕ) < 2 by omega,
        show ¬ ((6 : ℕ) < 2) by omega, true_and, false_and, ↓reduceIte, sub_zero, ite_self] at hT5
      split_ifs at hT5 with hle
      · dsimp [y]; omega
      · omega
    · simp only [ha, show u ≤ aj (f 5) by omega, show ¬ ((2 : ℕ) ≤ 1) by omega,
        show (2 : ℕ) ≤ 6 by omega, true_and, false_and, ↓reduceIte, zero_sub, ite_self] at hT5
      split_ifs at hT5 with hle <;> omega
  have hy2 : 5 * q + 1 ≤ y 2 ∧ y 2 ≤ M + 3 * q := by
    dsimp [termVal, cVal, kVal] at hT2
    by_cases ha : aj (f 2) < u
    · simp only [ha, show ¬ (u ≤ aj (f 2)) by omega, show ¬ ((6 : ℕ) < 2) by omega,
        show ¬ ((4 : ℕ) < 2) by omega, and_false, false_and, ↓reduceIte, ite_self] at hT2; omega
    · simp only [ha, show u ≤ aj (f 2) by omega, show (2 : ℕ) ≤ 6 by omega,
        show (2 : ℕ) ≤ 4 by omega, true_and, false_and, ↓reduceIte, zero_sub, ite_self] at hT2
      split_ifs at hT2 with h1 h2
      · omega
      · omega
      · dsimp [y]; omega
      · omega
  have hy4 : 5 * q + 1 ≤ y 4 ∧ N + 2 * q + 1 ≤ y 4 ∧ y 4 ≤ M + 4 * q := by
    dsimp [termVal, cVal, kVal] at hT4
    by_cases ha : aj (f 4) < u
    · simp only [ha, show ¬ (u ≤ aj (f 4)) by omega, show ¬ ((5 : ℕ) < 2) by omega,
        show ¬ ((3 : ℕ) < 2) by omega, and_false, false_and, ↓reduceIte, ite_self] at hT4; omega
    · simp only [ha, show u ≤ aj (f 4) by omega, show (2 : ℕ) ≤ 5 by omega,
        show (2 : ℕ) ≤ 3 by omega, true_and, false_and, ↓reduceIte, zero_sub, ite_self] at hT4
      split_ifs at hT4 with h1 h2
      · omega
      · omega
      · dsimp [y]; omega
      · omega
  have hy6 : N + 3 * q + 1 ≤ y 6 := by
    dsimp [termVal, cVal, kVal] at hT6
    by_cases ha : aj (f 6) < u
    · simp only [ha, show ¬ (u ≤ aj (f 6)) by omega, show ¬ ((4 : ℕ) < 2) by omega,
        show ¬ ((2 : ℕ) < 2) by omega, and_false, false_and, ↓reduceIte, ite_self] at hT6; omega
    · simp only [ha, show u ≤ aj (f 6) by omega, show (2 : ℕ) ≤ 4 by omega,
        show (2 : ℕ) ≤ 2 by omega, true_and, false_and, ↓reduceIte, zero_sub, ite_self] at hT6
      split_ifs at hT6 with h1 h2
      · omega
      · omega
      · dsimp [y]; omega
      · omega
  exact no_five_type1 q N M hq hN hM y (fun i => by dsimp [y]; have := haj (f i); omega)
    hcut hy0 hy2.1 hy2.2 hy4.1 hy4.2.1 hy4.2.2 hy5 hy6

private lemma contra_55 (q u N M : ℕ) (hq : 7 < q)
    (huv : 7 * u + 5 * q = 7 * q + 1) (hN : N ≤ 3 * q - 4) (hM : M ≤ 3 * q - 4)
    (aj : Fin 7 → ℕ) (bEquiv : Fin 7 ≃ Fin 7)
    (hcut : ∃ start : Fin 7, ∀ i1 i2 i3 : Fin 7,
      ((i1.val + 7 - start.val) % 7) + ((i3.val + 7 - start.val) % 7) =
        2 * ((i2.val + 7 - start.val) % 7) →
      ((7 * aj (bEquiv.symm ⟨(3 * i1.val) % 7, Nat.mod_lt _ (by omega)⟩) : ℤ) +
        (7 * aj (bEquiv.symm ⟨(3 * i3.val) % 7, Nat.mod_lt _ (by omega)⟩) : ℤ)) ≡
        2 * (7 * aj (bEquiv.symm ⟨(3 * i2.val) % 7, Nat.mod_lt _ (by omega)⟩) : ℤ) [ZMOD (7 * q : ℤ)])
    (hall : ∀ b : Fin 7, canBePos 5 5 b = true →
      termVal q u 5 N M (aj (bEquiv.symm b)) b.val ((b.val + 7 - 5) % 7) = 1) :
    False := by
  let f : Fin 7 → Fin 7 := fun i => bEquiv.symm ⟨(3 * i.val) % 7, Nat.mod_lt _ (by omega)⟩
  let y : Fin 7 → ℕ := fun i => 7 * aj (f i)
  have hT0 : termVal q u 5 N M (aj (f 0)) 0 2 = 1 := by
    simpa [f] using hall 0 (by decide)
  have hT1 : termVal q u 5 N M (aj (f 1)) 3 5 = 1 := by
    simpa [f] using hall 3 (by decide)
  have hT3 : termVal q u 5 N M (aj (f 3)) 2 4 = 1 := by
    simpa [f] using hall 2 (by decide)
  have hT5 : termVal q u 5 N M (aj (f 5)) 1 3 = 1 := by
    simpa [f] using hall 1 (by decide)
  have hT6 : termVal q u 5 N M (aj (f 6)) 4 6 = 1 := by
    simpa [f] using hall 4 (by decide)
  have hy0 : M + 1 ≤ y 0 + 2 * q ∧ y 0 ≤ 2 * q := by
    dsimp [termVal, cVal, kVal] at hT0
    by_cases ha : aj (f 0) < u
    · simp only [ha, show ¬ (u ≤ aj (f 0)) by omega, show (0 : ℕ) < 5 by omega,
        show (2 : ℕ) < 5 by omega, true_and, false_and, ↓reduceIte, sub_zero, ite_self] at hT0
      split_ifs at hT0 with h1 h2
      · omega
      · dsimp [y]; omega
      · omega
      · omega
    · simp only [ha, show u ≤ aj (f 0) by omega, show ¬ ((5 : ℕ) ≤ 0) by omega,
        show ¬ ((5 : ℕ) ≤ 2) by omega, and_false, false_and, ↓reduceIte, ite_self] at hT0; omega
  have hy1 : 2 * q + 1 ≤ y 1 ∧ y 1 ≤ M + 2 * q := by
    dsimp [termVal, cVal, kVal] at hT1
    by_cases ha : aj (f 1) < u
    · simp only [ha, show ¬ (u ≤ aj (f 1)) by omega, show (3 : ℕ) < 5 by omega,
        show ¬ ((5 : ℕ) < 5) by omega, true_and, false_and, ↓reduceIte, sub_zero, ite_self] at hT1
      split_ifs at hT1 with hle <;> omega
    · simp only [ha, show u ≤ aj (f 1) by omega, show ¬ ((5 : ℕ) ≤ 3) by omega,
        show (5 : ℕ) ≤ 5 by omega, true_and, false_and, ↓reduceIte, zero_sub, ite_self] at hT1
      split_ifs at hT1 <;> (try dsimp [y]; omega)
  have hy3 : y 3 + 2 * q ≤ N := by
    dsimp [termVal, cVal, kVal] at hT3
    by_cases ha : aj (f 3) < u
    · simp only [ha, show ¬ (u ≤ aj (f 3)) by omega, show (2 : ℕ) < 5 by omega,
        show (4 : ℕ) < 5 by omega, true_and, false_and, ↓reduceIte, sub_zero, ite_self] at hT3
      split_ifs at hT3 with h1 h2
      · omega
      · dsimp [y]; omega
      · omega
      · omega
    · simp only [ha, show u ≤ aj (f 3) by omega, show ¬ ((5 : ℕ) ≤ 2) by omega,
        show ¬ ((5 : ℕ) ≤ 4) by omega, and_false, false_and, ↓reduceIte, ite_self] at hT3; omega
  have hy5 : y 5 + q ≤ N := by
    dsimp [termVal, cVal, kVal] at hT5
    by_cases ha : aj (f 5) < u
    · simp only [ha, show ¬ (u ≤ aj (f 5)) by omega, show (1 : ℕ) < 5 by omega,
        show (3 : ℕ) < 5 by omega, true_and, false_and, ↓reduceIte, sub_zero, ite_self] at hT5
      split_ifs at hT5 with h1 h2
      · omega
      · dsimp [y]; omega
      · omega
      · omega
    · simp only [ha, show u ≤ aj (f 5) by omega, show ¬ ((5 : ℕ) ≤ 1) by omega,
        show ¬ ((5 : ℕ) ≤ 3) by omega, and_false, false_and, ↓reduceIte, ite_self] at hT5; omega
  have hy6 : 2 * q + 1 ≤ y 6 ∧ y 6 ≤ M + q := by
    dsimp [termVal, cVal, kVal] at hT6
    by_cases ha : aj (f 6) < u
    · simp only [ha, show ¬ (u ≤ aj (f 6)) by omega, show (4 : ℕ) < 5 by omega,
        show ¬ ((6 : ℕ) < 5) by omega, true_and, false_and, ↓reduceIte, sub_zero, ite_self] at hT6
      split_ifs at hT6 with hle <;> omega
    · simp only [ha, show u ≤ aj (f 6) by omega, show ¬ ((5 : ℕ) ≤ 4) by omega,
        show (5 : ℕ) ≤ 6 by omega, true_and, false_and, ↓reduceIte, zero_sub, ite_self] at hT6
      split_ifs at hT6 <;> (try dsimp [y]; omega)
  exact no_five_type2 q N M hq hN hM y hcut hy0.1 hy0.2 hy1.1 hy1.2 hy3 hy5 hy6.1 hy6.2

private lemma sum_termVal_le_four (q u v d N M : ℕ)
    (hq : 7 < q) (huq : u < q) (hv1 : 1 ≤ v) (hv7 : v < 7) (hd1 : 1 ≤ d) (hd7 : d < 7)
    (huv : 7 * u + v * q = 7 * q + 1)
    (hN : N ≤ 3 * q - 4) (hM : M ≤ 3 * q - 4) (hNM : N ≤ M + q) (hMN : M ≤ N + q)
    (aj : Fin 7 → ℕ) (haj : ∀ j, aj j < q) (bEquiv : Fin 7 ≃ Fin 7)
    (hb_step : (∀ j : Fin 7,
        ((bEquiv j).val : ZMod 7) = ((bEquiv 0).val : ZMod 7) - (v : ZMod 7) * (d : ZMod 7) * (j.val : ZMod 7)) ∨
      (∀ j : Fin 7,
        ((bEquiv j).val : ZMod 7) = ((bEquiv 0).val : ZMod 7) + (v : ZMod 7) * (d : ZMod 7) * (j.val : ZMod 7)))
    (haj_ap : ∀ j1 j2 j3 : Fin 7, j1.val + j3.val = 2 * j2.val →
      ((7 * aj j1 : ℤ) + (7 * aj j3 : ℤ)) ≡ 2 * (7 * aj j2 : ℤ) [ZMOD (7 * q : ℤ)]) :
    ∑ j : Fin 7, termVal q u v N M (aj j) (bEquiv j).val (((bEquiv j).val + 7 - d) % 7) ≤ 4 := by
  let TB : Fin 7 → ℤ := fun b => termVal q u v N M (aj (bEquiv.symm b)) b.val ((b.val + 7 - d) % 7)
  have hsum : ∑ j : Fin 7, termVal q u v N M (aj j) (bEquiv j).val (((bEquiv j).val + 7 - d) % 7) =
      ∑ b : Fin 7, TB b := by
    have := (Equiv.sum_comp bEquiv.symm
      (fun j => termVal q u v N M (aj j) (bEquiv j).val (((bEquiv j).val + 7 - d) % 7))).symm
    simpa [TB] using this
  rw [hsum]
  let S := Finset.univ.filter (fun b : Fin 7 => canBePos ⟨v, hv7⟩ ⟨d, hd7⟩ b = true)
  have hTB1 : ∀ b, TB b ≤ 1 := fun b => termVal_le_one q u v N M _ _ _
  have hTB0 : ∀ b, b ∉ S → TB b ≤ 0 := by
    intro b hb
    by_contra hgt
    have hpos : 0 < TB b := by omega
    have hcan := termVal_pos_imp_canBePos q u v d N M (aj (bEquiv.symm b)) b.val
      ((b.val + 7 - d) % 7) hq huq hv1 hv7 hd1 hd7 huv hN hM hNM hMN (haj _) b.isLt rfl hpos
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcan⟩)
  have hmk_step : (v : ZMod 7) * (d : ZMod 7) = 4 →
      (∀ j : Fin 7, ((bEquiv j).val : ZMod 7) = ((bEquiv 0).val : ZMod 7) + 3 * (j.val : ZMod 7)) ∨
      (∀ j : Fin 7, ((bEquiv j).val : ZMod 7) =
        ((bEquiv 6).val : ZMod 7) + 3 * ((6 - j.val : ℕ) : ZMod 7)) := by
    intro hvd4
    have h7z : (7 : ZMod 7) = 0 := by decide
    rcases hb_step with h1 | h2
    · left
      intro j
      rw [h1 j, hvd4]
      linear_combination -(j.val : ZMod 7) * h7z
    · right
      intro j
      have h2j := h2 j
      have h26 := h2 6
      rw [hvd4] at h2j h26
      rw [Nat.cast_sub (by omega : j.val ≤ 6)]
      push_cast
      have h6v : ((6 : Fin 7).val : ZMod 7) = 6 := by decide
      rw [h6v] at h26
      linear_combination h2j - h26 - (6 : ZMod 7) * h7z + (j.val : ZMod 7) * h7z
  by_cases h22 : v = 2 ∧ d = 2
  · obtain ⟨rfl, rfl⟩ := h22
    by_contra hgt
    have h5 : (S.card : ℤ) ≤ ∑ b : Fin 7, TB b := by
      have hc : S.card = 5 := canBePos_22_card
      omega
    have hall := all_eq_one_of_sum_eq_card TB S hTB1 hTB0 h5
    have hcut := cut_from_ap q aj bEquiv (hmk_step (by decide)) haj_ap
    exact contra_22 q u N M hq huv hN hM aj haj bEquiv hcut
      (fun b hb => hall b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩))
  · by_cases h55 : v = 5 ∧ d = 5
    · obtain ⟨rfl, rfl⟩ := h55
      by_contra hgt
      have h5 : (S.card : ℤ) ≤ ∑ b : Fin 7, TB b := by
        have hc : S.card = 5 := canBePos_55_card
        omega
      have hall := all_eq_one_of_sum_eq_card TB S hTB1 hTB0 h5
      have hcut := cut_from_ap q aj bEquiv (hmk_step (by decide)) haj_ap
      exact contra_55 q u N M hq huv hN hM aj bEquiv hcut
        (fun b hb => hall b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩))
    · have hle := sum_fin7_le_of_filter TB S hTB1 hTB0
      have hcard : S.card ≤ 4 := canBePos_card_le_four ⟨v, hv7⟩ ⟨d, hd7⟩ hv1 hd1
        (by tauto) (by tauto)
      omega

private lemma le_div_iff_add_le (q r n k s : ℕ) (hq : 7 < q) (hr : 0 < r)
    (hs : s < 7 * q) (hmod : (r * k + s) % (7 * q) = n % (7 * q))
    (hs_small : s < 7 ∨ (q ≤ s ∧ s < q + 7)) :
    r * k + s ≤ n ↔ (s / q) * q ≤ n ∧ k ≤ (n - (s / q) * q) / r := by
  have hsq : (s / q) * q ≤ s := Nat.div_mul_le_self s q
  have hs_rem : s - (s / q) * q < 7 := by
    rcases hs_small with h1 | ⟨h2, h3⟩
    · have hd0 : s / q = 0 := Nat.div_eq_of_lt (by omega)
      rw [hd0]; omega
    · have hd1 : s / q = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [hd1]; omega
  constructor
  · intro h
    refine ⟨by omega, (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; omega)⟩
  · rintro ⟨hqn, h⟩
    have hrm : r * k ≤ n - (s / q) * q := by
      have := (Nat.le_div_iff_mul_le hr).mp h
      linarith
    by_contra hgt
    have hpos : 0 < r * k + s - n := by omega
    have hlt : r * k + s - n < 7 * q := by omega
    have hcast : ((r * k + s : ℕ) : ZMod (7 * q)) = (n : ZMod (7 * q)) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
    have hsub : ((r * k + s - n : ℕ) : ZMod (7 * q)) = 0 := by
      rw [Nat.cast_sub (by omega), hcast, sub_self]
    have hdiv : 7 * q ∣ (r * k + s - n) := (ZMod.natCast_eq_zero_iff _ _).mp hsub
    have hle := Nat.le_of_dvd hpos hdiv
    omega

private lemma ite_coeff_eq_kVal (q u v N k a b : ℕ) (hq : q.Prime) (h7q : 7 < q)
    (hu1 : 1 ≤ u) (huq : u < q) (hv1 : 1 ≤ v) (hv7 : v < 7)
    (huv : 7 * u + v * q = 7 * q + 1)
    (hk : k < 7 * q) (ha : a < q) (hb : b < 7)
    (hmod : (7 * a + b * q) % (7 * q) = k) :
    (if k ≤ N then (cyclotomic (7 * q) ℤ).coeff k else 0) =
      if kVal q u v a b ≤ N then cVal u v a b else 0 := by
  have hck : (cyclotomic (7 * q) ℤ).coeff k = cVal u v a b :=
    cyclotomic_seven_mul_coeff_ab q u v hq h7q hu1 huq hv1 hv7 huv hk ha hb hmod
  rw [hck]
  by_cases hp : a < u ∧ b < v
  · have hkeq : k = kVal q u v a b := by
      dsimp [kVal]; rw [if_pos hp]
      have hlt : 7 * a + b * q < 7 * q := by nlinarith
      rw [Nat.mod_eq_of_lt hlt] at hmod
      exact hmod.symm
    rw [hkeq]
  · by_cases hn' : u ≤ a ∧ v ≤ b
    · have hkeq : k = kVal q u v a b := by
        dsimp [kVal]; rw [if_neg hp]
        have hge : 7 * q ≤ 7 * a + b * q := by nlinarith
        have hlt' : 7 * a + b * q < 14 * q := by nlinarith
        have hlt : 7 * a + b * q - 7 * q < 7 * q := by omega
        rw [← Nat.sub_add_cancel hge, Nat.add_mod_right, Nat.mod_eq_of_lt hlt] at hmod
        exact hmod.symm
      rw [hkeq]
    · have h0 : cVal u v a b = 0 := by dsimp [cVal]; simp [hp, hn']
      simp [h0]

private lemma case_distinct_primes (q r : ℕ) (hq : q.Prime) (hr : r.Prime)
    (h7q : 7 < q) (hqr : q < r) (i : ℕ) :
    |(cyclotomic (7 * q * r) ℤ).coeff i| ≤ 4 := by
  have hcop7q : Nat.Coprime 7 q := by
    rw [Nat.coprime_comm]
    exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) h7q)
  have hcop7r : Nat.Coprime 7 r := by
    rw [Nat.coprime_comm]
    exact hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hcopqr : Nat.Coprime q r := by
    rw [Nat.coprime_comm]
    exact hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos hqr)
  have hcop7q_r : Nat.Coprime (7 * q) r := hcop7r.mul_left hcopqr
  have htot : (7 * q * r).totient = 6 * (q - 1) * (r - 1) := by
    rw [Nat.totient_mul hcop7q_r, Nat.totient_mul hcop7q,
      Nat.totient_prime (by norm_num), Nat.totient_prime hq, Nat.totient_prime hr]
  by_cases hi_gt : (7 * q * r).totient < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic]; exact hi_gt)]
    norm_num
  have hi_le : i ≤ (7 * q * r).totient := Nat.le_of_not_lt hi_gt
  suffices hhalf : ∀ n : ℕ, n ≤ 3 * (q - 1) * (r - 1) →
      |(cyclotomic (7 * q * r) ℤ).coeff n| ≤ 4 by
    by_cases hle : i ≤ 3 * (q - 1) * (r - 1)
    · exact hhalf i hle
    · rw [← cyclotomic_coeff_symm (7 * q * r) (by nlinarith) i hi_le]
      apply hhalf
      rw [htot]
      have h2 : 6 * (q - 1) * (r - 1) = 2 * (3 * (q - 1) * (r - 1)) := by ring
      omega
  intro n hn
  obtain ⟨u, v, hu1, huq, hv1, hv7, huv⟩ := exists_uv q hq h7q
  obtain ⟨rinv, hrinv, hkap⟩ := kaplan_coeff_formula q r hq hr h7q hqr
  have hN_le : n / r ≤ 3 * q - 4 := by
    have hlt : n < (3 * q - 3) * r := by
      have h1 : 3 * (q - 1) * (r - 1) + 3 * (q - 1) = (3 * q - 3) * r := by
        zify [show 1 ≤ q by omega, show 1 ≤ r by omega, show 3 ≤ 3 * q by omega]
        ring
      omega
    have hdiv : n / r < 3 * q - 3 := (Nat.div_lt_iff_lt_mul hr.pos).mpr hlt
    omega
  have h7q_pos : 0 < 7 * q := by omega
  let kj : Fin 7 → ℕ := fun j => ((n + 7 * q - j.val) * rinv) % (7 * q)
  let kpj : Fin 7 → ℕ := fun j => ((n + 7 * q - q - j.val) * rinv) % (7 * q)
  let c : ℕ → ℤ := fun k => (cyclotomic (7 * q) ℤ).coeff k
  have hAn : (cyclotomic (7 * q * r) ℤ).coeff n =
      ∑ j : Fin 7,
        ((if r * kj j + j.val ≤ n then c (kj j) else 0) -
         (if r * kpj j + q + j.val ≤ n then c (kpj j) else 0)) := by
    rw [hkap n, ← Fin.sum_univ_eq_sum_range]
  have hkj_lt : ∀ j : Fin 7, kj j < 7 * q := fun j => Nat.mod_lt _ h7q_pos
  have hkpj_lt : ∀ j : Fin 7, kpj j < 7 * q := fun j => Nat.mod_lt _ h7q_pos
  have hkj_mod : ∀ j : Fin 7, (r * kj j + j.val) % (7 * q) = n % (7 * q) := by
    intro j
    have h1 : (r * kj j) % (7 * q) = (n + 7 * q - j.val) % (7 * q) := by
      dsimp [kj]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      calc (r * ((n + 7 * q - j.val) * rinv)) % (7 * q)
          = ((r * rinv) * (n + 7 * q - j.val)) % (7 * q) := by ring_nf
        _ = (((r * rinv) % (7 * q)) * ((n + 7 * q - j.val) % (7 * q))) % (7 * q) :=
            Nat.mul_mod _ _ _
        _ = (n + 7 * q - j.val) % (7 * q) := by rw [hrinv, one_mul, Nat.mod_mod]
    rw [Nat.add_mod, h1, ← Nat.add_mod, Nat.sub_add_cancel (by have := j.isLt; omega),
      Nat.add_mod_right]
  have hkpj_mod : ∀ j : Fin 7, (r * kpj j + (q + j.val)) % (7 * q) = n % (7 * q) := by
    intro j
    have h1 : (r * kpj j) % (7 * q) = (n + 7 * q - q - j.val) % (7 * q) := by
      dsimp [kpj]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      calc (r * ((n + 7 * q - q - j.val) * rinv)) % (7 * q)
          = ((r * rinv) * (n + 7 * q - q - j.val)) % (7 * q) := by ring_nf
        _ = (((r * rinv) % (7 * q)) * ((n + 7 * q - q - j.val) % (7 * q))) % (7 * q) :=
            Nat.mul_mod _ _ _
        _ = (n + 7 * q - q - j.val) % (7 * q) := by rw [hrinv, one_mul, Nat.mod_mod]
    rw [Nat.add_mod, h1, ← Nat.add_mod,
      show n + 7 * q - q - j.val + (q + j.val) = n + 7 * q by have := j.isLt; omega,
      Nat.add_mod_right]
  have hkj_le_iff : ∀ j : Fin 7, r * kj j + j.val ≤ n ↔ kj j ≤ n / r := by
    intro j
    have h1 := le_div_iff_add_le q r n (kj j) j.val h7q hr.pos
      (by have := j.isLt; omega) (hkj_mod j) (Or.inl j.isLt)
    have hdiv0 : j.val / q = 0 := Nat.div_eq_of_lt (by have := j.isLt; omega)
    simpa [hdiv0] using h1
  have hkpj_le_iff : ∀ j : Fin 7,
      r * kpj j + q + j.val ≤ n ↔ q ≤ n ∧ kpj j ≤ (n - q) / r := by
    intro j
    have h1 := le_div_iff_add_le q r n (kpj j) (q + j.val) h7q hr.pos
      (by have := j.isLt; omega) (hkpj_mod j) (Or.inr ⟨by omega, by have := j.isLt; omega⟩)
    have hdiv1 : (q + j.val) / q = 1 := by
      apply Nat.div_eq_of_lt_le <;> (have := j.isLt; omega)
    rw [show r * kpj j + q + j.val = r * kpj j + (q + j.val) by omega]
    simpa [hdiv1] using h1
  -- Edge case: n < q
  by_cases hqn : n < q
  · have hNr0 : n / r = 0 := Nat.div_eq_of_lt (lt_trans hqn hqr)
    rw [hAn]
    have hsum_le := Finset.abs_sum_le_sum_abs
      (fun j : Fin 7 => (if r * kj j + j.val ≤ n then c (kj j) else 0) -
        (if r * kpj j + q + j.val ≤ n then c (kpj j) else 0)) Finset.univ
    have hterm_le : ∀ j : Fin 7,
        |(if r * kj j + j.val ≤ n then c (kj j) else 0) -
         (if r * kpj j + q + j.val ≤ n then c (kpj j) else 0)| ≤
        if kj j = 0 then (1 : ℤ) else 0 := by
      intro j
      have hf2 : ¬ (r * kpj j + q + j.val ≤ n) := by omega
      simp only [if_neg hf2, sub_zero, hkj_le_iff, hNr0]
      by_cases hk0 : kj j = 0
      · simp only [hk0, le_refl, ↓reduceIte]
        exact cyclotomic_seven_mul_abs_le_one q hq h7q 0
      · have hne : ¬ (kj j ≤ 0) := by omega
        simp only [hne, hk0, ↓reduceIte, abs_zero, le_refl]
    have hcard_le : (∑ j : Fin 7, if kj j = 0 then (1 : ℤ) else 0) ≤ 1 := by
      have hinj : ∀ j1 j2 : Fin 7, kj j1 = 0 → kj j2 = 0 → j1 = j2 := by
        intro j1 j2 h1 h2
        have m1 := hkj_mod j1; have m2 := hkj_mod j2
        rw [h1, mul_zero, zero_add, Nat.mod_eq_of_lt (by have := j1.isLt; omega)] at m1
        rw [h2, mul_zero, zero_add, Nat.mod_eq_of_lt (by have := j2.isLt; omega)] at m2
        exact Fin.ext (m1.trans m2.symm)
      by_cases hex : ∃ j0 : Fin 7, kj j0 = 0
      · obtain ⟨j0, hj0⟩ := hex
        rw [Finset.sum_eq_single j0]
        · simp [hj0]
        · intro j _ hne; rw [if_neg]; intro h; exact hne (hinj j j0 h hj0)
        · intro h; exact absurd (Finset.mem_univ j0) h
      · push Not at hex
        have : (∑ j : Fin 7, if kj j = 0 then (1 : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg (hex j)
        linarith
    have h2 : ∑ j : Fin 7,
        |(if r * kj j + j.val ≤ n then c (kj j) else 0) -
         (if r * kpj j + q + j.val ≤ n then c (kpj j) else 0)| ≤
        ∑ j : Fin 7, if kj j = 0 then (1 : ℤ) else 0 :=
      Finset.sum_le_sum fun j _ => hterm_le j
    linarith
  -- Main case: q <= n
  have hqn' : q ≤ n := Nat.le_of_not_lt hqn
  set N : ℕ := n / r
  set M : ℕ := (n - q) / r
  have hM_le_N : M ≤ N := Nat.div_le_div_right (Nat.sub_le n q)
  have hN_le_M1 : N ≤ M + 1 := by
    have h1 : n ≤ (n - q) + r := by omega
    have h2 : n / r ≤ ((n - q) + r) / r := Nat.div_le_div_right h1
    rwa [Nat.add_div_right _ hr.pos] at h2
  have hM_le : M ≤ 3 * q - 4 := le_trans hM_le_N hN_le
  have hNM : N ≤ M + q := by omega
  have hMN : M ≤ N + q := by omega
  let d : ℕ := rinv % 7
  have hd_lt : d < 7 := Nat.mod_lt _ (by omega)
  have hrd : (r * d) % 7 = 1 := by
    have h1 := congrArg (· % 7) hrinv
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 7 q)] at h1
    norm_num at h1
    dsimp [d]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    exact h1
  have hd1 : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero, Nat.zero_mod] at hrd
    omega
  have : NeZero q := ⟨hq.ne_zero⟩
  have h7z : (7 : ZMod 7) = 0 := by decide
  let aj : Fin 7 → ℕ := fun j => ((kj j : ZMod q) * (7 : ZMod q)⁻¹).val
  let bj : Fin 7 → ℕ := fun j => ((kj j : ZMod 7) * (q : ZMod 7)⁻¹).val
  let bpj : Fin 7 → ℕ := fun j => (bj j + 7 - d) % 7
  have haj_lt : ∀ j, aj j < q := fun j => ZMod.val_lt _
  have hbj_lt : ∀ j, bj j < 7 := fun j => ZMod.val_lt _
  have hbpj_lt : ∀ j, bpj j < 7 := fun j => Nat.mod_lt _ (by omega)
  have hkj_ab : ∀ j : Fin 7, (7 * aj j + bj j * q) % (7 * q) = kj j := by
    intro j
    have huq7 : IsUnit (7 : ZMod q) := (ZMod.isUnit_iff_coprime 7 q).mpr hcop7q
    have hu7q : IsUnit (q : ZMod 7) := (ZMod.isUnit_iff_coprime q 7).mpr hcop7q.symm
    have hq_eq : (7 * aj j + bj j * q) % q = kj j % q := by
      have hcast : ((7 * aj j + bj j * q : ℕ) : ZMod q) = (kj j : ZMod q) := by
        push_cast; rw [ZMod.natCast_self, mul_zero, add_zero]
        dsimp [aj]; rw [ZMod.natCast_zmod_val, mul_comm (7 : ZMod q), mul_assoc,
          ZMod.inv_mul_of_unit _ huq7, mul_one]
      exact (ZMod.natCast_eq_natCast_iff' _ _ q).mp hcast
    have h7_eq : (7 * aj j + bj j * q) % 7 = kj j % 7 := by
      have hcast : ((7 * aj j + bj j * q : ℕ) : ZMod 7) = (kj j : ZMod 7) := by
        push_cast; rw [h7z, zero_mul, zero_add]
        dsimp [bj]; rw [ZMod.natCast_zmod_val, mul_assoc,
          ZMod.inv_mul_of_unit _ hu7q, mul_one]
      exact (ZMod.natCast_eq_natCast_iff' _ _ 7).mp hcast
    have h7q_eq : (7 * aj j + bj j * q) ≡ kj j [MOD 7 * q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop7q).mp ⟨h7_eq, hq_eq⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hkj_lt j)] at h7q_eq
    exact h7q_eq
  have hkpj_ab : ∀ j : Fin 7, (7 * aj j + bpj j * q) % (7 * q) = kpj j := by
    intro j
    have hdiff_mod : (r * kpj j + q) % (7 * q) = (r * kj j) % (7 * q) := by
      have h1 := hkpj_mod j; have h2 := hkj_mod j
      have hc1 : ((r * kpj j + (q + j.val) : ℕ) : ZMod (7 * q)) =
          ((r * kj j + j.val : ℕ) : ZMod (7 * q)) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (h1.trans h2.symm)
      push_cast at hc1
      have hc2 : ((r * kpj j + q : ℕ) : ZMod (7 * q)) = ((r * kj j : ℕ) : ZMod (7 * q)) := by
        push_cast; linear_combination hc1
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc2
    have hq_eq : (7 * aj j + bpj j * q) % q = kpj j % q := by
      have hm1 := congrArg (· % q) hdiff_mod
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left q 7), Nat.mod_mod_of_dvd _ (dvd_mul_left q 7)] at hm1
      have hc1 : ((r * kpj j : ℕ) : ZMod q) = ((r * kj j : ℕ) : ZMod q) := by
        have := (ZMod.natCast_eq_natCast_iff' _ _ q).mpr hm1
        push_cast at this ⊢
        simpa [ZMod.natCast_self] using this
      push_cast at hc1
      have hur : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcopqr.symm
      have hc2 : (kpj j : ZMod q) = (kj j : ZMod q) := hur.mul_left_cancel hc1
      have hk_eq : kpj j % q = kj j % q := (ZMod.natCast_eq_natCast_iff' _ _ q).mp hc2
      rw [hk_eq, ← hkj_ab j]
      simp [Nat.add_mod, Nat.mul_mod_left]
    have h7_eq : (7 * aj j + bpj j * q) % 7 = kpj j % 7 := by
      have hm1 := congrArg (· % 7) hdiff_mod
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 7 q), Nat.mod_mod_of_dvd _ (dvd_mul_right 7 q)] at hm1
      have hc1 : ((r * kpj j + q : ℕ) : ZMod 7) = ((r * kj j : ℕ) : ZMod 7) :=
        (ZMod.natCast_eq_natCast_iff' _ _ 7).mpr hm1
      have hkj7 : ((kj j : ℕ) : ZMod 7) = ((bj j * q : ℕ) : ZMod 7) := by
        have := congrArg (· % 7) (hkj_ab j)
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 7 q)] at this
        have h2 := (ZMod.natCast_eq_natCast_iff' _ _ 7).mpr this
        push_cast at h2 ⊢
        rw [h7z, zero_mul, zero_add] at h2
        exact h2.symm
      have hrd7 : ((r : ZMod 7) * (d : ZMod 7)) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff' (r * d) 1 7).mpr (by rw [hrd])
        push_cast at this; exact this
      have hbp7 : (bpj j : ZMod 7) = (bj j : ZMod 7) - (d : ZMod 7) := by
        dsimp [bpj]
        have hge : d ≤ bj j + 7 := by omega
        have h2 : ((bj j + 7 - d : ℕ) : ZMod 7) = ((bj j + 7 - d) % 7 : ℕ) := by
          rw [ZMod.natCast_eq_natCast_iff']; exact (Nat.mod_mod _ _).symm
        rw [← h2, Nat.cast_sub hge]; push_cast; rw [h7z, add_zero]
      have hur : IsUnit (r : ZMod 7) := (ZMod.isUnit_iff_coprime r 7).mpr hcop7r.symm
      have hgoal : ((7 * aj j + bpj j * q : ℕ) : ZMod 7) = (kpj j : ZMod 7) := by
        apply hur.mul_left_cancel
        push_cast at hc1 hkj7 ⊢
        rw [h7z, zero_mul, zero_add, hbp7]
        have hstep : (r : ZMod 7) * (((bj j : ZMod 7) - d) * q) + q =
            (r : ZMod 7) * ((bj j : ZMod 7) * q) := by
          linear_combination -q * hrd7
        rw [← hkj7] at hstep
        linear_combination hstep - hc1
      exact (ZMod.natCast_eq_natCast_iff' _ _ 7).mp hgoal
    have h7q_eq : (7 * aj j + bpj j * q) ≡ kpj j [MOD 7 * q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop7q).mp ⟨h7_eq, hq_eq⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hkpj_lt j)] at h7q_eq
    exact h7q_eq
  -- Rewrite coefficient sum using termVal
  have hAn_term : (cyclotomic (7 * q * r) ℤ).coeff n =
      ∑ j : Fin 7, termVal q u v N M (aj j) (bj j) (bpj j) := by
    rw [hAn]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hkj_le_iff, hkpj_le_iff, hqn', true_and]
    dsimp [termVal, c]
    rw [ite_coeff_eq_kVal q u v N (kj j) (aj j) (bj j) hq h7q hu1 huq hv1 hv7 huv
          (hkj_lt j) (haj_lt j) (hbj_lt j) (hkj_ab j),
        ite_coeff_eq_kVal q u v M (kpj j) (aj j) (bpj j) hq h7q hu1 huq hv1 hv7 huv
          (hkpj_lt j) (haj_lt j) (hbpj_lt j) (hkpj_ab j)]
  -- Bijectivity & step formula for bj and bpj
  have hvq7 : (v * q) % 7 = 1 := by
    have h1 := congrArg (· % 7) huv
    have h2 : (7 * u + v * q) % 7 = (v * q) % 7 := by simp [Nat.add_mod]
    have h3 : (7 * q + 1) % 7 = 1 := by simp [Nat.add_mod]
    omega
  have hbj_formula : ∀ j : Fin 7,
      (bj j : ZMod 7) = (v : ZMod 7) * (d : ZMod 7) * ((n : ZMod 7) - (j.val : ZMod 7)) := by
    intro j
    have hvq : (v : ZMod 7) * (q : ZMod 7) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' (v * q) 1 7).mpr (by rw [hvq7])
      push_cast at this; exact this
    have hrd7 : (r : ZMod 7) * (d : ZMod 7) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' (r * d) 1 7).mpr (by rw [hrd])
      push_cast at this; exact this
    have h1 : ((r * kj j + j.val : ℕ) : ZMod 7) = (n : ZMod 7) := by
      have := congrArg (· % 7) (hkj_mod j)
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 7 q), Nat.mod_mod_of_dvd _ (dvd_mul_right 7 q)] at this
      exact (ZMod.natCast_eq_natCast_iff' _ _ 7).mpr this
    have h2 : ((kj j : ℕ) : ZMod 7) = (bj j : ZMod 7) * (q : ZMod 7) := by
      have := congrArg (· % 7) (hkj_ab j)
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 7 q)] at this
      have hc := (ZMod.natCast_eq_natCast_iff' _ _ 7).mpr this
      push_cast at hc ⊢
      rw [h7z, zero_mul, zero_add] at hc
      exact hc.symm
    push_cast at h1
    rw [h2] at h1
    linear_combination (v : ZMod 7) * (d : ZMod 7) * h1 -
      (bj j : ZMod 7) * (q : ZMod 7) * (v : ZMod 7) * hrd7 - (bj j : ZMod 7) * hvq
  have hbj_inj : Function.Injective (fun j : Fin 7 => (⟨bj j, hbj_lt j⟩ : Fin 7)) := by
    intro j1 j2 heq
    have hval0 : bj j1 = bj j2 := congrArg Fin.val heq
    have hval : (bj j1 : ZMod 7) = (bj j2 : ZMod 7) := congrArg Nat.cast hval0
    rw [hbj_formula j1, hbj_formula j2] at hval
    have hv_u : IsUnit (v : ZMod 7) := (ZMod.isUnit_iff_coprime v 7).mpr
      (((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hv7)).symm)
    have hd_u : IsUnit (d : ZMod 7) := (ZMod.isUnit_iff_coprime d 7).mpr
      (((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hd_lt)).symm)
    have hsub := (hv_u.mul hd_u).mul_left_cancel hval
    have hjc : (j1.val : ZMod 7) = (j2.val : ZMod 7) := by linear_combination -hsub
    have hm := (ZMod.natCast_eq_natCast_iff' j1.val j2.val 7).mp hjc
    rw [Nat.mod_eq_of_lt j1.isLt, Nat.mod_eq_of_lt j2.isLt] at hm
    exact Fin.ext hm
  let bEquiv : Fin 7 ≃ Fin 7 := Equiv.ofBijective (fun j : Fin 7 => ⟨bj j, hbj_lt j⟩)
    (Finite.injective_iff_bijective.mp hbj_inj)
  have hbpj_inj : Function.Injective (fun j : Fin 7 => (⟨bpj j, hbpj_lt j⟩ : Fin 7)) := by
    intro j1 j2 heq
    have h1 : (bj j1 + 7 - d) % 7 = (bj j2 + 7 - d) % 7 := congrArg Fin.val heq
    have h2 : bj j1 = bj j2 := by
      have l1 := hbj_lt j1; have l2 := hbj_lt j2
      omega
    exact hbj_inj (Fin.ext h2)
  let bpEquiv : Fin 7 ≃ Fin 7 := Equiv.ofBijective (fun j : Fin 7 => ⟨bpj j, hbpj_lt j⟩)
    (Finite.injective_iff_bijective.mp hbpj_inj)
  -- AP property of 7 * aj
  have haj_ap : ∀ j1 j2 j3 : Fin 7, j1.val + j3.val = 2 * j2.val →
      ((7 * aj j1 : ℤ) + (7 * aj j3 : ℤ)) ≡ 2 * (7 * aj j2 : ℤ) [ZMOD (7 * q : ℤ)] := by
    intro j1 j2 j3 hjeq
    have hq_mod : ((aj j1 : ℤ) + (aj j3 : ℤ)) ≡ 2 * (aj j2 : ℤ) [ZMOD (q : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have hkj_q : ∀ j : Fin 7, (7 : ZMod q) * (r : ZMod q) * (aj j : ZMod q) =
          (n : ZMod q) - (j.val : ZMod q) := by
        intro j
        have h1 : ((r * kj j + j.val : ℕ) : ZMod q) = (n : ZMod q) := by
          have := congrArg (· % q) (hkj_mod j)
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_left q 7), Nat.mod_mod_of_dvd _ (dvd_mul_left q 7)] at this
          exact (ZMod.natCast_eq_natCast_iff' _ _ q).mpr this
        have h2 : ((kj j : ℕ) : ZMod q) = (7 : ZMod q) * (aj j : ZMod q) := by
          have := congrArg (· % q) (hkj_ab j)
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_left q 7)] at this
          have hc := (ZMod.natCast_eq_natCast_iff' _ _ q).mpr this
          push_cast at hc ⊢
          simpa [ZMod.natCast_self] using hc.symm
        push_cast at h1; rw [h2] at h1; linear_combination h1
      have hu7 : IsUnit (7 : ZMod q) := (ZMod.isUnit_iff_coprime 7 q).mpr hcop7q
      have hur : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcopqr.symm
      apply (hu7.mul hur).mul_left_cancel
      push_cast
      have h1 := hkj_q j1; have h2 := hkj_q j2; have h3 := hkj_q j3
      have hjc0 : ((j1.val + j3.val : ℕ) : ZMod q) = ((2 * j2.val : ℕ) : ZMod q) :=
        congrArg Nat.cast hjeq
      push_cast at hjc0
      linear_combination h1 + h3 - 2 * h2 - hjc0
    rw [Int.modEq_iff_dvd] at hq_mod ⊢
    obtain ⟨t, ht⟩ := hq_mod
    exact ⟨t, by linear_combination 7 * ht⟩
  -- Apply sum_termVal_le_four to both +coeff and -coeff!
  rw [abs_le]
  constructor
  · have hneg : -(cyclotomic (7 * q * r) ℤ).coeff n =
        ∑ j : Fin 7, termVal q u v M N (aj j) (bpEquiv j).val (((bpEquiv j).val + 7 - (7 - d)) % 7) := by
      rw [hAn_term, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hbp_val : (bpEquiv j).val = bpj j := rfl
      have hback : ((bpj j + 7 - (7 - d)) % 7) = bj j := by
        have := hbj_lt j
        dsimp [bpj]
        omega
      rw [hbp_val, hback]
      dsimp [termVal]; ring
    have hle := sum_termVal_le_four q u v (7 - d) M N h7q huq hv1 hv7 (by omega) (by omega) huv
      hM_le hN_le hMN hNM aj haj_lt bpEquiv (Or.inr fun j => by
        have hbp7 : ((bpEquiv j).val : ZMod 7) = (bj j : ZMod 7) - (d : ZMod 7) := by
          change (bpj j : ZMod 7) = (bj j : ZMod 7) - (d : ZMod 7)
          dsimp [bpj]
          have hge : d ≤ bj j + 7 := by omega
          have h2 : ((bj j + 7 - d : ℕ) : ZMod 7) = ((bj j + 7 - d) % 7 : ℕ) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact (Nat.mod_mod _ _).symm
          rw [← h2, Nat.cast_sub hge]; push_cast; rw [h7z, add_zero]
        have hbp0 : ((bpEquiv 0).val : ZMod 7) = (bj 0 : ZMod 7) - (d : ZMod 7) := by
          change (bpj 0 : ZMod 7) = (bj 0 : ZMod 7) - (d : ZMod 7)
          dsimp [bpj]
          have hge : d ≤ bj 0 + 7 := by omega
          have h2 : ((bj 0 + 7 - d : ℕ) : ZMod 7) = ((bj 0 + 7 - d) % 7 : ℕ) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact (Nat.mod_mod _ _).symm
          rw [← h2, Nat.cast_sub hge]; push_cast; rw [h7z, add_zero]
        rw [hbp7, hbp0, hbj_formula j, hbj_formula 0, Nat.cast_sub (by omega : d ≤ 7)]
        simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
        rw [ZMod.natCast_self]
        ring) haj_ap
    linarith
  · rw [hAn_term]
    exact sum_termVal_le_four q u v d N M h7q huq hv1 hv7 hd1 hd_lt huv
      hN_le hM_le hNM hMN aj haj_lt bEquiv (Or.inl fun j => by
        change (bj j : ZMod 7) = (bj 0 : ZMod 7) - (v : ZMod 7) * (d : ZMod 7) * (j.val : ZMod 7)
        rw [hbj_formula j, hbj_formula 0]
        simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
        ring) haj_ap

end SisterBeiter7

/-- Corrected Sister Beiter Conjecture (MATH-10310) for smallest prime p = 7:
for all primes 7 <= q <= r, every coefficient of Phi_{7*q*r}(X) satisfies |c_i| <= 4 = floor(2*7/3). -/
theorem sister_beiter_p7 (q r : ℕ) (hq : q.Prime) (hr : r.Prime)
    (h7q : 7 ≤ q) (hqr : q ≤ r) (i : ℕ) :
    |(Polynomial.cyclotomic (7 * q * r) ℤ).coeff i| ≤ 4 := by
  rcases eq_or_lt_of_le h7q with rfl | hlt7q
  · exact SisterBeiter7.case_q_eq_seven r hr hqr i
  · rcases eq_or_lt_of_le hqr with rfl | hltqr
    · exact SisterBeiter7.case_q_eq_r q hq hlt7q i
    · exact SisterBeiter7.case_distinct_primes q r hq hr hlt7q hltqr i
