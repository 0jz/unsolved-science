import Mathlib

open Polynomial

noncomputable section

namespace ARXC30162

/-!
# Algebraic Reduction and Infinite Families for Ding & Helleseth's 8th Open Problem (ARXC-30162)

We formalize in Lean 4.36.0 + Mathlib v4.36.0:
1. Cyclotomic coset and parity conditions (`e_even`, `e_not_in_C1`, `cyclotomic_coset_size_eq_m`)
   for `e = 3^h + 13`, `m ≥ 5` prime, `3 ≤ h ≤ m - 1` (formalizing Lemma 3.1 of arXiv:2506.09651v1).
2. Irreducibility over `ZMod 3` and the prime-degree no-roots criterion for irreducible
   polynomials of degree `2 ≤ d ≤ 4` over any finite extension `K / ZMod 3` of prime degree `m ≥ 5`.
3. General degree-6/7 rational-function reduction (`Q2_reduction`, `Q2_denom_ne_zero`,
   `Q3_reduction`, `Q3_denom_ne_zero`) for ALL primes `m ≥ 5` and ALL `h : ℕ`.
4. Frobenius duality (`Q2_frobenius_duality`, `Q3_frobenius_duality`) reducing `h = m - 1` to
   `h = 3` (`e = 40`).
5. Unconditional proof of Ding–Helleseth conditions `Q2` and `Q3` for the infinite families
   `h = 3` (`e = 40`) and `h = m - 1` (`e = 3^(m-1) + 13`) for ALL primes `m ≥ 5`.
-/

/-! ## Section 1: Cyclotomic Cosets and Q1 (Parity) -/

theorem e_even (h : Nat) : Even (3 ^ h + 13) := by
  have ho : Odd (3 ^ h) := (show Odd 3 by decide).pow
  rcases ho with ⟨k, hk⟩
  refine ⟨k + 7, ?_⟩
  omega

theorem e_not_in_C1 (m h : Nat) (_hm : Nat.Prime m) (_hm5 : 5 ≤ m)
    (_hh3 : 3 ≤ h) (_hhm : h ≤ m - 1) (k : Nat) :
    (3 ^ h + 13) % (3 ^ m - 1) ≠ (3 ^ k) % (3 ^ m - 1) := by
  have he : Even (3 ^ h + 13) := e_even h
  have hm_odd : Odd (3 ^ m) := (show Odd 3 by decide).pow
  have hk_odd : Odd (3 ^ k) := (show Odd 3 by decide).pow
  have hdvd : 2 ∣ 3 ^ m - 1 := by
    rcases hm_odd with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    omega
  intro heq
  have hmod := congrArg (fun n => n % 2) heq
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at hmod
  rcases he with ⟨a, ha⟩
  rcases hk_odd with ⟨b, hb⟩
  omega

private lemma gcd_three_pow_sub_one : ∀ a b : Nat,
    Nat.gcd (3 ^ a - 1) (3 ^ b - 1) = 3 ^ (Nat.gcd a b) - 1 := by
  intro a b
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases ha : a = 0
    · subst ha; simp
    by_cases hb : b = 0
    · subst hb; simp
    by_cases hba : b ≤ a
    · have hsub : a - b + b = a := Nat.sub_add_cancel hba
      have hpow : 3 ^ a - 1 = (3 ^ (a - b) - 1) + (3 ^ b - 1) * 3 ^ (a - b) := by
        have h1 : 1 ≤ 3 ^ (a - b) := Nat.one_le_pow _ 3 (by omega)
        have h2 : 1 ≤ 3 ^ b := Nat.one_le_pow _ 3 (by omega)
        have h3 : 3 ^ a = 3 ^ (a - b) * 3 ^ b := by
          rw [← pow_add, hsub]
        have h4 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by omega)
        rw [h3] at h4 ⊢
        zify [h1, h2, h4]
        ring
      rw [hpow, Nat.gcd_add_mul_left_left]
      have hgcd_ab : Nat.gcd a b = Nat.gcd (a - b) b := by
        conv_lhs => rw [← hsub]
        rw [Nat.gcd_add_self_left]
      rw [hgcd_ab]
      exact ih (a - b + b) (by omega) (a - b) b rfl
    · have hab : a ≤ b := by omega
      rw [Nat.gcd_comm, Nat.gcd_comm a b]
      have hsub : b - a + a = b := Nat.sub_add_cancel hab
      have hpow : 3 ^ b - 1 = (3 ^ (b - a) - 1) + (3 ^ a - 1) * 3 ^ (b - a) := by
        have h1 : 1 ≤ 3 ^ (b - a) := Nat.one_le_pow _ 3 (by omega)
        have h2 : 1 ≤ 3 ^ a := Nat.one_le_pow _ 3 (by omega)
        have h3 : 3 ^ b = 3 ^ (b - a) * 3 ^ a := by
          rw [← pow_add, hsub]
        have h4 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by omega)
        rw [h3] at h4 ⊢
        zify [h1, h2, h4]
        ring
      rw [hpow, Nat.gcd_add_mul_left_left]
      have hgcd_ba : Nat.gcd b a = Nat.gcd (b - a) a := by
        conv_lhs => rw [← hsub]
        rw [Nat.gcd_add_self_left]
      rw [hgcd_ba]
      exact ih (b - a + a) (by omega) (b - a) a rfl

theorem cyclotomic_coset_size_eq_m (m h : Nat) (hm : Nat.Prime m) (hm5 : 5 ≤ m)
    (_hh3 : 3 ≤ h) (hhm : h ≤ m - 1) (k : Nat) (hk1 : 1 ≤ k) (hkm : k < m) :
    (3 ^ k * (3 ^ h + 13)) % (3 ^ m - 1) ≠ (3 ^ h + 13) % (3 ^ m - 1) := by
  intro heq
  set e := 3 ^ h + 13
  have hk_ge : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hle : e ≤ 3 ^ k * e := Nat.le_mul_of_pos_left e (by omega)
  have hdvd : 3 ^ m - 1 ∣ (3 ^ k - 1) * e := by
    have hsub : 3 ^ k * e - e = (3 ^ k - 1) * e := by
      rw [Nat.sub_mul, one_mul]
    rw [← hsub]
    exact (Nat.modEq_iff_dvd' hle).mp heq.symm
  have hgcd_km : Nat.gcd k m = 1 := by
    have hndvd : ¬ m ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) hkm
    exact (hm.coprime_iff_not_dvd.mpr hndvd).symm
  have hgcd : Nat.gcd (3 ^ m - 1) (3 ^ k - 1) = 2 := by
    rw [Nat.gcd_comm, gcd_three_pow_sub_one, hgcd_km]
    norm_num
  have h2m : 2 ∣ 3 ^ m - 1 := by
    rw [← hgcd]; exact Nat.gcd_dvd_left _ _
  have h2k : 2 ∣ 3 ^ k - 1 := by
    rw [← hgcd]; exact Nat.gcd_dvd_right _ _
  rcases h2m with ⟨M, hM⟩
  rcases h2k with ⟨K0, hK0⟩
  have hcop : Nat.Coprime M K0 := by
    have h1 : 2 * Nat.gcd M K0 = 2 := by
      rw [← Nat.gcd_mul_left, ← hM, ← hK0, hgcd]
    exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  have hMdvd : M ∣ K0 * e := by
    have : 2 * M ∣ 2 * (K0 * e) := by
      rw [← mul_assoc, ← hK0, ← hM]
      exact hdvd
    exact (mul_dvd_mul_iff_left (by omega : 2 ≠ 0)).mp this
  have hMe : M ∣ e := hcop.dvd_of_dvd_mul_left hMdvd
  have h2e : 3 ^ m - 1 ∣ 2 * e := by
    rw [hM]
    exact mul_dvd_mul_left 2 hMe
  have he_pos : 0 < 2 * e := by positivity
  have hle_dvd : 3 ^ m - 1 ≤ 2 * e := Nat.le_of_dvd he_pos h2e
  have hpow_le : 3 ^ h ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by omega) hhm
  have hpow_m : 3 ^ m = 3 * 3 ^ (m - 1) := by
    have hm1 : m - 1 + 1 = m := by omega
    conv_lhs => rw [← hm1, pow_succ']
  have hpow_big : 81 ≤ 3 ^ (m - 1) := by
    have : 4 ≤ m - 1 := by omega
    calc 81 = 3 ^ 4 := by norm_num
      _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by omega) this
  omega

/-! ## Section 2: Irreducibility over `ZMod 3` and Prime-Degree No-Roots Lemma -/

theorem no_root_of_irreducible_deg_le_four {K : Type*} [Field K] [Algebra (ZMod 3) K]
    [FiniteDimensional (ZMod 3) K]
    (hm : Nat.Prime (Module.finrank (ZMod 3) K))
    (hm5 : 5 ≤ Module.finrank (ZMod 3) K)
    {p : (ZMod 3)[X]} (hp : Irreducible p) (hd1 : 2 ≤ p.natDegree) (hd2 : p.natDegree ≤ 4)
    (x : K) : Polynomial.aeval x p ≠ 0 := by
  intro hx
  have h_int : IsIntegral (ZMod 3) x := Algebra.IsIntegral.isIntegral x
  have h_dvd : minpoly (ZMod 3) x ∣ p := minpoly.dvd (ZMod 3) x hx
  have h_irr : Irreducible (minpoly (ZMod 3) x) := minpoly.irreducible h_int
  have h_deg : (minpoly (ZMod 3) x).natDegree = p.natDegree := by
    rcases h_dvd with ⟨q, hq⟩
    rcases hp.isUnit_or_isUnit hq with hu | hu
    · exact absurd hu h_irr.not_isUnit
    · rw [hq, Polynomial.natDegree_mul h_irr.ne_zero hu.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit hu, add_zero]
  have h_fin : Module.finrank (ZMod 3) (IntermediateField.adjoin (ZMod 3) ({x} : Set K)) =
      (minpoly (ZMod 3) x).natDegree :=
    IntermediateField.adjoin.finrank h_int
  have h_mul : Module.finrank (ZMod 3) (IntermediateField.adjoin (ZMod 3) ({x} : Set K)) *
      Module.finrank (IntermediateField.adjoin (ZMod 3) ({x} : Set K)) K =
      Module.finrank (ZMod 3) K :=
    Module.finrank_mul_finrank (ZMod 3) (IntermediateField.adjoin (ZMod 3) ({x} : Set K)) K
  have hdvd_m : p.natDegree ∣ Module.finrank (ZMod 3) K := by
    refine ⟨Module.finrank (IntermediateField.adjoin (ZMod 3) ({x} : Set K)) K, ?_⟩
    rw [← h_deg, ← h_fin, h_mul]
  rcases hm.eq_one_or_self_of_dvd p.natDegree hdvd_m with h1 | hself <;> omega

private lemma irreducible_of_deg_le_three {p : (ZMod 3)[X]}
    (hd1 : 2 ≤ p.natDegree) (hd2 : p.natDegree ≤ 3)
    (hroot : ∀ a : ZMod 3, p.eval a ≠ 0) : Irreducible p := by
  have hp0 : p ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hd1; omega
  have hnu : ¬ IsUnit p := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnu, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h => hp0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hp0 (by rw [hab, h, mul_zero])
  have hdeg : a.natDegree + b.natDegree = p.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha0 hb0]
  by_cases ha1 : a.natDegree = 0
  · left
    exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0, by
      have : a = C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha1
      exact isUnit_iff_ne_zero.mpr (fun hc => ha0 (by rw [this, hc, map_zero])),
      (Polynomial.eq_C_of_natDegree_eq_zero ha1).symm⟩
  by_cases hb1 : b.natDegree = 0
  · right
    exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0, by
      have : b = C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb1
      exact isUnit_iff_ne_zero.mpr (fun hc => hb0 (by rw [this, hc, map_zero])),
      (Polynomial.eq_C_of_natDegree_eq_zero hb1).symm⟩
  exfalso
  have hone : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
  rcases hone with ha_deg | hb_deg
  · have hlin : a = C (a.coeff 1) * X + C (a.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
    have hc1 : a.coeff 1 ≠ 0 := by
      intro hc
      have : a.natDegree = 0 := by rw [hlin, hc, map_zero, zero_mul, zero_add]; exact natDegree_C _
      omega
    let r : ZMod 3 := -(a.coeff 0) * (a.coeff 1)⁻¹
    have har : a.eval r = 0 := by
      rw [hlin]
      simp only [eval_add, eval_mul, eval_C, eval_X, r]
      have : a.coeff 1 * (-(a.coeff 0) * (a.coeff 1)⁻¹) = -(a.coeff 0) := by
        rw [mul_comm (-(a.coeff 0)), ← mul_assoc, mul_inv_cancel₀ hc1, one_mul]
      rw [this, neg_add_cancel]
    exact hroot r (by rw [hab, eval_mul, har, zero_mul])
  · have hlin : b = C (b.coeff 1) * X + C (b.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
    have hc1 : b.coeff 1 ≠ 0 := by
      intro hc
      have : b.natDegree = 0 := by rw [hlin, hc, map_zero, zero_mul, zero_add]; exact natDegree_C _
      omega
    let r : ZMod 3 := -(b.coeff 0) * (b.coeff 1)⁻¹
    have hbr : b.eval r = 0 := by
      rw [hlin]
      simp only [eval_add, eval_mul, eval_C, eval_X, r]
      have : b.coeff 1 * (-(b.coeff 0) * (b.coeff 1)⁻¹) = -(b.coeff 0) := by
        rw [mul_comm (-(b.coeff 0)), ← mul_assoc, mul_inv_cancel₀ hc1, one_mul]
      rw [this, neg_add_cancel]
    exact hroot r (by rw [hab, eval_mul, hbr, mul_zero])

private def qIrr1 : (ZMod 3)[X] := X ^ 2 + 1
private def qIrr2 : (ZMod 3)[X] := X ^ 2 + X + 2
private def qIrr3 : (ZMod 3)[X] := X ^ 2 + 2 * X + 2

private lemma monic_quad_no_root_cases (q : (ZMod 3)[X]) (hm : q.Monic) (hd : q.natDegree = 2)
    (hroot : ∀ a : ZMod 3, q.eval a ≠ 0) :
    q = qIrr1 ∨ q = qIrr2 ∨ q = qIrr3 := by
  have hq : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    ext n
    rcases n with _ | _ | _ | n
    · simp [coeff_X, coeff_C]
    · simp [coeff_X, coeff_C]
    · have hlc : q.coeff 2 = 1 := by rw [← hd]; exact hm.leadingCoeff
      simp [hlc, coeff_X, coeff_C]
    · have hgt : q.natDegree < n + 3 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, coeff_X, coeff_C]
  have hr0 := hroot 0
  have hr1 := hroot 1
  have hr2 := hroot 2
  rw [hq] at hr0 hr1 hr2 ⊢
  generalize q.coeff 1 = c1 at hr0 hr1 hr2 ⊢
  generalize q.coeff 0 = c0 at hr0 hr1 hr2 ⊢
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hr0 hr1 hr2
  have hc1 : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 := by
    fin_cases c1
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  have hc0 : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 := by
    fin_cases c0
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  rcases hc1 with rfl | rfl | rfl <;> rcases hc0 with rfl | rfl | rfl
  all_goals first
    | (exfalso; apply hr0; decide)
    | (exfalso; apply hr1; decide)
    | (exfalso; apply hr2; decide)
    | (left; simp [qIrr1]; done)
    | (right; left; simp [qIrr2, map_ofNat]; done)
    | (right; right; simp [qIrr3, map_ofNat]; done)

private lemma irreducible_of_deg_four {p : (ZMod 3)[X]} (hd : p.natDegree = 4)
    (hroot : ∀ a : ZMod 3, p.eval a ≠ 0)
    (h1 : ¬ qIrr1 ∣ p) (h2 : ¬ qIrr2 ∣ p) (h3 : ¬ qIrr3 ∣ p) : Irreducible p := by
  have hp0 : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hd; omega
  have hnu : ¬ IsUnit p := by
    intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnu, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h => hp0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hp0 (by rw [hab, h, mul_zero])
  have hdeg : a.natDegree + b.natDegree = 4 := by
    rw [← hd, hab, Polynomial.natDegree_mul ha0 hb0]
  by_cases ha0d : a.natDegree = 0
  · left
    exact Polynomial.isUnit_iff.mpr ⟨a.coeff 0, by
      have : a = C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha0d
      exact isUnit_iff_ne_zero.mpr (fun hc => ha0 (by rw [this, hc, map_zero])),
      (Polynomial.eq_C_of_natDegree_eq_zero ha0d).symm⟩
  by_cases hb0d : b.natDegree = 0
  · right
    exact Polynomial.isUnit_iff.mpr ⟨b.coeff 0, by
      have : b = C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb0d
      exact isUnit_iff_ne_zero.mpr (fun hc => hb0 (by rw [this, hc, map_zero])),
      (Polynomial.eq_C_of_natDegree_eq_zero hb0d).symm⟩
  exfalso
  have hno1 : ∀ g : (ZMod 3)[X], g ∣ p → g.natDegree ≠ 1 := by
    intro g hg hgd
    have hlin : g = C (g.coeff 1) * X + C (g.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
    have hc1 : g.coeff 1 ≠ 0 := by
      intro hc
      have : g.natDegree = 0 := by rw [hlin, hc, map_zero, zero_mul, zero_add]; exact natDegree_C _
      omega
    let r : ZMod 3 := -(g.coeff 0) * (g.coeff 1)⁻¹
    have hgr : g.eval r = 0 := by
      rw [hlin]
      simp only [eval_add, eval_mul, eval_C, eval_X, r]
      have : g.coeff 1 * (-(g.coeff 0) * (g.coeff 1)⁻¹) = -(g.coeff 0) := by
        rw [mul_comm (-(g.coeff 0)), ← mul_assoc, mul_inv_cancel₀ hc1, one_mul]
      rw [this, neg_add_cancel]
    rcases hg with ⟨k, hk⟩
    exact hroot r (by rw [hk, eval_mul, hgr, zero_mul])
  have ha_ne1 : a.natDegree ≠ 1 := hno1 a ⟨b, hab⟩
  have hb_ne1 : b.natDegree ≠ 1 := hno1 b ⟨a, by rw [mul_comm]; exact hab⟩
  have ha2 : a.natDegree = 2 := by omega
  let q : (ZMod 3)[X] := C (a.leadingCoeff⁻¹) * a
  have hlc0 : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
  have hq_monic : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hlc0
  have hq_deg : q.natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc0), ha2]
  have hq_dvd : q ∣ p := by
    refine ⟨C a.leadingCoeff * b, ?_⟩
    calc p = a * b := hab
      _ = (C (a.leadingCoeff⁻¹) * a) * (C a.leadingCoeff * b) := by
          have : C (a.leadingCoeff⁻¹) * C a.leadingCoeff = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hlc0, map_one]
          calc a * b = 1 * (a * b) := (one_mul _).symm
            _ = (C (a.leadingCoeff⁻¹) * C a.leadingCoeff) * (a * b) := by rw [this]
            _ = (C (a.leadingCoeff⁻¹) * a) * (C a.leadingCoeff * b) := by ring
  have hq_nroot : ∀ r : ZMod 3, q.eval r ≠ 0 := by
    intro r hr
    rcases hq_dvd with ⟨k, hk⟩
    exact hroot r (by rw [hk, eval_mul, hr, zero_mul])
  rcases monic_quad_no_root_cases q hq_monic hq_deg hq_nroot with h | h | h
  · rw [h] at hq_dvd; exact h1 hq_dvd
  · rw [h] at hq_dvd; exact h2 hq_dvd
  · rw [h] at hq_dvd; exact h3 hq_dvd

private lemma not_dvd_of_rem {q p quot rem : (ZMod 3)[X]}
    (heq : p = q * quot + rem) (hrem0 : rem ≠ 0) (hdeg : rem.natDegree < q.natDegree) :
    ¬ q ∣ p := by
  intro hdvd
  have hqrem : q ∣ rem := by
    have : rem = p - q * quot := by rw [heq]; ring
    rw [this]
    exact dvd_sub hdvd (dvd_mul_right q quot)
  have hle : q.natDegree ≤ rem.natDegree := Polynomial.natDegree_le_of_dvd hqrem hrem0
  omega

private lemma qIrr1_deg : qIrr1.natDegree = 2 := by unfold qIrr1; compute_degree!
private lemma qIrr2_deg : qIrr2.natDegree = 2 := by unfold qIrr2; compute_degree!
private lemma qIrr3_deg : qIrr3.natDegree = 2 := by unfold qIrr3; compute_degree!

private lemma irr_q1 : Irreducible qIrr1 :=
  irreducible_of_deg_le_three (by rw [qIrr1_deg]) (by rw [qIrr1_deg]; omega) (by
    intro a; unfold qIrr1; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide)

private lemma irr_q2 : Irreducible qIrr2 :=
  irreducible_of_deg_le_three (by rw [qIrr2_deg]) (by rw [qIrr2_deg]; omega) (by
    intro a; unfold qIrr2; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide)

private lemma irr_q3 : Irreducible qIrr3 :=
  irreducible_of_deg_le_three (by rw [qIrr3_deg]) (by rw [qIrr3_deg]; omega) (by
    intro a; unfold qIrr3; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide)

-- Four irreducible cubics over ZMod 3
private def cIrr1 : (ZMod 3)[X] := X ^ 3 + X ^ 2 + X + 2
private def cIrr2 : (ZMod 3)[X] := X ^ 3 + 2 * X ^ 2 + 2 * X + 2
private def cIrr3 : (ZMod 3)[X] := X ^ 3 + 2 * X + 2
private def cIrr4 : (ZMod 3)[X] := X ^ 3 + X ^ 2 + 2

private lemma cIrr1_deg : cIrr1.natDegree = 3 := by unfold cIrr1; compute_degree!
private lemma cIrr2_deg : cIrr2.natDegree = 3 := by unfold cIrr2; compute_degree!
private lemma cIrr3_deg : cIrr3.natDegree = 3 := by unfold cIrr3; compute_degree!
private lemma cIrr4_deg : cIrr4.natDegree = 3 := by unfold cIrr4; compute_degree!

private lemma irr_c1 : Irreducible cIrr1 :=
  irreducible_of_deg_le_three (by rw [cIrr1_deg]; omega) (by rw [cIrr1_deg]) (by
    intro a; unfold cIrr1; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide)

private lemma irr_c2 : Irreducible cIrr2 :=
  irreducible_of_deg_le_three (by rw [cIrr2_deg]; omega) (by rw [cIrr2_deg]) (by
    intro a; unfold cIrr2; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide)

private lemma irr_c3 : Irreducible cIrr3 :=
  irreducible_of_deg_le_three (by rw [cIrr3_deg]; omega) (by rw [cIrr3_deg]) (by
    intro a; unfold cIrr3; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide)

private lemma irr_c4 : Irreducible cIrr4 :=
  irreducible_of_deg_le_three (by rw [cIrr4_deg]; omega) (by rw [cIrr4_deg]) (by
    intro a; unfold cIrr4; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide)

-- Helper to prove a linear/constant remainder over ZMod 3 is nonzero and has degree < 2
private lemma lin_ne_zero_of_coeff0 {c1 c0 : ZMod 3} (h : c0 ≠ 0) :
    (C c1 * X + C c0 : (ZMod 3)[X]) ≠ 0 := by
  intro hz
  have := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) hz
  simp at this
  exact h this

private lemma lin_ne_zero_of_coeff1 {c1 c0 : ZMod 3} (h : c1 ≠ 0) :
    (C c1 * X + C c0 : (ZMod 3)[X]) ≠ 0 := by
  intro hz
  have := congrArg (fun p : (ZMod 3)[X] => p.coeff 1) hz
  simp at this
  exact h this

private lemma lin_deg_lt_two (c1 c0 : ZMod 3) :
    (C c1 * X + C c0 : (ZMod 3)[X]).natDegree < 2 := by
  have : (C c1 * X + C c0 : (ZMod 3)[X]).natDegree ≤ 1 := by compute_degree!
  omega

-- Eight irreducible quartics over ZMod 3 (3 from Q2, 5 from Q3 for h = 3, e = 40)
private def fQ2_1 : (ZMod 3)[X] := X ^ 4 + X ^ 2 + 2 * X + 1
private def fQ2_2 : (ZMod 3)[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
private def fQ2_3 : (ZMod 3)[X] := X ^ 4 + 2 * X ^ 3 + X ^ 2 + 1

private def fQ3_1 : (ZMod 3)[X] := X ^ 4 + X ^ 2 + X + 1
private def fQ3_2 : (ZMod 3)[X] := X ^ 4 + X ^ 3 + 2 * X + 1
private def fQ3_3 : (ZMod 3)[X] := X ^ 4 + X ^ 3 + X ^ 2 + 1
private def fQ3_4 : (ZMod 3)[X] := X ^ 4 + 2 * X ^ 3 + X + 1
private def fQ3_5 : (ZMod 3)[X] := X ^ 4 + 2 * X ^ 3 + X ^ 2 + 2 * X + 1

private lemma fQ2_1_deg : fQ2_1.natDegree = 4 := by unfold fQ2_1; compute_degree!
private lemma fQ2_2_deg : fQ2_2.natDegree = 4 := by unfold fQ2_2; compute_degree!
private lemma fQ2_3_deg : fQ2_3.natDegree = 4 := by unfold fQ2_3; compute_degree!
private lemma fQ3_1_deg : fQ3_1.natDegree = 4 := by unfold fQ3_1; compute_degree!
private lemma fQ3_2_deg : fQ3_2.natDegree = 4 := by unfold fQ3_2; compute_degree!
private lemma fQ3_3_deg : fQ3_3.natDegree = 4 := by unfold fQ3_3; compute_degree!
private lemma fQ3_4_deg : fQ3_4.natDegree = 4 := by unfold fQ3_4; compute_degree!
private lemma fQ3_5_deg : fQ3_5.natDegree = 4 := by unfold fQ3_5; compute_degree!

private lemma poly3_eq_zero : (3 : (ZMod 3)[X]) = 0 :=
  CharP.cast_eq_zero ((ZMod 3)[X]) 3

private lemma check_div_rem (p q quot : (ZMod 3)[X]) (c1 c0 : ZMod 3)
    (heq : p = q * quot + (C c1 * X + C c0)) (hneq : c1 ≠ 0 ∨ c0 ≠ 0) (hqd : q.natDegree = 2) :
    ¬ q ∣ p := by
  refine not_dvd_of_rem heq ?_ (by rw [hqd]; exact lin_deg_lt_two c1 c0)
  rcases hneq with h1 | h0
  · exact lin_ne_zero_of_coeff1 h1
  · exact lin_ne_zero_of_coeff0 h0

private lemma irr_fQ2_1 : Irreducible fQ2_1 := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := poly3_eq_zero
  refine irreducible_of_deg_four fQ2_1_deg
    (by intro a; unfold fQ2_1; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide) ?_ ?_ ?_
  · exact check_div_rem fQ2_1 qIrr1 (X ^ 2) 2 1 (by
      unfold fQ2_1 qIrr1; simp only [map_ofNat, map_one]; ring) (Or.inl (by decide)) qIrr1_deg
  · exact check_div_rem fQ2_1 qIrr2 (X ^ 2 + 2 * X) 1 1 (by
      unfold fQ2_1 qIrr2; simp only [map_one, one_mul]
      linear_combination -(X ^ 3 + X ^ 2 + X) * h3) (Or.inl (by decide)) qIrr2_deg
  · exact check_div_rem fQ2_1 qIrr3 (X ^ 2 + X) 0 1 (by
      unfold fQ2_1 qIrr3; simp only [map_zero, zero_mul, zero_add, map_one]
      linear_combination -(X ^ 3 + X ^ 2) * h3) (Or.inr (by decide)) qIrr3_deg

private lemma irr_fQ2_2 : Irreducible fQ2_2 := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := poly3_eq_zero
  refine irreducible_of_deg_four fQ2_2_deg
    (by intro a; unfold fQ2_2; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide) ?_ ?_ ?_
  · exact check_div_rem fQ2_2 qIrr1 (X ^ 2 + X) 0 1 (by
      unfold fQ2_2 qIrr1; simp only [map_zero, zero_mul, zero_add, map_one]; ring) (Or.inr (by decide)) qIrr1_deg
  · exact check_div_rem fQ2_2 qIrr2 (X ^ 2 + 2) 2 0 (by
      unfold fQ2_2 qIrr2; simp only [map_ofNat, map_zero, add_zero]
      linear_combination -(X ^ 2 + X + 1) * h3) (Or.inl (by decide)) qIrr2_deg
  · exact check_div_rem fQ2_2 qIrr3 (X ^ 2 + 2 * X + 1) 1 2 (by
      unfold fQ2_2 qIrr3; simp only [map_one, one_mul, map_ofNat]
      linear_combination -(X ^ 3 + 2 * X ^ 2 + 2 * X + 1) * h3) (Or.inl (by decide)) qIrr3_deg

private lemma irr_fQ2_3 : Irreducible fQ2_3 := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := poly3_eq_zero
  refine irreducible_of_deg_four fQ2_3_deg
    (by intro a; unfold fQ2_3; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide) ?_ ?_ ?_
  · exact check_div_rem fQ2_3 qIrr1 (X ^ 2 + 2 * X) 1 1 (by
      unfold fQ2_3 qIrr1; simp only [map_one, one_mul]
      linear_combination -X * h3) (Or.inl (by decide)) qIrr1_deg
  · exact check_div_rem fQ2_3 qIrr2 (X ^ 2 + X + 1) 0 2 (by
      unfold fQ2_3 qIrr2; simp only [map_zero, zero_mul, zero_add, map_ofNat]
      linear_combination -(X ^ 2 + X + 1) * h3) (Or.inr (by decide)) qIrr2_deg
  · exact check_div_rem fQ2_3 qIrr3 (X ^ 2 + 2) 2 0 (by
      unfold fQ2_3 qIrr3; simp only [map_ofNat, map_zero, add_zero]
      linear_combination -(X ^ 2 + 2 * X + 1) * h3) (Or.inl (by decide)) qIrr3_deg

private lemma irr_fQ3_1 : Irreducible fQ3_1 := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := poly3_eq_zero
  refine irreducible_of_deg_four fQ3_1_deg
    (by intro a; unfold fQ3_1; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide) ?_ ?_ ?_
  · exact check_div_rem fQ3_1 qIrr1 (X ^ 2) 1 1 (by
      unfold fQ3_1 qIrr1; simp only [map_one, one_mul]; ring) (Or.inl (by decide)) qIrr1_deg
  · exact check_div_rem fQ3_1 qIrr2 (X ^ 2 + 2 * X) 0 1 (by
      unfold fQ3_1 qIrr2; simp only [map_zero, zero_mul, zero_add, map_one]
      linear_combination -(X ^ 3 + X ^ 2 + X) * h3) (Or.inr (by decide)) qIrr2_deg
  · exact check_div_rem fQ3_1 qIrr3 (X ^ 2 + X) 2 1 (by
      unfold fQ3_1 qIrr3; simp only [map_ofNat, map_one]
      linear_combination -(X ^ 3 + X ^ 2 + X) * h3) (Or.inl (by decide)) qIrr3_deg

private lemma irr_fQ3_2 : Irreducible fQ3_2 := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := poly3_eq_zero
  refine irreducible_of_deg_four fQ3_2_deg
    (by intro a; unfold fQ3_2; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide) ?_ ?_ ?_
  · exact check_div_rem fQ3_2 qIrr1 (X ^ 2 + X + 2) 1 2 (by
      unfold fQ3_2 qIrr1; simp only [map_one, one_mul, map_ofNat]
      linear_combination -(X ^ 2 + 1) * h3) (Or.inl (by decide)) qIrr1_deg
  · exact check_div_rem fQ3_2 qIrr2 (X ^ 2 + 1) 1 2 (by
      unfold fQ3_2 qIrr2; simp only [map_one, one_mul, map_ofNat]
      linear_combination -(X ^ 2 + 1) * h3) (Or.inl (by decide)) qIrr2_deg
  · exact check_div_rem fQ3_2 qIrr3 (X ^ 2 + 2 * X) 1 1 (by
      unfold fQ3_2 qIrr3; simp only [map_one, one_mul]
      linear_combination -(X ^ 3 + 2 * X ^ 2 + X) * h3) (Or.inl (by decide)) qIrr3_deg

private lemma irr_fQ3_3 : Irreducible fQ3_3 := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := poly3_eq_zero
  refine irreducible_of_deg_four fQ3_3_deg
    (by intro a; unfold fQ3_3; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide) ?_ ?_ ?_
  · exact check_div_rem fQ3_3 qIrr1 (X ^ 2 + X) 2 1 (by
      unfold fQ3_3 qIrr1; simp only [map_ofNat, map_one]
      linear_combination -X * h3) (Or.inl (by decide)) qIrr1_deg
  · exact check_div_rem fQ3_3 qIrr2 (X ^ 2 + 2) 1 0 (by
      unfold fQ3_3 qIrr2; simp only [map_one, one_mul, map_zero, add_zero]
      linear_combination -(X ^ 2 + X + 1) * h3) (Or.inl (by decide)) qIrr2_deg
  · exact check_div_rem fQ3_3 qIrr3 (X ^ 2 + 2 * X + 1) 0 2 (by
      unfold fQ3_3 qIrr3; simp only [map_zero, zero_mul, zero_add, map_ofNat]
      linear_combination -(X ^ 3 + 2 * X ^ 2 + 2 * X + 1) * h3) (Or.inr (by decide)) qIrr3_deg

private lemma irr_fQ3_4 : Irreducible fQ3_4 := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := poly3_eq_zero
  refine irreducible_of_deg_four fQ3_4_deg
    (by intro a; unfold fQ3_4; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide) ?_ ?_ ?_
  · exact check_div_rem fQ3_4 qIrr1 (X ^ 2 + 2 * X + 2) 2 2 (by
      unfold fQ3_4 qIrr1; simp only [map_ofNat]
      linear_combination -(X ^ 2 + X + 1) * h3) (Or.inl (by decide)) qIrr1_deg
  · exact check_div_rem fQ3_4 qIrr2 (X ^ 2 + X) 2 1 (by
      unfold fQ3_4 qIrr2; simp only [map_ofNat, map_one]
      linear_combination -(X ^ 2 + X) * h3) (Or.inl (by decide)) qIrr2_deg
  · exact check_div_rem fQ3_4 qIrr3 (X ^ 2 + 1) 2 2 (by
      unfold fQ3_4 qIrr3; simp only [map_ofNat]
      linear_combination -(X ^ 2 + X + 1) * h3) (Or.inl (by decide)) qIrr3_deg

private lemma irr_fQ3_5 : Irreducible fQ3_5 := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := poly3_eq_zero
  refine irreducible_of_deg_four fQ3_5_deg
    (by intro a; unfold fQ3_5; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]; fin_cases a <;> decide) ?_ ?_ ?_
  · exact check_div_rem fQ3_5 qIrr1 (X ^ 2 + 2 * X) 0 1 (by
      unfold fQ3_5 qIrr1; simp only [map_zero, zero_mul, zero_add, map_one]; ring) (Or.inr (by decide)) qIrr1_deg
  · exact check_div_rem fQ3_5 qIrr2 (X ^ 2 + X + 1) 2 2 (by
      unfold fQ3_5 qIrr2; simp only [map_ofNat]
      linear_combination -(X ^ 2 + X + 1) * h3) (Or.inl (by decide)) qIrr2_deg
  · exact check_div_rem fQ3_5 qIrr3 (X ^ 2 + 2) 1 0 (by
      unfold fQ3_5 qIrr3; simp only [map_one, one_mul, map_zero, add_zero]
      linear_combination -(X ^ 2 + X + 1) * h3) (Or.inl (by decide)) qIrr3_deg

/-! ## Section 3: General Degree-6/7 Rational-Function Reduction (All Primes `m ≥ 5`, All `h`) -/

section FieldResults

variable {K : Type*} [Field K] [Algebra (ZMod 3) K]

local instance : CharP K 3 :=
  charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod 3) K)) 3

private lemma char3_eq_zero : (3 : K) = 0 := CharP.cast_eq_zero K 3

private lemma frobenius_power (x : K) (h : Nat) : (x + 1) ^ (3 ^ h) = x ^ (3 ^ h) + 1 := by
  simpa using add_pow_char_pow x (1 : K) 3 h

private lemma aeval_cIrr1 (x : K) :
    Polynomial.aeval x cIrr1 = x ^ 3 + x ^ 2 + x - 1 := by
  have h3 : (3 : K) = 0 := char3_eq_zero
  simp only [cIrr1, map_add, map_pow, map_ofNat, aeval_X]
  linear_combination h3

private lemma aeval_cIrr2 (x : K) :
    Polynomial.aeval x cIrr2 = x ^ 3 - x ^ 2 - x - 1 := by
  have h3 : (3 : K) = 0 := char3_eq_zero
  simp only [cIrr2, map_add, map_mul, map_pow, map_ofNat, aeval_X]
  linear_combination (x ^ 2 + x + 1) * h3

private lemma aeval_cIrr3 (x : K) :
    Polynomial.aeval x cIrr3 = x ^ 3 - x - 1 := by
  have h3 : (3 : K) = 0 := char3_eq_zero
  simp only [cIrr3, map_add, map_mul, map_pow, map_ofNat, aeval_X]
  linear_combination (x + 1) * h3

private lemma aeval_cIrr4 (x : K) :
    Polynomial.aeval x cIrr4 = x ^ 3 + x ^ 2 - 1 := by
  have h3 : (3 : K) = 0 := char3_eq_zero
  simp only [cIrr4, map_add, map_pow, map_ofNat, aeval_X]
  linear_combination h3

private lemma Q2_factor_identity (x y : K) :
    (y + 1) * (x + 1) ^ 13 + y * x ^ 13 + 1 =
      -(x - 1) * (x ^ 3 + x ^ 2 + x - 1) * (x ^ 3 - x ^ 2 - x - 1) *
        (y * (x ^ 6 + x ^ 4 - x + 1) - (x ^ 6 - x ^ 5 + x ^ 2 + 1)) := by
  have h3 : (3 : K) = 0 := char3_eq_zero
  linear_combination
    (y * (x ^ 13 + 4 * x ^ 12 + 26 * x ^ 11 + 94 * x ^ 10 + 239 * x ^ 9 + 428 * x ^ 8 +
      574 * x ^ 7 + 572 * x ^ 6 + 430 * x ^ 5 + 236 * x ^ 4 + 96 * x ^ 3 + 26 * x ^ 2 + 5 * x) +
      (5 * x ^ 12 + 26 * x ^ 11 + 96 * x ^ 10 + 236 * x ^ 9 + 430 * x ^ 8 + 572 * x ^ 7 +
      574 * x ^ 6 + 428 * x ^ 5 + 239 * x ^ 4 + 94 * x ^ 3 + 26 * x ^ 2 + 4 * x + 1)) * h3

private lemma Q3_factor_identity (x y : K) :
    (y + 1) * (x + 1) ^ 13 - y * x ^ 13 - 1 =
      (x ^ 3 - x - 1) * (x ^ 3 + x ^ 2 - 1) *
        (y * (x ^ 6 - x ^ 5 + x ^ 2 + 1) - (-x ^ 7 - x ^ 5 + x ^ 2 - x)) := by
  have h3 : (3 : K) = 0 := char3_eq_zero
  linear_combination
    (y * (4 * x ^ 12 + 26 * x ^ 11 + 96 * x ^ 10 + 239 * x ^ 9 + 428 * x ^ 8 + 571 * x ^ 7 +
      572 * x ^ 6 + 430 * x ^ 5 + 239 * x ^ 4 + 96 * x ^ 3 + 26 * x ^ 2 + 4 * x) +
      (4 * x ^ 12 + 26 * x ^ 11 + 96 * x ^ 10 + 239 * x ^ 9 + 430 * x ^ 8 + 572 * x ^ 7 +
      571 * x ^ 6 + 428 * x ^ 5 + 239 * x ^ 4 + 96 * x ^ 3 + 26 * x ^ 2 + 4 * x)) * h3

theorem Q2_reduction [FiniteDimensional (ZMod 3) K]
    (hm : Nat.Prime (Module.finrank (ZMod 3) K)) (hm5 : 5 ≤ Module.finrank (ZMod 3) K)
    (h : Nat) (x : K) (hx1 : x ≠ 1) :
    (x + 1) ^ (3 ^ h + 13) + x ^ (3 ^ h + 13) + 1 = 0 ↔
      x ^ (3 ^ h) * (x ^ 6 + x ^ 4 - x + 1) = x ^ 6 - x ^ 5 + x ^ 2 + 1 := by
  rw [pow_add, pow_add, frobenius_power, Q2_factor_identity]
  have hc1 : x ^ 3 + x ^ 2 + x - 1 ≠ 0 := by
    rw [← aeval_cIrr1]
    exact no_root_of_irreducible_deg_le_four hm hm5 irr_c1 (by rw [cIrr1_deg]; omega) (by rw [cIrr1_deg]; omega) x
  have hc2 : x ^ 3 - x ^ 2 - x - 1 ≠ 0 := by
    rw [← aeval_cIrr2]
    exact no_root_of_irreducible_deg_le_four hm hm5 irr_c2 (by rw [cIrr2_deg]; omega) (by rw [cIrr2_deg]; omega) x
  have hxm1 : -(x - 1) ≠ 0 := by
    intro h0; exact hx1 (sub_eq_zero.mp (neg_eq_zero.mp h0))
  simp [hxm1, hc1, hc2, sub_eq_zero, hx1, hx1.symm]

theorem Q2_denom_ne_zero [FiniteDimensional (ZMod 3) K]
    (hm : Nat.Prime (Module.finrank (ZMod 3) K)) (hm5 : 5 ≤ Module.finrank (ZMod 3) K)
    (h : Nat) (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm1 : x ≠ -1)
    (heq : (x + 1) ^ (3 ^ h + 13) + x ^ (3 ^ h + 13) + 1 = 0) :
    x ^ 6 + x ^ 4 - x + 1 ≠ 0 := by
  intro hd
  have hred := (Q2_reduction hm hm5 h x hx1).mp heq
  rw [hd, mul_zero] at hred
  have h3 : (3 : K) = 0 := char3_eq_zero
  have hprod : x * (x + 1) * (x - 1) ^ 3 = 0 := by
    linear_combination hd + hred + (-x ^ 4 + x ^ 2) * h3
  have hcase : x = 0 ∨ x + 1 = 0 ∨ x - 1 = 0 := by
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact Or.inl h1a
      · exact Or.inr (Or.inl h1b)
    · exact Or.inr (Or.inr (eq_zero_of_pow_eq_zero h2))
  rcases hcase with rfl | h1 | h2
  · exact hx0 rfl
  · exact hxm1 (eq_neg_of_add_eq_zero_left h1)
  · exact hx1 (sub_eq_zero.mp h2)

theorem Q3_reduction [FiniteDimensional (ZMod 3) K]
    (hm : Nat.Prime (Module.finrank (ZMod 3) K)) (hm5 : 5 ≤ Module.finrank (ZMod 3) K)
    (h : Nat) (x : K) :
    (x + 1) ^ (3 ^ h + 13) - x ^ (3 ^ h + 13) - 1 = 0 ↔
      x ^ (3 ^ h) * (x ^ 6 - x ^ 5 + x ^ 2 + 1) = -x ^ 7 - x ^ 5 + x ^ 2 - x := by
  rw [pow_add, pow_add, frobenius_power, Q3_factor_identity]
  have hc3 : x ^ 3 - x - 1 ≠ 0 := by
    rw [← aeval_cIrr3]
    exact no_root_of_irreducible_deg_le_four hm hm5 irr_c3 (by rw [cIrr3_deg]; omega) (by rw [cIrr3_deg]; omega) x
  have hc4 : x ^ 3 + x ^ 2 - 1 ≠ 0 := by
    rw [← aeval_cIrr4]
    exact no_root_of_irreducible_deg_le_four hm hm5 irr_c4 (by rw [cIrr4_deg]; omega) (by rw [cIrr4_deg]; omega) x
  simp [hc3, hc4, sub_eq_zero]

theorem Q3_denom_ne_zero [FiniteDimensional (ZMod 3) K]
    (hm : Nat.Prime (Module.finrank (ZMod 3) K)) (hm5 : 5 ≤ Module.finrank (ZMod 3) K)
    (h : Nat) (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm1 : x ≠ -1)
    (heq : (x + 1) ^ (3 ^ h + 13) - x ^ (3 ^ h + 13) - 1 = 0) :
    x ^ 6 - x ^ 5 + x ^ 2 + 1 ≠ 0 := by
  intro hd
  have hred := (Q3_reduction hm hm5 h x).mp heq
  rw [hd, mul_zero] at hred
  have h3 : (3 : K) = 0 := char3_eq_zero
  have hprod : x ^ 2 * (x + 1) * (x - 1) ^ 3 = 0 := by
    linear_combination -x * hd + hred + (-x ^ 5 + x ^ 3) * h3
  have hcase : x = 0 ∨ x + 1 = 0 ∨ x - 1 = 0 := by
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact Or.inl (eq_zero_of_pow_eq_zero h1a)
      · exact Or.inr (Or.inl h1b)
    · exact Or.inr (Or.inr (eq_zero_of_pow_eq_zero h2))
  rcases hcase with rfl | h1 | h2
  · exact hx0 rfl
  · exact hxm1 (eq_neg_of_add_eq_zero_left h1)
  · exact hx1 (sub_eq_zero.mp h2)

/-! ## Section 4: Frobenius Duality (`h = m - 1` reduces to `h = 3`, `e = 40`) -/

private lemma frobenius_duality_base [Fintype K] (m : Nat) (hm : 1 ≤ m)
    (hc : Fintype.card K = 3 ^ m) (x : K) :
    (x ^ (3 ^ (m - 1) + 13)) ^ 3 = x ^ 40 := by
  rw [← pow_mul]
  have he : (3 ^ (m - 1) + 13) * 3 = 3 ^ m + 39 := by
    have h : m - 1 + 1 = m := by omega
    have hp : 3 ^ m = 3 ^ (m - 1) * 3 := by
      conv_lhs => rw [← h]
      rw [pow_succ]
    rw [hp]
    omega
  rw [he, pow_add, ← hc, FiniteField.pow_card]
  rw [show 40 = 1 + 39 by norm_num, pow_add, pow_one]

theorem Q2_frobenius_duality [Fintype K] (m : Nat) (hm : 1 ≤ m)
    (hc : Fintype.card K = 3 ^ m) (x : K) :
    ((x + 1) ^ (3 ^ (m - 1) + 13) + x ^ (3 ^ (m - 1) + 13) + 1) ^ 3 =
      (x + 1) ^ 40 + x ^ 40 + 1 := by
  rw [add_pow_char _ _ 3, add_pow_char _ _ 3]
  simp only [one_pow, frobenius_duality_base m hm hc]

theorem Q3_frobenius_duality [Fintype K] (m : Nat) (hm : 1 ≤ m)
    (hc : Fintype.card K = 3 ^ m) (x : K) :
    ((x + 1) ^ (3 ^ (m - 1) + 13) - x ^ (3 ^ (m - 1) + 13) - 1) ^ 3 =
      (x + 1) ^ 40 - x ^ 40 - 1 := by
  rw [sub_pow_char, sub_pow_char]
  simp only [one_pow, frobenius_duality_base m hm hc]

/-! ## Section 5: Unconditional `Q2` and `Q3` Proofs for `h = 3` (`e = 40`) and `h = m - 1` -/

private lemma Q2_h3_reduced_factor (x : K) :
    x ^ 27 * (x ^ 6 + x ^ 4 - x + 1) - (x ^ 6 - x ^ 5 + x ^ 2 + 1) =
      (x - 1) ^ 3 * (x ^ 2 + 1) * (x ^ 2 + x + 2) * (x ^ 2 + 2 * x + 2) *
        (x ^ 3 + x ^ 2 + x + 2) ^ 2 * (x ^ 3 + 2 * x ^ 2 + 2 * x + 2) ^ 2 *
        (x ^ 4 + x ^ 2 + 2 * x + 1) * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) *
        (x ^ 4 + 2 * x ^ 3 + x ^ 2 + 1) := by
  have h3 : (3 : K) = 0 := char3_eq_zero
  have hq : (x ^ 2 + 1) * (x ^ 2 + x + 2) * (x ^ 2 + 2 * x + 2) = x ^ 6 + x ^ 4 + x ^ 2 + 1 := by
    linear_combination (x ^ 5 + 2 * x ^ 4 + 3 * x ^ 3 + 3 * x ^ 2 + 2 * x + 1) * h3
  have hc : (x ^ 3 + x ^ 2 + x + 2) * (x ^ 3 + 2 * x ^ 2 + 2 * x + 2) =
      x ^ 6 + 2 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 1 := by
    linear_combination (x ^ 5 + x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 2 * x + 1) * h3
  have hf : (x ^ 4 + x ^ 2 + 2 * x + 1) * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) *
      (x ^ 4 + 2 * x ^ 3 + x ^ 2 + 1) =
      x ^ 12 + 2 * x ^ 10 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + 2 * x ^ 2 + 1 := by
    linear_combination (x ^ 11 + x ^ 10 + 3 * x ^ 9 + 5 * x ^ 8 + 6 * x ^ 7 + 6 * x ^ 6 +
      6 * x ^ 5 + 5 * x ^ 4 + 3 * x ^ 3 + x ^ 2 + x) * h3
  have hcube : (x - 1) ^ 3 = x ^ 3 - 1 := by
    linear_combination (-x ^ 2 + x) * h3
  have hprod : (x ^ 3 - 1) * (x ^ 6 + x ^ 4 + x ^ 2 + 1) *
      (x ^ 6 + 2 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 1) ^ 2 *
      (x ^ 12 + 2 * x ^ 10 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + 2 * x ^ 2 + 1) =
      x ^ 27 * (x ^ 6 + x ^ 4 - x + 1) - (x ^ 6 - x ^ 5 + x ^ 2 + 1) := by
    linear_combination (2 * x ^ 31 + x ^ 30 + 8 * x ^ 29 + 5 * x ^ 28 + 18 * x ^ 27 +
      10 * x ^ 26 + 30 * x ^ 25 + 13 * x ^ 24 + 37 * x ^ 23 + 11 * x ^ 22 + 38 * x ^ 21 +
      4 * x ^ 20 + 31 * x ^ 19 - 8 * x ^ 18 + 20 * x ^ 17 - 20 * x ^ 16 + 8 * x ^ 15 -
      31 * x ^ 14 - 4 * x ^ 13 - 38 * x ^ 12 - 11 * x ^ 11 - 37 * x ^ 10 - 13 * x ^ 9 -
      30 * x ^ 8 - 10 * x ^ 7 - 18 * x ^ 6 - 5 * x ^ 5 - 8 * x ^ 4 - x ^ 3 - 2 * x ^ 2) * h3
  calc x ^ 27 * (x ^ 6 + x ^ 4 - x + 1) - (x ^ 6 - x ^ 5 + x ^ 2 + 1)
      = (x ^ 3 - 1) * (x ^ 6 + x ^ 4 + x ^ 2 + 1) *
        (x ^ 6 + 2 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 1) ^ 2 *
        (x ^ 12 + 2 * x ^ 10 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + 2 * x ^ 2 + 1) := hprod.symm
    _ = _ := by rw [← hcube, ← hq, ← hc, ← hf]; ring

private lemma Q3_h3_reduced_factor (x : K) :
    x ^ 27 * (x ^ 6 - x ^ 5 + x ^ 2 + 1) - (-x ^ 7 - x ^ 5 + x ^ 2 - x) =
      x * (x ^ 3 + 2 * x + 2) ^ 2 * (x ^ 3 + x ^ 2 + 2) ^ 2 *
        (x ^ 4 + x ^ 2 + x + 1) * (x ^ 4 + x ^ 3 + 2 * x + 1) *
        (x ^ 4 + x ^ 3 + x ^ 2 + 1) * (x ^ 4 + 2 * x ^ 3 + x + 1) *
        (x ^ 4 + 2 * x ^ 3 + x ^ 2 + 2 * x + 1) := by
  have h3 : (3 : K) = 0 := char3_eq_zero
  have hc : (x ^ 3 + 2 * x + 2) * (x ^ 3 + x ^ 2 + 2) =
      x ^ 6 + x ^ 5 + 2 * x ^ 4 + 2 * x ^ 2 + x + 1 := by
    linear_combination (2 * x ^ 3 + x + 1) * h3
  have hf1 : (x ^ 4 + x ^ 2 + x + 1) * (x ^ 4 + x ^ 3 + 2 * x + 1) * (x ^ 4 + x ^ 3 + x ^ 2 + 1) =
      x ^ 12 + 2 * x ^ 11 + 2 * x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + 1 := by
    linear_combination (x ^ 10 + 2 * x ^ 9 + 3 * x ^ 8 + 3 * x ^ 7 + 3 * x ^ 6 + 4 * x ^ 5 +
      3 * x ^ 4 + 2 * x ^ 3 + x ^ 2 + x) * h3
  have hf2 : (x ^ 4 + 2 * x ^ 3 + x + 1) * (x ^ 4 + 2 * x ^ 3 + x ^ 2 + 2 * x + 1) =
      x ^ 8 + x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + 1 := by
    linear_combination (x ^ 7 + x ^ 6 + x ^ 5 + 2 * x ^ 4 + x ^ 3 + x ^ 2 + x) * h3
  have hprod : x * (x ^ 6 + x ^ 5 + 2 * x ^ 4 + 2 * x ^ 2 + x + 1) ^ 2 *
      (x ^ 12 + 2 * x ^ 11 + 2 * x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + 1) *
      (x ^ 8 + x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + 1) =
      x ^ 27 * (x ^ 6 - x ^ 5 + x ^ 2 + 1) - (-x ^ 7 - x ^ 5 + x ^ 2 - x) := by
    linear_combination (2 * x ^ 32 + 5 * x ^ 31 + 11 * x ^ 30 + 19 * x ^ 29 + 32 * x ^ 28 +
      46 * x ^ 27 + 66 * x ^ 26 + 82 * x ^ 25 + 104 * x ^ 24 + 122 * x ^ 23 + 144 * x ^ 22 +
      158 * x ^ 21 + 171 * x ^ 20 + 184 * x ^ 19 + 192 * x ^ 18 + 193 * x ^ 17 + 184 * x ^ 16 +
      174 * x ^ 15 + 159 * x ^ 14 + 137 * x ^ 13 + 113 * x ^ 12 + 88 * x ^ 11 + 68 * x ^ 10 +
      48 * x ^ 9 + 32 * x ^ 8 + 21 * x ^ 7 + 12 * x ^ 6 + 7 * x ^ 5 + 3 * x ^ 4 +
      2 * x ^ 3 + x ^ 2) * h3
  calc x ^ 27 * (x ^ 6 - x ^ 5 + x ^ 2 + 1) - (-x ^ 7 - x ^ 5 + x ^ 2 - x)
      = x * (x ^ 6 + x ^ 5 + 2 * x ^ 4 + 2 * x ^ 2 + x + 1) ^ 2 *
        (x ^ 12 + 2 * x ^ 11 + 2 * x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + 1) *
        (x ^ 8 + x ^ 7 + 2 * x ^ 6 + 2 * x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + 1) := hprod.symm
    _ = _ := by rw [← hc, ← hf1, ← hf2]; ring

theorem Q2_h3 [FiniteDimensional (ZMod 3) K]
    (hm : Nat.Prime (Module.finrank (ZMod 3) K)) (hm5 : 5 ≤ Module.finrank (ZMod 3) K)
    (x : K) : (x + 1) ^ 40 + x ^ 40 + 1 = 0 ↔ x = 1 := by
  constructor
  · intro heq
    by_contra hx1
    have hred := (Q2_reduction hm hm5 3 x hx1).mp (by simpa using heq)
    have hsub : x ^ 27 * (x ^ 6 + x ^ 4 - x + 1) - (x ^ 6 - x ^ 5 + x ^ 2 + 1) = 0 := by
      simpa using sub_eq_zero.mpr hred
    rw [Q2_h3_reduced_factor] at hsub
    have hq1 : x ^ 2 + 1 ≠ 0 := by
      simpa [qIrr1, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_q1 (by rw [qIrr1_deg]) (by rw [qIrr1_deg]; omega) x
    have hq2 : x ^ 2 + x + 2 ≠ 0 := by
      simpa [qIrr2, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_q2 (by rw [qIrr2_deg]) (by rw [qIrr2_deg]; omega) x
    have hq3 : x ^ 2 + 2 * x + 2 ≠ 0 := by
      simpa [qIrr3, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_q3 (by rw [qIrr3_deg]) (by rw [qIrr3_deg]; omega) x
    have hc1 : x ^ 3 + x ^ 2 + x + 2 ≠ 0 := by
      simpa [cIrr1, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_c1 (by rw [cIrr1_deg]; omega) (by rw [cIrr1_deg]; omega) x
    have hc2 : x ^ 3 + 2 * x ^ 2 + 2 * x + 2 ≠ 0 := by
      simpa [cIrr2, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_c2 (by rw [cIrr2_deg]; omega) (by rw [cIrr2_deg]; omega) x
    have hf1 : x ^ 4 + x ^ 2 + 2 * x + 1 ≠ 0 := by
      simpa [fQ2_1, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_fQ2_1 (by rw [fQ2_1_deg]; omega) (by rw [fQ2_1_deg]) x
    have hf2 : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 ≠ 0 := by
      simpa [fQ2_2, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_fQ2_2 (by rw [fQ2_2_deg]; omega) (by rw [fQ2_2_deg]) x
    have hf3 : x ^ 4 + 2 * x ^ 3 + x ^ 2 + 1 ≠ 0 := by
      simpa [fQ2_3, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_fQ2_3 (by rw [fQ2_3_deg]; omega) (by rw [fQ2_3_deg]) x
    have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    simp [hxm1, hq1, hq2, hq3, hc1, hc2, hf1, hf2, hf3] at hsub
  · rintro rfl
    have h3 : (3 : K) = 0 := char3_eq_zero
    have h2 : ((1 : K) + 1) ^ 2 = 1 := by linear_combination h3
    calc ((1 : K) + 1) ^ 40 + 1 ^ 40 + 1
        = (((1 : K) + 1) ^ 2) ^ 20 + 1 + 1 := by ring
      _ = 1 ^ 20 + 1 + 1 := by rw [h2]
      _ = 3 := by ring
      _ = 0 := h3

theorem Q3_h3 [FiniteDimensional (ZMod 3) K]
    (hm : Nat.Prime (Module.finrank (ZMod 3) K)) (hm5 : 5 ≤ Module.finrank (ZMod 3) K)
    (x : K) : (x + 1) ^ 40 - x ^ 40 - 1 = 0 ↔ x = 0 := by
  constructor
  · intro heq
    have hred := (Q3_reduction hm hm5 3 x).mp (by simpa using heq)
    have hsub : x ^ 27 * (x ^ 6 - x ^ 5 + x ^ 2 + 1) - (-x ^ 7 - x ^ 5 + x ^ 2 - x) = 0 := by
      simpa using sub_eq_zero.mpr hred
    rw [Q3_h3_reduced_factor] at hsub
    have hc3 : x ^ 3 + 2 * x + 2 ≠ 0 := by
      simpa [cIrr3, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_c3 (by rw [cIrr3_deg]; omega) (by rw [cIrr3_deg]; omega) x
    have hc4 : x ^ 3 + x ^ 2 + 2 ≠ 0 := by
      simpa [cIrr4, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_c4 (by rw [cIrr4_deg]; omega) (by rw [cIrr4_deg]; omega) x
    have hf1 : x ^ 4 + x ^ 2 + x + 1 ≠ 0 := by
      simpa [fQ3_1, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_fQ3_1 (by rw [fQ3_1_deg]; omega) (by rw [fQ3_1_deg]) x
    have hf2 : x ^ 4 + x ^ 3 + 2 * x + 1 ≠ 0 := by
      simpa [fQ3_2, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_fQ3_2 (by rw [fQ3_2_deg]; omega) (by rw [fQ3_2_deg]) x
    have hf3 : x ^ 4 + x ^ 3 + x ^ 2 + 1 ≠ 0 := by
      simpa [fQ3_3, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_fQ3_3 (by rw [fQ3_3_deg]; omega) (by rw [fQ3_3_deg]) x
    have hf4 : x ^ 4 + 2 * x ^ 3 + x + 1 ≠ 0 := by
      simpa [fQ3_4, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_fQ3_4 (by rw [fQ3_4_deg]; omega) (by rw [fQ3_4_deg]) x
    have hf5 : x ^ 4 + 2 * x ^ 3 + x ^ 2 + 2 * x + 1 ≠ 0 := by
      simpa [fQ3_5, map_ofNat] using no_root_of_irreducible_deg_le_four hm hm5 irr_fQ3_5 (by rw [fQ3_5_deg]; omega) (by rw [fQ3_5_deg]) x
    simp [hc3, hc4, hf1, hf2, hf3, hf4, hf5] at hsub
    exact hsub
  · rintro rfl
    simp

theorem Q2_hm1 [Fintype K] [FiniteDimensional (ZMod 3) K] (m : Nat)
    (hdim : Module.finrank (ZMod 3) K = m) (hm : Nat.Prime m) (hm5 : 5 ≤ m)
    (hc : Fintype.card K = 3 ^ m) (x : K) :
    (x + 1) ^ (3 ^ (m - 1) + 13) + x ^ (3 ^ (m - 1) + 13) + 1 = 0 ↔ x = 1 := by
  have hd := Q2_frobenius_duality m (by omega) hc x
  have hz : ((x + 1) ^ (3 ^ (m - 1) + 13) + x ^ (3 ^ (m - 1) + 13) + 1) ^ 3 = 0 ↔
      (x + 1) ^ (3 ^ (m - 1) + 13) + x ^ (3 ^ (m - 1) + 13) + 1 = 0 := by
    simp
  rw [← hz, hd]
  exact Q2_h3 (hdim ▸ hm) (hdim ▸ hm5) x

theorem Q3_hm1 [Fintype K] [FiniteDimensional (ZMod 3) K] (m : Nat)
    (hdim : Module.finrank (ZMod 3) K = m) (hm : Nat.Prime m) (hm5 : 5 ≤ m)
    (hc : Fintype.card K = 3 ^ m) (x : K) :
    (x + 1) ^ (3 ^ (m - 1) + 13) - x ^ (3 ^ (m - 1) + 13) - 1 = 0 ↔ x = 0 := by
  have hd := Q3_frobenius_duality m (by omega) hc x
  have hz : ((x + 1) ^ (3 ^ (m - 1) + 13) - x ^ (3 ^ (m - 1) + 13) - 1) ^ 3 = 0 ↔
      (x + 1) ^ (3 ^ (m - 1) + 13) - x ^ (3 ^ (m - 1) + 13) - 1 = 0 := by
    simp
  rw [← hz, hd]
  exact Q3_h3 (hdim ▸ hm) (hdim ▸ hm5) x

end FieldResults

end ARXC30162
