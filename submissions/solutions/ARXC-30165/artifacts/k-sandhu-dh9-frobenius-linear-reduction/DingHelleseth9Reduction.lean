import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Frobenius-Linear Reduction and Infinite-Family Resolutions for Ding–Helleseth Open Problem 9 (`ARXC-30165`)

This file formalizes structural reductions, unconditional non-optimality obstructions, and infinite
optimal families for Ding and Helleseth's 9th Open Problem (2013; arXiv:2511.01306v1):

> Let `e = (3 ^ (m - 1) - 1) / 2 + 3 ^ h + 1`, where `0 ≤ h ≤ m - 1`. Determine the conditions on
> `m` and `h` under which the ternary cyclic code `C_{(1, e)}` has optimal parameters
> `[3 ^ m - 1, 3 ^ m - 1 - 2 * m, 4]`.

We formalize in Lean 4.36.0 + Mathlib v4.36.0 (zero `sorry`, standard axioms only):
1. **Parity & Cyclotomic Cosets:** Even `m` always makes `e` odd (producing a weight-2 codeword in
   `C_{(1,e)}`). Odd `m` always makes `e` even (`e ∉ C_1`), and for prime `m ≥ 5`, `|C_e| = m`.
2. **Complete `h = m - 1` Obstruction:** For every odd `m ≥ 3` and `h = m - 1`, `e = (3^m + 1) / 2`,
   and both `Q_3` specifically (via exact Jacobsthal count `4 * #{squares x : x+1 square} = 3^m - 3 ≥ 24`)
   and `Q_2 ∨ Q_3` fail, yielding a weight-3 codeword (generalizing the two Magma examples `(5,4)`
   and `(7,6)` of arXiv:2511.01306v1 to all odd `m ≥ 3`).
3. **Subfield Inheritance & Composite Obstructions:** For odd `m` with `d ∣ m` and `h ≡ h₀ (mod d)`,
   `e(m, h) ≡ e(d, h₀) (mod 3^d - 1)`, lifting every subfield counterexample (in particular all
   `d ≥ 3` with `h ≡ d - 1 (mod d)`).
4. **Lossless Frobenius-Linear Reduction:** Over any finite field `K` of order `3^m` (`m` odd),
   non-trivial `Q_2` / `Q_3` solutions are *equivalent* (`↔`) to four linear-in-`y` (`y = x^{3^{h+1}}`)
   relations depending on the quadratic characters `(η(x), η(x+1))`.
5. **Infinite Optimal Families `h = 0` and `h = m - 2`:** Using the Frobenius-linear reduction,
   both `h = 0` and `h = m - 2` satisfy `Q_2` and `Q_3` for **all** odd `m ≥ 3`.
-/

namespace ARXC30165

open scoped BigOperators

/-- The Ding–Helleseth 9th Open Problem exponent `e(m, h) = (3^(m-1) - 1)/2 + 3^h + 1`. -/
def dh9Exponent (m h : ℕ) : ℕ :=
  (3 ^ (m - 1) - 1) / 2 + 3 ^ h + 1

/-! ### Part 1: Parity and Cyclotomic Coset Structure -/

lemma three_pow_mod_four (k : ℕ) : 3 ^ k % 4 = if Even k then 1 else 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by
        intro h
        exact absurd (Nat.even_add_one.mp h) (not_not.mpr hk)
      simp [hk, hk1]
    · have hk1 : Even (k + 1) := Nat.even_add_one.mpr hk
      simp [hk, hk1]

lemma half_three_pow_pred_parity (k : ℕ) :
    ((3 ^ k - 1) / 2) % 2 = if Even k then 0 else 1 := by
  have hge : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have hmod := three_pow_mod_four k
  by_cases hk : Even k
  · simp [hk] at hmod ⊢
    omega
  · simp [hk] at hmod ⊢
    omega

theorem dh9Exponent_odd_of_even {m h : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    Odd (dh9Exponent m h) := by
  have hnot : ¬ Even (m - 1) := by
    intro h
    rcases heven with ⟨k, hk⟩
    have hm1 : m = k + k := hk
    have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    rcases h with ⟨r, hr⟩
    omega
  have hhalf := half_three_pow_pred_parity (m - 1)
  simp [hnot] at hhalf
  have h3h : 3 ^ h % 2 = 1 := by
    rw [Nat.pow_mod]
    simp
  rw [Nat.odd_iff, dh9Exponent]
  omega

theorem dh9Exponent_even_of_odd {m h : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    Even (dh9Exponent m h) := by
  have hev : Even (m - 1) := by
    rcases hodd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    omega
  have hhalf := half_three_pow_pred_parity (m - 1)
  simp [hev] at hhalf
  have h3h : 3 ^ h % 2 = 1 := by
    rw [Nat.pow_mod]
    simp
  rw [Nat.even_iff, dh9Exponent]
  omega

theorem dh9Exponent_not_in_C1 {m h : ℕ} (hm : 1 ≤ m) (hodd : Odd m) (s : ℕ) :
    (3 ^ s * dh9Exponent m h) % (3 ^ m - 1) ≠ 1 := by
  have hev : Even (dh9Exponent m h) := dh9Exponent_even_of_odd hm hodd
  have hev_prod : 2 ∣ 3 ^ s * dh9Exponent m h := dvd_mul_of_dvd_right (even_iff_two_dvd.mp hev) _
  have h3m_odd : Odd (3 ^ m) := Odd.pow (by decide)
  have hmod2 : 2 ∣ 3 ^ m - 1 := by
    rcases h3m_odd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    omega
  intro hcontra
  have hdvd : 2 ∣ (3 ^ s * dh9Exponent m h) % (3 ^ m - 1) :=
    (Nat.dvd_mod_iff hmod2).mpr hev_prod
  rw [hcontra] at hdvd
  norm_num at hdvd

theorem dh9Exponent_coset_full_prime {m h : ℕ} (hprime : Nat.Prime m) (hm : 5 ≤ m)
    (hh : h ≤ m - 1) :
    ∀ k : ℕ, 0 < k → k < m →
      (3 ^ k * dh9Exponent m h) % (3 ^ m - 1) ≠ dh9Exponent m h % (3 ^ m - 1) := by
  have h3m_gt1 : 1 < 3 ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have h3m1_ge1 : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow (m - 1) 3 (by norm_num)
  have h3h_ge1 : 1 ≤ 3 ^ h := Nat.one_le_pow h 3 (by norm_num)
  have he_pos : 0 < dh9Exponent m h := by
    unfold dh9Exponent; omega
  have he_lt : dh9Exponent m h < 3 ^ m - 1 := by
    unfold dh9Exponent
    have h1 : 3 ^ (m - 1) - 1 = 2 * ((3 ^ (m - 1) - 1) / 2) := by
      have hodd : Odd (3 ^ (m - 1)) := Odd.pow (by decide)
      rcases hodd with ⟨t, ht⟩; omega
    have h2 : 3 ^ h ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) hh
    have h3 : 3 ^ m = 3 * 3 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
    have h4 : 9 ≤ 3 ^ (m - 1) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  intro k hk0 hkm hcong
  have hdvd_eq : (3 ^ m - 1) ∣ (3 ^ k - 1) * dh9Exponent m h := by
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
    have hdiff : (3 ^ k - 1) * dh9Exponent m h = 3 ^ k * dh9Exponent m h - dh9Exponent m h := by
      rw [Nat.sub_mul, one_mul]
    rw [hdiff]
    have hmod_le : dh9Exponent m h ≤ 3 ^ k * dh9Exponent m h :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num))
    exact (Nat.modEq_iff_dvd' hmod_le).mp hcong.symm
  have h2m : 2 ∣ 3 ^ m - 1 := by
    have hodd : Odd (3 ^ m) := Odd.pow (by decide)
    rcases hodd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have h2k : 2 ∣ 3 ^ k - 1 := by
    have hodd : Odd (3 ^ k) := Odd.pow (by decide)
    rcases hodd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hgcd : Nat.gcd (3 ^ k - 1) (3 ^ m - 1) = 2 := by
    set g := Nat.gcd (3 ^ k - 1) (3 ^ m - 1)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have hg_dvd_k : g ∣ 3 ^ k - 1 := Nat.gcd_dvd_left _ _
    have hg_dvd_m : g ∣ 3 ^ m - 1 := Nat.gcd_dvd_right _ _
    have h2_dvd_g : 2 ∣ g := Nat.dvd_gcd h2k h2m
    have hcop_g3 : Nat.Coprime 3 g := by
      have hcop3m : Nat.Coprime 3 (3 ^ m - 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        have hd3 : 3 ∣ Nat.gcd 3 (3 ^ m - 1) := by
          have : Nat.gcd 3 (3 ^ m - 1) ∣ 3 := Nat.gcd_dvd_left _ _
          rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp this with h1' | h3'
          · exact absurd h1' hne
          · rw [h3']
        have : 3 ∣ 3 ^ m - 1 := dvd_trans hd3 (Nat.gcd_dvd_right _ _)
        have h3d : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
        have : 3 ∣ 1 := by
          have hsub : 3 ^ m - (3 ^ m - 1) = 1 := by omega
          rw [← hsub]
          exact Nat.dvd_sub h3d this
        omega
      exact hcop3m.coprime_dvd_right hg_dvd_m
    haveI : NeZero g := ⟨by omega⟩
    let u : (ZMod g)ˣ := ZMod.unitOfCoprime 3 hcop_g3
    have hu_k : u ^ k = 1 := by
      ext
      simp only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
      have h1k : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
      have hmod : (3 ^ k : ℕ) ≡ 1 [MOD g] := (Nat.modEq_iff_dvd' h1k).mpr hg_dvd_k |>.symm
      have hcast := (ZMod.natCast_eq_natCast_iff (3 ^ k) 1 g).mpr hmod
      simpa using hcast
    have hu_m : u ^ m = 1 := by
      ext
      simp only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
      have hmod : (3 ^ m : ℕ) ≡ 1 [MOD g] := (Nat.modEq_iff_dvd' (by omega)).mpr hg_dvd_m |>.symm
      have hcast := (ZMod.natCast_eq_natCast_iff (3 ^ m) 1 g).mpr hmod
      simpa using hcast
    have hcop : Nat.Coprime k m :=
      ((hprime.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hk0 hkm)).symm
    have hu_1 : u ^ 1 = 1 := by
      rw [← hcop]
      exact pow_gcd_eq_one.mpr ⟨hu_k, hu_m⟩
    have h3_eq_1 : (3 : ZMod g) = 1 := by
      have := congrArg (fun x : (ZMod g)ˣ => (x : ZMod g)) hu_1
      simpa [u] using this
    have hg_dvd_2 : g ∣ 2 := by
      have hmod : (3 : ℕ) ≡ 1 [MOD g] := (ZMod.natCast_eq_natCast_iff 3 1 g).mp (by simpa using h3_eq_1)
      exact (Nat.modEq_iff_dvd' (by norm_num)).mp hmod.symm
    exact Nat.dvd_antisymm hg_dvd_2 h2_dvd_g
  have hhalf_dvd : (3 ^ m - 1) / 2 ∣ dh9Exponent m h := by
    rcases h2m with ⟨M, hM⟩
    rcases h2k with ⟨K, hK⟩
    have hcopKM : Nat.Coprime K M := by
      have hgcd' := hgcd
      rw [hK, hM, Nat.gcd_mul_left] at hgcd'
      omega
    have hdvd' : 2 * M ∣ (2 * K) * dh9Exponent m h := by
      rw [← hM, ← hK]; exact hdvd_eq
    have hdvdM : M ∣ K * dh9Exponent m h := by
      rw [mul_assoc] at hdvd'
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd'
    have hM_eq : (3 ^ m - 1) / 2 = M := by omega
    rw [hM_eq]
    exact hcopKM.symm.dvd_of_dvd_mul_left hdvdM
  -- Since `0 < e < 3^m - 1 = 2 * ((3^m - 1)/2)` and `(3^m - 1)/2 ∣ e`, we must have `e = (3^m - 1)/2`!
  rcases hhalf_dvd with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    rcases q with _ | q
    · simp at hq; omega
    · omega
  have hq_lt2 : q < 2 := by
    have h2m' : 3 ^ m - 1 = 2 * ((3 ^ m - 1) / 2) := by
      rcases h2m with ⟨t, ht⟩; omega
    nlinarith
  have hq1 : q = 1 := by omega
  have he_eq_half : dh9Exponent m h = (3 ^ m - 1) / 2 := by rw [hq, hq1, mul_one]
  unfold dh9Exponent at he_eq_half
  have h1 : 3 ^ (m - 1) - 1 = 2 * ((3 ^ (m - 1) - 1) / 2) := by
    have hodd : Odd (3 ^ (m - 1)) := Odd.pow (by decide)
    rcases hodd with ⟨t, ht⟩; omega
  have h2 : 3 ^ m - 1 = 2 * ((3 ^ m - 1) / 2) := by
    have hodd : Odd (3 ^ m) := Odd.pow (by decide)
    rcases hodd with ⟨t, ht⟩; omega
  have h3 : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
  have hsub : 3 ^ (m - 1) - 3 ^ h = 1 := by omega
  have hodd1 : Odd (3 ^ (m - 1)) := Odd.pow (by decide)
  have hodd2 : Odd (3 ^ h) := Odd.pow (by decide)
  rcases hodd1 with ⟨a, ha⟩
  rcases hodd2 with ⟨b, hb⟩
  omega

/-! ### Part 2: `h = m - 1` Formula and Subfield Exponent Congruence -/

theorem dh9Exponent_h_pred_m {m : ℕ} (hm : 1 ≤ m) :
    dh9Exponent m (m - 1) = (3 ^ m + 1) / 2 := by
  unfold dh9Exponent
  have hodd : Odd (3 ^ (m - 1)) := Odd.pow (by decide)
  rcases hodd with ⟨t, ht⟩
  have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  omega

theorem dh9Exponent_subfield_congr {m d h h₀ : ℕ} (hd : 1 ≤ d) (hdvd : d ∣ m)
    (hodd_quot : Odd (m / d)) (hh : h % d = h₀) :
    dh9Exponent m h ≡ dh9Exponent d h₀ [MOD 3 ^ d - 1] := by
  rcases hdvd with ⟨k, rfl⟩
  have hk_eq : d * k / d = k := Nat.mul_div_right k hd
  rw [hk_eq] at hodd_quot
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hodd_quot)
  -- Since `k` is odd, `d * k - 1 = d * (k - 1) + (d - 1)` where `k - 1` is even.
  have hk_even : Even (k - 1) := by
    rcases hodd_quot with ⟨t, ht⟩; exact ⟨t, by omega⟩
  rcases hk_even with ⟨r, hr⟩
  have hm1 : d * k - 1 = 2 * d * r + (d - 1) := by
    have hdk : d * k = d * (k - 1) + d := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, mul_add, mul_one]
    have hdkr : d * (k - 1) = 2 * d * r := by
      rw [hr]; ring
    omega
  -- `3 ^ (2 * d) ≡ 1 [MOD 2 * (3 ^ d - 1)]`
  have h3d_ge1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
  have h3_2d_ge1 : 1 ≤ 3 ^ (2 * d) := Nat.one_le_pow (2 * d) 3 (by norm_num)
  have h3_2d_mod : 3 ^ (2 * d * r) ≡ 1 [MOD 2 * (3 ^ d - 1)] := by
    have hbase : 3 ^ (2 * d) ≡ 1 [MOD 2 * (3 ^ d - 1)] := by
      have hfactor : 3 ^ (2 * d) - 1 = (3 ^ d + 1) * (3 ^ d - 1) := by
        have hsq : 3 ^ (2 * d) = (3 ^ d) ^ 2 := by rw [mul_comm, pow_mul]
        rw [hsq]
        zify [h3d_ge1, Nat.one_le_pow 2 (3 ^ d) h3d_ge1]
        ring
      have hev : 2 ∣ 3 ^ d + 1 := by
        have hodd : Odd (3 ^ d) := Odd.pow (by decide)
        rcases hodd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      rcases hev with ⟨s, hs⟩
      have hdvd2 : 2 * (3 ^ d - 1) ∣ 3 ^ (2 * d) - 1 := by
        rw [hfactor, hs]
        exact ⟨s, by ring⟩
      exact (Nat.modEq_iff_dvd' h3_2d_ge1).mpr hdvd2 |>.symm
    rw [pow_mul]
    simpa using hbase.pow r
  have h3m1_mod : 3 ^ (d * k - 1) ≡ 3 ^ (d - 1) [MOD 2 * (3 ^ d - 1)] := by
    rw [hm1, pow_add]
    simpa [one_mul] using h3_2d_mod.mul_right (3 ^ (d - 1))
  have hhalf_mod : (3 ^ (d * k - 1) - 1) / 2 ≡ (3 ^ (d - 1) - 1) / 2 [MOD 3 ^ d - 1] := by
    have hge1 : 1 ≤ 3 ^ (d * k - 1) := Nat.one_le_pow _ 3 (by norm_num)
    have hge2 : 1 ≤ 3 ^ (d - 1) := Nat.one_le_pow _ 3 (by norm_num)
    have hodd1 : Odd (3 ^ (d * k - 1)) := Odd.pow (by decide)
    have hodd2 : Odd (3 ^ (d - 1)) := Odd.pow (by decide)
    rcases hodd1 with ⟨A, hA⟩
    rcases hodd2 with ⟨B, hB⟩
    have hdiv_diff : ((2 * (3 ^ d - 1) : ℕ) : ℤ) ∣ (3 ^ (d * k - 1) : ℤ) - 3 ^ (d - 1) :=
      (Nat.modEq_iff_dvd).mp h3m1_mod.symm
    rcases hdiv_diff with ⟨q, hq⟩
    push_cast [h3d_ge1] at hq
    have hAB : (A : ℤ) - B = ((3 ^ d : ℤ) - 1) * q := by
      have h1' : (3 ^ (d * k - 1) : ℤ) = 2 * (A : ℤ) + 1 := by exact_mod_cast hA
      have h2' : (3 ^ (d - 1) : ℤ) = 2 * (B : ℤ) + 1 := by exact_mod_cast hB
      linarith
    have hdiv_half : ((3 ^ d - 1 : ℕ) : ℤ) ∣
        ((3 ^ (d * k - 1) - 1) / 2 : ℕ) - ((3 ^ (d - 1) - 1) / 2 : ℕ) := by
      have hA_eq : (3 ^ (d * k - 1) - 1) / 2 = A := by omega
      have hB_eq : (3 ^ (d - 1) - 1) / 2 = B := by omega
      rw [hA_eq, hB_eq]
      refine ⟨q, ?_⟩
      push_cast [h3d_ge1]
      exact hAB
    exact (Nat.modEq_iff_dvd).mpr hdiv_half |>.symm
  -- Next, `3 ^ h ≡ 3 ^ h₀ [MOD 3 ^ d - 1]` since `h = d * (h / d) + h₀`
  have h3h_mod : 3 ^ h ≡ 3 ^ h₀ [MOD 3 ^ d - 1] := by
    have hdiv : h = d * (h / d) + h₀ := by
      rw [← hh]
      exact (Nat.div_add_mod h d).symm
    have hbase : 3 ^ d ≡ 1 [MOD 3 ^ d - 1] :=
      (Nat.modEq_iff_dvd' h3d_ge1).mpr dvd_rfl |>.symm
    have hpow : 3 ^ (d * (h / d)) ≡ 1 [MOD 3 ^ d - 1] := by
      rw [pow_mul]
      simpa using hbase.pow (h / d)
    rw [hdiv, pow_add]
    simpa [one_mul] using hpow.mul_right (3 ^ h₀)
  unfold dh9Exponent
  exact (hhalf_mod.add h3h_mod).add_right 1

/-! ### Part 3: Cyclic Code Parity-Check Word Formalism and Weight-2/3 Obstructions -/

/-- A ternary word `c : Fin (3^m - 1) → ZMod 3` lies in the cyclic code `C_{(1, e)}` over `K`
(with primitive element `α : Kˣ`) iff `c(α) = 0` and `c(α^e) = 0`. -/
def InCyclicCode (K : Type*) [Field K] (m e : ℕ) (α : Kˣ)
    (c : Fin (3 ^ m - 1) → ZMod 3) : Prop :=
  (∑ i : Fin (3 ^ m - 1), (c i).val • (α : K) ^ (i : ℕ)) = 0 ∧
  (∑ i : Fin (3 ^ m - 1), (c i).val • (α : K) ^ ((i : ℕ) * e)) = 0

/-- Hamming weight of a ternary word. -/
def hammingWeight {n : ℕ} (c : Fin n → ZMod 3) : ℕ :=
  (Finset.univ.filter fun i => c i ≠ 0).card

lemma orderOf_prim_eq {K : Type*} [Field K] [Fintype K] {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card K = 3 ^ m) (α : Kˣ) (hgen : ∀ u : Kˣ, ∃ i : ℕ, α ^ i = u) :
    orderOf α = 3 ^ m - 1 := by
  classical
  have h3m_gt1 : 1 < 3 ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have hcard_units : Fintype.card Kˣ = 3 ^ m - 1 := by
    rw [Fintype.card_units, hcard]
  have hdvd1 : orderOf α ∣ 3 ^ m - 1 := by
    rw [← hcard_units]
    exact orderOf_dvd_card
  have hpos : 0 < orderOf α := orderOf_pos α
  haveI : NeZero (orderOf α) := ⟨Nat.ne_of_gt hpos⟩
  have hle : 3 ^ m - 1 ≤ orderOf α := by
    rw [← hcard_units]
    have hsurj : Function.Surjective (fun k : ZMod (orderOf α) => α ^ k.val) := by
      intro u
      rcases hgen u with ⟨i, hi⟩
      refine ⟨(i : ZMod (orderOf α)), ?_⟩
      dsimp only
      rw [ZMod.val_natCast, pow_mod_orderOf, hi]
    have hle' : Fintype.card Kˣ ≤ Fintype.card (ZMod (orderOf α)) :=
      Fintype.card_le_of_surjective _ hsurj
    rwa [ZMod.card] at hle'
  exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hdvd1) hle

lemma exists_fin_pow_eq {K : Type*} [Field K] [Fintype K] {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card K = 3 ^ m) (α : Kˣ)
    (hgen : ∀ u : Kˣ, ∃ i : ℕ, α ^ i = u) {x : K} (hx : x ≠ 0) :
    ∃ i : Fin (3 ^ m - 1), (α : K) ^ (i : ℕ) = x := by
  have h3m_gt1 : 1 < 3 ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have hpos : 0 < 3 ^ m - 1 := by omega
  rcases hgen (Units.mk0 x hx) with ⟨j, hj⟩
  refine ⟨⟨j % (3 ^ m - 1), Nat.mod_lt j hpos⟩, ?_⟩
  have hord : orderOf α = 3 ^ m - 1 := orderOf_prim_eq hm hcard α hgen
  have hpow : α ^ (j % (3 ^ m - 1)) = α ^ j := by
    rw [← hord, pow_mod_orderOf]
  have hval := congrArg (fun u : Kˣ => (u : K)) (hpow.trans hj)
  simpa using hval

/-- When `e` is odd (in particular whenever `m ≥ 2` is even), `C_{(1, e)}` contains a codeword
of Hamming weight 2 supported on `{0, (3^m - 1)/2}`. -/
theorem weight2_codeword_of_odd_e {K : Type*} [Field K] [Fintype K] [CharP K 3] {m e : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card K = 3 ^ m) (α : Kˣ)
    (hgen : ∀ u : Kˣ, ∃ i : ℕ, α ^ i = u) (he : Odd e) :
    ∃ c : Fin (3 ^ m - 1) → ZMod 3, InCyclicCode K m e α c ∧ hammingWeight c = 2 := by
  classical
  have h3m_gt1 : 1 < 3 ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have h2m : 2 ∣ 3 ^ m - 1 := by
    have hodd : Odd (3 ^ m) := Odd.pow (by decide)
    rcases hodd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  set hidx : ℕ := (3 ^ m - 1) / 2
  have hidx_pos : 0 < hidx := by
    rcases h2m with ⟨t, ht⟩
    have : 0 < t := by omega
    omega
  have hidx_lt : hidx < 3 ^ m - 1 := Nat.div_lt_self (by omega) (by norm_num)
  let i0 : Fin (3 ^ m - 1) := ⟨0, by omega⟩
  let i1 : Fin (3 ^ m - 1) := ⟨hidx, hidx_lt⟩
  have hne : i0 ≠ i1 := by
    intro h
    have : (0 : ℕ) = hidx := congrArg Fin.val h
    omega
  let c : Fin (3 ^ m - 1) → ZMod 3 := fun i => if i = i0 ∨ i = i1 then 1 else 0
  have hord : orderOf α = 3 ^ m - 1 := orderOf_prim_eq hm hcard α hgen
  have hsq : ((α : K) ^ hidx) ^ 2 = 1 := by
    rw [← pow_mul]
    have h2 : hidx * 2 = 3 ^ m - 1 := by
      rcases h2m with ⟨t, ht⟩; omega
    rw [h2, ← hord, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hne1 : (α : K) ^ hidx ≠ 1 := by
    intro h1
    have h1' : α ^ hidx = 1 := Units.ext (by simpa using h1)
    have hdvd : orderOf α ∣ hidx := orderOf_dvd_of_pow_eq_one h1'
    rw [hord] at hdvd
    exact absurd (Nat.le_of_dvd hidx_pos hdvd) (not_le_of_gt hidx_lt)
  have hhalf_eq : (α : K) ^ hidx = -1 := by
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact absurd h hne1
    · exact h
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · have hsum : (∑ i : Fin (3 ^ m - 1), (c i).val • (α : K) ^ (i : ℕ)) =
        (c i0).val • (α : K) ^ (i0 : ℕ) + (c i1).val • (α : K) ^ (i1 : ℕ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, (c i).val • (α : K) ^ (i : ℕ) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [c, hi0, hi1]
      rw [hrest, add_zero]
    rw [hsum]
    simp [c, i0, i1, hhalf_eq]
  · have hsum : (∑ i : Fin (3 ^ m - 1), (c i).val • (α : K) ^ ((i : ℕ) * e)) =
        (c i0).val • (α : K) ^ ((i0 : ℕ) * e) + (c i1).val • (α : K) ^ ((i1 : ℕ) * e) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, (c i).val • (α : K) ^ ((i : ℕ) * e) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [c, hi0, hi1]
      rw [hrest, add_zero]
    rw [hsum]
    simp only [c, i0, i1, or_true, true_or, ↓reduceIte, ZMod.val_one, one_smul, zero_mul, pow_zero]
    rw [pow_mul, hhalf_eq, Odd.neg_one_pow he]
    ring
  · have hfilt : (Finset.univ.filter fun i : Fin (3 ^ m - 1) => c i ≠ 0) = {i0, i1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, c]
      constructor
      · intro h
        by_cases h01 : i = i0 ∨ i = i1
        · exact h01
        · simp [h01] at h
      · intro h
        simp [h]
    rw [hammingWeight, hfilt, Finset.card_pair hne]

/-- Any non-trivial `Q₃` root `x ∈ K \ {0, 1, -1}` produces a codeword of Hamming weight 3
in `C_{(1, e)}`. -/
theorem weight3_codeword_of_Q3_root {K : Type*} [Field K] [Fintype K] [CharP K 3] {m e : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card K = 3 ^ m) (α : Kˣ)
    (hgen : ∀ u : Kˣ, ∃ i : ℕ, α ^ i = u) {x : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm1 : x ≠ -1)
    (hq3 : (x + 1) ^ e - x ^ e - 1 = 0) :
    ∃ c : Fin (3 ^ m - 1) → ZMod 3, InCyclicCode K m e α c ∧ hammingWeight c = 3 := by
  classical
  have h3m_gt1 : 1 < 3 ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have hxp1_ne0 : x + 1 ≠ 0 := fun h => hxm1 (eq_neg_of_add_eq_zero_left h)
  rcases exists_fin_pow_eq hm hcard α hgen hx0 with ⟨ix, hix⟩
  rcases exists_fin_pow_eq hm hcard α hgen hxp1_ne0 with ⟨jxp1, hjxp1⟩
  let i0 : Fin (3 ^ m - 1) := ⟨0, by omega⟩
  have hix0 : ix ≠ i0 := by
    intro h; apply hx1; rw [← hix, h]; simp [i0]
  have hj0 : jxp1 ≠ i0 := by
    intro h; apply hx0
    have : x + 1 = 1 := by rw [← hjxp1, h]; simp [i0]
    exact add_right_cancel (this.trans (zero_add 1).symm)
  have hixj : ix ≠ jxp1 := by
    intro h
    have hpow : (α : K) ^ (ix : ℕ) = (α : K) ^ (jxp1 : ℕ) := by rw [h]
    rw [hix, hjxp1] at hpow
    have h10 : (0 : K) = 1 := by linear_combination hpow
    exact zero_ne_one h10
  let c : Fin (3 ^ m - 1) → ZMod 3 := fun t =>
    if t = i0 then 2 else if t = ix then 2 else if t = jxp1 then 1 else 0
  have hsum : ∀ (f : Fin (3 ^ m - 1) → K),
      (∑ t : Fin (3 ^ m - 1), (c t).val • f t) = 2 * f i0 + 2 * f ix + f jxp1 := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hix0, Finset.mem_univ ix⟩)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hixj.symm, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ jxp1⟩⟩)]
    have hrest : ∑ t ∈ ((Finset.univ.erase i0).erase ix).erase jxp1, (c t).val • f t = 0 := by
      refine Finset.sum_eq_zero (fun t ht => ?_)
      have ht3 : t ≠ jxp1 := (Finset.mem_erase.mp ht).1
      have ht2 : t ≠ ix := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have ht1 : t ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
      simp [c, ht1, ht2, ht3]
    rw [hrest, add_zero]
    have hc0 : c i0 = 2 := by simp [c]
    have hcx : c ix = 2 := by simp [c, hix0.symm]
    have hcj : c jxp1 = 1 := by simp [c, hj0, hixj.symm]
    have h1v : (1 : ZMod 3).val = 1 := by decide
    have h2v : (2 : ZMod 3).val = 2 := by decide
    rw [hc0, hcx, hcj, h1v, h2v, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · rw [hsum (fun t => (α : K) ^ (t : ℕ))]
    simp only [i0, Fin.val_zero, pow_zero, hix, hjxp1]
    have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
    linear_combination h3 * (x + 1)
  · rw [hsum (fun t => (α : K) ^ ((t : ℕ) * e))]
    simp only [i0, Fin.val_zero, zero_mul, pow_zero, pow_mul, hix, hjxp1]
    have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
    linear_combination hq3 + h3 * (1 + x ^ e)
  · have hfilt : (Finset.univ.filter fun t : Fin (3 ^ m - 1) => c t ≠ 0) = {i0, ix, jxp1} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, c]
      constructor
      · intro h
        by_cases h1 : t = i0
        · exact Or.inl h1
        · by_cases h2 : t = ix
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : t = jxp1
            · exact Or.inr (Or.inr h3)
            · simp [h1, h2, h3] at h
      · rintro (rfl | rfl | rfl)
        · simp [c]; decide
        · simp [c, hix0]; decide
        · simp [c, hj0, hixj.symm]
    rw [hammingWeight, hfilt, Finset.card_insert_of_notMem, Finset.card_pair hixj]
    simp [hix0.symm, hj0.symm]

/-- For even `e`, any non-trivial `Q₂` root `x ∈ K \ {0, 1, -1}` produces a codeword of Hamming
weight 3 in `C_{(1, e)}`. -/
theorem weight3_codeword_of_Q2_root {K : Type*} [Field K] [Fintype K] [CharP K 3] {m e : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card K = 3 ^ m) (α : Kˣ)
    (hgen : ∀ u : Kˣ, ∃ i : ℕ, α ^ i = u) (he : Even e) {x : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm1 : x ≠ -1)
    (hq2 : (x + 1) ^ e + x ^ e + 1 = 0) :
    ∃ c : Fin (3 ^ m - 1) → ZMod 3, InCyclicCode K m e α c ∧ hammingWeight c = 3 := by
  classical
  have h3m_gt1 : 1 < 3 ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hnxp1_ne0 : -(x + 1) ≠ 0 := by
    intro h; apply hxm1
    have : x + 1 = 0 := neg_eq_zero.mp h
    exact eq_neg_of_add_eq_zero_left this
  rcases exists_fin_pow_eq hm hcard α hgen hx0 with ⟨ix, hix⟩
  rcases exists_fin_pow_eq hm hcard α hgen hnxp1_ne0 with ⟨jnxp1, hjnxp1⟩
  let i0 : Fin (3 ^ m - 1) := ⟨0, by omega⟩
  have hix0 : ix ≠ i0 := by
    intro h; apply hx1; rw [← hix, h]; simp [i0]
  have hj0 : jnxp1 ≠ i0 := by
    intro h; apply hx1
    have htmp : -(x + 1) = 1 := by rw [← hjnxp1, h]; simp [i0]
    linear_combination -htmp - h3
  have hixj : ix ≠ jnxp1 := by
    intro h; apply hx1
    have hpow : (α : K) ^ (ix : ℕ) = (α : K) ^ (jnxp1 : ℕ) := by rw [h]
    rw [hix, hjnxp1] at hpow
    linear_combination h3 * x - hpow
  let c : Fin (3 ^ m - 1) → ZMod 3 := fun t =>
    if t = i0 then 1 else if t = ix then 1 else if t = jnxp1 then 1 else 0
  have hsum : ∀ (f : Fin (3 ^ m - 1) → K),
      (∑ t : Fin (3 ^ m - 1), (c t).val • f t) = f i0 + f ix + f jnxp1 := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hix0, Finset.mem_univ ix⟩)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hixj.symm, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ jnxp1⟩⟩)]
    have hrest : ∑ t ∈ ((Finset.univ.erase i0).erase ix).erase jnxp1, (c t).val • f t = 0 := by
      refine Finset.sum_eq_zero (fun t ht => ?_)
      have ht3 : t ≠ jnxp1 := (Finset.mem_erase.mp ht).1
      have ht2 : t ≠ ix := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have ht1 : t ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
      simp [c, ht1, ht2, ht3]
    rw [hrest, add_zero]
    have hc0 : c i0 = 1 := by simp [c]
    have hcx : c ix = 1 := by simp [c, hix0.symm]
    have hcj : c jnxp1 = 1 := by simp [c, hj0.symm, hixj.symm]
    have h1v : (1 : ZMod 3).val = 1 := by decide
    rw [hc0, hcx, hcj, h1v, one_smul, one_smul, one_smul]
    ring
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · rw [hsum (fun t => (α : K) ^ (t : ℕ))]
    simp only [i0, Fin.val_zero, pow_zero, hix, hjnxp1]
    ring
  · rw [hsum (fun t => (α : K) ^ ((t : ℕ) * e))]
    simp only [i0, Fin.val_zero, zero_mul, pow_zero, pow_mul, hix, hjnxp1]
    rw [Even.neg_pow he (x + 1)]
    linear_combination hq2
  · have hfilt : (Finset.univ.filter fun t : Fin (3 ^ m - 1) => c t ≠ 0) = {i0, ix, jnxp1} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, c]
      constructor
      · intro h
        by_cases h1 : t = i0
        · exact Or.inl h1
        · by_cases h2 : t = ix
          · exact Or.inr (Or.inl h2)
          · by_cases h3' : t = jnxp1
            · exact Or.inr (Or.inr h3')
            · simp [h1, h2, h3'] at h
      · rintro (rfl | rfl | rfl)
        · simp
        · simp [hix0]
        · simp [hj0, hixj.symm]
    rw [hammingWeight, hfilt, Finset.card_insert_of_notMem, Finset.card_pair hixj]
    simp [hix0.symm, hj0.symm]

/-! ### Part 4: Quadratic Character, `h = m - 1` Obstruction, and Jacobsthal Count -/

lemma pow_card_sub_one_eq_one {K : Type*} [Field K] [Fintype K] {m : ℕ}
    (hcard : Fintype.card K = 3 ^ m) {x : K} (hx : x ≠ 0) :
    x ^ (3 ^ m - 1) = 1 := by
  classical
  have hcard_u : Fintype.card Kˣ = 3 ^ m - 1 := by rw [Fintype.card_units, hcard]
  have hx' : (Units.mk0 x hx) ^ (3 ^ m - 1) = 1 := by
    rw [← hcard_u]; exact pow_card_eq_one
  simpa using congrArg (fun u : Kˣ => (u : K)) hx'

lemma pow_half_eq_one_or_neg_one {K : Type*} [Field K] [Fintype K] {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card K = 3 ^ m) {x : K} (hx : x ≠ 0) :
    x ^ ((3 ^ m - 1) / 2) = 1 ∨ x ^ ((3 ^ m - 1) / 2) = -1 := by
  have h2m : 2 ∣ 3 ^ m - 1 := by
    have hodd : Odd (3 ^ m) := Odd.pow (by decide)
    rcases hodd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hsq : (x ^ ((3 ^ m - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have h2 : (3 ^ m - 1) / 2 * 2 = 3 ^ m - 1 := Nat.div_mul_cancel h2m
    rw [h2]
    exact pow_card_sub_one_eq_one hcard hx
  exact sq_eq_one_iff.mp hsq

lemma neg_one_pow_half_card {K : Type*} [Field K] [Fintype K] {m : ℕ}
    (hm : 1 ≤ m) (hodd : Odd m) (hcard : Fintype.card K = 3 ^ m) :
    (-1 : K) ^ ((3 ^ m - 1) / 2) = -1 := by
  have hpar := half_three_pow_pred_parity m
  have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
  simp [hnot] at hpar
  have hodd_half : Odd ((3 ^ m - 1) / 2) := Nat.odd_iff.mpr hpar
  exact Odd.neg_one_pow hodd_half

open Classical in
/-- Quadratic character `η : K → ℤ` on a field of order `3^m`. -/
noncomputable def quadChar (K : Type*) [Field K] [Fintype K] (m : ℕ) (x : K) : ℤ :=
  if x = 0 then 0 else if x ^ ((3 ^ m - 1) / 2) = 1 then 1 else -1

lemma quadChar_one {K : Type*} [Field K] [Fintype K] (m : ℕ) :
    quadChar K m 1 = 1 := by
  simp [quadChar, one_ne_zero, one_pow]

lemma quadChar_neg_one {K : Type*} [Field K] [Fintype K] [CharP K 3] {m : ℕ}
    (hm : 1 ≤ m) (hodd : Odd m) (hcard : Fintype.card K = 3 ^ m) :
    quadChar K m (-1) = -1 := by
  have hne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hpow := neg_one_pow_half_card hm hodd hcard
  have h1ne : (-1 : K) ≠ 1 := by
    intro h
    have h2 : (2 : K) = 0 := by linear_combination -h
    have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
    have h1 : (1 : K) = 0 := by linear_combination h3 - h2
    exact one_ne_zero h1
  simp [quadChar, hne, hpow, h1ne]

lemma quadChar_mul {K : Type*} [Field K] [Fintype K] [CharP K 3] {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card K = 3 ^ m) (x y : K) :
    quadChar K m (x * y) = quadChar K m x * quadChar K m y := by
  classical
  have h1ne : (-1 : K) ≠ 1 := by
    intro h
    have h2 : (2 : K) = 0 := by linear_combination -h
    have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
    exact one_ne_zero (by linear_combination h3 - h2 : (1 : K) = 0)
  by_cases hx : x = 0
  · simp [quadChar, hx]
  by_cases hy : y = 0
  · simp [quadChar, hy]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  rcases pow_half_eq_one_or_neg_one hm hcard hx with hx1 | hxm1 <;>
    rcases pow_half_eq_one_or_neg_one hm hcard hy with hy1 | hym1
  · have hmul : (x * y) ^ ((3 ^ m - 1) / 2) = 1 := by rw [mul_pow, hx1, hy1, mul_one]
    simp [quadChar, hx, hy, hxy, hx1, hy1, hmul]
  · have hmul : (x * y) ^ ((3 ^ m - 1) / 2) = -1 := by rw [mul_pow, hx1, hym1, one_mul]
    simp [quadChar, hx, hy, hxy, hx1, hym1, hmul, h1ne]
  · have hmul : (x * y) ^ ((3 ^ m - 1) / 2) = -1 := by rw [mul_pow, hxm1, hy1, mul_one]
    simp [quadChar, hx, hy, hxy, hxm1, hy1, hmul, h1ne]
  · have hmul : (x * y) ^ ((3 ^ m - 1) / 2) = 1 := by rw [mul_pow, hxm1, hym1, neg_mul_neg, one_mul]
    simp [quadChar, hx, hy, hxy, hxm1, hym1, hmul, h1ne]

lemma sum_quadChar_eq_zero {K : Type*} [Field K] [Fintype K] [CharP K 3] {m : ℕ}
    (hm : 1 ≤ m) (hodd : Odd m) (hcard : Fintype.card K = 3 ^ m) :
    (∑ x : K, quadChar K m x) = 0 := by
  have hneg : ∑ x : K, quadChar K m (-x) = ∑ x : K, quadChar K m x :=
    Equiv.sum_comp (Equiv.neg K) (quadChar K m)
  have h2 : ∑ x : K, quadChar K m (-x) = - ∑ x : K, quadChar K m x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [neg_eq_neg_one_mul, quadChar_mul hm hcard, quadChar_neg_one hm hodd hcard]
    ring
  omega

lemma sum_quadChar_mul_add_one {K : Type*} [Field K] [Fintype K] [CharP K 3] {m : ℕ}
    (hm : 1 ≤ m) (hodd : Odd m) (hcard : Fintype.card K = 3 ^ m) :
    (∑ x : K, quadChar K m (x * (x + 1))) = -1 := by
  classical
  have hzero : quadChar K m (0 * (0 + 1 : K)) = 0 := by simp [quadChar]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), hzero, zero_add]
  have hbij : (∑ x ∈ Finset.univ.erase (0 : K), quadChar K m (x * (x + 1))) =
      ∑ t ∈ Finset.univ.erase (1 : K), quadChar K m t := by
    refine Finset.sum_bij (fun x _ => 1 + x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_erase] at hx ⊢
      refine ⟨?_, Finset.mem_univ _⟩
      intro h1
      have : x⁻¹ = 0 := add_left_cancel (h1.trans (add_zero 1).symm)
      exact hx.1 (inv_eq_zero.mp this)
    · intro x hx y hy hxy
      have hinv : x⁻¹ = y⁻¹ := add_left_cancel hxy
      exact inv_injective hinv
    · intro t ht
      rw [Finset.mem_erase] at ht
      refine ⟨(t - 1)⁻¹, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro h
        exact ht.1 (sub_eq_zero.mp (inv_eq_zero.mp h))
      · rw [inv_inv]
        ring
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have heq : x * (x + 1) = x * x * (1 + x⁻¹) := by
        field_simp [hx0]
      rw [heq, quadChar_mul hm hcard, quadChar_mul hm hcard]
      have hsq : quadChar K m x * quadChar K m x = 1 := by
        have h1ne : (-1 : K) ≠ 1 := by
          intro h
          have h2 : (2 : K) = 0 := by linear_combination -h
          have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
          exact one_ne_zero (by linear_combination h3 - h2 : (1 : K) = 0)
        rcases pow_half_eq_one_or_neg_one hm hcard hx0 with h | h <;> simp [quadChar, hx0, h, h1ne]
      rw [hsq, one_mul]
  rw [hbij]
  have hsum := sum_quadChar_eq_zero hm hodd hcard
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : K)), quadChar_one] at hsum
  omega

open Classical in
/-- For every odd `m ≥ 3` and `h = m - 1`, `4` times the number of elements `x ∈ K \ {0, -1}`
with both `x` and `x + 1` squares equals `3^m - 3` (hence at least `24`, so ≥ 6 solutions!). -/
theorem jacobsthal_square_pair_count {K : Type*} [Field K] [Fintype K] [CharP K 3] {m : ℕ}
    (hm : 1 ≤ m) (hodd : Odd m) (hcard : Fintype.card K = 3 ^ m) :
    4 * (Finset.univ.filter fun x : K =>
      x ≠ 0 ∧ x ≠ -1 ∧ x ^ ((3 ^ m - 1) / 2) = 1 ∧ (x + 1) ^ ((3 ^ m - 1) / 2) = 1).card =
      3 ^ m - 3 := by
  set S := Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ≠ -1)
  set P := Finset.univ.filter (fun x : K =>
    x ≠ 0 ∧ x ≠ -1 ∧ x ^ ((3 ^ m - 1) / 2) = 1 ∧ (x + 1) ^ ((3 ^ m - 1) / 2) = 1)
  have h1ne : (-1 : K) ≠ 1 := by
    intro h
    have h2 : (2 : K) = 0 := by linear_combination -h
    have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
    exact one_ne_zero (by linear_combination h3 - h2 : (1 : K) = 0)
  have h0nm1 : (0 : K) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
  have hS_card : (S.card : ℤ) = (3 ^ m : ℤ) - 2 := by
    have hS_eq : S = (Finset.univ.erase (0 : K)).erase (-1 : K) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      tauto
    rw [hS_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0nm1.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    have h3m_ge3 : 3 ≤ 3 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
    have h3m_ge1 : 1 ≤ 3 ^ m := by omega
    have h3m1_ge1 : 1 ≤ 3 ^ m - 1 := by omega
    zify [h3m_ge1, h3m1_ge1]
    ring
  have hlhs : (∑ x ∈ S, (1 + quadChar K m x) * (1 + quadChar K m (x + 1))) = 4 * (P.card : ℤ) := by
    have hP_sub : P ⊆ S := by
      intro x hx
      simp only [P, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    have hsplit : ∑ x ∈ S, (1 + quadChar K m x) * (1 + quadChar K m (x + 1)) =
        (∑ x ∈ P, (1 + quadChar K m x) * (1 + quadChar K m (x + 1))) +
        (∑ x ∈ S \ P, (1 + quadChar K m x) * (1 + quadChar K m (x + 1))) := by
      rw [← Finset.sum_sdiff hP_sub, add_comm]
    rw [hsplit]
    have h1 : ∑ x ∈ P, (1 + quadChar K m x) * (1 + quadChar K m (x + 1)) = 4 * (P.card : ℤ) := by
      have hterm : ∀ x ∈ P, (1 + quadChar K m x) * (1 + quadChar K m (x + 1)) = 4 := by
        intro x hx
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxp1 : x + 1 ≠ 0 := fun h => hx.2.1 (eq_neg_of_add_eq_zero_left h)
        simp [quadChar, hx.1, hxp1, hx.2.2.1, hx.2.2.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    have h2 : ∑ x ∈ S \ P, (1 + quadChar K m x) * (1 + quadChar K m (x + 1)) = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      simp only [Finset.mem_sdiff, S, P, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx0 : x ≠ 0 := hx.1.1
      have hxm1 : x ≠ -1 := hx.1.2
      have hxp1 : x + 1 ≠ 0 := fun h => hxm1 (eq_neg_of_add_eq_zero_left h)
      have hnot : ¬ (x ^ ((3 ^ m - 1) / 2) = 1 ∧ (x + 1) ^ ((3 ^ m - 1) / 2) = 1) := by
        intro h; apply hx.2; exact ⟨hx0, hxm1, h.1, h.2⟩
      rcases pow_half_eq_one_or_neg_one hm hcard hx0 with ha | ha <;>
        rcases pow_half_eq_one_or_neg_one hm hcard hxp1 with hb | hb
      · exact absurd ⟨ha, hb⟩ hnot
      · simp [quadChar, hx0, hxp1, ha, hb, h1ne]
      · simp [quadChar, hx0, hxp1, ha, hb, h1ne]
      · simp [quadChar, hx0, hxp1, ha, hb, h1ne]
    rw [h1, h2, add_zero]
  have hrhs : (∑ x ∈ S, (1 + quadChar K m x) * (1 + quadChar K m (x + 1))) = (3 ^ m : ℤ) - 3 := by
    have hexp : ∀ x ∈ S, (1 + quadChar K m x) * (1 + quadChar K m (x + 1)) =
        1 + quadChar K m x + quadChar K m (x + 1) + quadChar K m (x * (x + 1)) := by
      intro x _
      rw [quadChar_mul hm hcard]
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hS_card]
    have hS_eq : S = (Finset.univ.erase (0 : K)).erase (-1 : K) := by
      ext x; simp [S, Finset.mem_erase, and_comm]
    have hsum1 : ∑ x ∈ S, quadChar K m x = 1 := by
      have h0 := sum_quadChar_eq_zero hm hodd hcard
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0nm1.symm, Finset.mem_univ (-1 : K)⟩)] at h0
      rw [← hS_eq] at h0
      have hq0 : quadChar K m (0 : K) = 0 := by simp [quadChar]
      rw [hq0, quadChar_neg_one hm hodd hcard] at h0
      omega
    have hsum2 : ∑ x ∈ S, quadChar K m (x + 1) = -1 := by
      have h0 : ∑ x : K, quadChar K m (x + 1) = 0 := by
        simpa using (Equiv.sum_comp (Equiv.addRight (1 : K)) (quadChar K m)).trans
          (sum_quadChar_eq_zero hm hodd hcard)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0nm1.symm, Finset.mem_univ (-1 : K)⟩)] at h0
      rw [← hS_eq] at h0
      have hq01 : quadChar K m (0 + 1 : K) = 1 := by simpa using quadChar_one (K := K) m
      have hqm1 : quadChar K m (-1 + 1 : K) = 0 := by simp [quadChar]
      rw [hq01, hqm1] at h0
      omega
    have hsum3 : ∑ x ∈ S, quadChar K m (x * (x + 1)) = -1 := by
      have h0 := sum_quadChar_mul_add_one hm hodd hcard
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0nm1.symm, Finset.mem_univ (-1 : K)⟩)] at h0
      rw [← hS_eq] at h0
      have hq0 : quadChar K m ((0 : K) * (0 + 1)) = 0 := by simp [quadChar]
      have hqm1 : quadChar K m ((-1 : K) * (-1 + 1)) = 0 := by simp [quadChar]
      rw [hq0, hqm1] at h0
      omega
    rw [hsum1, hsum2, hsum3]
    ring
  have h3m_ge3 : 3 ≤ 3 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
  have heq : (4 : ℤ) * (P.card : ℤ) = (3 ^ m : ℤ) - 3 := hlhs.symm.trans hrhs
  change 4 * P.card = 3 ^ m - 3
  zify [h3m_ge3]
  exact heq

open Classical in
/-- For **every** odd `m ≥ 3` and `h = m - 1`, `Q₃` ALWAYS fails (with at least `(3^m - 3) / 4 ≥ 6`
non-trivial roots in `K \ {0, 1, -1}`), producing a weight-3 codeword in `C_{(1, e)}`. -/
theorem h_pred_m_always_fails_Q3 {K : Type*} [Field K] [Fintype K] [CharP K 3] {m : ℕ}
    (hm : 3 ≤ m) (hodd : Odd m) (hcard : Fintype.card K = 3 ^ m) :
    ∃ x : K, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧
      (x + 1) ^ dh9Exponent m (m - 1) - x ^ dh9Exponent m (m - 1) - 1 = 0 := by
  have hm1 : 1 ≤ m := by omega
  have hj := jacobsthal_square_pair_count (K := K) hm1 hodd hcard
  have h3m_ge27 : 27 ≤ 3 ^ m :=
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  set P := Finset.univ.filter (fun x : K =>
    x ≠ 0 ∧ x ≠ -1 ∧ x ^ ((3 ^ m - 1) / 2) = 1 ∧ (x + 1) ^ ((3 ^ m - 1) / 2) = 1)
  have hsub : 24 ≤ 3 ^ m - 3 := Nat.le_sub_of_add_le h3m_ge27
  change 4 * P.card = 3 ^ m - 3 at hj
  have hP_pos : 0 < P.card := by omega
  rcases Finset.card_pos.mp hP_pos with ⟨x, hx⟩
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨hx0, hxm1, hsqx, hsqxp1⟩
  have hx1 : x ≠ 1 := by
    intro h
    rw [h] at hsqxp1
    have h2eq : (1 + 1 : K) = -1 := by
      have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
      linear_combination h3
    rw [h2eq, neg_one_pow_half_card hm1 hodd hcard] at hsqxp1
    have h2 : (2 : K) = 0 := by linear_combination -hsqxp1
    have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
    exact one_ne_zero (by linear_combination h3 - h2 : (1 : K) = 0)
  refine ⟨x, hx0, hx1, hxm1, ?_⟩
  rw [dh9Exponent_h_pred_m hm1]
  have h2m : 2 ∣ 3 ^ m - 1 := by
    have hodd3 : Odd (3 ^ m) := Odd.pow (by decide)
    rcases hodd3 with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hexp : (3 ^ m + 1) / 2 = (3 ^ m - 1) / 2 + 1 := by
    rcases h2m with ⟨t, ht⟩; omega
  rw [hexp, pow_succ, pow_succ, hsqx, hsqxp1]
  ring

/-! ### Part 5: Subfield Lifting and Composite-`m` Obstructions -/

lemma pow_eq_of_modEq {F : Type*} [Field F] [Fintype F] {d a b : ℕ}
    (hd : 1 ≤ d) (hcardF : Fintype.card F = 3 ^ d) (hmod : a ≡ b [MOD 3 ^ d - 1])
    {u : F} (hu : u ≠ 0) : u ^ a = u ^ b := by
  have h3d_gt1 : 1 < 3 ^ d := one_lt_pow₀ (by norm_num) (by omega)
  set n := 3 ^ d - 1
  have hn_pos : 0 < n := by omega
  have hu_n : u ^ n = 1 := pow_card_sub_one_eq_one hcardF hu
  have ha : a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
  have hb : b = n * (b / n) + b % n := (Nat.div_add_mod b n).symm
  rw [ha, pow_add, pow_mul, hu_n, one_pow, one_mul]
  rw [hb, pow_add, pow_mul, hu_n, one_pow, one_mul]
  rw [show a % n = b % n from hmod]

/-- Any non-trivial `Q₂` or `Q₃` root in a subfield `F` of size `3^d` lifts via `f : F →+* K`
to a non-trivial root in `K` (of size `3^m`, `d ∣ m`, `Odd (m / d)`) for `h ≡ h₀ (mod d)`. -/
theorem subfield_lifting {F K : Type*} [Field F] [Fintype F] [CharP F 3]
    [Field K] [Fintype K] [CharP K 3] {m d h h₀ : ℕ}
    (hd : 1 ≤ d) (hdvd : d ∣ m) (hodd_quot : Odd (m / d)) (hh : h % d = h₀)
    (hcardF : Fintype.card F = 3 ^ d) (f : F →+* K) {x : F}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm1 : x ≠ -1)
    (hroot : (x + 1) ^ dh9Exponent d h₀ + x ^ dh9Exponent d h₀ + 1 = 0 ∨
             (x + 1) ^ dh9Exponent d h₀ - x ^ dh9Exponent d h₀ - 1 = 0) :
    f x ≠ 0 ∧ f x ≠ 1 ∧ f x ≠ -1 ∧
      ((f x + 1) ^ dh9Exponent m h + (f x) ^ dh9Exponent m h + 1 = 0 ∨
       (f x + 1) ^ dh9Exponent m h - (f x) ^ dh9Exponent m h - 1 = 0) := by
  have hmod := dh9Exponent_subfield_congr hd hdvd hodd_quot hh
  have hxp1_ne0 : x + 1 ≠ 0 := fun h' => hxm1 (eq_neg_of_add_eq_zero_left h')
  have hpowx : x ^ dh9Exponent m h = x ^ dh9Exponent d h₀ :=
    pow_eq_of_modEq hd hcardF hmod hx0
  have hpowxp1 : (x + 1) ^ dh9Exponent m h = (x + 1) ^ dh9Exponent d h₀ :=
    pow_eq_of_modEq hd hcardF hmod hxp1_ne0
  have hinj := f.injective
  refine ⟨fun h => hx0 (hinj (by simpa using h)),
          fun h => hx1 (hinj (by simpa using h)),
          fun h => hxm1 (hinj (by simpa using h)), ?_⟩
  rcases hroot with hq2 | hq3
  · left
    rw [← hpowxp1, ← hpowx] at hq2
    have hmap := congrArg f hq2
    simpa [map_add, map_pow, map_one, map_zero] using hmap
  · right
    rw [← hpowxp1, ← hpowx] at hq3
    have hmap := congrArg f hq3
    simpa [map_sub, map_add, map_pow, map_one, map_zero] using hmap

/-- In particular, whenever `m` is odd, `d ∣ m` with `d ≥ 3`, and `h ≡ d - 1 (mod d)`,
any subfield `F` of size `3^d` inside `K` guarantees a `Q₃` failure in `K`. -/
theorem subfield_h_mod_d_neg1_fails {F K : Type*} [Field F] [Fintype F] [CharP F 3]
    [Field K] [Fintype K] [CharP K 3] {m d h : ℕ}
    (hd : 3 ≤ d) (hdvd : d ∣ m) (hodd : Odd m) (hh : h % d = d - 1)
    (hcardF : Fintype.card F = 3 ^ d) (f : F →+* K) :
    ∃ y : K, y ≠ 0 ∧ y ≠ 1 ∧ y ≠ -1 ∧
      (y + 1) ^ dh9Exponent m h - y ^ dh9Exponent m h - 1 = 0 := by
  have hodd_d : Odd d := hodd.of_dvd_nat hdvd
  have hodd_q : Odd (m / d) := by
    rcases hdvd with ⟨q, rfl⟩
    rw [Nat.mul_div_right q (by omega)]
    exact hodd.of_dvd_nat ⟨d, mul_comm d q⟩
  rcases h_pred_m_always_fails_Q3 hd hodd_d hcardF with ⟨x, hx0, hx1, hxm1, hq3⟩
  have hlift := subfield_lifting (by omega) hdvd hodd_q hh hcardF f hx0 hx1 hxm1 (Or.inr hq3)
  rcases hlift with ⟨hy0, hy1, hym1, hq23⟩
  rcases hq23 with hq2 | hq3'
  · exfalso
    have hmod := dh9Exponent_subfield_congr (by omega : 1 ≤ d) hdvd hodd_q hh
    have hxp1_ne0 : x + 1 ≠ 0 := fun h' => hxm1 (eq_neg_of_add_eq_zero_left h')
    have hpowx := pow_eq_of_modEq (by omega : 1 ≤ d) hcardF hmod hx0
    have hpowxp1 := pow_eq_of_modEq (by omega : 1 ≤ d) hcardF hmod hxp1_ne0
    have hmap : (f x + 1) ^ dh9Exponent m h - (f x) ^ dh9Exponent m h - 1 = 0 := by
      rw [← hpowxp1, ← hpowx] at hq3
      have hm0 := congrArg f hq3
      simpa [map_sub, map_add, map_pow, map_one, map_zero] using hm0
    have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
    have hsum : 2 * (f x + 1) ^ dh9Exponent m h = 0 := by linear_combination hq2 + hmap
    have hxp1_eq0 : (f x + 1) ^ dh9Exponent m h = 0 := by
      have hne2 : (2 : K) ≠ 0 := by
        intro h2
        exact one_ne_zero (by linear_combination h3 - h2 : (1 : K) = 0)
      exact (mul_eq_zero.mp hsum).resolve_left hne2
    have hfx1 : f x + 1 = 0 := eq_zero_of_pow_eq_zero hxp1_eq0
    exact hym1 (eq_neg_of_add_eq_zero_left hfx1)
  · exact ⟨f x, hy0, hy1, hym1, hq3'⟩

/-! ### Part 6: Lossless Frobenius-Linear Reduction (`frobenius_linear_reduction`) -/

lemma add_pow_three_char3 {K : Type*} [CommRing K] [CharP K 3] (a b : K) :
    (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  linear_combination h3 * (a ^ 2 * b + a * b ^ 2)

lemma sub_pow_three_char3 {K : Type*} [CommRing K] [CharP K 3] (a b : K) :
    (a - b) ^ 3 = a ^ 3 - b ^ 3 := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  linear_combination h3 * (-a ^ 2 * b + a * b ^ 2)

lemma frobenius_eq_zero_iff {K : Type*} [Field K] [CharP K 3] (a : K) :
    a ^ 3 = 0 ↔ a = 0 := pow_eq_zero_iff (by norm_num)

lemma frobenius_inj_char3 {K : Type*} [Field K] [CharP K 3] (a b : K) :
    a ^ 3 = b ^ 3 ↔ a = b := by
  constructor
  · intro h
    have h0 : (a - b) ^ 3 = 0 := by rw [sub_pow_three_char3, h, sub_self]
    exact sub_eq_zero.mp ((frobenius_eq_zero_iff (a - b)).mp h0)
  · intro h; rw [h]

lemma add_one_pow_three_pow {K : Type*} [CommRing K] [CharP K 3] (x : K) (k : ℕ) :
    (x + 1) ^ (3 ^ k) = x ^ (3 ^ k) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (x + 1) ^ (3 ^ (k + 1)) = ((x + 1) ^ (3 ^ k)) ^ 3 := by rw [pow_succ, pow_mul]
      _ = (x ^ (3 ^ k) + 1) ^ 3 := by rw [ih]
      _ = (x ^ (3 ^ k)) ^ 3 + 1 ^ 3 := add_pow_three_char3 _ 1
      _ = x ^ (3 ^ (k + 1)) + 1 := by rw [← pow_mul, ← pow_succ, one_pow]

lemma three_mul_dh9Exponent {m h : ℕ} (hm : 1 ≤ m) :
    3 * dh9Exponent m h = (3 ^ m - 1) / 2 + 3 ^ (h + 1) + 2 := by
  unfold dh9Exponent
  have hodd1 : Odd (3 ^ (m - 1)) := Odd.pow (by decide)
  have hodd2 : Odd (3 ^ m) := Odd.pow (by decide)
  rcases hodd1 with ⟨A, hA⟩
  rcases hodd2 with ⟨B, hB⟩
  have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have h3h1 : 3 ^ (h + 1) = 3 * 3 ^ h := pow_succ' 3 h
  omega

/-- Exact lossless Frobenius-linear reduction for Ding–Helleseth's 9th open problem:
for any odd `m ≥ 3`, `0 ≤ h ≤ m - 1`, and any `x ∈ K \ {0, 1, -1}`, `Q₂` and `Q₃` are
equivalent (`↔`) to four linear-in-`y` (`y = x^{3^{h+1}}`) relations indexed by
`(η(x), η(x + 1))`. -/
theorem frobenius_linear_reduction {K : Type*} [Field K] [Fintype K] [CharP K 3]
    {m h : ℕ} (hm : 3 ≤ m) (hcard : Fintype.card K = 3 ^ m) (x : K)
    (hx0 : x ≠ 0) (hxm1 : x ≠ -1) :
    let e := dh9Exponent m h
    let y := x ^ (3 ^ (h + 1))
    let η₀ := x ^ ((3 ^ m - 1) / 2)
    let η₁ := (x + 1) ^ ((3 ^ m - 1) / 2)
    ((x + 1) ^ e + x ^ e + 1 = 0 ↔
      η₁ * (y + 1) * (x + 1) ^ 2 + η₀ * y * x ^ 2 + 1 = 0) ∧
    ((x + 1) ^ e - x ^ e - 1 = 0 ↔
      η₁ * (y + 1) * (x + 1) ^ 2 - η₀ * y * x ^ 2 - 1 = 0) := by
  intro e y η₀ η₁
  have hm1 : 1 ≤ m := by omega
  have hxp1_ne0 : x + 1 ≠ 0 := fun h' => hxm1 (eq_neg_of_add_eq_zero_left h')
  have h3e : 3 * e = (3 ^ m - 1) / 2 + 3 ^ (h + 1) + 2 := three_mul_dh9Exponent hm1
  have hxe3 : (x ^ e) ^ 3 = η₀ * y * x ^ 2 := by
    rw [← pow_mul, mul_comm e 3, h3e, pow_add, pow_add]
  have hxp1e3 : ((x + 1) ^ e) ^ 3 = η₁ * (y + 1) * (x + 1) ^ 2 := by
    rw [← pow_mul, mul_comm e 3, h3e, pow_add, pow_add, add_one_pow_three_pow x (h + 1)]
  constructor
  · calc (x + 1) ^ e + x ^ e + 1 = 0
        ↔ ((x + 1) ^ e + x ^ e + 1) ^ 3 = 0 := (frobenius_eq_zero_iff _).symm
      _ ↔ ((x + 1) ^ e) ^ 3 + (x ^ e) ^ 3 + 1 = 0 := by
          rw [add_pow_three_char3, add_pow_three_char3, one_pow]
      _ ↔ η₁ * (y + 1) * (x + 1) ^ 2 + η₀ * y * x ^ 2 + 1 = 0 := by
          rw [hxp1e3, hxe3]
  · calc (x + 1) ^ e - x ^ e - 1 = 0
        ↔ ((x + 1) ^ e - x ^ e - 1) ^ 3 = 0 := (frobenius_eq_zero_iff _).symm
      _ ↔ ((x + 1) ^ e) ^ 3 - (x ^ e) ^ 3 - 1 = 0 := by
          rw [sub_pow_three_char3, sub_pow_three_char3, one_pow]
      _ ↔ η₁ * (y + 1) * (x + 1) ^ 2 - η₀ * y * x ^ 2 - 1 = 0 := by
          rw [hxp1e3, hxe3]

/-- Explicit 4-case linear-in-`y` characterization of `Q₂` and `Q₃` failures for any `x ∉ {0, 1, -1}`. -/
theorem frobenius_linear_cases {K : Type*} [Field K] [Fintype K] [CharP K 3]
    {m h : ℕ} (hm : 3 ≤ m) (hcard : Fintype.card K = 3 ^ m) (x : K)
    (hx0 : x ≠ 0) (hxm1 : x ≠ -1)
    (hfail : (x + 1) ^ dh9Exponent m h + x ^ dh9Exponent m h + 1 = 0 ∨
             (x + 1) ^ dh9Exponent m h - x ^ dh9Exponent m h - 1 = 0) :
    let y := x ^ (3 ^ (h + 1))
    y = x ∨
    y * (x ^ 2 + x - 1) = x ^ 2 - x - 1 ∨
    y * (x - 1) = x ^ 2 - x - 1 ∨
    y * (x ^ 2 + x - 1) = x ^ 2 - x := by
  intro y
  have hm1 : 1 ≤ m := by omega
  have hxp1_ne0 : x + 1 ≠ 0 := fun h' => hxm1 (eq_neg_of_add_eq_zero_left h')
  have hred := frobenius_linear_reduction (h := h) hm hcard x hx0 hxm1
  dsimp only at hred
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  rcases pow_half_eq_one_or_neg_one hm1 hcard hx0 with h0 | h0 <;>
    rcases pow_half_eq_one_or_neg_one hm1 hcard hxp1_ne0 with h1 | h1
  · rcases hfail with hq2 | hq3
    · have heq := hred.1.mp hq2
      rw [h0, h1] at heq
      right; left
      linear_combination -heq + h3 * (x ^ 2 * y + x * y + x + 1)
    · have heq := hred.2.mp hq3
      rw [h0, h1] at heq
      left
      have hfac : (x - 1) * (y - x) = 0 := by
        linear_combination -heq + h3 * (x * y + x)
      rcases mul_eq_zero.mp hfac with hx1' | hyx
      · have hx1_eq : x = 1 := sub_eq_zero.mp hx1'
        dsimp only [y]
        rw [hx1_eq, one_pow]
      · exact sub_eq_zero.mp hyx
  · rcases hfail with hq2 | hq3
    · have heq := hred.1.mp hq2
      rw [h0, h1] at heq
      left
      have hfac : (x - 1) * (y - x) = 0 := by
        linear_combination heq + h3 * (x * y + x)
      rcases mul_eq_zero.mp hfac with hx1' | hyx
      · have hx1_eq : x = 1 := sub_eq_zero.mp hx1'
        dsimp only [y]
        rw [hx1_eq, one_pow]
      · exact sub_eq_zero.mp hyx
    · have heq := hred.2.mp hq3
      rw [h0, h1] at heq
      right; left
      linear_combination heq + h3 * (x ^ 2 * y + x * y + x + 1)
  · rcases hfail with hq2 | hq3
    · have heq := hred.1.mp hq2
      rw [h0, h1] at heq
      right; right; left
      linear_combination -heq + h3 * (x * y + x + 1)
    · have heq := hred.2.mp hq3
      rw [h0, h1] at heq
      right; right; right
      linear_combination -heq + h3 * (x ^ 2 * y + x * y + x)
  · rcases hfail with hq2 | hq3
    · have heq := hred.1.mp hq2
      rw [h0, h1] at heq
      right; right; right
      linear_combination heq + h3 * (x ^ 2 * y + x * y + x)
    · have heq := hred.2.mp hq3
      rw [h0, h1] at heq
      right; right; left
      linear_combination heq + h3 * (x * y + x + 1)

/-! ### Part 7: New Infinite Optimal Families (`h = 0` and `h = m - 2` for ALL odd `m ≥ 3`) -/

lemma quad_irreducibles_no_root {K : Type*} [Field K] [Fintype K] [CharP K 3] {m : ℕ}
    (hm : 1 ≤ m) (hodd : Odd m) (hcard : Fintype.card K = 3 ^ m) (x : K) :
    x ^ 2 + 1 ≠ 0 ∧ x ^ 2 + x - 1 ≠ 0 ∧ x ^ 2 - x - 1 ≠ 0 := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hns : ∀ u : K, u ^ 2 ≠ -1 := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, sq, zero_mul] at hu
      exact one_ne_zero (neg_eq_zero.mp hu.symm)
    have hpow := pow_card_sub_one_eq_one hcard hu0
    have hodd_half : Odd ((3 ^ m - 1) / 2) := by
      have hpar := half_three_pow_pred_parity m
      have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
      simp [hnot] at hpar
      exact Nat.odd_iff.mpr hpar
    have h2m : 2 ∣ 3 ^ m - 1 := by
      have hodd3 : Odd (3 ^ m) := Odd.pow (by decide)
      rcases hodd3 with ⟨t, ht⟩; exact ⟨t, by omega⟩
    have hsq : u ^ (3 ^ m - 1) = (u ^ 2) ^ ((3 ^ m - 1) / 2) := by
      rw [← pow_mul, Nat.mul_div_cancel' h2m]
    rw [hpow, hu, Odd.neg_one_pow hodd_half] at hsq
    have h2 : (2 : K) = 0 := by linear_combination hsq
    exact one_ne_zero (by linear_combination h3 - h2 : (1 : K) = 0)
  refine ⟨fun h => hns x (by linear_combination h),
          fun h => hns (x - 1) (by linear_combination h + h3 * (1 - x)),
          fun h => hns (x + 1) (by linear_combination h + h3 * (x + 1))⟩

lemma cubic_eq_self_roots {K : Type*} [Field K] {x : K} (hx : x ^ 3 = x) :
    x = 0 ∨ x = 1 ∨ x = -1 := by
  have hfac : x * (x - 1) * (x + 1) = 0 := by linear_combination hx
  rcases mul_eq_zero.mp hfac with h01 | hm1
  · rcases mul_eq_zero.mp h01 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hm1))

/-- **Infinite Optimal Family `h = 0`:** For every odd `m ≥ 3`, neither `Q₂` nor `Q₃` has any
solution in `K \ {0, 1, -1}` when `h = 0`. -/
theorem h_zero_optimal_Q2_Q3 {K : Type*} [Field K] [Fintype K] [CharP K 3] {m : ℕ}
    (hm : 3 ≤ m) (hodd : Odd m) (hcard : Fintype.card K = 3 ^ m) {x : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    (x + 1) ^ dh9Exponent m 0 + x ^ dh9Exponent m 0 + 1 ≠ 0 ∧
    (x + 1) ^ dh9Exponent m 0 - x ^ dh9Exponent m 0 - 1 ≠ 0 := by
  have hm1 : 1 ≤ m := by omega
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hquad := quad_irreducibles_no_root hm1 hodd hcard x
  have not_fail : ¬ ((x + 1) ^ dh9Exponent m 0 + x ^ dh9Exponent m 0 + 1 = 0 ∨
                     (x + 1) ^ dh9Exponent m 0 - x ^ dh9Exponent m 0 - 1 = 0) := by
    intro hfail
    have hcases := frobenius_linear_cases hm hcard x hx0 hxm1 hfail
    dsimp only at hcases
    norm_num at hcases
    rcases hcases with h0 | h1 | h2 | h3'
    · rcases cubic_eq_self_roots h0 with rfl | rfl | rfl <;> contradiction
    · have hfac : (x + 1) * (x ^ 2 + 1) ^ 2 = 0 := by
        linear_combination h1 + h3 * (x ^ 3 + x ^ 2)
      rcases mul_eq_zero.mp hfac with hxp1 | hsq
      · exact hxm1 (eq_neg_of_add_eq_zero_left hxp1)
      · exact hquad.1 (eq_zero_of_pow_eq_zero hsq)
    · have hfac : (x ^ 2 + x - 1) ^ 2 = 0 := by
        linear_combination h2 + h3 * (x ^ 3 - x)
      exact hquad.2.1 (eq_zero_of_pow_eq_zero hfac)
    · have hfac : x * (x ^ 2 - x - 1) ^ 2 = 0 := by
        linear_combination h3' + h3 * (-x ^ 4 + x ^ 2)
      rcases mul_eq_zero.mp hfac with hx0' | hsq
      · exact hx0 hx0'
      · exact hquad.2.2 (eq_zero_of_pow_eq_zero hsq)
  exact ⟨fun h => not_fail (Or.inl h), fun h => not_fail (Or.inr h)⟩

lemma gcd_80_three_pow_sub_one_eq_two {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    Nat.gcd 80 (3 ^ m - 1) = 2 := by
  have h3m_ge3 : 3 ≤ 3 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
  -- `3 ^ m % 8 = 3` for odd `m`
  have hmod8 : 3 ^ m % 8 = 3 := by
    rcases hodd with ⟨k, rfl⟩
    rw [pow_add, pow_one, pow_mul]
    have h9 : 9 ^ k % 8 = 1 := by
      rw [Nat.pow_mod]; norm_num
    rw [Nat.mul_mod, show (3 ^ 2) ^ k = 9 ^ k by norm_num, h9]
  -- `3 ^ m % 5 ∈ {2, 3}`, so `¬ 5 ∣ 3 ^ m - 1`
  have hmod5 : 3 ^ m % 5 = 2 ∨ 3 ^ m % 5 = 3 := by
    rcases hodd with ⟨k, rfl⟩
    rw [pow_add, pow_one, pow_mul]
    have h9 : 9 ^ k % 5 = 1 ∨ 9 ^ k % 5 = 4 := by
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · left
        have hk : k = 2 * r := by omega
        rw [hk, pow_mul, Nat.pow_mod]; norm_num
      · right
        have hk : k = 2 * r + 1 := by omega
        rw [hk, pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    rw [show (3 ^ 2) ^ k = 9 ^ k by norm_num]
    rcases h9 with h9 | h9 <;> rw [Nat.mul_mod, h9]
    · right; norm_num
    · left; norm_num
  set g := Nat.gcd 80 (3 ^ m - 1)
  have hg_dvd80 : g ∣ 80 := Nat.gcd_dvd_left 80 (3 ^ m - 1)
  have hg_dvd3m : g ∣ 3 ^ m - 1 := Nat.gcd_dvd_right 80 (3 ^ m - 1)
  have h2_dvd_g : 2 ∣ g := by
    refine Nat.dvd_gcd (by norm_num) ?_
    omega
  have hnot4 : ¬ 4 ∣ 3 ^ m - 1 := by omega
  have hnot5 : ¬ 5 ∣ 3 ^ m - 1 := by omega
  have hg_not4 : ¬ 4 ∣ g := fun h => hnot4 (dvd_trans h hg_dvd3m)
  have hg_not5 : ¬ 5 ∣ g := fun h => hnot5 (dvd_trans h hg_dvd3m)
  -- Divisors of 80 are bounded; check all `g ≤ 80`
  have hg_le : g ≤ 80 := Nat.le_of_dvd (by norm_num) hg_dvd80
  interval_cases g <;> simp_all

lemma quartic_roots_impossible_odd_m {K : Type*} [Field K] [Fintype K] [CharP K 3] {m : ℕ}
    (hm : 1 ≤ m) (hodd : Odd m) (hcard : Fintype.card K = 3 ^ m) {x : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    x ^ 4 + x ^ 3 + x ^ 2 + x + 1 ≠ 0 ∧
    x ^ 4 - x ^ 3 + x ^ 2 + 1 ≠ 0 ∧
    x ^ 4 + x ^ 2 - x + 1 ≠ 0 := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hx80_ne1 : x ^ 80 ≠ 1 := by
    intro hx80
    have hx3m : x ^ (3 ^ m - 1) = 1 := pow_card_sub_one_eq_one hcard hx0
    have hgcd : x ^ Nat.gcd 80 (3 ^ m - 1) = 1 := pow_gcd_eq_one.mpr ⟨hx80, hx3m⟩
    rw [gcd_80_three_pow_sub_one_eq_two hm hodd] at hgcd
    rcases sq_eq_one_iff.mp hgcd with h | h
    · exact hx1 h
    · exact hxm1 h
  refine ⟨fun hf1 => hx80_ne1 ?_, fun hf2 => hx80_ne1 ?_, fun hf3 => hx80_ne1 ?_⟩
  · have hx5 : x ^ 5 = 1 := by linear_combination (x - 1) * hf1
    calc x ^ 80 = (x ^ 5) ^ 16 := by ring
      _ = 1 ^ 16 := by rw [hx5]
      _ = 1 := one_pow 16
  · have hx9 : x ^ 9 = -x - 1 := by
      linear_combination (x ^ 5 + x ^ 4 - x ^ 2 + x + 1) * hf2 - h3 * x ^ 5
    have hx27 : x ^ 27 = -x ^ 3 - 1 := by
      calc x ^ 27 = (x ^ 9) ^ 3 := by ring
        _ = (-x - 1) ^ 3 := by rw [hx9]
        _ = (-x) ^ 3 - 1 ^ 3 := sub_pow_three_char3 (-x) 1
        _ = -x ^ 3 - 1 := by ring
    have hx81 : x ^ 81 = x := by
      calc x ^ 81 = (x ^ 27) ^ 3 := by ring
        _ = (-x ^ 3 - 1) ^ 3 := by rw [hx27]
        _ = (-x ^ 3) ^ 3 - 1 ^ 3 := sub_pow_three_char3 (-x ^ 3) 1
        _ = -x ^ 9 - 1 := by ring
        _ = -(-x - 1) - 1 := by rw [hx9]
        _ = x := by ring
    have hmul : x * (x ^ 80 - 1) = 0 := by linear_combination hx81
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx0)
  · have hx9 : x ^ 9 = -x ^ 3 + x ^ 2 + x - 1 := by
      linear_combination (x ^ 5 - x ^ 3 + x ^ 2 + 1) * hf3 + h3 * (-x ^ 4 + x ^ 3 - x ^ 2)
    have hx27 : x ^ 27 = -x ^ 2 + x + 1 := by
      have hcube : (x ^ 9) ^ 3 = (-x ^ 3 + x ^ 2 + x - 1) ^ 3 := by rw [hx9]
      have hexp : (-x ^ 3 + x ^ 2 + x - 1) ^ 3 = -x ^ 9 + x ^ 6 + x ^ 3 - 1 := by
        rw [show -x ^ 3 + x ^ 2 + x - 1 = ((-x ^ 3 + x ^ 2) + x) - 1 by ring]
        rw [sub_pow_three_char3, add_pow_three_char3, add_pow_three_char3]
        ring
      have hx27' : x ^ 27 = -x ^ 9 + x ^ 6 + x ^ 3 - 1 := by
        calc x ^ 27 = (x ^ 9) ^ 3 := by ring
          _ = -x ^ 9 + x ^ 6 + x ^ 3 - 1 := by rw [hcube, hexp]
      rw [hx9] at hx27'
      linear_combination hx27' + (x ^ 2 - 1) * hf3 + h3 * (x ^ 3 - x)
    have hx81 : x ^ 81 = x := by
      have hcube : (x ^ 27) ^ 3 = (-x ^ 2 + x + 1) ^ 3 := by rw [hx27]
      have hexp : (-x ^ 2 + x + 1) ^ 3 = -x ^ 6 + x ^ 3 + 1 := by
        rw [show -x ^ 2 + x + 1 = (-x ^ 2 + x) + 1 by ring]
        rw [add_pow_three_char3, add_pow_three_char3]
        ring
      have hx81' : x ^ 81 = -x ^ 6 + x ^ 3 + 1 := by
        calc x ^ 81 = (x ^ 27) ^ 3 := by ring
          _ = -x ^ 6 + x ^ 3 + 1 := by rw [hcube, hexp]
      linear_combination hx81' + (1 - x ^ 2) * hf3
    have hmul : x * (x ^ 80 - 1) = 0 := by linear_combination hx81
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hx0)

/-- **Infinite Optimal Family `h = m - 2`:** For every odd `m ≥ 3`, neither `Q₂` nor `Q₃` has any
solution in `K \ {0, 1, -1}` when `h = m - 2`. -/
theorem h_m_minus_2_optimal_Q2_Q3 {K : Type*} [Field K] [Fintype K] [CharP K 3] {m : ℕ}
    (hm : 3 ≤ m) (hodd : Odd m) (hcard : Fintype.card K = 3 ^ m) {x : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    (x + 1) ^ dh9Exponent m (m - 2) + x ^ dh9Exponent m (m - 2) + 1 ≠ 0 ∧
    (x + 1) ^ dh9Exponent m (m - 2) - x ^ dh9Exponent m (m - 2) - 1 ≠ 0 := by
  have hm1 : 1 ≤ m := by omega
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hquad := quad_irreducibles_no_root hm1 hodd hcard x
  have hquart := quartic_roots_impossible_odd_m hm1 hodd hcard hx0 hx1 hxm1
  have hy3 : (x ^ (3 ^ (m - 2 + 1))) ^ 3 = x := by
    have hexp : m - 2 + 1 + 1 = m := by omega
    rw [← pow_mul, ← pow_succ, hexp, ← hcard]
    have hxm : x ^ (3 ^ m) = x := by
      have h0 : x ^ (3 ^ m - 1) = 1 := pow_card_sub_one_eq_one hcard hx0
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_pow m 3 (by norm_num)), pow_succ, h0, one_mul]
    simpa [hcard] using hxm
  have not_fail : ¬ ((x + 1) ^ dh9Exponent m (m - 2) + x ^ dh9Exponent m (m - 2) + 1 = 0 ∨
                     (x + 1) ^ dh9Exponent m (m - 2) - x ^ dh9Exponent m (m - 2) - 1 = 0) := by
    intro hfail
    have hcases := frobenius_linear_cases hm hcard x hx0 hxm1 hfail
    dsimp only at hcases
    set y := x ^ (3 ^ (m - 2 + 1))
    rcases hcases with h0 | h1 | h2 | h3'
    · have hxc : x ^ 3 = x := calc
        x ^ 3 = y ^ 3 := by rw [h0]
        _ = x := hy3
      rcases cubic_eq_self_roots hxc with rfl | rfl | rfl <;> contradiction
    · have hcube : (y * (x ^ 2 + x - 1)) ^ 3 = (x ^ 2 - x - 1) ^ 3 := by rw [h1]
      rw [mul_pow, hy3] at hcube
      have hfac : (x + 1) * (x ^ 2 + 1) * (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) = 0 := by
        linear_combination hcube + h3 * (3 * x ^ 4 + 3 * x ^ 3)
      rcases mul_eq_zero.mp hfac with h12 | hf1
      · rcases mul_eq_zero.mp h12 with hxp1 | hq1
        · exact hxm1 (eq_neg_of_add_eq_zero_left hxp1)
        · exact hquad.1 hq1
      · exact hquart.1 hf1
    · have hcube : (y * (x - 1)) ^ 3 = (x ^ 2 - x - 1) ^ 3 := by rw [h2]
      rw [mul_pow, hy3] at hcube
      have hfac : -(x ^ 2 + x - 1) * (x ^ 4 - x ^ 3 + x ^ 2 + 1) = 0 := by
        linear_combination hcube + h3 * (-x ^ 5 + 2 * x ^ 3 - x ^ 2 - x)
      rcases mul_eq_zero.mp hfac with hq2 | hf2
      · exact hquad.2.1 (neg_eq_zero.mp hq2)
      · exact hquart.2.1 hf2
    · have hcube : (y * (x ^ 2 + x - 1)) ^ 3 = (x ^ 2 - x) ^ 3 := by rw [h3']
      rw [mul_pow, hy3] at hcube
      have hfac : x * (x ^ 2 - x - 1) * (x ^ 4 + x ^ 2 - x + 1) = 0 := by
        linear_combination hcube + h3 * (-x ^ 6 - x ^ 5 + 2 * x ^ 4 - x ^ 2)
      rcases mul_eq_zero.mp hfac with h12 | hf3
      · rcases mul_eq_zero.mp h12 with hx0' | hq3
        · exact hx0 hx0'
        · exact hquad.2.2 hq3
      · exact hquart.2.2 hf3
  exact ⟨fun h => not_fail (Or.inl h), fun h => not_fail (Or.inr h)⟩

end ARXC30165



