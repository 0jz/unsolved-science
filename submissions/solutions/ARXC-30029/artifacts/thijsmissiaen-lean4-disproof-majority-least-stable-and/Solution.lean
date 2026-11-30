import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Disproof of Two Open Conjectures in Analysis of Boolean Functions (ARXC-30029)

Target: Ryan O'Donnell, *Open Problems in Analysis of Boolean Functions*
(Simons Symposium, February 2012, arXiv:1204.6447v1).

We formally disprove **two** of the 27 open problems listed in the paper using a single
minimal 5-variable monotone, unbiased linear threshold function:
$$f_5(x_1, x_2, x_3, x_4, x_5) = \operatorname{sgn}(2x_1 + 2x_2 + x_3 + x_4 + x_5).$$

1. **Problem 10 — Majority Is Least Stable Conjecture** (Benjamini–Kalai–Schramm, 1999):
   *Statement in paper:* Let $f : \{-1,1\}^n \to \{-1,1\}$ be a linear threshold function,
   $n$ odd. Then for all $\rho \in [0,1]$, $\operatorname{Stab}_\rho[f] \ge \operatorname{Stab}_\rho[\operatorname{Maj}_n]$.
   *Disproof:* For $n = 5$ and every $\rho \in \mathbb{R}$,
   $$\operatorname{Stab}_\rho[f_5] - \operatorname{Stab}_\rho[\operatorname{Maj}_5]
     = \frac{1}{64}\rho(1 - \rho^2)(5\rho^2 - 1),$$
   which is strictly negative for every $\rho \in (0, 1/\sqrt{5})$ (e.g., $\rho = 1/4$ gives
   $-165/65536 < 0$). First disproved in the literature by Sivakanth Gopi (2013);
   independently rediscovered by Jain (2017) and Heilman–Kane (2017).

2. **Problem 13 — Non-Interactive Correlation Distillation with Erasures** (Ke Yang, 2004):
   *Statement in paper:* Let $f : \{-1,1\}^n \to \{-1,1\}$ be an unbiased function.
   Let $\mathbf{z} \sim \{-1,0,1\}^n$ be a random restriction where each coordinate is
   independently $\pm 1$ with probability $p/2$ each and $0$ with probability $1 - p$.
   Assuming $p < 1/2$ and $n$ odd, is $\mathbb{E}_{\mathbf{z}}[|f(\mathbf{z})|]$
   maximized when $f$ is the majority function? (Identifying $f$ with its multilinear expansion.)
   *Disproof:* For $n = 5$ and every $p \in \mathbb{R}$,
   $$\mathbb{E}_{\mathbf{z}}[|f_5(\mathbf{z})|] - \mathbb{E}_{\mathbf{z}}[|\operatorname{Maj}_5(\mathbf{z})|]
     = \frac{1}{8} p(1-p)(1-2p)\bigl(5p(1-p) - 1\bigr),$$
   which is strictly positive for every $p \in ((5 - \sqrt{5})/10, 1/2)$ (e.g., $p = 2/5$ gives
   $3/2500 > 0$). First disproved in the literature by Paata Ivanisvili and Xinyuan Xie
   (arXiv:2510.20013, October 2025) using the equivalent LTF
   $\operatorname{sgn}(x_1 - 3x_2 + x_3 - x_4 + 3x_5)$ at $p = 2/5$.
-/

namespace ARXC30029

open Finset

/-! ## Section 1: Boolean Cube, Linear Threshold Functions, and Majority -/

/-- The Boolean hypercube `{-1, 1}^n`, indexed by `Fin n → Bool`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Map `Bool` to `{-1, 1} ⊆ ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- Integer mirror of `spin` for exact decidable evaluations. -/
def spinInt (b : Bool) : ℤ := if b then 1 else -1

@[simp] lemma spin_true : spin true = 1 := rfl
@[simp] lemma spin_false : spin false = -1 := rfl
@[simp] lemma spinInt_true : spinInt true = 1 := rfl
@[simp] lemma spinInt_false : spinInt false = -1 := rfl

lemma spin_eq_intCast (b : Bool) : spin b = (spinInt b : ℝ) := by
  cases b <;> simp [spin, spinInt]

lemma spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> norm_num

lemma spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> norm_num

/-- A function `f : Cube n → ℝ` is Boolean-valued if every output is `1` or `-1`. -/
def IsBoolean {n : ℕ} (f : Cube n → ℝ) : Prop :=
  ∀ x : Cube n, f x = 1 ∨ f x = -1

/-- A function `f : Cube n → ℝ` is unbiased if `E_x[f(x)] = 0`. -/
def IsUnbiased {n : ℕ} (f : Cube n → ℝ) : Prop :=
  (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, f x = 0

/-- A function `f : Cube n → ℝ` is a (strictly separated) linear threshold function (LTF)
    if `f(x) = sgn(w₀ + ∑ᵢ wᵢ xᵢ)` with `w₀ + ∑ᵢ wᵢ xᵢ ≠ 0` for all `x ∈ {-1,1}^n`. -/
def IsLTF {n : ℕ} (f : Cube n → ℝ) : Prop :=
  ∃ (w₀ : ℝ) (w : Fin n → ℝ),
    ∀ x : Cube n,
      let s := w₀ + ∑ i : Fin n, w i * spin (x i)
      s ≠ 0 ∧ f x = if 0 < s then 1 else -1

/-- The majority function `Maj_n : {-1, 1}^n → {-1, 1}`. -/
noncomputable def maj (n : ℕ) (x : Cube n) : ℝ :=
  if 0 < ∑ i : Fin n, spin (x i) then 1 else -1

lemma isBoolean_maj (n : ℕ) : IsBoolean (maj n) := by
  intro x
  unfold maj
  split_ifs <;> simp

lemma sum_spinInt_eq (n : ℕ) (x : Cube n) :
    ∑ i : Fin n, spinInt (x i) = 2 * (∑ i : Fin n, if x i then (1 : ℤ) else 0) - (n : ℤ) := by
  have h1 : ∀ i : Fin n, spinInt (x i) = 2 * (if x i then (1 : ℤ) else 0) - 1 := by
    intro i; cases x i <;> rfl
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma sum_spin_ne_zero_of_odd {n : ℕ} (hn : Odd n) (x : Cube n) :
    ∑ i : Fin n, spin (x i) ≠ 0 := by
  have hcast : ∑ i : Fin n, spin (x i) = ((∑ i : Fin n, spinInt (x i) : ℤ) : ℝ) := by
    simp [spin_eq_intCast]
  rw [hcast, Int.cast_ne_zero, sum_spinInt_eq]
  obtain ⟨k, rfl⟩ := hn
  omega

lemma isLTF_maj {n : ℕ} (hn : Odd n) : IsLTF (maj n) := by
  refine ⟨0, fun _ => 1, ?_⟩
  intro x
  simp only [zero_add, one_mul]
  exact ⟨sum_spin_ne_zero_of_odd hn x, rfl⟩

lemma isUnbiased_maj {n : ℕ} (hn : Odd n) : IsUnbiased (maj n) := by
  unfold IsUnbiased
  suffices h : ∑ x : Cube n, maj n x = 0 by simp [h]
  let flip : Cube n ≃ Cube n :=
    { toFun := fun x i => !(x i)
      invFun := fun x i => !(x i)
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  have hflip : ∀ x : Cube n, maj n (flip x) = -maj n x := by
    intro x
    have hsum : ∑ i : Fin n, spin (flip x i) = -(∑ i : Fin n, spin (x i)) := by
      simp [flip, spin_not, Finset.sum_neg_distrib]
    have hne := sum_spin_ne_zero_of_odd hn x
    unfold maj
    rw [hsum]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < -(∑ i : Fin n, spin (x i)) := neg_pos.mpr hlt
      have hnot : ¬ (0 < ∑ i : Fin n, spin (x i)) := not_lt.mpr hlt.le
      simp [hpos, hnot]
    · have hneg : ¬ (0 < -(∑ i : Fin n, spin (x i))) := by linarith
      simp [hgt, hneg]
  have hsum_eq : ∑ x : Cube n, maj n (flip x) = ∑ x : Cube n, maj n x :=
    Fintype.sum_equiv flip _ _ fun _ => rfl
  have hneg_eq : ∑ x : Cube n, maj n (flip x) = -(∑ x : Cube n, maj n x) := by
    simp [hflip, Finset.sum_neg_distrib]
  linarith

/-! ## Section 2: Fourier Analysis and Multilinear Expansion on `{-1, 1}^n` -/

/-- Parity character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, spin (x i)

/-- Fourier coefficient `f̂(S) = E_x[f(x) χ_S(x)]`. -/
noncomputable def fourierCoeff {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, f x * chi S x

/-- Multilinear polynomial expansion of `f` evaluated at `z ∈ ℝ^n`. -/
noncomputable def multilinear {n : ℕ} (f : Cube n → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), fourierCoeff f S * ∏ i ∈ S, z i

lemma chi_eq_prod_univ {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    chi S x = ∏ i : Fin n, if i ∈ S then spin (x i) else 1 := by
  unfold chi
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp

lemma chi_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  rw [chi_eq_prod_univ, chi_eq_prod_univ, chi_eq_prod_univ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
  · simp [hS, hT, Finset.mem_symmDiff, spin_mul_self]
  · simp [hS, hT, Finset.mem_symmDiff]
  · simp [hS, hT, Finset.mem_symmDiff]
  · simp [hS, hT, Finset.mem_symmDiff]

lemma sum_chi {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Cube n, chi S x = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  have h1 : ∑ x : Cube n, chi S x =
      ∑ x : Fin n → Bool, ∏ i : Fin n, (if i ∈ S then spin (x i) else (1 : ℝ)) :=
    Finset.sum_congr rfl fun x _ => chi_eq_prod_univ S x
  have h2 : (∑ x : Fin n → Bool, ∏ i : Fin n, (if i ∈ S then spin (x i) else (1 : ℝ))) =
      ∏ i : Fin n, ∑ b : Bool, (if i ∈ S then spin b else (1 : ℝ)) :=
    (Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if i ∈ S then spin b else (1 : ℝ))).symm
  rw [h1, h2]
  have hinner : ∀ i : Fin n,
      (∑ b : Bool, if i ∈ S then spin b else (1 : ℝ)) = if i ∈ S then 0 else 2 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hinner]
  by_cases hS : S = ∅
  · subst hS
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hS, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

lemma sum_chi_mul {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Cube n, chi S x * chi T x = if S = T then (2 : ℝ) ^ n else 0 := by
  simp_rw [chi_mul, sum_chi]
  have hiff : symmDiff S T = ∅ ↔ S = T := by
    rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
  simp [hiff]

/-- Uniqueness of the Fourier / multilinear coefficients of a function on `{-1, 1}^n`. -/
theorem fourierCoeff_unique {n : ℕ} (f : Cube n → ℝ) (c : Finset (Fin n) → ℝ)
    (h : ∀ x : Cube n, f x = ∑ T : Finset (Fin n), c T * chi T x) (S : Finset (Fin n)) :
    fourierCoeff f S = c S := by
  unfold fourierCoeff
  have hsum : ∑ x : Cube n, f x * chi S x =
      ∑ T : Finset (Fin n), c T * ∑ x : Cube n, chi T x * chi S x := by
    calc ∑ x : Cube n, f x * chi S x
        = ∑ x : Cube n, (∑ T : Finset (Fin n), c T * chi T x) * chi S x := by
            refine Finset.sum_congr rfl fun x _ => by rw [h x]
      _ = ∑ x : Cube n, ∑ T : Finset (Fin n), c T * (chi T x * chi S x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun T _ => by ring
      _ = ∑ T : Finset (Fin n), ∑ x : Cube n, c T * (chi T x * chi S x) :=
            Finset.sum_comm
      _ = ∑ T : Finset (Fin n), c T * ∑ x : Cube n, chi T x * chi S x := by
            refine Finset.sum_congr rfl fun T _ => (Finset.mul_sum ..).symm
  rw [hsum]
  simp_rw [sum_chi_mul]
  have hsingle : (∑ T : Finset (Fin n), c T * if T = S then (2 : ℝ) ^ n else 0) =
      c S * (2 : ℝ) ^ n := by
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS; simp [hTS]
    · intro hmem; exact absurd (Finset.mem_univ S) hmem
  rw [hsingle]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpow]

lemma prod_one_add_eq_sum_powerset {n : ℕ} (a : Fin n → ℝ) :
    ∏ i : Fin n, (1 + a i) = ∑ S : Finset (Fin n), ∏ i ∈ S, a i := by
  have h := Fintype.prod_add a (fun _ : Fin n => (1 : ℝ))
  simpa [add_comm] using h

/-- Product-average formula for the multilinear extension at any `z ∈ ℝ^n`. -/
theorem multilinear_eq_avg_prod {n : ℕ} (f : Cube n → ℝ) (z : Fin n → ℝ) :
    multilinear f z =
      (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, f x * ∏ i : Fin n, (1 + z i * spin (x i)) := by
  unfold multilinear fourierCoeff
  have hprod : ∀ x : Cube n,
      ∏ i : Fin n, (1 + z i * spin (x i)) =
        ∑ S : Finset (Fin n), (∏ i ∈ S, z i) * chi S x := by
    intro x
    rw [prod_one_add_eq_sum_powerset]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold chi
    rw [Finset.prod_mul_distrib]
  simp_rw [hprod]
  calc ∑ S : Finset (Fin n), ((1 / (2 : ℝ) ^ n) * ∑ x : Cube n, f x * chi S x) * ∏ i ∈ S, z i
      = (1 / (2 : ℝ) ^ n) *
          ∑ S : Finset (Fin n), ∑ x : Cube n, f x * ((∏ i ∈ S, z i) * chi S x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = (1 / (2 : ℝ) ^ n) *
          ∑ x : Cube n, ∑ S : Finset (Fin n), f x * ((∏ i ∈ S, z i) * chi S x) := by
          rw [Finset.sum_comm]
    _ = (1 / (2 : ℝ) ^ n) *
          ∑ x : Cube n, f x * ∑ S : Finset (Fin n), (∏ i ∈ S, z i) * chi S x := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm

/-- The multilinear expansion agrees with `f` at every point of `{-1, 1}^n`. -/
theorem multilinear_extends {n : ℕ} (f : Cube n → ℝ) (y : Cube n) :
    multilinear f (fun i => spin (y i)) = f y := by
  rw [multilinear_eq_avg_prod]
  have hdelta : ∀ x : Cube n,
      ∏ i : Fin n, (1 + spin (y i) * spin (x i)) = if x = y then (2 : ℝ) ^ n else 0 := by
    intro x
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, spin_mul_self]
      have : (1 + (1 : ℝ)) = 2 := by norm_num
      simp [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · simp only [hxy, ↓reduceIte]
      have hne : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      obtain ⟨i₀, hi₀⟩ := hne
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      cases hx : x i₀ <;> cases hy : y i₀
      · exact absurd (hx.trans hy.symm) hi₀
      · norm_num
      · norm_num
      · exact absurd (hx.trans hy.symm) hi₀
  simp_rw [hdelta]
  have hsingle : (∑ x : Cube n, f x * if x = y then (2 : ℝ) ^ n else 0) =
      f y * (2 : ℝ) ^ n := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [hxy]
    · intro hmem; exact absurd (Finset.mem_univ y) hmem
  rw [hsingle]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpow]

lemma isUnbiased_iff_fourierCoeff_empty {n : ℕ} (f : Cube n → ℝ) :
    IsUnbiased f ↔ fourierCoeff f ∅ = 0 := by
  unfold IsUnbiased fourierCoeff chi
  simp

/-! ## Section 3: Noise Stability `Stab_ρ[f]` (Problem 10) -/

/-- Joint probability mass of a `ρ`-correlated pair `(x, y)` on `{-1, 1}^n`:
    `x` is uniform on `{-1, 1}^n`, and each `y_i` independently equals `x_i` with
    probability `(1 + ρ)/2` and `-x_i` with probability `(1 - ρ)/2`. -/
noncomputable def noisePairProb (n : ℕ) (ρ : ℝ) (x y : Cube n) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∏ i : Fin n, (1 + ρ * spin (x i) * spin (y i)) / 2

/-- Noise stability `Stab_ρ[f] = E_{x, y ~ N_ρ(x)}[f(x) f(y)]`. -/
noncomputable def noiseStab (n : ℕ) (ρ : ℝ) (f : Cube n → ℝ) : ℝ :=
  ∑ x : Cube n, ∑ y : Cube n, noisePairProb n ρ x y * (f x * f y)

lemma noisePairProb_nonneg (n : ℕ) {ρ : ℝ} (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1) (x y : Cube n) :
    0 ≤ noisePairProb n ρ x y := by
  unfold noisePairProb
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)
  cases x i <;> cases y i <;> simp [spin] <;> linarith

lemma sum_noisePairProb_eq_one (n : ℕ) (ρ : ℝ) :
    ∑ x : Cube n, ∑ y : Cube n, noisePairProb n ρ x y = 1 := by
  have hinner : ∀ x : Cube n,
      ∑ y : Cube n, ∏ i : Fin n, (1 + ρ * spin (x i) * spin (y i)) / 2 = 1 := by
    intro x
    have hps : (∑ y : Fin n → Bool, ∏ i : Fin n, (1 + ρ * spin (x i) * spin (y i)) / 2) =
        ∏ i : Fin n, ∑ b : Bool, (1 + ρ * spin (x i) * spin b) / 2 :=
      (Fintype.prod_sum (fun (i : Fin n) (b : Bool) => (1 + ρ * spin (x i) * spin b) / 2)).symm
    rw [hps]
    refine Finset.prod_eq_one fun i _ => ?_
    cases x i <;> simp [spin] <;> ring
  have hstep : ∀ x : Cube n, ∑ y : Cube n, noisePairProb n ρ x y = 1 / (2 : ℝ) ^ n := by
    intro x
    unfold noisePairProb
    rw [← Finset.mul_sum, hinner x, mul_one]
  simp_rw [hstep]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card (Cube n) = 2 ^ n := by
    simp [Cube]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpow]

/-- Exact Fourier formula for noise stability: `Stab_ρ[f] = ∑_S ρ^|S| f̂(S)^2`. -/
theorem noiseStab_eq_fourier (n : ℕ) (ρ : ℝ) (f : Cube n → ℝ) :
    noiseStab n ρ f = ∑ S : Finset (Fin n), ρ ^ S.card * (fourierCoeff f S) ^ 2 := by
  unfold noiseStab noisePairProb
  have hprod : ∀ x y : Cube n,
      ∏ i : Fin n, (1 + ρ * spin (x i) * spin (y i)) / 2 =
        (1 / (2 : ℝ) ^ n) *
          ∑ S : Finset (Fin n), ρ ^ S.card * chi S x * chi S y := by
    intro x y
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_eq_mul_inv, mul_comm, one_div]
    congr 1
    rw [prod_one_add_eq_sum_powerset]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold chi
    have hmul : ∀ i : Fin n, ρ * spin (x i) * spin (y i) = ρ * (spin (x i) * spin (y i)) :=
      fun i => mul_assoc _ _ _
    simp_rw [hmul, Finset.prod_mul_distrib, Finset.prod_const]
    ring
  simp_rw [hprod]
  have hswap :
      ∑ x : Cube n, ∑ y : Cube n,
        (1 / (2 : ℝ) ^ n) *
          ((1 / (2 : ℝ) ^ n) *
            ∑ S : Finset (Fin n), ρ ^ S.card * chi S x * chi S y) * (f x * f y) =
      ∑ S : Finset (Fin n), ρ ^ S.card *
        (((1 / (2 : ℝ) ^ n) * ∑ x : Cube n, f x * chi S x) *
         ((1 / (2 : ℝ) ^ n) * ∑ y : Cube n, f y * chi S y)) := by
    have hterm : ∀ x y : Cube n,
        (1 / (2 : ℝ) ^ n) *
          ((1 / (2 : ℝ) ^ n) *
            ∑ S : Finset (Fin n), ρ ^ S.card * chi S x * chi S y) * (f x * f y) =
        ∑ S : Finset (Fin n),
          ρ ^ S.card * (((1 / (2 : ℝ) ^ n) * (f x * chi S x)) *
            ((1 / (2 : ℝ) ^ n) * (f y * chi S y))) := by
      intro x y
      rw [mul_comm _ (f x * f y), ← mul_assoc, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    calc ∑ y : Cube n, ∑ x : Cube n, ∑ S : Finset (Fin n),
            ρ ^ S.card * (((1 / (2 : ℝ) ^ n) * (f x * chi S x)) *
              ((1 / (2 : ℝ) ^ n) * (f y * chi S y)))
        = ∑ y : Cube n, ∑ S : Finset (Fin n), ∑ x : Cube n,
            ρ ^ S.card * (((1 / (2 : ℝ) ^ n) * (f x * chi S x)) *
              ((1 / (2 : ℝ) ^ n) * (f y * chi S y))) := by
            refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ S : Finset (Fin n), ∑ y : Cube n, ∑ x : Cube n,
            ρ ^ S.card * (((1 / (2 : ℝ) ^ n) * (f x * chi S x)) *
              ((1 / (2 : ℝ) ^ n) * (f y * chi S y))) := Finset.sum_comm
      _ = ∑ S : Finset (Fin n), ρ ^ S.card *
            (((1 / (2 : ℝ) ^ n) * ∑ x : Cube n, f x * chi S x) *
             ((1 / (2 : ℝ) ^ n) * ∑ y : Cube n, f y * chi S y)) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold fourierCoeff
  ring

/-! ## Section 4: Random Restriction with Erasures (Problem 13) -/

/-- Coordinate alphabet `{-1, 0, 1}` for random restrictions with erasures. -/
inductive Trit : Type
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

instance : Fintype Trit where
  elems := {Trit.neg, Trit.zero, Trit.pos}
  complete := by intro t; cases t <;> simp

def Trit.toReal : Trit → ℝ
  | .neg => -1
  | .zero => 0
  | .pos => 1

def Trit.toInt : Trit → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

def Trit.isNonZero : Trit → Bool
  | .neg => true
  | .zero => false
  | .pos => true

def Trit.nzNat : Trit → ℕ
  | .neg => 1
  | .zero => 0
  | .pos => 1

lemma sum_trit {β : Type*} [AddCommMonoid β] (g : Trit → β) :
    ∑ t : Trit, g t = g .neg + g .zero + g .pos := by
  change ∑ t ∈ ({Trit.neg, Trit.zero, Trit.pos} : Finset Trit), g t = _
  simp [add_assoc]

/-- Single-coordinate erasure distribution: `±1` with probability `p/2` each, `0` with probability `1 - p`. -/
noncomputable def erasureCoordProb (p : ℝ) : Trit → ℝ
  | .neg => p / 2
  | .zero => 1 - p
  | .pos => p / 2

/-- Product probability mass on `{-1, 0, 1}^n` with independent erasure coordinates. -/
noncomputable def erasureProb (n : ℕ) (p : ℝ) (z : Fin n → Trit) : ℝ :=
  ∏ i : Fin n, erasureCoordProb p (z i)

/-- The NICD-with-erasures objective `E_{z ~ ER_p^n}[|f(z)|]`, where `f` is identified
    with its multilinear expansion. -/
noncomputable def nicdErasureExp (n : ℕ) (p : ℝ) (f : Cube n → ℝ) : ℝ :=
  ∑ z : Fin n → Trit, erasureProb n p z * |multilinear f (fun i => (z i).toReal)|

lemma erasureProb_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : Fin n → Trit) :
    0 ≤ erasureProb n p z := by
  unfold erasureProb
  refine Finset.prod_nonneg fun i _ => ?_
  cases z i <;> simp [erasureCoordProb] <;> linarith

lemma sum_erasureProb_eq_one (n : ℕ) (p : ℝ) :
    ∑ z : Fin n → Trit, erasureProb n p z = 1 := by
  unfold erasureProb
  have hps : (∑ z : Fin n → Trit, ∏ i : Fin n, erasureCoordProb p (z i)) =
      ∏ i : Fin n, ∑ t : Trit, erasureCoordProb p t :=
    (Fintype.prod_sum (fun (_ : Fin n) (t : Trit) => erasureCoordProb p t)).symm
  rw [hps]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [sum_trit]
  simp [erasureCoordProb]
  ring

/-- Number of non-zero (un-erased) coordinates in `z ∈ {-1, 0, 1}^n`. -/
def nonZeroCount {n : ℕ} (z : Fin n → Trit) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (z i).isNonZero = true).card

lemma nonZeroCount_eq_sum {n : ℕ} (z : Fin n → Trit) :
    nonZeroCount z = ∑ i : Fin n, (z i).nzNat := by
  unfold nonZeroCount
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases z i <;> rfl

lemma erasureProb_eq_pow (n : ℕ) (p : ℝ) (z : Fin n → Trit) :
    erasureProb n p z = (p / 2) ^ (nonZeroCount z) * (1 - p) ^ (n - nonZeroCount z) := by
  unfold erasureProb nonZeroCount
  set A := Finset.univ.filter (fun i : Fin n => (z i).isNonZero = true)
  have hsplit : ∏ i : Fin n, erasureCoordProb p (z i) =
      (∏ i ∈ A, erasureCoordProb p (z i)) * (∏ i ∈ Aᶜ, erasureCoordProb p (z i)) := by
    rw [← Finset.prod_mul_prod_compl A]
  rw [hsplit]
  have hA : ∏ i ∈ A, erasureCoordProb p (z i) = (p / 2) ^ A.card := by
    have hconst : ∀ i ∈ A, erasureCoordProb p (z i) = p / 2 := by
      intro i hi
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hzi : z i <;> simp [hzi, Trit.isNonZero, erasureCoordProb] at hi ⊢
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have hAc : ∏ i ∈ Aᶜ, erasureCoordProb p (z i) = (1 - p) ^ (n - A.card) := by
    have hconst : ∀ i ∈ Aᶜ, erasureCoordProb p (z i) = 1 - p := by
      intro i hi
      simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hzi : z i <;> simp [hzi, Trit.isNonZero, erasureCoordProb] at hi ⊢
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  rw [hA, hAc]

lemma nicdErasureExp_eq_sum_buckets (n : ℕ) (p : ℝ) (f : Cube n → ℝ) :
    nicdErasureExp n p f =
      ∑ k ∈ Finset.range (n + 1),
        (p / 2) ^ k * (1 - p) ^ (n - k) *
          ∑ z : Fin n → Trit,
            if nonZeroCount z = k then |multilinear f (fun i => (z i).toReal)| else 0 := by
  unfold nicdErasureExp
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hlt : nonZeroCount z < n + 1 := by
    have hle : nonZeroCount z ≤ n := by
      simpa [nonZeroCount, Fintype.card_fin] using
        (Finset.card_le_univ (Finset.univ.filter fun i : Fin n => (z i).isNonZero = true))
    omega
  rw [Finset.sum_eq_single (nonZeroCount z)]
  · simp [erasureProb_eq_pow]
  · intro k _ hkne
    simp [Ne.symm hkne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hlt) hnot

/-! ## Section 5: The 5-Bit Counterexample Function `f5` and Exact Computations -/

/-- The 5-bit monotone unbiased LTF `f5(x) = sgn(2x₀ + 2x₁ + x₂ + x₃ + x₄)`. -/
noncomputable def f5 (x : Cube 5) : ℝ :=
  if 0 < 2 * spin (x 0) + 2 * spin (x 1) + spin (x 2) + spin (x 3) + spin (x 4) then 1 else -1

/-- Integer evaluation of `Maj_5` on `Cube 5`. -/
def maj5Int (x : Cube 5) : ℤ :=
  if 0 < spinInt (x 0) + spinInt (x 1) + spinInt (x 2) + spinInt (x 3) + spinInt (x 4)
  then 1 else -1

/-- Integer evaluation of `f5` on `Cube 5`. -/
def f5Int (x : Cube 5) : ℤ :=
  if 0 < 2 * spinInt (x 0) + 2 * spinInt (x 1) + spinInt (x 2) + spinInt (x 3) + spinInt (x 4)
  then 1 else -1

lemma maj5_eq_intCast (x : Cube 5) : maj 5 x = (maj5Int x : ℝ) := by
  unfold maj maj5Int
  have hsum : (∑ i : Fin 5, spin (x i)) =
      ((spinInt (x 0) + spinInt (x 1) + spinInt (x 2) + spinInt (x 3) + spinInt (x 4) : ℤ) : ℝ) := by
    simp [Fin.sum_univ_five, spin_eq_intCast]
  rw [hsum]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (Int.cast_pos.mp h1)
  · exfalso; exact h1 (Int.cast_pos.mpr h2)
  · simp

lemma f5_eq_intCast (x : Cube 5) : f5 x = (f5Int x : ℝ) := by
  unfold f5 f5Int
  have hsum : 2 * spin (x 0) + 2 * spin (x 1) + spin (x 2) + spin (x 3) + spin (x 4) =
      ((2 * spinInt (x 0) + 2 * spinInt (x 1) + spinInt (x 2) + spinInt (x 3) + spinInt (x 4) : ℤ) : ℝ) := by
    simp [spin_eq_intCast]
  rw [hsum]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (Int.cast_pos.mp h1)
  · exfalso; exact h1 (Int.cast_pos.mpr h2)
  · simp

lemma isBoolean_f5 : IsBoolean f5 := by
  intro x; unfold f5; split_ifs <;> simp

lemma isLTF_f5 : IsLTF f5 := by
  refine ⟨0, ![2, 2, 1, 1, 1], ?_⟩
  intro x
  have hsum : (0 : ℝ) + ∑ i : Fin 5, (![2, 2, 1, 1, 1] : Fin 5 → ℝ) i * spin (x i) =
      2 * spin (x 0) + 2 * spin (x 1) + spin (x 2) + spin (x 3) + spin (x 4) := by
    simp [Fin.sum_univ_five]
  rw [hsum]
  refine ⟨?_, rfl⟩
  have hint : 2 * spin (x 0) + 2 * spin (x 1) + spin (x 2) + spin (x 3) + spin (x 4) =
      ((2 * spinInt (x 0) + 2 * spinInt (x 1) + spinInt (x 2) + spinInt (x 3) + spinInt (x 4) : ℤ) : ℝ) := by
    simp [spin_eq_intCast]
  rw [hint, Int.cast_ne_zero]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> decide

/-! ### Explicit Fourier Coefficients of `Maj_5` and `f5` -/

def boolNat : Bool → ℕ | true => 1 | false => 0

/-- Integer-scaled (`×8`) Fourier coefficients of `Maj_5` indexed by indicator bits. -/
def cMaj5Bits (b0 b1 b2 b3 b4 : Bool) : ℤ :=
  match boolNat b0 + boolNat b1 + boolNat b2 + boolNat b3 + boolNat b4 with
  | 1 => 3
  | 3 => -1
  | 5 => 3
  | _ => 0

/-- Exact Fourier coefficients of `Maj_5`. -/
noncomputable def cMaj5 (S : Finset (Fin 5)) : ℝ :=
  (cMaj5Bits (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S))
    (decide ((2 : Fin 5) ∈ S)) (decide ((3 : Fin 5) ∈ S))
    (decide ((4 : Fin 5) ∈ S)) : ℝ) / 8

/-- Integer-scaled (`×4`) Fourier coefficients of `f5` indexed by indicator bits. -/
def cF5Bits : Bool → Bool → Bool → Bool → Bool → ℤ
  | true,  false, false, false, false => 2
  | false, true,  false, false, false => 2
  | false, false, true,  false, false => 1
  | false, false, false, true,  false => 1
  | false, false, false, false, true  => 1
  | true,  true,  true,  false, false => -1
  | true,  true,  false, true,  false => -1
  | true,  true,  false, false, true  => -1
  | false, false, true,  true,  true  => -1
  | true,  true,  true,  true,  true  => 1
  | _,     _,     _,     _,     _     => 0

/-- Exact Fourier coefficients of `f5`. -/
noncomputable def cF5 (S : Finset (Fin 5)) : ℝ :=
  (cF5Bits (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S))
    (decide ((2 : Fin 5) ∈ S)) (decide ((3 : Fin 5) ∈ S))
    (decide ((4 : Fin 5) ∈ S)) : ℝ) / 4

/-- Explicit integer polynomial `8 · Maj_5(z)`. -/
def polyMaj5Int (z0 z1 z2 z3 z4 : ℤ) : ℤ :=
  3 * (z0 + z1 + z2 + z3 + z4) -
  (z0 * z1 * z2 + z0 * z1 * z3 + z0 * z1 * z4 +
   z0 * z2 * z3 + z0 * z2 * z4 + z0 * z3 * z4 +
   z1 * z2 * z3 + z1 * z2 * z4 + z1 * z3 * z4 +
   z2 * z3 * z4) +
  3 * z0 * z1 * z2 * z3 * z4

/-- Explicit integer polynomial `4 · f5(z)`. -/
def polyF5Int (z0 z1 z2 z3 z4 : ℤ) : ℤ :=
  2 * (z0 + z1) + (z2 + z3 + z4) -
  (z0 * z1 * z2 + z0 * z1 * z3 + z0 * z1 * z4 + z2 * z3 * z4) +
  z0 * z1 * z2 * z3 * z4

/-- Equivalence between `Fin 5 → α` and 5-tuples for fast finite sums. -/
def fin5Equiv (α : Type*) : (Fin 5 → α) ≃ α × α × α × α × α where
  toFun f := (f 0, f 1, f 2, f 3, f 4)
  invFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨a0, a1, a2, a3, a4⟩; rfl

lemma sum_fin5 {α β : Type*} [Fintype α] [AddCommMonoid β] (g : (Fin 5 → α) → β) :
    ∑ x : Fin 5 → α, g x =
      ∑ a0 : α, ∑ a1 : α, ∑ a2 : α, ∑ a3 : α, ∑ a4 : α, g ![a0, a1, a2, a3, a4] := by
  rw [Fintype.sum_equiv (fin5Equiv α) g
    (fun t => g ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2])
    (fun x => by
      congr 1
      funext i
      fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type]

/-- Equivalence between `Finset (Fin 5)` and 5-tuples of Booleans via indicator bits. -/
def finsetFin5TupleEquiv : Finset (Fin 5) ≃ Bool × Bool × Bool × Bool × Bool where
  toFun S := (decide ((0 : Fin 5) ∈ S), decide ((1 : Fin 5) ∈ S),
              decide ((2 : Fin 5) ∈ S), decide ((3 : Fin 5) ∈ S),
              decide ((4 : Fin 5) ∈ S))
  invFun t := Finset.univ.filter fun i : Fin 5 =>
    (![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2] : Fin 5 → Bool) i = true
  left_inv S := by
    ext i
    fin_cases i <;> simp
  right_inv t := by
    rcases t with ⟨b0, b1, b2, b3, b4⟩
    simp

lemma card_finset_fin5 (S : Finset (Fin 5)) :
    S.card = boolNat (decide ((0 : Fin 5) ∈ S)) + boolNat (decide ((1 : Fin 5) ∈ S)) +
             boolNat (decide ((2 : Fin 5) ∈ S)) + boolNat (decide ((3 : Fin 5) ∈ S)) +
             boolNat (decide ((4 : Fin 5) ∈ S)) := by
  have h1 : S.card = ∑ i : Fin 5, if i ∈ S then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp
  rw [h1, Fin.sum_univ_five]
  have hb : ∀ i : Fin 5, (if i ∈ S then (1 : ℕ) else 0) = boolNat (decide (i ∈ S)) := by
    intro i; by_cases hi : i ∈ S <;> simp [hi, boolNat]
  simp_rw [hb]

lemma prod_finset_fin5 (S : Finset (Fin 5)) (z : Fin 5 → ℝ) :
    ∏ i ∈ S, z i =
      (if decide ((0 : Fin 5) ∈ S) then z 0 else 1) *
      (if decide ((1 : Fin 5) ∈ S) then z 1 else 1) *
      (if decide ((2 : Fin 5) ∈ S) then z 2 else 1) *
      (if decide ((3 : Fin 5) ∈ S) then z 3 else 1) *
      (if decide ((4 : Fin 5) ∈ S) then z 4 else 1) := by
  have h1 : ∏ i ∈ S, z i = ∏ i : Fin 5, if i ∈ S then z i else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext i
    simp
  rw [h1, Fin.prod_univ_five]
  simp only [decide_eq_true_eq]

lemma sum_finset_fin5_bits {β : Type*} [AddCommMonoid β]
    (h : Bool → Bool → Bool → Bool → Bool → β) :
    ∑ S : Finset (Fin 5),
        h (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S))
          (decide ((2 : Fin 5) ∈ S)) (decide ((3 : Fin 5) ∈ S))
          (decide ((4 : Fin 5) ∈ S)) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool,
        h b0 b1 b2 b3 b4 := by
  have heq :
      ∑ S : Finset (Fin 5),
          h (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S))
            (decide ((2 : Fin 5) ∈ S)) (decide ((3 : Fin 5) ∈ S))
            (decide ((4 : Fin 5) ∈ S)) =
      ∑ t : Bool × Bool × Bool × Bool × Bool,
          h t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 :=
    Fintype.sum_equiv finsetFin5TupleEquiv
      (fun S => h (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S))
                  (decide ((2 : Fin 5) ∈ S)) (decide ((3 : Fin 5) ∈ S))
                  (decide ((4 : Fin 5) ∈ S)))
      (fun t => h t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      (fun _ => rfl)
  rw [heq]
  simp only [Fintype.sum_prod_type]

lemma sum_cMaj5_eq (z : Fin 5 → ℝ) :
    ∑ S : Finset (Fin 5), cMaj5 S * ∏ i ∈ S, z i =
      (3 * (z 0 + z 1 + z 2 + z 3 + z 4) -
       (z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 1 * z 4 +
        z 0 * z 2 * z 3 + z 0 * z 2 * z 4 + z 0 * z 3 * z 4 +
        z 1 * z 2 * z 3 + z 1 * z 2 * z 4 + z 1 * z 3 * z 4 +
        z 2 * z 3 * z 4) +
       3 * z 0 * z 1 * z 2 * z 3 * z 4) / 8 := by
  simp_rw [cMaj5, prod_finset_fin5]
  rw [sum_finset_fin5_bits (fun b0 b1 b2 b3 b4 =>
    ((cMaj5Bits b0 b1 b2 b3 b4 : ℝ) / 8) *
      ((if b0 then z 0 else 1) * (if b1 then z 1 else 1) * (if b2 then z 2 else 1) *
       (if b3 then z 3 else 1) * (if b4 then z 4 else 1)))]
  simp only [Fintype.sum_bool, cMaj5Bits, boolNat, ↓reduceIte, Bool.false_eq_true]
  norm_num
  ring

lemma sum_cF5_eq (z : Fin 5 → ℝ) :
    ∑ S : Finset (Fin 5), cF5 S * ∏ i ∈ S, z i =
      (2 * (z 0 + z 1) + (z 2 + z 3 + z 4) -
       (z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 1 * z 4 + z 2 * z 3 * z 4) +
       z 0 * z 1 * z 2 * z 3 * z 4) / 4 := by
  simp_rw [cF5, prod_finset_fin5]
  rw [sum_finset_fin5_bits (fun b0 b1 b2 b3 b4 =>
    ((cF5Bits b0 b1 b2 b3 b4 : ℝ) / 4) *
      ((if b0 then z 0 else 1) * (if b1 then z 1 else 1) * (if b2 then z 2 else 1) *
       (if b3 then z 3 else 1) * (if b4 then z 4 else 1)))]
  simp only [Fintype.sum_bool, cF5Bits, ↓reduceIte, Bool.false_eq_true]
  norm_num
  ring

lemma maj5_eq_sum_cMaj5 (x : Cube 5) :
    maj 5 x = ∑ S : Finset (Fin 5), cMaj5 S * chi S x := by
  have hchi : ∀ S : Finset (Fin 5), chi S x = ∏ i ∈ S, spin (x i) := fun _ => rfl
  simp_rw [hchi, sum_cMaj5_eq, maj5_eq_intCast, spin_eq_intCast]
  have hint : 8 * maj5Int x =
      polyMaj5Int (spinInt (x 0)) (spinInt (x 1)) (spinInt (x 2)) (spinInt (x 3)) (spinInt (x 4)) := by
    have h0 : x = ![x 0, x 1, x 2, x 3, x 4] := by funext i; fin_cases i <;> rfl
    rw [h0]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> decide
  have hreal : (8 : ℝ) * (maj5Int x : ℝ) =
      (polyMaj5Int (spinInt (x 0)) (spinInt (x 1)) (spinInt (x 2)) (spinInt (x 3)) (spinInt (x 4)) : ℝ) := by
    exact_mod_cast hint
  unfold polyMaj5Int at hreal
  push_cast at hreal
  linarith

lemma f5_eq_sum_cF5 (x : Cube 5) :
    f5 x = ∑ S : Finset (Fin 5), cF5 S * chi S x := by
  have hchi : ∀ S : Finset (Fin 5), chi S x = ∏ i ∈ S, spin (x i) := fun _ => rfl
  simp_rw [hchi, sum_cF5_eq, f5_eq_intCast, spin_eq_intCast]
  have hint : 4 * f5Int x =
      polyF5Int (spinInt (x 0)) (spinInt (x 1)) (spinInt (x 2)) (spinInt (x 3)) (spinInt (x 4)) := by
    have h0 : x = ![x 0, x 1, x 2, x 3, x 4] := by funext i; fin_cases i <;> rfl
    rw [h0]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> decide
  have hreal : (4 : ℝ) * (f5Int x : ℝ) =
      (polyF5Int (spinInt (x 0)) (spinInt (x 1)) (spinInt (x 2)) (spinInt (x 3)) (spinInt (x 4)) : ℝ) := by
    exact_mod_cast hint
  unfold polyF5Int at hreal
  push_cast at hreal
  linarith

theorem fourierCoeff_maj5 (S : Finset (Fin 5)) :
    fourierCoeff (maj 5) S = cMaj5 S :=
  fourierCoeff_unique (maj 5) cMaj5 maj5_eq_sum_cMaj5 S

theorem fourierCoeff_f5 (S : Finset (Fin 5)) :
    fourierCoeff f5 S = cF5 S :=
  fourierCoeff_unique f5 cF5 f5_eq_sum_cF5 S

lemma isUnbiased_f5 : IsUnbiased f5 := by
  rw [isUnbiased_iff_fourierCoeff_empty, fourierCoeff_f5]
  simp [cF5, cF5Bits]

lemma multilinear_maj5_trit (z : Fin 5 → Trit) :
    multilinear (maj 5) (fun i => (z i).toReal) =
      (polyMaj5Int (z 0).toInt (z 1).toInt (z 2).toInt (z 3).toInt (z 4).toInt : ℝ) / 8 := by
  unfold multilinear
  simp_rw [fourierCoeff_maj5]
  rw [sum_cMaj5_eq]
  have htrit : ∀ t : Trit, t.toReal = (t.toInt : ℝ) := by
    intro t; cases t <;> simp [Trit.toReal, Trit.toInt]
  simp_rw [htrit]
  unfold polyMaj5Int
  push_cast
  ring

lemma multilinear_f5_trit (z : Fin 5 → Trit) :
    multilinear f5 (fun i => (z i).toReal) =
      (polyF5Int (z 0).toInt (z 1).toInt (z 2).toInt (z 3).toInt (z 4).toInt : ℝ) / 4 := by
  unfold multilinear
  simp_rw [fourierCoeff_f5]
  rw [sum_cF5_eq]
  have htrit : ∀ t : Trit, t.toReal = (t.toInt : ℝ) := by
    intro t; cases t <;> simp [Trit.toReal, Trit.toInt]
  simp_rw [htrit]
  unfold polyF5Int
  push_cast
  ring

/-! ## Section 6: Exact Resolution of Problem 10 (Majority Is Least Stable Conjecture) -/

theorem noiseStab_maj5 (ρ : ℝ) :
    noiseStab 5 ρ (maj 5) = (45 / 64) * ρ + (10 / 64) * ρ ^ 3 + (9 / 64) * ρ ^ 5 := by
  rw [noiseStab_eq_fourier]
  simp_rw [fourierCoeff_maj5, cMaj5, card_finset_fin5]
  rw [sum_finset_fin5_bits (fun b0 b1 b2 b3 b4 =>
    ρ ^ (boolNat b0 + boolNat b1 + boolNat b2 + boolNat b3 + boolNat b4) *
      ((cMaj5Bits b0 b1 b2 b3 b4 : ℝ) / 8) ^ 2)]
  simp only [Fintype.sum_bool, cMaj5Bits, boolNat]
  norm_num
  ring

theorem noiseStab_f5 (ρ : ℝ) :
    noiseStab 5 ρ f5 = (11 / 16) * ρ + (1 / 4) * ρ ^ 3 + (1 / 16) * ρ ^ 5 := by
  rw [noiseStab_eq_fourier]
  simp_rw [fourierCoeff_f5, cF5, card_finset_fin5]
  rw [sum_finset_fin5_bits (fun b0 b1 b2 b3 b4 =>
    ρ ^ (boolNat b0 + boolNat b1 + boolNat b2 + boolNat b3 + boolNat b4) *
      ((cF5Bits b0 b1 b2 b3 b4 : ℝ) / 4) ^ 2)]
  simp only [Fintype.sum_bool, cF5Bits, boolNat]
  norm_num
  ring

theorem noiseStab_f5_sub_maj5 (ρ : ℝ) :
    noiseStab 5 ρ f5 - noiseStab 5 ρ (maj 5) =
      (1 / 64) * ρ * (1 - ρ ^ 2) * (5 * ρ ^ 2 - 1) := by
  rw [noiseStab_f5, noiseStab_maj5]
  ring

/-- For every `ρ ∈ (0, 1/√5)`, `Stab_ρ[f5] < Stab_ρ[Maj_5]`. -/
theorem majority_is_least_stable_counterexample_interval
    (ρ : ℝ) (h0 : 0 < ρ) (h1 : 5 * ρ ^ 2 < 1) :
    noiseStab 5 ρ f5 < noiseStab 5 ρ (maj 5) := by
  rw [noiseStab_f5, noiseStab_maj5]
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith
  have hneg : 5 * ρ ^ 2 - 1 < 0 := by linarith
  have hpos : 0 < (1 / 64) * ρ * (1 - ρ ^ 2) := by positivity
  have hprod : (1 / 64) * ρ * (1 - ρ ^ 2) * (5 * ρ ^ 2 - 1) < 0 :=
    mul_neg_of_pos_of_neg hpos hneg
  linarith

/-- **Disproof of Problem 10 (Majority Is Least Stable Conjecture, BKS 1999).**
    There exist odd `n` (`n = 5`), a Boolean LTF `f` (`f5`), and `ρ ∈ [0, 1]` (`ρ = 1/4`)
    with `Stab_ρ[f] < Stab_ρ[Maj_n]`. -/
theorem disproof_majority_is_least_stable :
    ¬ (∀ (n : ℕ), Odd n →
        ∀ (f : Cube n → ℝ), IsBoolean f → IsLTF f →
        ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1 →
          noiseStab n ρ (maj n) ≤ noiseStab n ρ f) := by
  intro hconj
  have h5 : Odd (5 : ℕ) := ⟨2, rfl⟩
  have hle := hconj 5 h5 f5 isBoolean_f5 isLTF_f5 (1 / 4) (by norm_num) (by norm_num)
  rw [noiseStab_maj5, noiseStab_f5] at hle
  norm_num at hle

/-! ## Section 7: Exact Resolution of Problem 13 (NICD with Erasures) -/

/-- Direct computable sum over `Trit` (no `Finset` overhead in kernel reduction). -/
def sumTritInt (g : Trit → ℤ) : ℤ :=
  g .neg + g .zero + g .pos

/-- Direct computable bucket sum `∑_{z : Trit^5, nonZeroCount z = k} |P(z)|`. -/
def bucketSum5 (P : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ) (k : ℕ) : ℤ :=
  sumTritInt fun a0 =>
  sumTritInt fun a1 =>
  sumTritInt fun a2 =>
  sumTritInt fun a3 =>
  sumTritInt fun a4 =>
    if a0.nzNat + a1.nzNat + a2.nzNat + a3.nzNat + a4.nzNat = k
    then |P a0.toInt a1.toInt a2.toInt a3.toInt a4.toInt|
    else 0

lemma bucketSum5_eq (P : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ) (k : ℕ) :
    (∑ z : Fin 5 → Trit,
      if nonZeroCount z = k
      then |(P (z 0).toInt (z 1).toInt (z 2).toInt (z 3).toInt (z 4).toInt : ℝ)|
      else 0) =
    (bucketSum5 P k : ℝ) := by
  have hnz : ∀ z : Fin 5 → Trit,
      nonZeroCount z = (z 0).nzNat + (z 1).nzNat + (z 2).nzNat + (z 3).nzNat + (z 4).nzNat := by
    intro z; rw [nonZeroCount_eq_sum, Fin.sum_univ_five]
  simp_rw [hnz]
  rw [sum_fin5]
  unfold bucketSum5 sumTritInt
  simp only [sum_trit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val]
  push_cast
  simp

lemma bucket_maj5_0 : bucketSum5 polyMaj5Int 0 = 0 := by decide
lemma bucket_maj5_1 : bucketSum5 polyMaj5Int 1 = 30 := by decide
lemma bucket_maj5_2 : bucketSum5 polyMaj5Int 2 = 120 := by decide
lemma bucket_maj5_3 : bucketSum5 polyMaj5Int 3 = 400 := by decide
lemma bucket_maj5_4 : bucketSum5 polyMaj5Int 4 = 400 := by decide
lemma bucket_maj5_5 : bucketSum5 polyMaj5Int 5 = 256 := by decide

lemma bucket_f5_0 : bucketSum5 polyF5Int 0 = 0 := by decide
lemma bucket_f5_1 : bucketSum5 polyF5Int 1 = 14 := by decide
lemma bucket_f5_2 : bucketSum5 polyF5Int 2 = 68 := by decide
lemma bucket_f5_3 : bucketSum5 polyF5Int 3 = 184 := by decide
lemma bucket_f5_4 : bucketSum5 polyF5Int 4 = 208 := by decide
lemma bucket_f5_5 : bucketSum5 polyF5Int 5 = 128 := by decide

theorem nicdErasureExp_maj5 (p : ℝ) :
    nicdErasureExp 5 p (maj 5) =
      (15 / 8) * p - (15 / 4) * p ^ 2 + (25 / 4) * p ^ 3 - (45 / 8) * p ^ 4 + (9 / 4) * p ^ 5 := by
  rw [nicdErasureExp_eq_sum_buckets]
  have hrew : ∀ k : ℕ,
      (∑ z : Fin 5 → Trit,
        if nonZeroCount z = k then |multilinear (maj 5) (fun i => (z i).toReal)| else 0) =
      (bucketSum5 polyMaj5Int k : ℝ) / 8 := by
    intro k
    have h1 : (∑ z : Fin 5 → Trit,
        if nonZeroCount z = k then |multilinear (maj 5) (fun i => (z i).toReal)| else 0) =
        (∑ z : Fin 5 → Trit,
          if nonZeroCount z = k
          then |(polyMaj5Int (z 0).toInt (z 1).toInt (z 2).toInt (z 3).toInt (z 4).toInt : ℝ)|
          else 0) / 8 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [multilinear_maj5_trit]
      split_ifs
      · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      · simp
    rw [h1, bucketSum5_eq]
  simp_rw [hrew]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [bucket_maj5_0, bucket_maj5_1, bucket_maj5_2, bucket_maj5_3, bucket_maj5_4, bucket_maj5_5]
  norm_num
  ring

theorem nicdErasureExp_f5 (p : ℝ) :
    nicdErasureExp 5 p f5 =
      (7 / 4) * p - (11 / 4) * p ^ 2 + (7 / 2) * p ^ 3 - (5 / 2) * p ^ 4 + p ^ 5 := by
  rw [nicdErasureExp_eq_sum_buckets]
  have hrew : ∀ k : ℕ,
      (∑ z : Fin 5 → Trit,
        if nonZeroCount z = k then |multilinear f5 (fun i => (z i).toReal)| else 0) =
      (bucketSum5 polyF5Int k : ℝ) / 4 := by
    intro k
    have h1 : (∑ z : Fin 5 → Trit,
        if nonZeroCount z = k then |multilinear f5 (fun i => (z i).toReal)| else 0) =
        (∑ z : Fin 5 → Trit,
          if nonZeroCount z = k
          then |(polyF5Int (z 0).toInt (z 1).toInt (z 2).toInt (z 3).toInt (z 4).toInt : ℝ)|
          else 0) / 4 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [multilinear_f5_trit]
      split_ifs
      · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      · simp
    rw [h1, bucketSum5_eq]
  simp_rw [hrew]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [bucket_f5_0, bucket_f5_1, bucket_f5_2, bucket_f5_3, bucket_f5_4, bucket_f5_5]
  norm_num
  ring

theorem nicdErasureExp_f5_sub_maj5 (p : ℝ) :
    nicdErasureExp 5 p f5 - nicdErasureExp 5 p (maj 5) =
      (1 / 8) * p * (1 - p) * (1 - 2 * p) * (5 * p * (1 - p) - 1) := by
  rw [nicdErasureExp_f5, nicdErasureExp_maj5]
  ring

/-- For every `p ∈ ((5 - √5)/10, 1/2)`, `E_z[|f5(z)|] > E_z[|Maj_5(z)|]`. -/
theorem nicd_erasure_counterexample_interval
    (p : ℝ) (h0 : 0 < p) (h1 : p < 1 / 2) (h2 : 1 < 5 * p * (1 - p)) :
    nicdErasureExp 5 p (maj 5) < nicdErasureExp 5 p f5 := by
  rw [nicdErasureExp_maj5, nicdErasureExp_f5]
  have h1mp : 0 < 1 - p := by linarith
  have h1m2p : 0 < 1 - 2 * p := by linarith
  have hquad : 0 < 5 * p * (1 - p) - 1 := by linarith
  have hprod : 0 < (1 / 8) * p * (1 - p) * (1 - 2 * p) * (5 * p * (1 - p) - 1) := by
    positivity
  linarith

/-- **Disproof of Problem 13 (Non-Interactive Correlation Distillation with Erasures, Yang 2004).**
    There exist odd `n` (`n = 5`), `p ∈ (0, 1/2)` (`p = 2/5`), and an unbiased Boolean
    function `f` (`f5`) with `E_z[|f(z)|] > E_z[|Maj_n(z)|]`. -/
theorem disproof_nicd_with_erasures :
    ¬ (∀ (n : ℕ), Odd n →
        ∀ (p : ℝ), 0 < p → p < 1 / 2 →
        ∀ (f : Cube n → ℝ), IsBoolean f → IsUnbiased f →
          nicdErasureExp n p f ≤ nicdErasureExp n p (maj n)) := by
  intro hconj
  have h5 : Odd (5 : ℕ) := ⟨2, rfl⟩
  have hle := hconj 5 h5 (2 / 5) (by norm_num) (by norm_num) f5 isBoolean_f5 isUnbiased_f5
  rw [nicdErasureExp_f5, nicdErasureExp_maj5] at hle
  norm_num at hle

end ARXC30029
