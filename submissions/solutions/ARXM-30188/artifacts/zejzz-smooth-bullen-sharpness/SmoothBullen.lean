import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sharp smooth-convex coefficients for ARXM-30188

Formalization by Zejzz, assisted by ChatGPT / GPT-6 Astra Pro.
The normalized bound is valid exactly for alpha >= 1/4.
This formalizes the smooth-class question from arXiv:1611.01905;
the underlying Bullen inequality and general-convex sharpness are prior work.
See the accompanying SOLUTION.md for the exact statement and attribution.
-/


open Set MeasureTheory

namespace SmoothBullen

/-- The upper Hermite--Hadamard inequality, obtained by integrating the chord. -/
theorem trapezoid_upper {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hconv : ConvexOn ℝ (Icc a b) f) :
    (∫ x in a..b, f x) ≤ (b - a) * (f a + f b) / 2 := by
  have hd : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  let g : ℝ → ℝ := fun x =>
    (f b - f a) / (b - a) * x + (b * f a - a * f b) / (b - a)
  have hg : Continuous g :=
    (continuous_const.mul continuous_id).add continuous_const
  have hle : ∀ x ∈ Icc a b, f x ≤ g x := by
    intro x hx
    have hw : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
      field_simp [hd]
      ring
    have hcx := hconv.2 (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
      (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
      (div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hab).le)
      (div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le) hw
    simp only [smul_eq_mul] at hcx
    have hxrep : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by
      field_simp [hd]
      ring
    rw [hxrep] at hcx
    calc
      f x ≤ (b - x) / (b - a) * f a + (x - a) / (b - a) * f b := hcx
      _ = g x := by
        dsimp [g]
        field_simp [hd]
        ring
  have hbound := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (hcont.intervalIntegrable_of_Icc hab.le) (hg.intervalIntegrable a b) hle
  have hgi : (∫ x in a..b, g x) = (b - a) * (f a + f b) / 2 := by
    have hlin : IntervalIntegrable
        (fun x : ℝ => (f b - f a) / (b - a) * x) volume a b :=
      (continuous_const.mul continuous_id).intervalIntegrable a b
    dsimp [g]
    rw [intervalIntegral.integral_add hlin intervalIntegrable_const]
    rw [intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hd]
    ring
  rwa [hgi] at hbound

/-- The midpoint-refined trapezoid bound, valid for every continuous convex function. -/
theorem bullen_upper {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hconv : ConvexOn ℝ (Icc a b) f) :
    (∫ x in a..b, f x) / (b - a) ≤
      (f a + f b) / 4 + f ((a + b) / 2) / 2 := by
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hs₁ : Icc a m ⊆ Icc a b := fun x hx => ⟨hx.1, hx.2.trans hmb.le⟩
  have hs₂ : Icc m b ⊆ Icc a b := fun x hx => ⟨ham.le.trans hx.1, hx.2⟩
  have hc₁ := hcont.mono hs₁
  have hc₂ := hcont.mono hs₂
  have h₁ := trapezoid_upper ham hc₁ (hconv.subset hs₁ (convex_Icc a m))
  have h₂ := trapezoid_upper hmb hc₂ (hconv.subset hs₂ (convex_Icc m b))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc₁.intervalIntegrable_of_Icc ham.le) (hc₂.intervalIntegrable_of_Icc hmb.le)
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  calc
    (∫ x in a..b, f x) = (∫ x in a..m, f x) + (∫ x in m..b, f x) := hsplit.symm
    _ ≤ (m - a) * (f a + f m) / 2 + (b - m) * (f m + f b) / 2 :=
      add_le_add h₁ h₂
    _ = ((f a + f b) / 4 + f ((a + b) / 2) / 2) * (b - a) := by
      dsimp [m]
      ring

end SmoothBullen


noncomputable section

namespace SmoothBullen

open scoped ContDiff

/-- A smooth convex approximation to the absolute value, with error at most `ε`.
The complex representation makes convexity a direct consequence of the triangle inequality. -/
def smoothAbs (ε x : ℝ) : ℝ := ‖(x : ℂ) + (ε : ℂ) * Complex.I‖

theorem smoothAbs_sqrt (ε x : ℝ) :
    smoothAbs ε x = Real.sqrt (x ^ 2 + ε ^ 2) :=
  Complex.norm_add_mul_I x ε

theorem smoothAbs_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (smoothAbs ε) := by
  have hpoly : ContDiff ℝ ∞ (fun x : ℝ => x ^ 2 + ε ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  have hnonzero (x : ℝ) : x ^ 2 + ε ^ 2 ≠ 0 := by
    have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
    exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) hsq)
  have heq : smoothAbs ε = (fun x : ℝ => Real.sqrt (x ^ 2 + ε ^ 2)) :=
    funext (fun x => smoothAbs_sqrt ε x)
  rw [heq]
  exact hpoly.sqrt hnonzero

theorem smoothAbs_convexOn (ε : ℝ) :
    ConvexOn ℝ Set.univ (smoothAbs ε) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc : (a : ℂ) + (b : ℂ) = 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using
      congrArg (fun r : ℝ => (r : ℂ)) hab
  have hmix :
      ((a * x + b * y : ℝ) : ℂ) + (ε : ℂ) * Complex.I =
        a • ((x : ℂ) + (ε : ℂ) * Complex.I) +
          b • ((y : ℂ) + (ε : ℂ) * Complex.I) := by
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul]
    calc
      (a : ℂ) * (x : ℂ) + (b : ℂ) * (y : ℂ) + (ε : ℂ) * Complex.I =
          (a : ℂ) * (x : ℂ) + (b : ℂ) * (y : ℂ) +
            ((a : ℂ) + (b : ℂ)) * ((ε : ℂ) * Complex.I) := by rw [hc, one_mul]
      _ = _ := by ring
  change ‖((a * x + b * y : ℝ) : ℂ) + (ε : ℂ) * Complex.I‖ ≤
    a * ‖(x : ℂ) + (ε : ℂ) * Complex.I‖ +
      b * ‖(y : ℂ) + (ε : ℂ) * Complex.I‖
  rw [hmix]
  calc
    _ ≤ ‖a • ((x : ℂ) + (ε : ℂ) * Complex.I)‖ +
        ‖b • ((y : ℂ) + (ε : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ = _ := by simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb]

theorem abs_le_smoothAbs (ε x : ℝ) : |x| ≤ smoothAbs ε x := by
  simpa [smoothAbs] using
    Complex.abs_re_le_norm ((x : ℂ) + (ε : ℂ) * Complex.I)

theorem smoothAbs_le_abs_add {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    smoothAbs ε x ≤ |x| + ε := by
  simpa [smoothAbs, norm_mul, abs_of_nonneg hε] using
    norm_add_le (x : ℂ) ((ε : ℂ) * Complex.I)

theorem smoothAbs_zero {ε : ℝ} (hε : 0 ≤ ε) : smoothAbs ε 0 = ε := by
  simp [smoothAbs, abs_of_nonneg hε]

theorem epsilon_le_smoothAbs {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    ε ≤ smoothAbs ε x := by
  simpa [smoothAbs, abs_of_nonneg hε] using
    Complex.abs_im_le_norm ((x : ℂ) + (ε : ℂ) * Complex.I)

theorem epsilon_lt_smoothAbs_one {ε : ℝ} (hε : 0 ≤ ε) :
    ε < smoothAbs ε 1 := by
  rw [smoothAbs_sqrt]
  apply (Real.lt_sqrt hε).2
  nlinarith

theorem smoothAbs_neg (ε x : ℝ) : smoothAbs ε (-x) = smoothAbs ε x := by
  simp only [smoothAbs_sqrt, neg_sq]

theorem smoothAbs_neg_one (ε : ℝ) : smoothAbs ε (-1) = smoothAbs ε 1 :=
  smoothAbs_neg ε 1

theorem smoothAbs_one_bounds {ε : ℝ} (hε : 0 ≤ ε) :
    1 ≤ smoothAbs ε 1 ∧ smoothAbs ε 1 ≤ 1 + ε := by
  constructor
  · simpa using abs_le_smoothAbs ε 1
  · simpa using smoothAbs_le_abs_add hε 1

end SmoothBullen

open Set MeasureTheory
open scoped ContDiff

namespace SmoothBullen

/-- An exact lower bound; no numerical integration or limiting argument is used. -/
theorem smoothAbs_integral_lower {ε : ℝ} (hε : 0 < ε) :
    (1 : ℝ) ≤ ∫ x in (-1 : ℝ)..1, smoothAbs ε x := by
  have hc := (smoothAbs_contDiff hε).continuous
  have hl := intervalIntegral.integral_mono (μ := volume) (a := (-1 : ℝ)) (b := 0)
    (by norm_num) (continuous_id.neg.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable (-1) 0)
    (fun x => (neg_le_abs x).trans (abs_le_smoothAbs ε x))
  have hr := intervalIntegral.integral_mono (μ := volume) (a := (0 : ℝ)) (b := 1)
    (by norm_num) (continuous_id.intervalIntegrable 0 1)
    (hc.intervalIntegrable 0 1)
    (fun x => (le_abs_self x).trans (abs_le_smoothAbs ε x))
  change (∫ x in (-1 : ℝ)..0, -x) ≤ ∫ x in (-1 : ℝ)..0, smoothAbs ε x at hl
  change (∫ x in (0 : ℝ)..1, x) ≤ ∫ x in (0 : ℝ)..1, smoothAbs ε x at hr
  rw [intervalIntegral.integral_neg, integral_id] at hl
  rw [integral_id] at hr
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)
  norm_num at hl hr
  linarith

/-- Every coefficient below one quarter fails on an explicitly smooth convex function. -/
theorem smaller_coefficient_fails {α : ℝ} (hα : α < 1 / 4) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ConvexOn ℝ univ f ∧
      α * (f (-1) + f 1) + (1 - 2 * α) * f 0 <
        (∫ x in (-1 : ℝ)..1, f x) / 2 := by
  by_cases ha : 0 ≤ α
  · let ε : ℝ := 1 / 4 - α
    have hε : 0 < ε := by dsimp [ε]; linarith
    refine ⟨smoothAbs ε, smoothAbs_contDiff hε, smoothAbs_convexOn ε, ?_⟩
    have hl := smoothAbs_integral_lower hε
    have hb := (smoothAbs_one_bounds hε.le).2
    have hm := mul_le_mul_of_nonneg_left hb ha
    rw [smoothAbs_neg_one, smoothAbs_zero hε.le]
    dsimp [ε] at hm hl ⊢
    nlinarith
  · have hε : (0 : ℝ) < 1 / 4 := by norm_num
    refine ⟨smoothAbs (1 / 4), smoothAbs_contDiff hε,
      smoothAbs_convexOn (1 / 4), ?_⟩
    have hl := smoothAbs_integral_lower hε
    have hb := (smoothAbs_one_bounds hε.le).1
    have hm : α * (smoothAbs (1 / 4) 1 - 1 / 4) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (by linarith)
    rw [smoothAbs_neg_one, smoothAbs_zero hε.le]
    nlinarith

/-- The normalized upper bound from the open question. Smoothness is required only
on the interval being integrated, and convexity has its usual Mathlib meaning. -/
def SmoothUpperBound (α : ℝ) : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ), a < b →
    ContDiffOn ℝ ∞ f (Icc a b) → ConvexOn ℝ (Icc a b) f →
      (∫ x in a..b, f x) / (b - a) ≤
        α * (f a + f b) + (1 - 2 * α) * f ((a + b) / 2)

/-- Complete classification of the normalized coefficients: the sharp endpoint
coefficient is one quarter, including within the infinitely differentiable class. -/
theorem smoothUpperBound_iff (α : ℝ) :
    SmoothUpperBound α ↔ (1 / 4 : ℝ) ≤ α := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨f, hs, hc, hf⟩ := smaller_coefficient_fails (lt_of_not_ge hn)
    have ht := h f (-1) 1 (by norm_num) hs.contDiffOn
      (hc.subset (subset_univ _) (convex_Icc (-1) 1))
    norm_num at ht
    exact (not_lt_of_ge ht) hf
  · intro hα f a b hab hs hc
    have hu := bullen_upper hab hs.continuousOn hc
    have hm := hc.2 (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
      (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    simp only [smul_eq_mul] at hm
    have hmid : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
    rw [hmid] at hm
    have hgap : 0 ≤ f a + f b - 2 * f ((a + b) / 2) := by linarith
    have hp := mul_nonneg (sub_nonneg.mpr hα) hgap
    nlinarith

theorem optimal_bound : SmoothUpperBound (1 / 4) :=
  (smoothUpperBound_iff (1 / 4)).mpr le_rfl

end SmoothBullen
