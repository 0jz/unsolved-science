import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Counterexample to an Open Problem of Dorff (ARXM-30046)

This file formalizes a negative answer to Dorff's 2001 bounded-domain self-convolution
problem (Dorff, *Convolutions of planar harmonic convex mappings*, Complex Variables Theory
Appl. 45 (2001), Question 10), following the explicit counterexample of Zhi-Gang Wang and
Deguang Zhong (*A counterexample to an open problem of Dorff*, arXiv:2609.11556v1).

Specifically, we construct an explicit normalized, sense-preserving, univalent harmonic
mapping `fFn = hFn + conj ∘ gFn` on the open unit disk `unitDisk = Metric.ball 0 1` whose
image is a bounded open ellipse (hence convex and bounded), yet whose harmonic
self-convolution `F = (hFn * hFn) + conj ∘ (gFn * gFn)` has negative Jacobian at
`-99 / 100 ∈ unitDisk`, has vanishing Jacobian at an interior point `ξ ∈ (-99 / 100, 0)`,
is not locally injective at `ξ`, and fails to lie in `K_H` (or `K_H^0`).
-/

noncomputable section

open Complex Metric Set Filter Topology InnerProductSpace
open scoped ComplexConjugate ENNReal NNReal

namespace DorffCounterexample

/-! ## 1. Intrinsic Problem Definitions -/

/-- The open unit disk `𝔻 = {z ∈ ℂ | ‖z‖ < 1}`. -/
def unitDisk : Set ℂ := Metric.ball 0 1

/-- A complex-valued map is harmonic on `s` when it (and its real and imaginary parts)
satisfies `InnerProductSpace.HarmonicOnNhd` (`ContDiffAt ℝ 2` and `Δ = 0` locally). -/
def IsHarmonicOn (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  HarmonicOnNhd f s ∧ HarmonicOnNhd (fun z => (f z).re) s ∧ HarmonicOnNhd (fun z => (f z).im) s

/-- The `n`-th Taylor coefficient of `φ` at `0`. -/
def taylorCoeff (φ : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n φ 0 / (Nat.factorial n : ℂ)

/-- Hadamard self-convolution `φ * φ` of an analytic function on the unit disk. -/
def hadamardSelfConv (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (taylorCoeff φ n) ^ 2 * z ^ n

/-- Harmonic self-convolution `f ⋆̃ f = (h * h) + conj ∘ (g * g)`. -/
def harmonicSelfConv (h g : ℂ → ℂ) (z : ℂ) : ℂ :=
  hadamardSelfConv h z + star (hadamardSelfConv g z)

/-- The harmonic Jacobian `J = |h'|² - |g'|²` of `h + conj ∘ g`. -/
def jacobian (h g : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2

/-- Local injectivity at a point `ξ`. -/
def LocallyInjectiveAt (f : ℂ → ℂ) (ξ : ℂ) : Prop :=
  ∃ ε > 0, Set.InjOn f (Metric.ball ξ ε)

/-- Local univalence on a set `s`. -/
def LocallyUnivalentOn (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∀ ξ ∈ s, LocallyInjectiveAt f ξ

/-- Membership in Dorff's normalized sense-preserving convex harmonic class `K_H`,
witnessed by canonical harmonic decomposition `f = h + conj ∘ g` on `unitDisk`. -/
structure InKH (f h g : ℂ → ℂ) : Prop where
  decomp : ∀ z ∈ unitDisk, f z = h z + star (g z)
  h_analytic : AnalyticOnNhd ℂ h unitDisk
  g_analytic : AnalyticOnNhd ℂ g unitDisk
  harmonic : IsHarmonicOn f unitDisk
  h_zero : h 0 = 0
  g_zero : g 0 = 0
  f_zero : f 0 = 0
  h_deriv_zero : deriv h 0 = 1
  sense_preserving : ∀ z ∈ unitDisk, 0 < jacobian h g z
  real_det_pos : ∀ z ∈ unitDisk, 0 < LinearMap.det (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ)
  univalent : Set.InjOn f unitDisk
  convex_image : Convex ℝ (f '' unitDisk)

/-- Membership in the normalized subclass `K_H^0 ⊂ K_H` (`g'(0) = 0`). -/
structure InKH0 (f h g : ℂ → ℂ) : Prop extends InKH f h g where
  g_deriv_zero : deriv g 0 = 0

/-- Bounded image on the unit disk. -/
def BoundedImage (f : ℂ → ℂ) : Prop :=
  Bornology.IsBounded (f '' unitDisk)

/-! ## 2. General Harmonic and Real-Linear Helpers -/

/-- Any sum `φ + conj ∘ ψ` of `ℂ`-analytic functions on an open set `s` is harmonic on `s`. -/
lemma isHarmonicOn_add_conj {φ ψ : ℂ → ℂ} {s : Set ℂ} (_hs : IsOpen s)
    (hφ : AnalyticOnNhd ℂ φ s) (hψ : AnalyticOnNhd ℂ ψ s) :
    IsHarmonicOn (fun z => φ z + star (ψ z)) s := by
  have hmain : HarmonicOnNhd (fun z => φ z + star (ψ z)) s := fun z hz => by
    have h1 : HarmonicAt φ z := (hφ z hz).harmonicAt
    have h2 : HarmonicAt (fun w => star (ψ w)) z := (hψ z hz).harmonicAt_conj
    exact h1.add h2
  refine ⟨hmain, ?_, ?_⟩
  · simpa [Function.comp_def] using hmain.comp_CLM Complex.reCLM
  · simpa [Function.comp_def] using hmain.comp_CLM Complex.imCLM

/-- If `f` agrees with `g` on an open set `s`, then `f` is harmonic on `s` whenever `g` is. -/
lemma isHarmonicOn_congr {f g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hfg : ∀ z ∈ s, f z = g z) (hg : IsHarmonicOn g s) : IsHarmonicOn f s := by
  have h_nhds : ∀ z ∈ s, f =ᶠ[𝓝 z] g := fun z hz =>
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hz, hfg⟩
  refine ⟨fun z hz => (harmonicAt_congr_nhds (h_nhds z hz)).2 (hg.1 z hz),
    fun z hz => ?_, fun z hz => ?_⟩
  · have hre : (fun w => (f w).re) =ᶠ[𝓝 z] (fun w => (g w).re) :=
      (h_nhds z hz).mono fun w hw => congrArg Complex.re hw
    exact (harmonicAt_congr_nhds hre).2 (hg.2.1 z hz)
  · have him : (fun w => (f w).im) =ᶠ[𝓝 z] (fun w => (g w).im) :=
      (h_nhds z hz).mono fun w hw => congrArg Complex.im hw
    exact (harmonicAt_congr_nhds him).2 (hg.2.2 z hz)

/-- The `ℝ`-linear map `v ↦ α * v + β * star v` on `ℂ`. -/
def realLinearMap (α β : ℂ) : ℂ →L[ℝ] ℂ :=
  (α • (1 : ℂ →L[ℝ] ℂ)) + (β • (Complex.conjCLE : ℂ →L[ℝ] ℂ))

@[simp]
lemma realLinearMap_apply (α β v : ℂ) : realLinearMap α β v = α * v + β * star v := by
  simp [realLinearMap]

/-- The determinant of `v ↦ α * v + β * star v` over `ℝ` is `‖α‖² - ‖β‖²`. -/
lemma det_realLinearMap (α β : ℂ) :
    LinearMap.det ((realLinearMap α β : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = ‖α‖ ^ 2 - ‖β‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    Complex.coe_basisOneI, Complex.coe_basisOneI_repr, realLinearMap_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_one, mul_one,
    Complex.star_def, Complex.conj_I, mul_neg, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero]
  rw [← Complex.normSq_eq_norm_sq α, ← Complex.normSq_eq_norm_sq β,
    Complex.normSq_apply, Complex.normSq_apply]
  ring

/-- When `‖β‖ < ‖α‖`, `realLinearMap α β` is a continuous `ℝ`-linear equivalence `ℂ ≃L[ℝ] ℂ`. -/
def realLinearEquiv (α β : ℂ) (h : ‖β‖ < ‖α‖) : ℂ ≃L[ℝ] ℂ where
  toFun := realLinearMap α β
  map_add' := (realLinearMap α β).map_add
  map_smul' := (realLinearMap α β).map_smul
  invFun w := (star α * w - β * star w) / ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ)
  left_inv v := by
    have hd : (‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) ≠ 0 := by
      have h0 : 0 ≤ ‖β‖ := norm_nonneg β
      nlinarith
    have hdc : ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    have ha : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hb : β * star β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only
    rw [realLinearMap_apply]
    simp only [star_add, star_mul, star_star]
    apply (div_eq_iff hdc).mpr
    calc
      star α * (α * v + β * star v) - β * (star v * star α + v * star β)
        = (α * star α - β * star β) * v := by ring
      _ = ((‖α‖ ^ 2 : ℝ) : ℂ) * v - ((‖β‖ ^ 2 : ℝ) : ℂ) * v := by rw [ha, hb]; ring
      _ = v * ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  right_inv w := by
    have hd : (‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) ≠ 0 := by
      have h0 : 0 ≤ ‖β‖ := norm_nonneg β
      nlinarith
    have hdc : ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    have ha : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hb : β * star β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only
    rw [realLinearMap_apply]
    simp only [Complex.star_def, map_div₀, map_sub, map_mul, starRingEnd_self_apply,
      Complex.conj_ofReal]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      α * ((starRingEnd ℂ α * w - β * starRingEnd ℂ w) * (((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ))⁻¹) +
          β * ((α * starRingEnd ℂ w - starRingEnd ℂ β * w) * (((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ))⁻¹)
        = (α * starRingEnd ℂ α - β * starRingEnd ℂ β) * w *
            (((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ))⁻¹ := by ring
      _ = ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) * w *
            (((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
          have ha' : α * starRingEnd ℂ α = ((‖α‖ ^ 2 : ℝ) : ℂ) := ha
          have hb' : β * starRingEnd ℂ β = ((‖β‖ ^ 2 : ℝ) : ℂ) := hb
          rw [ha', hb']; push_cast; ring
      _ = w := by field_simp [hdc]
  continuous_toFun := (realLinearMap α β).continuous
  continuous_invFun := by fun_prop

@[simp]
lemma realLinearEquiv_toContinuousLinearMap (α β : ℂ) (h : ‖β‖ < ‖α‖) :
    ((realLinearEquiv α β h : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) = realLinearMap α β := rfl

/-- If `h` and `g` have strict complex derivatives `h'` and `g'` at `z₀`, then
`h + star ∘ g` has strict `ℝ`-Fréchet derivative `realLinearMap h' (star g')` at `z₀`. -/
lemma hasStrictFDerivAt_add_conj {h g : ℂ → ℂ} {h' g' z₀ : ℂ}
    (hh : HasStrictDerivAt h h' z₀) (hg : HasStrictDerivAt g g' z₀) :
    HasStrictFDerivAt (fun z => h z + star (g z)) (realLinearMap h' (star g')) z₀ := by
  have h1 : HasStrictFDerivAt h (h' • (1 : ℂ →L[ℝ] ℂ)) z₀ := hh.complexToReal_fderiv
  have h2 : HasStrictFDerivAt g (g' • (1 : ℂ →L[ℝ] ℂ)) z₀ := hg.complexToReal_fderiv
  have h2' : HasStrictFDerivAt (fun z => star (g z))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (g' • (1 : ℂ →L[ℝ] ℂ))) z₀ :=
    (Complex.conjCLE.hasStrictFDerivAt).comp z₀ h2
  have hsum := h1.add h2'
  have heq : ((h' • (1 : ℂ →L[ℝ] ℂ)) +
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (g' • (1 : ℂ →L[ℝ] ℂ))) =
      realLinearMap h' (star g') := by
    ext v
    simp [realLinearMap_apply]
  rwa [heq] at hsum

/-- Power-series uniqueness: if `φ` equals `∑' n, c n * z^n` on `unitDisk` with bounded
coefficients `c`, then `taylorCoeff φ n = c n` for all `n`. -/
lemma taylorCoeff_eq_of_hasSum_of_bdd {φ : ℂ → ℂ} {c : ℕ → ℂ} {K : ℝ}
    (hK : ∀ n, ‖c n‖ ≤ K) (hsum : ∀ z ∈ unitDisk, HasSum (fun n => c n * z ^ n) (φ z))
    (n : ℕ) : taylorCoeff φ n = c n := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    apply FormalMultilinearSeries.le_radius_of_bound p K
    intro m
    dsimp only [p]
    rw [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
    exact hK m
  have hp : HasFPowerSeriesOnBall φ p 0 1 :=
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy => by
        have hy' : y ∈ unitDisk := by
          rw [unitDisk, Metric.mem_ball, dist_zero_right]
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at hy
          exact hy
        simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm, zero_add] using
          hsum y hy' }
  have hid := hp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ => (1 : ℂ))
  have hlhs : iteratedDeriv n φ 0 = (iteratedFDeriv ℂ n φ 0) fun _ => 1 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
  have hrhs : (∑ _σ : Equiv.Perm (Fin n), (p n) fun _ => (1 : ℂ)) = (Nat.factorial n : ℂ) * c n := by
    simp [p, Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]
  rw [taylorCoeff, hlhs, hid, hrhs]
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

/-! ## 3. Parameters and Rational Building Blocks -/

def aVal : ℝ := -10 / 11
def bVal : ℝ := 1 / 44
def CStarVal : ℝ := -104181 / 543400
def c0Val : ℝ := 79335 / 86944
def c1Val : ℝ := 295 / 1976
def c2Val : ℝ := -861 / 5434
def cm1Val : ℝ := 79335 / 3825536
def deltaVal : ℝ := c1Val ^ 2 - cm1Val ^ 2
def AVal : ℝ := c1Val * c2Val / deltaVal
def BVal : ℝ := -(cm1Val ^ 2) * bVal / deltaVal
def CVal : ℝ := c1Val * cm1Val * bVal / deltaVal
def DVal : ℝ := -cm1Val * c2Val / deltaVal

lemma deltaVal_pos : 0 < deltaVal := by
  norm_num [deltaVal, c1Val, cm1Val]

lemma c1_sub_cm1_pos : 0 < c1Val - cm1Val := by
  norm_num [c1Val, cm1Val]

lemma c1_add_cm1_pos : 0 < c1Val + cm1Val := by
  norm_num [c1Val, cm1Val]

lemma cm1Val_pos : 0 < cm1Val := by
  norm_num [cm1Val]

def H0 (z : ℂ) : ℂ :=
  -(z / 40) + (CStarVal : ℂ) * (aVal : ℂ) * z / (1 - (aVal : ℂ) * z)

def G0 (z : ℂ) : ℂ :=
  (cm1Val : ℂ) * z / (1 - (bVal : ℂ) * z)

def U (z : ℂ) : ℂ :=
  (c0Val : ℂ) + H0 z + star (G0 z)

def T (w : ℂ) : ℂ :=
  ((c1Val : ℂ) * w - (cm1Val : ℂ) * star w) / (deltaVal : ℂ)

def hFn (z : ℂ) : ℂ :=
  ((c1Val : ℂ) * H0 z - (cm1Val : ℂ) * G0 z) / (deltaVal : ℂ)

def gFn (z : ℂ) : ℂ :=
  ((c1Val : ℂ) * G0 z - (cm1Val : ℂ) * H0 z) / (deltaVal : ℂ)

def fFn (z : ℂ) : ℂ :=
  hFn z + star (gFn z)

lemma fFn_eq_T_U (z : ℂ) : fFn z = T (U z - (c0Val : ℂ)) := by
  simp only [fFn, hFn, gFn, T, U, Complex.star_def, map_add, map_div₀,
    map_sub, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
  ring

lemma one_sub_a_ne_zero {z : ℂ} (hz : ‖z‖ < 11 / 10) : 1 - (aVal : ℂ) * z ≠ 0 := by
  have hn : ‖(aVal : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ha : |aVal| = 10 / 11 := by norm_num [aVal]
    rw [ha]
    linarith
  exact sub_ne_zero.mpr fun h => by linarith [h ▸ norm_one (α := ℂ)]

lemma one_sub_b_ne_zero {z : ℂ} (hz : ‖z‖ < 11 / 10) : 1 - (bVal : ℂ) * z ≠ 0 := by
  have hn : ‖(bVal : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb : |bVal| = 1 / 44 := by norm_num [bVal]
    rw [hb]
    linarith
  exact sub_ne_zero.mpr fun h => by linarith [h ▸ norm_one (α := ℂ)]

lemma one_sub_b_star_ne_zero {z : ℂ} (hz : ‖z‖ < 11 / 10) : 1 - (bVal : ℂ) * star z ≠ 0 := by
  apply one_sub_b_ne_zero
  simpa using hz

lemma H0_differentiableOn : DifferentiableOn ℂ H0 (Metric.ball 0 (11 / 10)) := by
  intro z hz
  have hden : 1 - (aVal : ℂ) * z ≠ 0 := one_sub_a_ne_zero (by simpa [Metric.mem_ball] using hz)
  have h1 : DifferentiableAt ℂ (fun w : ℂ => -(w / 40)) z :=
    (differentiableAt_id.div_const (40 : ℂ)).fun_neg
  have hnum : DifferentiableAt ℂ (fun w : ℂ => (CStarVal : ℂ) * (aVal : ℂ) * w) z :=
    differentiableAt_id.const_mul ((CStarVal : ℂ) * (aVal : ℂ))
  have hdenD : DifferentiableAt ℂ (fun w : ℂ => 1 - (aVal : ℂ) * w) z :=
    (differentiableAt_const _).fun_sub (differentiableAt_id.const_mul (aVal : ℂ))
  exact (h1.fun_add (hnum.fun_div hdenD hden)).differentiableWithinAt

lemma G0_differentiableOn : DifferentiableOn ℂ G0 (Metric.ball 0 (11 / 10)) := by
  intro z hz
  have hden : 1 - (bVal : ℂ) * z ≠ 0 := one_sub_b_ne_zero (by simpa [Metric.mem_ball] using hz)
  have hnum : DifferentiableAt ℂ (fun w : ℂ => (cm1Val : ℂ) * w) z :=
    differentiableAt_id.const_mul (cm1Val : ℂ)
  have hdenD : DifferentiableAt ℂ (fun w : ℂ => 1 - (bVal : ℂ) * w) z :=
    (differentiableAt_const _).fun_sub (differentiableAt_id.const_mul (bVal : ℂ))
  exact (hnum.fun_div hdenD hden).differentiableWithinAt

lemma hFn_analyticOnNhd : AnalyticOnNhd ℂ hFn unitDisk := by
  have hd : DifferentiableOn ℂ hFn (Metric.ball 0 (11 / 10)) :=
    (((H0_differentiableOn.const_mul _).sub (G0_differentiableOn.const_mul _)).div_const _)
  exact (hd.analyticOnNhd Metric.isOpen_ball).mono (Metric.ball_subset_ball (by norm_num))

lemma gFn_analyticOnNhd : AnalyticOnNhd ℂ gFn unitDisk := by
  have hd : DifferentiableOn ℂ gFn (Metric.ball 0 (11 / 10)) :=
    (((G0_differentiableOn.const_mul _).sub (H0_differentiableOn.const_mul _)).div_const _)
  exact (hd.analyticOnNhd Metric.isOpen_ball).mono (Metric.ball_subset_ball (by norm_num))

lemma fFn_harmonic : IsHarmonicOn fFn unitDisk :=
  isHarmonicOn_add_conj Metric.isOpen_ball hFn_analyticOnNhd gFn_analyticOnNhd

/-! ## 4. Boundary Map and Maximum Principle for `U` -/

def Gamma (z : ℂ) : ℂ :=
  z * ((z - (aVal : ℂ)) / (1 - (aVal : ℂ) * z)) * ((1 - (bVal : ℂ) * z) / (z - (bVal : ℂ)))

lemma U_eq_Gamma_on_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : U z = Gamma z := by
  have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hzlt : ‖z‖ < 11 / 10 := by linarith
  have h1a : 1 - (aVal : ℂ) * z ≠ 0 := one_sub_a_ne_zero hzlt
  have hzb : z - (bVal : ℂ) ≠ 0 := by
    intro h
    have hb : z = (bVal : ℂ) := sub_eq_zero.mp h
    have hn : ‖z‖ = |bVal| := by rw [hb, Complex.norm_real, Real.norm_eq_abs]
    norm_num [bVal, hnorm] at hn
  have h1bs : 1 - (bVal : ℂ) * star z ≠ 0 := one_sub_b_star_ne_zero hzlt
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hstarG : star (G0 z) = (cm1Val : ℂ) / (z - (bVal : ℂ)) := by
    have h1bs' : starRingEnd ℂ (1 - (bVal : ℂ) * z) ≠ 0 := by
      simpa [Complex.star_def, map_sub, map_one, map_mul, Complex.conj_ofReal] using h1bs
    simp only [G0, Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal]
    apply (eq_div_iff hzb).mpr
    rw [div_mul_eq_mul_div, div_eq_iff h1bs']
    calc
      (cm1Val : ℂ) * starRingEnd ℂ z * (z - (bVal : ℂ))
        = (cm1Val : ℂ) * (z * star z - (bVal : ℂ) * starRingEnd ℂ z) := by
          rw [Complex.star_def]; ring
      _ = (cm1Val : ℂ) * (1 - (bVal : ℂ) * starRingEnd ℂ z) := by rw [hmul]
      _ = (cm1Val : ℂ) * starRingEnd ℂ (1 - (bVal : ℂ) * z) := by
          simp only [map_sub, map_one, map_mul, Complex.conj_ofReal]
  have hd : (40 : ℂ) * (1 - (aVal : ℂ) * z) * (z - (bVal : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) h1a) hzb
  apply mul_right_cancel₀ hd
  have hH0 : H0 z * ((40 : ℂ) * (1 - (aVal : ℂ) * z)) =
      -z * (1 - (aVal : ℂ) * z) + 40 * (CStarVal : ℂ) * (aVal : ℂ) * z := by
    simp only [H0, add_mul]
    have h40 : -(z / 40) * ((40 : ℂ) * (1 - (aVal : ℂ) * z)) = -z * (1 - (aVal : ℂ) * z) := by
      have : (40 : ℂ) ≠ 0 := by norm_num
      field_simp [this]
    have hfrac : ((CStarVal : ℂ) * (aVal : ℂ) * z / (1 - (aVal : ℂ) * z)) *
        ((40 : ℂ) * (1 - (aVal : ℂ) * z)) = 40 * (CStarVal : ℂ) * (aVal : ℂ) * z := by
      rw [mul_comm (40 : ℂ) (1 - (aVal : ℂ) * z), ← mul_assoc, div_mul_cancel₀ _ h1a]
      ring
    rw [h40, hfrac]
  have hLHS : U z * ((40 : ℂ) * (1 - (aVal : ℂ) * z) * (z - (bVal : ℂ))) =
      ((c0Val : ℂ) * (40 * (1 - (aVal : ℂ) * z)) +
        (-z * (1 - (aVal : ℂ) * z) + 40 * (CStarVal : ℂ) * (aVal : ℂ) * z)) * (z - (bVal : ℂ)) +
      40 * (cm1Val : ℂ) * (1 - (aVal : ℂ) * z) := by
    rw [U, hstarG, add_mul, add_mul, ← mul_assoc (H0 z), hH0]
    have hG : (cm1Val : ℂ) / (z - (bVal : ℂ)) * ((40 : ℂ) * (1 - (aVal : ℂ) * z) * (z - (bVal : ℂ))) =
        40 * (cm1Val : ℂ) * (1 - (aVal : ℂ) * z) := by
      calc
        (cm1Val : ℂ) / (z - (bVal : ℂ)) * ((40 : ℂ) * (1 - (aVal : ℂ) * z) * (z - (bVal : ℂ)))
          = (cm1Val : ℂ) / (z - (bVal : ℂ)) * (z - (bVal : ℂ)) * (40 * (1 - (aVal : ℂ) * z)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hzb]; ring
    rw [hG]; ring
  have hRHS : Gamma z * ((40 : ℂ) * (1 - (aVal : ℂ) * z) * (z - (bVal : ℂ))) =
      40 * z * (z - (aVal : ℂ)) * (1 - (bVal : ℂ) * z) := by
    simp only [Gamma]
    calc
      z * ((z - (aVal : ℂ)) / (1 - (aVal : ℂ) * z)) * ((1 - (bVal : ℂ) * z) / (z - (bVal : ℂ))) *
          ((40 : ℂ) * (1 - (aVal : ℂ) * z) * (z - (bVal : ℂ)))
        = 40 * z * ((z - (aVal : ℂ)) / (1 - (aVal : ℂ) * z) * (1 - (aVal : ℂ) * z)) *
            ((1 - (bVal : ℂ) * z) / (z - (bVal : ℂ)) * (z - (bVal : ℂ))) := by ring
      _ = 40 * z * (z - (aVal : ℂ)) * (1 - (bVal : ℂ) * z) := by
          rw [div_mul_cancel₀ _ h1a, div_mul_cancel₀ _ hzb]
  rw [hLHS, hRHS]
  simp only [aVal, bVal, CStarVal, c0Val, cm1Val]
  push_cast
  ring

lemma norm_sub_ofReal_eq_on_sphere {z : ℂ} (hz : ‖z‖ = 1) (r : ℝ) :
    ‖z - (r : ℂ)‖ = ‖1 - (r : ℂ) * z‖ := by
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have h1 : z - (r : ℂ) = z * (1 - (r : ℂ) * star z) := by
    calc
      z - (r : ℂ) = z * 1 - (r : ℂ) * 1 := by ring
      _ = z * 1 - (r : ℂ) * (z * star z) := by rw [hmul]
      _ = z * (1 - (r : ℂ) * star z) := by ring
  rw [h1, norm_mul, hz, one_mul, ← Complex.norm_conj]
  simp [Complex.conj_ofReal]

lemma norm_Gamma_on_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : ‖Gamma z‖ = 1 := by
  have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hzlt : ‖z‖ < 11 / 10 := by linarith
  have h1a : ‖1 - (aVal : ℂ) * z‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_a_ne_zero hzlt)
  have hzb : ‖z - (bVal : ℂ)‖ ≠ 0 := by
    intro h
    have hb : z = (bVal : ℂ) := sub_eq_zero.mp (norm_eq_zero.mp h)
    have hn : ‖z‖ = |bVal| := by rw [hb, Complex.norm_real, Real.norm_eq_abs]
    norm_num [bVal, hnorm] at hn
  have h1b : ‖1 - (bVal : ℂ) * z‖ ≠ 0 := by
    rwa [← norm_sub_ofReal_eq_on_sphere hnorm bVal]
  simp only [Gamma, norm_mul, norm_div, hnorm, one_mul]
  rw [norm_sub_ofReal_eq_on_sphere hnorm aVal, norm_sub_ofReal_eq_on_sphere hnorm bVal]
  rw [div_self h1a, div_self h1b]; ring

lemma U_one : U 1 = 1 := by
  have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  rw [U_eq_Gamma_on_sphere h1]
  simp only [Gamma, aVal, bVal]
  push_cast
  norm_num

lemma U_neg_one : U (-1) = -1 := by
  have h1 : (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  rw [U_eq_Gamma_on_sphere h1]
  simp only [Gamma, aVal, bVal]
  push_cast
  norm_num

lemma U_zero : U 0 = (c0Val : ℂ) := by
  simp [U, H0, G0]

lemma U_norm_lt_one {z : ℂ} (hz : z ∈ unitDisk) : ‖U z‖ < 1 := by
  let Phi : ℂ → ℂ → ℂ := fun u w => star u * ((c0Val : ℂ) + H0 w) + u * G0 w
  have hPhi_re : ∀ u w, (Phi u w).re = (star u * U w).re := by
    intro u w
    have hconj : (u * G0 w).re = (star u * star (G0 w)).re := by
      have hsc : star u * star (G0 w) = star (u * G0 w) := by
        simp only [star_mul]; ring
      rw [hsc, Complex.star_def, Complex.conj_re]
    simp only [Phi, U, mul_add, Complex.add_re]
    linarith
  have hPhi_diff : ∀ u, DiffContOnCl ℂ (fun w => Complex.exp (Phi u w)) unitDisk := by
    intro u
    have hd : DifferentiableOn ℂ (fun w => Complex.exp (Phi u w)) (Metric.ball 0 (11 / 10)) := by
      intro w hw
      have hH := (H0_differentiableOn w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
      have hG := (G0_differentiableOn w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
      have hP : DifferentiableAt ℂ (Phi u) w :=
        (((differentiableAt_const _).add hH).const_mul _).fun_add (hG.const_mul _)
      exact hP.cexp.differentiableWithinAt
    refine ⟨hd.mono (Metric.ball_subset_ball (by norm_num)), ?_⟩
    rw [unitDisk, closure_ball (0 : ℂ) one_ne_zero]
    exact hd.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))
  have hfrontier : ∀ u : ℂ, ‖u‖ = 1 → ∀ w ∈ frontier unitDisk,
      ‖Complex.exp (Phi u w)‖ ≤ Real.exp 1 := by
    intro u hu w hw
    rw [unitDisk, frontier_ball (0 : ℂ) one_ne_zero] at hw
    rw [Complex.norm_exp, hPhi_re, Real.exp_le_exp]
    calc
      (star u * U w).re ≤ ‖star u * U w‖ := Complex.re_le_norm _
      _ = ‖star u‖ * ‖U w‖ := norm_mul _ _
      _ = 1 := by rw [norm_star, hu, U_eq_Gamma_on_sphere hw, norm_Gamma_on_sphere hw, mul_one]
  have hle_on_closed : ∀ u : ℂ, ‖u‖ = 1 → ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      (star u * U w).re ≤ 1 := by
    intro u hu w hw
    have hcl : w ∈ closure unitDisk := by
      rw [unitDisk, closure_ball (0 : ℂ) one_ne_zero]
      exact hw
    have hbound := Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := unitDisk) Metric.isBounded_ball (hPhi_diff u) (hfrontier u hu) hcl
    rw [Complex.norm_exp, hPhi_re, Real.exp_le_exp] at hbound
    exact hbound
  by_cases hUz : U z = 0
  · simp [hUz]
  let u : ℂ := U z / (‖U z‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hUz)]
  have hre_z : (star u * U z).re = ‖U z‖ := by
    have hcalc : star u * U z = (‖U z‖ : ℂ) := by
      simp only [u, star_div₀, Complex.star_def, Complex.conj_ofReal]
      have hmul : starRingEnd ℂ (U z) * U z = ((‖U z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hn0 : ((‖U z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hUz)
      rw [div_mul_eq_mul_div, hmul]
      field_simp [hn0]
      push_cast; ring
    rw [hcalc, Complex.ofReal_re]
  have hz_le : ‖U z‖ ≤ 1 := by
    rw [← hre_z]
    exact hle_on_closed u hu z (Metric.ball_subset_closedBall hz)
  refine lt_of_le_of_ne hz_le ?_
  intro heq
  have hmax : IsMaxOn (norm ∘ (fun w => Complex.exp (Phi u w))) unitDisk z := by
    intro w hw
    change ‖Complex.exp (Phi u w)‖ ≤ ‖Complex.exp (Phi u z)‖
    rw [Complex.norm_exp, Complex.norm_exp, hPhi_re, hPhi_re, hre_z, heq, Real.exp_le_exp]
    exact hle_on_closed u hu w (Metric.ball_subset_closedBall hw)
  have heq_cl := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball (hPhi_diff u) hz hmax
  have h1cl : (1 : ℂ) ∈ closure unitDisk := by
    rw [unitDisk, closure_ball (0 : ℂ) one_ne_zero]
    simp
  have hm1cl : (-1 : ℂ) ∈ closure unitDisk := by
    rw [unitDisk, closure_ball (0 : ℂ) one_ne_zero]
    simp
  have h1 := heq_cl h1cl
  have hm1 := heq_cl hm1cl
  simp only [Function.comp_apply, Function.const_apply, Complex.norm_exp, hPhi_re,
    Real.exp_eq_exp, U_one, U_neg_one, mul_one, mul_neg, Complex.neg_re, Complex.star_def,
    Complex.conj_re] at h1 hm1
  simp only [Complex.star_def] at hre_z
  rw [hre_z, heq] at h1 hm1
  linarith

/-! ## 5. Bi-Lipschitz Injectivity, Sense-Preserving, and Ellipse Image -/

def WH (z₁ z₂ : ℂ) : ℂ :=
  -(1 / 40 : ℂ) + (CStarVal : ℂ) * (aVal : ℂ) / ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂))

def WG (z₁ z₂ : ℂ) : ℂ :=
  (cm1Val : ℂ) / ((1 - (bVal : ℂ) * star z₁) * (1 - (bVal : ℂ) * star z₂))

def lipLower : ℝ :=
  (CStarVal * aVal / (21 / 11) ^ 2 - 1 / 40) - cm1Val / (43 / 44) ^ 2

lemma lipLower_pos : 0 < lipLower := by
  norm_num [lipLower, CStarVal, aVal, cm1Val]

lemma U_sub_eq {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) 1)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : ℂ) 1) :
    U z₁ - U z₂ = (z₁ - z₂) * WH z₁ z₂ + star (z₁ - z₂) * WG z₁ z₂ := by
  have hlt₁ : ‖z₁‖ < 11 / 10 := lt_of_le_of_lt (by simpa using hz₁) (by norm_num)
  have hlt₂ : ‖z₂‖ < 11 / 10 := lt_of_le_of_lt (by simpa using hz₂) (by norm_num)
  have ha₁ : 1 - (aVal : ℂ) * z₁ ≠ 0 := one_sub_a_ne_zero hlt₁
  have ha₂ : 1 - (aVal : ℂ) * z₂ ≠ 0 := one_sub_a_ne_zero hlt₂
  have hb₁ : 1 - (bVal : ℂ) * star z₁ ≠ 0 := one_sub_b_star_ne_zero hlt₁
  have hb₂ : 1 - (bVal : ℂ) * star z₂ ≠ 0 := one_sub_b_star_ne_zero hlt₂
  have hH_sub : (H0 z₁ - H0 z₂) * ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)) =
      (z₁ - z₂) * WH z₁ z₂ * ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)) := by
    have ha12 : (1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂) ≠ 0 := mul_ne_zero ha₁ ha₂
    simp only [H0, WH]
    have c1 : (CStarVal : ℂ) * (aVal : ℂ) * z₁ / (1 - (aVal : ℂ) * z₁) *
        ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)) =
        (CStarVal : ℂ) * (aVal : ℂ) * z₁ * (1 - (aVal : ℂ) * z₂) := by
      rw [← mul_assoc, div_mul_cancel₀ _ ha₁]
    have c2 : (CStarVal : ℂ) * (aVal : ℂ) * z₂ / (1 - (aVal : ℂ) * z₂) *
        ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)) =
        (CStarVal : ℂ) * (aVal : ℂ) * z₂ * (1 - (aVal : ℂ) * z₁) := by
      rw [mul_comm (1 - (aVal : ℂ) * z₁), ← mul_assoc, div_mul_cancel₀ _ ha₂]
    have c3 : (z₁ - z₂) * ((CStarVal : ℂ) * (aVal : ℂ) /
        ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂))) *
        ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)) =
        (z₁ - z₂) * ((CStarVal : ℂ) * (aVal : ℂ)) := by
      rw [mul_assoc, div_mul_cancel₀ _ ha12]
    calc
      (-(z₁ / 40) + (CStarVal : ℂ) * (aVal : ℂ) * z₁ / (1 - (aVal : ℂ) * z₁) -
          (-(z₂ / 40) + (CStarVal : ℂ) * (aVal : ℂ) * z₂ / (1 - (aVal : ℂ) * z₂))) *
          ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂))
        = (-(z₁ / 40) - -(z₂ / 40)) * ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)) +
            ((CStarVal : ℂ) * (aVal : ℂ) * z₁ / (1 - (aVal : ℂ) * z₁) *
              ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)) -
            (CStarVal : ℂ) * (aVal : ℂ) * z₂ / (1 - (aVal : ℂ) * z₂) *
              ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂))) := by ring
      _ = (-(z₁ / 40) - -(z₂ / 40)) * ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)) +
            ((CStarVal : ℂ) * (aVal : ℂ) * z₁ * (1 - (aVal : ℂ) * z₂) -
            (CStarVal : ℂ) * (aVal : ℂ) * z₂ * (1 - (aVal : ℂ) * z₁)) := by rw [c1, c2]
      _ = (z₁ - z₂) * -(1 / 40 : ℂ) * ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)) +
            (z₁ - z₂) * ((CStarVal : ℂ) * (aVal : ℂ)) := by ring
      _ = (z₁ - z₂) * -(1 / 40 : ℂ) * ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)) +
            (z₁ - z₂) * ((CStarVal : ℂ) * (aVal : ℂ) /
              ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂))) *
              ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)) := by rw [← c3]
      _ = (z₁ - z₂) * (-(1 / 40 : ℂ) + (CStarVal : ℂ) * (aVal : ℂ) /
              ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂))) *
              ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)) := by ring
  have hG_sub : (star (G0 z₁) - star (G0 z₂)) *
      ((1 - (bVal : ℂ) * star z₁) * (1 - (bVal : ℂ) * star z₂)) =
      star (z₁ - z₂) * WG z₁ z₂ *
      ((1 - (bVal : ℂ) * star z₁) * (1 - (bVal : ℂ) * star z₂)) := by
    have hb12 : (1 - (bVal : ℂ) * star z₁) * (1 - (bVal : ℂ) * star z₂) ≠ 0 := mul_ne_zero hb₁ hb₂
    have hs1 : star (G0 z₁) = (cm1Val : ℂ) * star z₁ / (1 - (bVal : ℂ) * star z₁) := by
      simp only [G0, Complex.star_def, map_div₀, map_sub, map_mul, map_one, Complex.conj_ofReal]
    have hs2 : star (G0 z₂) = (cm1Val : ℂ) * star z₂ / (1 - (bVal : ℂ) * star z₂) := by
      simp only [G0, Complex.star_def, map_div₀, map_sub, map_mul, map_one, Complex.conj_ofReal]
    rw [hs1, hs2, sub_mul]
    have d1 : (cm1Val : ℂ) * star z₁ / (1 - (bVal : ℂ) * star z₁) *
        ((1 - (bVal : ℂ) * star z₁) * (1 - (bVal : ℂ) * star z₂)) =
        (cm1Val : ℂ) * star z₁ * (1 - (bVal : ℂ) * star z₂) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hb₁]
    have d2 : (cm1Val : ℂ) * star z₂ / (1 - (bVal : ℂ) * star z₂) *
        ((1 - (bVal : ℂ) * star z₁) * (1 - (bVal : ℂ) * star z₂)) =
        (cm1Val : ℂ) * star z₂ * (1 - (bVal : ℂ) * star z₁) := by
      rw [mul_comm (1 - (bVal : ℂ) * star z₁), ← mul_assoc, div_mul_cancel₀ _ hb₂]
    have d3 : star (z₁ - z₂) * WG z₁ z₂ *
        ((1 - (bVal : ℂ) * star z₁) * (1 - (bVal : ℂ) * star z₂)) =
        star (z₁ - z₂) * (cm1Val : ℂ) := by
      simp only [WG, mul_assoc, div_mul_cancel₀ _ hb12]
    rw [d1, d2, d3, star_sub]
    ring
  have hH : H0 z₁ - H0 z₂ = (z₁ - z₂) * WH z₁ z₂ :=
    mul_right_cancel₀ (mul_ne_zero ha₁ ha₂) hH_sub
  have hG : star (G0 z₁) - star (G0 z₂) = star (z₁ - z₂) * WG z₁ z₂ :=
    mul_right_cancel₀ (mul_ne_zero hb₁ hb₂) hG_sub
  calc
    U z₁ - U z₂ = (H0 z₁ - H0 z₂) + (star (G0 z₁) - star (G0 z₂)) := by simp only [U]; ring
    _ = (z₁ - z₂) * WH z₁ z₂ + star (z₁ - z₂) * WG z₁ z₂ := by rw [hH, hG]

lemma WH_WG_bounds {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) 1)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : ℂ) 1) :
    ((CStarVal * aVal / (21 / 11) ^ 2 - 1 / 40) ≤ ‖WH z₁ z₂‖) ∧
    (‖WG z₁ z₂‖ ≤ cm1Val / (43 / 44) ^ 2) := by
  have hn₁ : ‖z₁‖ ≤ 1 := by simpa using hz₁
  have hn₂ : ‖z₂‖ ≤ 1 := by simpa using hz₂
  have hlt₁ : ‖z₁‖ < 11 / 10 := by linarith
  have hlt₂ : ‖z₂‖ < 11 / 10 := by linarith
  have ha₁ : 1 - (aVal : ℂ) * z₁ ≠ 0 := one_sub_a_ne_zero hlt₁
  have ha₂ : 1 - (aVal : ℂ) * z₂ ≠ 0 := one_sub_a_ne_zero hlt₂
  have h1a_le : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - (aVal : ℂ) * z‖ ≤ 21 / 11 := fun z hz => by
    calc
      ‖1 - (aVal : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(aVal : ℂ) * z‖ := norm_sub_le _ _
      _ = 1 + (10 / 11) * ‖z‖ := by
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have : |aVal| = 10 / 11 := by norm_num [aVal]
        rw [this]
      _ ≤ 21 / 11 := by linarith
  have h1a_prod_le : ‖(1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)‖ ≤ (21 / 11) ^ 2 := by
    rw [norm_mul, sq]
    exact mul_le_mul (h1a_le z₁ hn₁) (h1a_le z₂ hn₂) (norm_nonneg _) (by norm_num)
  have h1a_prod_pos : 0 < ‖(1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)‖ :=
    norm_pos_iff.mpr (mul_ne_zero ha₁ ha₂)
  have hCa_pos : 0 ≤ CStarVal * aVal := by norm_num [CStarVal, aVal]
  have hfrac_ge : CStarVal * aVal / (21 / 11) ^ 2 ≤
      ‖(CStarVal : ℂ) * (aVal : ℂ) / ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂))‖ := by
    rw [norm_div, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hCa_pos]
    exact div_le_div_of_nonneg_left hCa_pos h1a_prod_pos h1a_prod_le
  have hWH : CStarVal * aVal / (21 / 11) ^ 2 - 1 / 40 ≤ ‖WH z₁ z₂‖ := by
    have heq : WH z₁ z₂ =
        (CStarVal : ℂ) * (aVal : ℂ) / ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)) -
          (1 / 40 : ℂ) := by
      simp only [WH]; ring
    rw [heq]
    have hrev := norm_sub_norm_le
      ((CStarVal : ℂ) * (aVal : ℂ) / ((1 - (aVal : ℂ) * z₁) * (1 - (aVal : ℂ) * z₂)))
      (1 / 40 : ℂ)
    have h40 : ‖(1 / 40 : ℂ)‖ = 1 / 40 := by
      have : (1 / 40 : ℂ) = ((1 / 40 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h1b_ge : ∀ z : ℂ, ‖z‖ ≤ 1 → 43 / 44 ≤ ‖1 - (bVal : ℂ) * star z‖ := fun z hz => by
    have hrev := norm_sub_norm_le (1 : ℂ) ((bVal : ℂ) * star z)
    have hbs : ‖(bVal : ℂ) * star z‖ ≤ 1 / 44 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
      have : |bVal| = 1 / 44 := by norm_num [bVal]
      rw [this]
      linarith
    rw [norm_one] at hrev
    linarith
  have h1b_prod_ge : (43 / 44) ^ 2 ≤ ‖(1 - (bVal : ℂ) * star z₁) * (1 - (bVal : ℂ) * star z₂)‖ := by
    rw [norm_mul, sq]
    exact mul_le_mul (h1b_ge z₁ hn₁) (h1b_ge z₂ hn₂) (by norm_num) (norm_nonneg _)
  have hWG : ‖WG z₁ z₂‖ ≤ cm1Val / (43 / 44) ^ 2 := by
    rw [WG, norm_div, Complex.norm_real, Real.norm_of_nonneg cm1Val_pos.le]
    exact div_le_div_of_nonneg_left cm1Val_pos.le (by norm_num) h1b_prod_ge
  exact ⟨hWH, hWG⟩

lemma U_biLipschitz {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) 1)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : ℂ) 1) :
    lipLower * ‖z₁ - z₂‖ ≤ ‖U z₁ - U z₂‖ := by
  rw [U_sub_eq hz₁ hz₂]
  have ⟨hWH, hWG⟩ := WH_WG_bounds hz₁ hz₂
  have hsub : ‖(z₁ - z₂) * WH z₁ z₂‖ - ‖star (z₁ - z₂) * WG z₁ z₂‖ ≤
      ‖(z₁ - z₂) * WH z₁ z₂ + star (z₁ - z₂) * WG z₁ z₂‖ := by
    simpa [sub_neg_eq_add] using
      norm_sub_norm_le ((z₁ - z₂) * WH z₁ z₂) (-(star (z₁ - z₂) * WG z₁ z₂))
  rw [norm_mul, norm_mul, norm_star] at hsub
  have hn : 0 ≤ ‖z₁ - z₂‖ := norm_nonneg _
  calc
    lipLower * ‖z₁ - z₂‖ = ((CStarVal * aVal / (21 / 11) ^ 2 - 1 / 40) - cm1Val / (43 / 44) ^ 2) * ‖z₁ - z₂‖ := rfl
    _ ≤ (‖WH z₁ z₂‖ - ‖WG z₁ z₂‖) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right (by linarith) hn
    _ = ‖z₁ - z₂‖ * ‖WH z₁ z₂‖ - ‖z₁ - z₂‖ * ‖WG z₁ z₂‖ := by ring
    _ ≤ ‖(z₁ - z₂) * WH z₁ z₂ + star (z₁ - z₂) * WG z₁ z₂‖ := hsub

lemma U_injOn_closedBall : Set.InjOn U (Metric.closedBall 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hle := U_biLipschitz hz₁ hz₂
  rw [hEq, sub_self, norm_zero] at hle
  have hnorm0 : ‖z₁ - z₂‖ ≤ 0 := nonpos_of_mul_nonpos_right hle lipLower_pos
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _)))

lemma H0_hasStrictDerivAt {z₀ : ℂ} (hz₀ : ‖z₀‖ < 11 / 10) :
    HasStrictDerivAt H0 (WH z₀ z₀) z₀ := by
  have hden : 1 - (aVal : ℂ) * z₀ ≠ 0 := one_sub_a_ne_zero hz₀
  have h1 : HasStrictDerivAt (fun z : ℂ => -(z / 40)) (-(1 / 40 : ℂ)) z₀ := by
    have h := ((hasStrictDerivAt_id z₀).div_const (40 : ℂ)).fun_neg
    refine h.congr_deriv ?_
    ring
  have hnum : HasStrictDerivAt (fun z : ℂ => (CStarVal : ℂ) * (aVal : ℂ) * z)
      ((CStarVal : ℂ) * (aVal : ℂ)) z₀ := by
    simpa [mul_one] using (hasStrictDerivAt_id z₀).const_mul ((CStarVal : ℂ) * (aVal : ℂ))
  have hdenD : HasStrictDerivAt (fun z : ℂ => 1 - (aVal : ℂ) * z) (-(aVal : ℂ)) z₀ := by
    have h := (hasStrictDerivAt_const z₀ (1 : ℂ)).fun_sub ((hasStrictDerivAt_id z₀).const_mul (aVal : ℂ))
    refine h.congr_deriv ?_
    ring
  have hsum := h1.fun_add (hnum.fun_div hdenD hden)
  refine hsum.congr_deriv ?_
  simp only [WH]
  field_simp [hden]
  ring

lemma G0_hasStrictDerivAt {z₀ : ℂ} (hz₀ : ‖z₀‖ < 11 / 10) :
    HasStrictDerivAt G0 ((cm1Val : ℂ) / (1 - (bVal : ℂ) * z₀) ^ 2) z₀ := by
  have hden : 1 - (bVal : ℂ) * z₀ ≠ 0 := one_sub_b_ne_zero hz₀
  have hnum : HasStrictDerivAt (fun z : ℂ => (cm1Val : ℂ) * z) (cm1Val : ℂ) z₀ := by
    simpa [mul_one] using (hasStrictDerivAt_id z₀).const_mul (cm1Val : ℂ)
  have hdenD : HasStrictDerivAt (fun z : ℂ => 1 - (bVal : ℂ) * z) (-(bVal : ℂ)) z₀ := by
    have h := (hasStrictDerivAt_const z₀ (1 : ℂ)).fun_sub ((hasStrictDerivAt_id z₀).const_mul (bVal : ℂ))
    refine h.congr_deriv ?_
    ring
  have hq := hnum.fun_div hdenD hden
  refine hq.congr_deriv ?_
  field_simp [hden]
  ring

lemma U_hasStrictFDerivAt {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.closedBall (0 : ℂ) 1) :
    HasStrictFDerivAt U (realLinearMap (WH z₀ z₀) (WG z₀ z₀)) z₀ := by
  have hlt : ‖z₀‖ < 11 / 10 := lt_of_le_of_lt (by simpa using hz₀) (by norm_num)
  have hH := H0_hasStrictDerivAt hlt
  have hG := G0_hasStrictDerivAt hlt
  have hsum := (hasStrictFDerivAt_add_conj hH hG).const_add (c0Val : ℂ)
  have hfn : (fun z => (c0Val : ℂ) + (H0 z + star (G0 z))) = U := by
    ext z; simp [U, add_assoc]
  have hderiv : star ((cm1Val : ℂ) / (1 - (bVal : ℂ) * z₀) ^ 2) = WG z₀ z₀ := by
    simp only [WG, Complex.star_def, map_div₀, map_sub, map_mul, map_one,
      Complex.conj_ofReal, sq]
  rw [hfn, hderiv] at hsum
  exact hsum

lemma WG_lt_WH_on_closedBall {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖WG z₀ z₀‖ < ‖WH z₀ z₀‖ := by
  have ⟨hWH, hWG⟩ := WH_WG_bounds hz₀ hz₀
  have hpos : 0 < (CStarVal * aVal / (21 / 11) ^ 2 - 1 / 40) - cm1Val / (43 / 44) ^ 2 :=
    lipLower_pos
  linarith

lemma U_image_unitDisk : U '' unitDisk = unitDisk := by
  have hsub : U '' unitDisk ⊆ unitDisk := by
    rintro w ⟨z, hz, rfl⟩
    simpa [unitDisk, Metric.mem_ball] using U_norm_lt_one hz
  have hopen : IsOpen (U '' unitDisk) := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨z₀, hz₀, rfl⟩
    have hz₀cl : z₀ ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz₀
    let L : ℂ ≃L[ℝ] ℂ := realLinearEquiv (WH z₀ z₀) (WG z₀ z₀) (WG_lt_WH_on_closedBall hz₀cl)
    have hfd : HasStrictFDerivAt U (L : ℂ →L[ℝ] ℂ) z₀ := by
      simpa [L, realLinearEquiv_toContinuousLinearMap] using U_hasStrictFDerivAt hz₀cl
    have hmap : Filter.map U (𝓝 z₀) = 𝓝 (U z₀) := hfd.map_nhds_eq_of_equiv
    rw [← hmap]
    exact Filter.image_mem_map (Metric.isOpen_ball.mem_nhds hz₀)
  have hclosed_img : IsClosed (U '' Metric.closedBall 0 1) := by
    have hcont : ContinuousOn U (Metric.closedBall 0 1) := by
      intro z hz
      exact (U_hasStrictFDerivAt hz).continuousAt.continuousWithinAt
    exact ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hcont).isClosed
  have hcov : unitDisk ⊆ (U '' unitDisk) ∪ (unitDisk ∩ (U '' Metric.closedBall 0 1)ᶜ) := by
    intro w hw
    by_cases hmem : w ∈ U '' Metric.closedBall 0 1
    · left
      rcases hmem with ⟨z, hzcl, rfl⟩
      refine ⟨z, ?_, rfl⟩
      rw [unitDisk, Metric.mem_ball, dist_zero_right]
      have hle : ‖z‖ ≤ 1 := by simpa using hzcl
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hs : z ∈ Metric.sphere (0 : ℂ) 1 := by simpa [Metric.mem_sphere] using heq
      have hnw : ‖U z‖ = 1 := by rw [U_eq_Gamma_on_sphere hs, norm_Gamma_on_sphere hs]
      have hlt : ‖U z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hw
      linarith
    · right
      exact ⟨hw, hmem⟩
  have hdisj : Disjoint (U '' unitDisk) (unitDisk ∩ (U '' Metric.closedBall 0 1)ᶜ) := by
    rw [Set.disjoint_left]
    rintro w ⟨z, hz, rfl⟩ ⟨_, hc⟩
    exact hc ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hne : (unitDisk ∩ (U '' unitDisk)).Nonempty := by
    refine ⟨U 0, hsub ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩,
      ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩⟩
  have hsup : unitDisk ⊆ U '' unitDisk :=
    (convex_ball (0 : ℂ) 1).isPreconnected.subset_left_of_subset_union
      hopen (Metric.isOpen_ball.inter hclosed_img.isOpen_compl) hdisj hcov hne
  exact Set.Subset.antisymm hsub hsup

lemma T_coords (w : ℂ) :
    (T w).re = w.re / (c1Val + cm1Val) ∧ (T w).im = w.im / (c1Val - cm1Val) := by
  have hd : deltaVal = (c1Val + cm1Val) * (c1Val - cm1Val) := by
    simp only [deltaVal]; ring
  have h1 : c1Val + cm1Val ≠ 0 := c1_add_cm1_pos.ne'
  have h2 : c1Val - cm1Val ≠ 0 := c1_sub_cm1_pos.ne'
  simp only [T, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero]
  constructor
  · rw [hd]; field_simp [h1, h2]
  · rw [hd]; field_simp [h1, h2]; ring

lemma T_injective : Function.Injective T := by
  intro w₁ w₂ h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [(T_coords w₁).1, (T_coords w₂).1] at hr
  rw [(T_coords w₁).2, (T_coords w₂).2] at hi
  apply Complex.ext
  · exact (div_left_inj' c1_add_cm1_pos.ne').mp hr
  · exact (div_left_inj' c1_sub_cm1_pos.ne').mp hi

lemma fFn_image_ellipse :
    fFn '' unitDisk =
      {w : ℂ | (w.re - (-c0Val / (c1Val + cm1Val))) ^ 2 / (1 / (c1Val + cm1Val)) ^ 2 +
        w.im ^ 2 / (1 / (c1Val - cm1Val)) ^ 2 < 1} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hUz : U z ∈ unitDisk := by rw [← U_image_unitDisk]; exact ⟨z, hz, rfl⟩
    have hn : (U z).re ^ 2 + (U z).im ^ 2 < 1 := by
      rw [unitDisk, Metric.mem_ball, dist_zero_right] at hUz
      have hsq : ‖U z‖ ^ 2 < 1 := by nlinarith [norm_nonneg (U z)]
      rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hsq
    rw [fFn_eq_T_U]
    have hre := (T_coords (U z - (c0Val : ℂ))).1
    have him := (T_coords (U z - (c0Val : ℂ))).2
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hre him
    have h1 : c1Val + cm1Val ≠ 0 := c1_add_cm1_pos.ne'
    have h2 : c1Val - cm1Val ≠ 0 := c1_sub_cm1_pos.ne'
    have hrx : (T (U z - (c0Val : ℂ))).re - (-c0Val / (c1Val + cm1Val)) =
        (U z).re / (c1Val + cm1Val) := by
      rw [hre]; field_simp [h1]; ring
    show ((T (U z - (c0Val : ℂ))).re - (-c0Val / (c1Val + cm1Val))) ^ 2 / (1 / (c1Val + cm1Val)) ^ 2 +
        (T (U z - (c0Val : ℂ))).im ^ 2 / (1 / (c1Val - cm1Val)) ^ 2 < 1
    rw [hrx, him]
    have hrx' : ((U z).re / (c1Val + cm1Val)) ^ 2 / (1 / (c1Val + cm1Val)) ^ 2 = (U z).re ^ 2 := by
      field_simp [h1]
    have hry' : ((U z).im / (c1Val - cm1Val)) ^ 2 / (1 / (c1Val - cm1Val)) ^ 2 = (U z).im ^ 2 := by
      field_simp [h2]
    rw [hrx', hry']
    exact hn
  · intro hw
    change (w.re - (-c0Val / (c1Val + cm1Val))) ^ 2 / (1 / (c1Val + cm1Val)) ^ 2 +
      w.im ^ 2 / (1 / (c1Val - cm1Val)) ^ 2 < 1 at hw
    let u₀ : ℂ := ⟨(w.re - (-c0Val / (c1Val + cm1Val))) * (c1Val + cm1Val),
      w.im * (c1Val - cm1Val)⟩
    have hu₀ : u₀ ∈ unitDisk := by
      rw [unitDisk, Metric.mem_ball, dist_zero_right]
      have hsq : u₀.re ^ 2 + u₀.im ^ 2 < 1 := by
        have h1 : c1Val + cm1Val ≠ 0 := c1_add_cm1_pos.ne'
        have h2 : c1Val - cm1Val ≠ 0 := c1_sub_cm1_pos.ne'
        have eq1 : u₀.re ^ 2 = (w.re - (-c0Val / (c1Val + cm1Val))) ^ 2 / (1 / (c1Val + cm1Val)) ^ 2 := by
          simp only [u₀]; field_simp [h1]
        have eq2 : u₀.im ^ 2 = w.im ^ 2 / (1 / (c1Val - cm1Val)) ^ 2 := by
          simp only [u₀]; field_simp [h2]
        rw [eq1, eq2]
        exact hw
      have hnorm : ‖u₀‖ ^ 2 < 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
        exact hsq
      nlinarith [norm_nonneg u₀]
    rw [← U_image_unitDisk] at hu₀
    rcases hu₀ with ⟨z, hz, hUz⟩
    refine ⟨z, hz, ?_⟩
    rw [fFn_eq_T_U, hUz]
    apply Complex.ext
    · rw [(T_coords _).1]
      simp only [Complex.sub_re, Complex.ofReal_re, u₀]
      have h1 : c1Val + cm1Val ≠ 0 := c1_add_cm1_pos.ne'
      field_simp [h1]; ring
    · rw [(T_coords _).2]
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, u₀]
      have h2 : c1Val - cm1Val ≠ 0 := c1_sub_cm1_pos.ne'
      field_simp [h2]

lemma fFn_inKH0 : InKH0 fFn hFn gFn ∧ BoundedImage fFn := by
  have hUnivalent : Set.InjOn fFn unitDisk := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [fFn_eq_T_U, fFn_eq_T_U] at hEq
    have hU := sub_left_inj.mp (T_injective hEq)
    exact U_injOn_closedBall (Metric.ball_subset_closedBall hz₁) (Metric.ball_subset_closedBall hz₂) hU
  have hImageT : fFn '' unitDisk = (fun w : ℂ => T (w - (c0Val : ℂ))) '' unitDisk := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨U z, ?_, (fFn_eq_T_U z).symm⟩
      rw [← U_image_unitDisk]
      exact ⟨z, hz, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rw [← U_image_unitDisk] at hu
      rcases hu with ⟨z, hz, rfl⟩
      exact ⟨z, hz, fFn_eq_T_U z⟩
  let Taff : ℂ →ᵃ[ℝ] ℂ :=
    { toFun := fun w => T (w - (c0Val : ℂ))
      linear :=
        { toFun := T
          map_add' := fun x y => by simp only [T, star_add]; ring
          map_smul' := fun r x => by
            simp only [T, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal,
              RingHom.id_apply]
            ring }
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, T, LinearMap.coe_mk, AddHom.coe_mk, star_sub, star_add]
        ring }
  have hConvex : Convex ℝ (fFn '' unitDisk) := by
    rw [hImageT]
    exact (convex_ball (0 : ℂ) 1).affine_image Taff
  have hBounded : BoundedImage fFn := by
    rw [BoundedImage, isBounded_iff_forall_norm_le]
    refine ⟨(c1Val + cm1Val) / deltaVal * (1 + |c0Val|), ?_⟩
    rintro w ⟨z, hz, rfl⟩
    rw [fFn_eq_T_U]
    have hUle : ‖U z‖ ≤ 1 := (U_norm_lt_one hz).le
    have hsub : ‖U z - (c0Val : ℂ)‖ ≤ 1 + |c0Val| := by
      calc
        ‖U z - (c0Val : ℂ)‖ ≤ ‖U z‖ + ‖(c0Val : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + |c0Val| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    calc
      ‖T (U z - (c0Val : ℂ))‖
        = ‖(c1Val : ℂ) * (U z - (c0Val : ℂ)) - (cm1Val : ℂ) * star (U z - (c0Val : ℂ))‖ /
            ‖(deltaVal : ℂ)‖ := by rw [T, norm_div]
      _ ≤ (‖(c1Val : ℂ) * (U z - (c0Val : ℂ))‖ +
            ‖(cm1Val : ℂ) * star (U z - (c0Val : ℂ))‖) / deltaVal := by
          rw [Complex.norm_real, Real.norm_of_nonneg deltaVal_pos.le]
          exact div_le_div_of_nonneg_right (norm_sub_le _ _) deltaVal_pos.le
      _ = (c1Val + cm1Val) / deltaVal * ‖U z - (c0Val : ℂ)‖ := by
          have hc1p : 0 ≤ c1Val := by norm_num [c1Val]
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hc1p, Real.norm_of_nonneg cm1Val_pos.le]
          ring
      _ ≤ (c1Val + cm1Val) / deltaVal * (1 + |c0Val|) := by
          apply mul_le_mul_of_nonneg_left hsub
          positivity [deltaVal_pos, c1_add_cm1_pos]
  have hDerivs : ∀ z ∈ unitDisk,
      HasStrictDerivAt hFn (((c1Val : ℂ) * WH z z - (cm1Val : ℂ) * ((cm1Val : ℂ) / (1 - (bVal : ℂ) * z) ^ 2)) / (deltaVal : ℂ)) z ∧
      HasStrictDerivAt gFn (((c1Val : ℂ) * ((cm1Val : ℂ) / (1 - (bVal : ℂ) * z) ^ 2) - (cm1Val : ℂ) * WH z z) / (deltaVal : ℂ)) z := by
    intro z hz
    have hlt : ‖z‖ < 11 / 10 := lt_of_lt_of_le (by simpa [unitDisk, Metric.mem_ball] using hz) (by norm_num)
    have hH := H0_hasStrictDerivAt hlt
    have hG := G0_hasStrictDerivAt hlt
    exact ⟨((hH.const_mul _).fun_sub (hG.const_mul _)).div_const _,
      ((hG.const_mul _).fun_sub (hH.const_mul _)).div_const _⟩
  have hSense : ∀ z ∈ unitDisk, 0 < jacobian hFn gFn z := by
    intro z hz
    obtain ⟨hh, hg⟩ := hDerivs z hz
    rw [jacobian, hh.hasDerivAt.deriv, hg.hasDerivAt.deriv]
    let u := WH z z
    let v := (cm1Val : ℂ) / (1 - (bVal : ℂ) * z) ^ 2
    have hdiff : ‖((c1Val : ℂ) * u - (cm1Val : ℂ) * v) / (deltaVal : ℂ)‖ ^ 2 -
        ‖((c1Val : ℂ) * v - (cm1Val : ℂ) * u) / (deltaVal : ℂ)‖ ^ 2 =
        (‖u‖ ^ 2 - ‖v‖ ^ 2) / deltaVal := by
      have hd0 : deltaVal ≠ 0 := deltaVal_pos.ne'
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg deltaVal_pos.le,
        div_pow, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq u, ← Complex.normSq_eq_norm_sq v]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      have hd_eq : deltaVal ^ 2 = deltaVal * (c1Val ^ 2 - cm1Val ^ 2) := by
        simp only [deltaVal]; ring
      have hcd : c1Val ^ 2 - cm1Val ^ 2 ≠ 0 := deltaVal_pos.ne'
      rw [← sub_div, hd_eq, div_eq_div_iff (mul_ne_zero hd0 hcd) hd0]
      ring
    rw [hdiff]
    have hv_eq : ‖v‖ = ‖WG z z‖ := by
      have : v = star (WG z z) := by
        simp only [WG, v, Complex.star_def, map_div₀, map_sub, map_mul, map_one,
          Complex.conj_ofReal, starRingEnd_self_apply, sq]
      rw [this, norm_star]
    have hlt_norm : ‖v‖ < ‖u‖ := by
      rw [hv_eq]
      exact WG_lt_WH_on_closedBall (Metric.ball_subset_closedBall hz)
    have hsq : 0 < ‖u‖ ^ 2 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    exact div_pos hsq deltaVal_pos
  have hDet : ∀ z ∈ unitDisk, 0 < LinearMap.det (fderiv ℝ fFn z : ℂ →ₗ[ℝ] ℂ) := by
    intro z hz
    obtain ⟨hh, hg⟩ := hDerivs z hz
    have hf : HasStrictFDerivAt fFn _ z := hasStrictFDerivAt_add_conj hh hg
    have hf_eq : fderiv ℝ fFn z = realLinearMap (deriv hFn z) (star (deriv gFn z)) := by
      rw [hf.hasFDerivAt.fderiv, hh.hasDerivAt.deriv, hg.hasDerivAt.deriv]
    rw [hf_eq, det_realLinearMap, norm_star]
    exact hSense z hz
  have hh0 : hFn 0 = 0 := by simp [hFn, H0, G0]
  have hg0 : gFn 0 = 0 := by simp [gFn, H0, G0]
  have hf0 : fFn 0 = 0 := by simp [fFn, hh0, hg0]
  have h0m : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hh_d0 : deriv hFn 0 = 1 := by
    rw [(hDerivs 0 h0m).1.hasDerivAt.deriv]
    simp only [WH, mul_zero, sub_zero, mul_one, one_pow, div_one, deltaVal, c1Val, cm1Val,
      CStarVal, aVal]
    push_cast
    norm_num
  have hg_d0 : deriv gFn 0 = 0 := by
    rw [(hDerivs 0 h0m).2.hasDerivAt.deriv]
    simp only [WH, mul_zero, sub_zero, mul_one, one_pow, div_one, deltaVal, c1Val, cm1Val,
      CStarVal, aVal]
    push_cast
    norm_num
  exact ⟨{
    decomp := fun _ _ => rfl
    h_analytic := hFn_analyticOnNhd
    g_analytic := gFn_analyticOnNhd
    harmonic := fFn_harmonic
    h_zero := hh0
    g_zero := hg0
    f_zero := hf0
    h_deriv_zero := hh_d0
    sense_preserving := hSense
    real_det_pos := hDet
    univalent := hUnivalent
    convex_image := hConvex
    g_deriv_zero := hg_d0 }, hBounded⟩

/-! ## 6. Taylor Coefficients and Closed Forms for the Self-Convolution -/

def MSeq : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n + 2 => (AVal : ℂ) * (aVal : ℂ) ^ n + (BVal : ℂ) * (bVal : ℂ) ^ n

def NSeq : ℕ → ℂ
  | 0 => 0
  | 1 => 0
  | n + 2 => (DVal : ℂ) * (aVal : ℂ) ^ n + (CVal : ℂ) * (bVal : ℂ) ^ n

def twoTailCoeff (α₁ α₂ r₁ r₂ c₀ c₁ : ℂ) : ℕ → ℂ
  | 0 => c₀
  | 1 => c₁
  | k + 2 => α₁ * r₁ ^ k + α₂ * r₂ ^ k

def threeTailCoeff (α₁ α₂ α₃ r₁ r₂ r₃ c₁ : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => c₁
  | k + 2 => α₁ * r₁ ^ k + α₂ * r₂ ^ k + α₃ * r₃ ^ k

lemma hFn_eq_series_closed {z : ℂ} (hz : z ∈ unitDisk) :
    hFn z = z + (AVal : ℂ) * z ^ 2 / (1 - (aVal : ℂ) * z) +
      (BVal : ℂ) * z ^ 2 / (1 - (bVal : ℂ) * z) := by
  have hlt : ‖z‖ < 11 / 10 := lt_of_lt_of_le (by simpa [unitDisk, Metric.mem_ball] using hz) (by norm_num)
  have ha : 1 - (aVal : ℂ) * z ≠ 0 := one_sub_a_ne_zero hlt
  have hb : 1 - (bVal : ℂ) * z ≠ 0 := one_sub_b_ne_zero hlt
  have hd0 : (deltaVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr deltaVal_pos.ne'
  have hden : (40 : ℂ) * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd0) ha) hb
  apply mul_right_cancel₀ hden
  have hH0 : H0 z * ((40 : ℂ) * (1 - (aVal : ℂ) * z)) =
      -z * (1 - (aVal : ℂ) * z) + 40 * (CStarVal : ℂ) * (aVal : ℂ) * z := by
    simp only [H0, add_mul]
    have h40 : -(z / 40) * ((40 : ℂ) * (1 - (aVal : ℂ) * z)) = -z * (1 - (aVal : ℂ) * z) := by
      have : (40 : ℂ) ≠ 0 := by norm_num
      field_simp [this]
    have hfrac : ((CStarVal : ℂ) * (aVal : ℂ) * z / (1 - (aVal : ℂ) * z)) *
        ((40 : ℂ) * (1 - (aVal : ℂ) * z)) = 40 * (CStarVal : ℂ) * (aVal : ℂ) * z := by
      rw [mul_comm (40 : ℂ) (1 - (aVal : ℂ) * z), ← mul_assoc, div_mul_cancel₀ _ ha]
      ring
    rw [h40, hfrac]
  have hG0 : G0 z * (1 - (bVal : ℂ) * z) = (cm1Val : ℂ) * z := by
    simp only [G0]; exact div_mul_cancel₀ _ hb
  have hLHS : hFn z * ((40 : ℂ) * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z)) =
      ((c1Val : ℂ) * (-z * (1 - (aVal : ℂ) * z) + 40 * (CStarVal : ℂ) * (aVal : ℂ) * z) *
        (1 - (bVal : ℂ) * z)) -
      (40 : ℂ) * (cm1Val : ℂ) * ((cm1Val : ℂ) * z) * (1 - (aVal : ℂ) * z) := by
    simp only [hFn]
    calc
      ((c1Val : ℂ) * H0 z - (cm1Val : ℂ) * G0 z) / (deltaVal : ℂ) *
          ((40 : ℂ) * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z))
        = ((c1Val : ℂ) * H0 z - (cm1Val : ℂ) * G0 z) / (deltaVal : ℂ) * (deltaVal : ℂ) *
            ((40 : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z)) := by ring
      _ = ((c1Val : ℂ) * H0 z - (cm1Val : ℂ) * G0 z) *
            ((40 : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z)) := by
          rw [div_mul_cancel₀ _ hd0]
      _ = (c1Val : ℂ) * (H0 z * ((40 : ℂ) * (1 - (aVal : ℂ) * z))) * (1 - (bVal : ℂ) * z) -
          (40 : ℂ) * (cm1Val : ℂ) * (G0 z * (1 - (bVal : ℂ) * z)) * (1 - (aVal : ℂ) * z) := by ring
      _ = _ := by rw [hH0, hG0]
  have hRHS : (z + (AVal : ℂ) * z ^ 2 / (1 - (aVal : ℂ) * z) +
        (BVal : ℂ) * z ^ 2 / (1 - (bVal : ℂ) * z)) *
        ((40 : ℂ) * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z)) =
      40 * (deltaVal : ℂ) * (z * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z) +
        (AVal : ℂ) * z ^ 2 * (1 - (bVal : ℂ) * z) +
        (BVal : ℂ) * z ^ 2 * (1 - (aVal : ℂ) * z)) := by
    have t1 : (AVal : ℂ) * z ^ 2 / (1 - (aVal : ℂ) * z) *
        ((40 : ℂ) * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z)) =
        40 * (deltaVal : ℂ) * ((AVal : ℂ) * z ^ 2 * (1 - (bVal : ℂ) * z)) := by
      calc
        _ = (AVal : ℂ) * z ^ 2 / (1 - (aVal : ℂ) * z) * (1 - (aVal : ℂ) * z) *
              (40 * (deltaVal : ℂ) * (1 - (bVal : ℂ) * z)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ ha]; ring
    have t2 : (BVal : ℂ) * z ^ 2 / (1 - (bVal : ℂ) * z) *
        ((40 : ℂ) * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z)) =
        40 * (deltaVal : ℂ) * ((BVal : ℂ) * z ^ 2 * (1 - (aVal : ℂ) * z)) := by
      calc
        _ = (BVal : ℂ) * z ^ 2 / (1 - (bVal : ℂ) * z) * (1 - (bVal : ℂ) * z) *
              (40 * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hb]; ring
    rw [add_mul, add_mul, t1, t2]
    ring
  rw [hLHS, hRHS]
  simp only [AVal, BVal, CStarVal, aVal, bVal, c1Val, c2Val, cm1Val, deltaVal]
  push_cast
  ring

lemma gFn_eq_series_closed {z : ℂ} (hz : z ∈ unitDisk) :
    gFn z = (DVal : ℂ) * z ^ 2 / (1 - (aVal : ℂ) * z) +
      (CVal : ℂ) * z ^ 2 / (1 - (bVal : ℂ) * z) := by
  have hlt : ‖z‖ < 11 / 10 := lt_of_lt_of_le (by simpa [unitDisk, Metric.mem_ball] using hz) (by norm_num)
  have ha : 1 - (aVal : ℂ) * z ≠ 0 := one_sub_a_ne_zero hlt
  have hb : 1 - (bVal : ℂ) * z ≠ 0 := one_sub_b_ne_zero hlt
  have hd0 : (deltaVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr deltaVal_pos.ne'
  have hden : (40 : ℂ) * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd0) ha) hb
  apply mul_right_cancel₀ hden
  have hH0 : H0 z * ((40 : ℂ) * (1 - (aVal : ℂ) * z)) =
      -z * (1 - (aVal : ℂ) * z) + 40 * (CStarVal : ℂ) * (aVal : ℂ) * z := by
    simp only [H0, add_mul]
    have h40 : -(z / 40) * ((40 : ℂ) * (1 - (aVal : ℂ) * z)) = -z * (1 - (aVal : ℂ) * z) := by
      have : (40 : ℂ) ≠ 0 := by norm_num
      field_simp [this]
    have hfrac : ((CStarVal : ℂ) * (aVal : ℂ) * z / (1 - (aVal : ℂ) * z)) *
        ((40 : ℂ) * (1 - (aVal : ℂ) * z)) = 40 * (CStarVal : ℂ) * (aVal : ℂ) * z := by
      rw [mul_comm (40 : ℂ) (1 - (aVal : ℂ) * z), ← mul_assoc, div_mul_cancel₀ _ ha]
      ring
    rw [h40, hfrac]
  have hG0 : G0 z * (1 - (bVal : ℂ) * z) = (cm1Val : ℂ) * z := by
    simp only [G0]; exact div_mul_cancel₀ _ hb
  have hLHS : gFn z * ((40 : ℂ) * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z)) =
      (40 : ℂ) * (c1Val : ℂ) * ((cm1Val : ℂ) * z) * (1 - (aVal : ℂ) * z) -
      (cm1Val : ℂ) * (-z * (1 - (aVal : ℂ) * z) + 40 * (CStarVal : ℂ) * (aVal : ℂ) * z) *
        (1 - (bVal : ℂ) * z) := by
    simp only [gFn]
    calc
      ((c1Val : ℂ) * G0 z - (cm1Val : ℂ) * H0 z) / (deltaVal : ℂ) *
          ((40 : ℂ) * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z))
        = ((c1Val : ℂ) * G0 z - (cm1Val : ℂ) * H0 z) / (deltaVal : ℂ) * (deltaVal : ℂ) *
            ((40 : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z)) := by ring
      _ = ((c1Val : ℂ) * G0 z - (cm1Val : ℂ) * H0 z) *
            ((40 : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z)) := by
          rw [div_mul_cancel₀ _ hd0]
      _ = (40 : ℂ) * (c1Val : ℂ) * (G0 z * (1 - (bVal : ℂ) * z)) * (1 - (aVal : ℂ) * z) -
          (cm1Val : ℂ) * (H0 z * ((40 : ℂ) * (1 - (aVal : ℂ) * z))) * (1 - (bVal : ℂ) * z) := by ring
      _ = _ := by rw [hH0, hG0]
  have hRHS : ((DVal : ℂ) * z ^ 2 / (1 - (aVal : ℂ) * z) +
        (CVal : ℂ) * z ^ 2 / (1 - (bVal : ℂ) * z)) *
        ((40 : ℂ) * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z)) =
      40 * (deltaVal : ℂ) * ((DVal : ℂ) * z ^ 2 * (1 - (bVal : ℂ) * z) +
        (CVal : ℂ) * z ^ 2 * (1 - (aVal : ℂ) * z)) := by
    have t1 : (DVal : ℂ) * z ^ 2 / (1 - (aVal : ℂ) * z) *
        ((40 : ℂ) * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z)) =
        40 * (deltaVal : ℂ) * ((DVal : ℂ) * z ^ 2 * (1 - (bVal : ℂ) * z)) := by
      calc
        _ = (DVal : ℂ) * z ^ 2 / (1 - (aVal : ℂ) * z) * (1 - (aVal : ℂ) * z) *
              (40 * (deltaVal : ℂ) * (1 - (bVal : ℂ) * z)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ ha]; ring
    have t2 : (CVal : ℂ) * z ^ 2 / (1 - (bVal : ℂ) * z) *
        ((40 : ℂ) * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z) * (1 - (bVal : ℂ) * z)) =
        40 * (deltaVal : ℂ) * ((CVal : ℂ) * z ^ 2 * (1 - (aVal : ℂ) * z)) := by
      calc
        _ = (CVal : ℂ) * z ^ 2 / (1 - (bVal : ℂ) * z) * (1 - (bVal : ℂ) * z) *
              (40 * (deltaVal : ℂ) * (1 - (aVal : ℂ) * z)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hb]; ring
    rw [add_mul, t1, t2]
    ring
  rw [hLHS, hRHS]
  simp only [DVal, CVal, CStarVal, aVal, bVal, c1Val, c2Val, cm1Val, deltaVal]
  push_cast
  ring

lemma hasSum_twoTail {α₁ α₂ r₁ r₂ z : ℂ} (hr₁ : ‖r₁ * z‖ < 1) (hr₂ : ‖r₂ * z‖ < 1)
    (c₀ c₁ : ℂ) :
    HasSum (fun n : ℕ => twoTailCoeff α₁ α₂ r₁ r₂ c₀ c₁ n * z ^ n)
      (c₀ + c₁ * z + α₁ * z ^ 2 / (1 - r₁ * z) + α₂ * z ^ 2 / (1 - r₂ * z)) := by
  have hg₁ : HasSum (fun k : ℕ => (α₁ * z ^ 2) * (r₁ * z) ^ k) (α₁ * z ^ 2 / (1 - r₁ * z)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hr₁).mul_left (α₁ * z ^ 2)
  have hg₂ : HasSum (fun k : ℕ => (α₂ * z ^ 2) * (r₂ * z) ^ k) (α₂ * z ^ 2 / (1 - r₂ * z)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hr₂).mul_left (α₂ * z ^ 2)
  have hshift : HasSum (fun k : ℕ => twoTailCoeff α₁ α₂ r₁ r₂ c₀ c₁ (k + 2) * z ^ (k + 2))
      (α₁ * z ^ 2 / (1 - r₁ * z) + α₂ * z ^ 2 / (1 - r₂ * z)) := by
    convert hg₁.add hg₂ using 1
    ext k
    simp only [twoTailCoeff]
    rw [mul_pow, pow_add]
    ring
  have hsum2 :
      (c₀ + c₁ * z + α₁ * z ^ 2 / (1 - r₁ * z) + α₂ * z ^ 2 / (1 - r₂ * z)) -
        ∑ i ∈ Finset.range 2, twoTailCoeff α₁ α₂ r₁ r₂ c₀ c₁ i * z ^ i =
      α₁ * z ^ 2 / (1 - r₁ * z) + α₂ * z ^ 2 / (1 - r₂ * z) := by
    have hr2 : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
    rw [hr2, Finset.sum_pair (by decide)]
    simp only [twoTailCoeff, pow_zero, mul_one, pow_one]
    ring
  rw [← hasSum_nat_add_iff' 2, hsum2]
  exact hshift

lemma taylorCoeff_hFn (n : ℕ) : taylorCoeff hFn n = MSeq n := by
  apply taylorCoeff_eq_of_hasSum_of_bdd (K := |AVal| + |BVal| + 1)
  · intro m
    cases m with
    | zero => simp only [MSeq, norm_zero]; positivity
    | succ m =>
      cases m with
      | zero => simp only [MSeq, norm_one]; linarith [abs_nonneg AVal, abs_nonneg BVal]
      | succ k =>
        simp only [MSeq]
        have ha : ‖(aVal : ℂ) ^ k‖ ≤ 1 := by
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have : |aVal| ≤ 1 := by norm_num [aVal]
          exact pow_le_one₀ (abs_nonneg _) this
        have hb : ‖(bVal : ℂ) ^ k‖ ≤ 1 := by
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have : |bVal| ≤ 1 := by norm_num [bVal]
          exact pow_le_one₀ (abs_nonneg _) this
        calc
          ‖(AVal : ℂ) * (aVal : ℂ) ^ k + (BVal : ℂ) * (bVal : ℂ) ^ k‖
            ≤ ‖(AVal : ℂ) * (aVal : ℂ) ^ k‖ + ‖(BVal : ℂ) * (bVal : ℂ) ^ k‖ := norm_add_le _ _
          _ ≤ |AVal| * 1 + |BVal| * 1 := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
            exact add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
          _ ≤ |AVal| + |BVal| + 1 := by linarith
  · intro z hz
    have hzn : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
    have ha : ‖(aVal : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : |aVal| = 10 / 11 := by norm_num [aVal]
      rw [this]; linarith
    have hb : ‖(bVal : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : |bVal| = 1 / 44 := by norm_num [bVal]
      rw [this]; linarith
    have hs := hasSum_twoTail ha hb 0 1 (α₁ := (AVal : ℂ)) (α₂ := (BVal : ℂ))
      (r₁ := (aVal : ℂ)) (r₂ := (bVal : ℂ))
    rw [hFn_eq_series_closed hz]
    convert hs using 1
    · ext m; cases m with | zero => rfl | succ m => cases m <;> rfl
    · ring

lemma taylorCoeff_gFn (n : ℕ) : taylorCoeff gFn n = NSeq n := by
  apply taylorCoeff_eq_of_hasSum_of_bdd (K := |DVal| + |CVal| + 1)
  · intro m
    cases m with
    | zero => simp only [NSeq, norm_zero]; positivity
    | succ m =>
      cases m with
      | zero => simp only [NSeq, norm_zero]; positivity
      | succ k =>
        simp only [NSeq]
        have ha : ‖(aVal : ℂ) ^ k‖ ≤ 1 := by
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have : |aVal| ≤ 1 := by norm_num [aVal]
          exact pow_le_one₀ (abs_nonneg _) this
        have hb : ‖(bVal : ℂ) ^ k‖ ≤ 1 := by
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have : |bVal| ≤ 1 := by norm_num [bVal]
          exact pow_le_one₀ (abs_nonneg _) this
        calc
          ‖(DVal : ℂ) * (aVal : ℂ) ^ k + (CVal : ℂ) * (bVal : ℂ) ^ k‖
            ≤ ‖(DVal : ℂ) * (aVal : ℂ) ^ k‖ + ‖(CVal : ℂ) * (bVal : ℂ) ^ k‖ := norm_add_le _ _
          _ ≤ |DVal| * 1 + |CVal| * 1 := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
            exact add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
          _ ≤ |DVal| + |CVal| + 1 := by linarith
  · intro z hz
    have hzn : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
    have ha : ‖(aVal : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : |aVal| = 10 / 11 := by norm_num [aVal]
      rw [this]; linarith
    have hb : ‖(bVal : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : |bVal| = 1 / 44 := by norm_num [bVal]
      rw [this]; linarith
    have hs := hasSum_twoTail ha hb 0 0 (α₁ := (DVal : ℂ)) (α₂ := (CVal : ℂ))
      (r₁ := (aVal : ℂ)) (r₂ := (bVal : ℂ))
    rw [gFn_eq_series_closed hz]
    convert hs using 1
    · ext m; cases m with | zero => rfl | succ m => cases m <;> rfl
    · ring

def pRat (z : ℂ) : ℂ :=
  z + (AVal : ℂ) ^ 2 * z ^ 2 / (1 - (aVal : ℂ) ^ 2 * z) +
    2 * (AVal : ℂ) * (BVal : ℂ) * z ^ 2 / (1 - (aVal : ℂ) * (bVal : ℂ) * z) +
    (BVal : ℂ) ^ 2 * z ^ 2 / (1 - (bVal : ℂ) ^ 2 * z)

def qRat (z : ℂ) : ℂ :=
  (DVal : ℂ) ^ 2 * z ^ 2 / (1 - (aVal : ℂ) ^ 2 * z) +
    2 * (DVal : ℂ) * (CVal : ℂ) * z ^ 2 / (1 - (aVal : ℂ) * (bVal : ℂ) * z) +
    (CVal : ℂ) ^ 2 * z ^ 2 / (1 - (bVal : ℂ) ^ 2 * z)

def SRat (r z : ℂ) : ℂ :=
  z * (2 - r * z) / (1 - r * z) ^ 2

def pDerivRat (z : ℂ) : ℂ :=
  1 + (AVal : ℂ) ^ 2 * SRat ((aVal : ℂ) ^ 2) z +
    2 * (AVal : ℂ) * (BVal : ℂ) * SRat ((aVal : ℂ) * (bVal : ℂ)) z +
    (BVal : ℂ) ^ 2 * SRat ((bVal : ℂ) ^ 2) z

def qDerivRat (z : ℂ) : ℂ :=
  (DVal : ℂ) ^ 2 * SRat ((aVal : ℂ) ^ 2) z +
    2 * (DVal : ℂ) * (CVal : ℂ) * SRat ((aVal : ℂ) * (bVal : ℂ)) z +
    (CVal : ℂ) ^ 2 * SRat ((bVal : ℂ) ^ 2) z

lemma hasSum_threeTail {α₁ α₂ α₃ r₁ r₂ r₃ z : ℂ}
    (hr₁ : ‖r₁ * z‖ < 1) (hr₂ : ‖r₂ * z‖ < 1) (hr₃ : ‖r₃ * z‖ < 1) (c₁ : ℂ) :
    HasSum (fun n : ℕ => threeTailCoeff α₁ α₂ α₃ r₁ r₂ r₃ c₁ n * z ^ n)
      (c₁ * z + α₁ * z ^ 2 / (1 - r₁ * z) + α₂ * z ^ 2 / (1 - r₂ * z) +
        α₃ * z ^ 2 / (1 - r₃ * z)) := by
  have hg₁ : HasSum (fun k : ℕ => (α₁ * z ^ 2) * (r₁ * z) ^ k) (α₁ * z ^ 2 / (1 - r₁ * z)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hr₁).mul_left (α₁ * z ^ 2)
  have hg₂ : HasSum (fun k : ℕ => (α₂ * z ^ 2) * (r₂ * z) ^ k) (α₂ * z ^ 2 / (1 - r₂ * z)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hr₂).mul_left (α₂ * z ^ 2)
  have hg₃ : HasSum (fun k : ℕ => (α₃ * z ^ 2) * (r₃ * z) ^ k) (α₃ * z ^ 2 / (1 - r₃ * z)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hr₃).mul_left (α₃ * z ^ 2)
  have hshift : HasSum (fun k : ℕ => threeTailCoeff α₁ α₂ α₃ r₁ r₂ r₃ c₁ (k + 2) * z ^ (k + 2))
      (α₁ * z ^ 2 / (1 - r₁ * z) + α₂ * z ^ 2 / (1 - r₂ * z) +
        α₃ * z ^ 2 / (1 - r₃ * z)) := by
    convert (hg₁.add hg₂).add hg₃ using 1
    ext k
    simp only [threeTailCoeff]
    rw [mul_pow, pow_add]
    ring
  have hsum2 :
      (c₁ * z + α₁ * z ^ 2 / (1 - r₁ * z) + α₂ * z ^ 2 / (1 - r₂ * z) +
          α₃ * z ^ 2 / (1 - r₃ * z)) -
        ∑ i ∈ Finset.range 2, threeTailCoeff α₁ α₂ α₃ r₁ r₂ r₃ c₁ i * z ^ i =
      α₁ * z ^ 2 / (1 - r₁ * z) + α₂ * z ^ 2 / (1 - r₂ * z) +
        α₃ * z ^ 2 / (1 - r₃ * z) := by
    have hr2 : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
    rw [hr2, Finset.sum_pair (by decide)]
    simp only [threeTailCoeff, pow_zero, zero_mul, pow_one]
    ring
  rw [← hasSum_nat_add_iff' 2, hsum2]
  exact hshift

lemma hadamardSelfConv_hFn_eq {z : ℂ} (hz : z ∈ unitDisk) :
    hadamardSelfConv hFn z = pRat z := by
  have hzn : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
  have ha2 : ‖(aVal : ℂ) ^ 2 * z‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have : |aVal| ^ 2 = 100 / 121 := by norm_num [aVal]
    rw [this]; linarith
  have hab : ‖(aVal : ℂ) * (bVal : ℂ) * z‖ < 1 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |aVal| * |bVal| = 10 / 484 := by norm_num [aVal, bVal]
    rw [h1]; linarith
  have hb2 : ‖(bVal : ℂ) ^ 2 * z‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have : |bVal| ^ 2 = 1 / 1936 := by norm_num [bVal]
    rw [this]; linarith
  have hs := hasSum_threeTail ha2 hab hb2 1
    (α₁ := (AVal : ℂ) ^ 2) (α₂ := 2 * (AVal : ℂ) * (BVal : ℂ)) (α₃ := (BVal : ℂ) ^ 2)
    (r₁ := (aVal : ℂ) ^ 2) (r₂ := (aVal : ℂ) * (bVal : ℂ)) (r₃ := (bVal : ℂ) ^ 2)
  refine HasSum.tsum_eq ?_
  convert hs using 1
  · ext n
    rw [taylorCoeff_hFn]
    cases n with
    | zero => simp [MSeq, threeTailCoeff]
    | succ n =>
      cases n with
      | zero => simp [MSeq, threeTailCoeff]
      | succ k =>
        simp only [MSeq, threeTailCoeff, mul_pow, ← pow_mul]
        ring
  · simp [pRat]

lemma hadamardSelfConv_gFn_eq {z : ℂ} (hz : z ∈ unitDisk) :
    hadamardSelfConv gFn z = qRat z := by
  have hzn : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
  have ha2 : ‖(aVal : ℂ) ^ 2 * z‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have : |aVal| ^ 2 = 100 / 121 := by norm_num [aVal]
    rw [this]; linarith
  have hab : ‖(aVal : ℂ) * (bVal : ℂ) * z‖ < 1 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |aVal| * |bVal| = 10 / 484 := by norm_num [aVal, bVal]
    rw [h1]; linarith
  have hb2 : ‖(bVal : ℂ) ^ 2 * z‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have : |bVal| ^ 2 = 1 / 1936 := by norm_num [bVal]
    rw [this]; linarith
  have hs := hasSum_threeTail ha2 hab hb2 0
    (α₁ := (DVal : ℂ) ^ 2) (α₂ := 2 * (DVal : ℂ) * (CVal : ℂ)) (α₃ := (CVal : ℂ) ^ 2)
    (r₁ := (aVal : ℂ) ^ 2) (r₂ := (aVal : ℂ) * (bVal : ℂ)) (r₃ := (bVal : ℂ) ^ 2)
  refine HasSum.tsum_eq ?_
  convert hs using 1
  · ext n
    rw [taylorCoeff_gFn]
    cases n with
    | zero => simp [NSeq, threeTailCoeff]
    | succ n =>
      cases n with
      | zero => simp [NSeq, threeTailCoeff]
      | succ k =>
        simp only [NSeq, threeTailCoeff, mul_pow, ← pow_mul]
        ring
  · simp [qRat]

lemma z_sq_div_hasStrictDerivAt (r z : ℂ) (hden : 1 - r * z ≠ 0) :
    HasStrictDerivAt (fun w : ℂ => w ^ 2 / (1 - r * w)) (SRat r z) z := by
  have hnum : HasStrictDerivAt (fun w : ℂ => w ^ 2) (2 * z ^ 1) z := by
    simpa using hasStrictDerivAt_pow 2 z
  have hdenD : HasStrictDerivAt (fun w : ℂ => 1 - r * w) (-r) z := by
    have h := (hasStrictDerivAt_const z (1 : ℂ)).fun_sub ((hasStrictDerivAt_id z).const_mul r)
    refine h.congr_deriv ?_
    ring
  have hq := hnum.fun_div hdenD hden
  refine hq.congr_deriv ?_
  simp only [SRat, pow_one]
  field_simp [hden]
  ring

lemma pRat_hasStrictDerivAt {z : ℂ} (hz : z ∈ unitDisk) :
    HasStrictDerivAt pRat (pDerivRat z) z := by
  have hzn : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
  have ha2 : 1 - (aVal : ℂ) ^ 2 * z ≠ 0 := sub_ne_zero.mpr fun h => by
    have hn : ‖(aVal : ℂ) ^ 2 * z‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have : |aVal| ^ 2 = 100 / 121 := by norm_num [aVal]
      rw [this]; linarith
    linarith [h ▸ norm_one (α := ℂ)]
  have hab : 1 - (aVal : ℂ) * (bVal : ℂ) * z ≠ 0 := sub_ne_zero.mpr fun h => by
    have hn : ‖(aVal : ℂ) * (bVal : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have : |aVal| * |bVal| = 10 / 484 := by norm_num [aVal, bVal]
      rw [this]; linarith
    linarith [h ▸ norm_one (α := ℂ)]
  have hb2 : 1 - (bVal : ℂ) ^ 2 * z ≠ 0 := sub_ne_zero.mpr fun h => by
    have hn : ‖(bVal : ℂ) ^ 2 * z‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have : |bVal| ^ 2 = 1 / 1936 := by norm_num [bVal]
      rw [this]; linarith
    linarith [h ▸ norm_one (α := ℂ)]
  have h1 := ((hasStrictDerivAt_id z).fun_add
    ((z_sq_div_hasStrictDerivAt ((aVal : ℂ) ^ 2) z ha2).const_mul ((AVal : ℂ) ^ 2))).fun_add
    ((z_sq_div_hasStrictDerivAt ((aVal : ℂ) * (bVal : ℂ)) z hab).const_mul (2 * (AVal : ℂ) * (BVal : ℂ)))
  have h2 := h1.fun_add
    ((z_sq_div_hasStrictDerivAt ((bVal : ℂ) ^ 2) z hb2).const_mul ((BVal : ℂ) ^ 2))
  have hfn : (fun i : ℂ => (id i + (AVal : ℂ) ^ 2 * (i ^ 2 / (1 - (aVal : ℂ) ^ 2 * i))) +
      2 * (AVal : ℂ) * (BVal : ℂ) * (i ^ 2 / (1 - (aVal : ℂ) * (bVal : ℂ) * i)) +
      (BVal : ℂ) ^ 2 * (i ^ 2 / (1 - (bVal : ℂ) ^ 2 * i))) = pRat := by
    ext w
    simp [pRat, mul_div_assoc]
  rw [hfn] at h2
  exact h2.congr_deriv rfl

lemma qRat_hasStrictDerivAt {z : ℂ} (hz : z ∈ unitDisk) :
    HasStrictDerivAt qRat (qDerivRat z) z := by
  have hzn : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
  have ha2 : 1 - (aVal : ℂ) ^ 2 * z ≠ 0 := sub_ne_zero.mpr fun h => by
    have hn : ‖(aVal : ℂ) ^ 2 * z‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have : |aVal| ^ 2 = 100 / 121 := by norm_num [aVal]
      rw [this]; linarith
    linarith [h ▸ norm_one (α := ℂ)]
  have hab : 1 - (aVal : ℂ) * (bVal : ℂ) * z ≠ 0 := sub_ne_zero.mpr fun h => by
    have hn : ‖(aVal : ℂ) * (bVal : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have : |aVal| * |bVal| = 10 / 484 := by norm_num [aVal, bVal]
      rw [this]; linarith
    linarith [h ▸ norm_one (α := ℂ)]
  have hb2 : 1 - (bVal : ℂ) ^ 2 * z ≠ 0 := sub_ne_zero.mpr fun h => by
    have hn : ‖(bVal : ℂ) ^ 2 * z‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have : |bVal| ^ 2 = 1 / 1936 := by norm_num [bVal]
      rw [this]; linarith
    linarith [h ▸ norm_one (α := ℂ)]
  have h1 := ((z_sq_div_hasStrictDerivAt ((aVal : ℂ) ^ 2) z ha2).const_mul ((DVal : ℂ) ^ 2)).fun_add
    ((z_sq_div_hasStrictDerivAt ((aVal : ℂ) * (bVal : ℂ)) z hab).const_mul (2 * (DVal : ℂ) * (CVal : ℂ)))
  have h2 := h1.fun_add
    ((z_sq_div_hasStrictDerivAt ((bVal : ℂ) ^ 2) z hb2).const_mul ((CVal : ℂ) ^ 2))
  have hfn : (fun w => ((DVal : ℂ) ^ 2 * (w ^ 2 / (1 - (aVal : ℂ) ^ 2 * w)) +
      2 * (DVal : ℂ) * (CVal : ℂ) * (w ^ 2 / (1 - (aVal : ℂ) * (bVal : ℂ) * w))) +
      (CVal : ℂ) ^ 2 * (w ^ 2 / (1 - (bVal : ℂ) ^ 2 * w))) = qRat := by
    ext w
    simp [qRat, mul_div_assoc]
  rw [hfn] at h2
  exact h2.congr_deriv rfl

lemma deriv_hadamardSelfConv_hFn {z : ℂ} (hz : z ∈ unitDisk) :
    deriv (hadamardSelfConv hFn) z = pDerivRat z := by
  have hev : hadamardSelfConv hFn =ᶠ[𝓝 z] pRat :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨unitDisk, Metric.isOpen_ball.mem_nhds hz,
      fun w hw => hadamardSelfConv_hFn_eq hw⟩
  exact ((pRat_hasStrictDerivAt hz).hasDerivAt.congr_of_eventuallyEq hev).deriv

lemma deriv_hadamardSelfConv_gFn {z : ℂ} (hz : z ∈ unitDisk) :
    deriv (hadamardSelfConv gFn) z = qDerivRat z := by
  have hev : hadamardSelfConv gFn =ᶠ[𝓝 z] qRat :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨unitDisk, Metric.isOpen_ball.mem_nhds hz,
      fun w hw => hadamardSelfConv_gFn_eq hw⟩
  exact ((qRat_hasStrictDerivAt hz).hasDerivAt.congr_of_eventuallyEq hev).deriv

lemma selfConv_harmonic : IsHarmonicOn (harmonicSelfConv hFn gFn) unitDisk := by
  have hp : AnalyticOnNhd ℂ pRat unitDisk :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (pRat_hasStrictDerivAt hz).hasDerivAt.differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball
  have hq : AnalyticOnNhd ℂ qRat unitDisk :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (qRat_hasStrictDerivAt hz).hasDerivAt.differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball
  refine isHarmonicOn_congr Metric.isOpen_ball ?_ (isHarmonicOn_add_conj Metric.isOpen_ball hp hq)
  intro z hz
  simp only [harmonicSelfConv, hadamardSelfConv_hFn_eq hz, hadamardSelfConv_gFn_eq hz]

/-! ## 7. Exact Sign Change, Vanishing Jacobian, and Failure of Local Univalence -/

def SReal (r x : ℝ) : ℝ := x * (2 - r * x) / (1 - r * x) ^ 2

def pReal (x : ℝ) : ℝ :=
  x + AVal ^ 2 * x ^ 2 / (1 - aVal ^ 2 * x) +
    2 * AVal * BVal * x ^ 2 / (1 - aVal * bVal * x) +
    BVal ^ 2 * x ^ 2 / (1 - bVal ^ 2 * x)

def qReal (x : ℝ) : ℝ :=
  DVal ^ 2 * x ^ 2 / (1 - aVal ^ 2 * x) +
    2 * DVal * CVal * x ^ 2 / (1 - aVal * bVal * x) +
    CVal ^ 2 * x ^ 2 / (1 - bVal ^ 2 * x)

def pDerivReal (x : ℝ) : ℝ :=
  1 + AVal ^ 2 * SReal (aVal ^ 2) x +
    2 * AVal * BVal * SReal (aVal * bVal) x +
    BVal ^ 2 * SReal (bVal ^ 2) x

def qDerivReal (x : ℝ) : ℝ :=
  DVal ^ 2 * SReal (aVal ^ 2) x +
    2 * DVal * CVal * SReal (aVal * bVal) x +
    CVal ^ 2 * SReal (bVal ^ 2) x

lemma pRat_ofReal (x : ℝ) : pRat (x : ℂ) = (pReal x : ℂ) := by
  simp only [pRat, pReal]; push_cast; rfl

lemma qRat_ofReal (x : ℝ) : qRat (x : ℂ) = (qReal x : ℂ) := by
  simp only [qRat, qReal]; push_cast; rfl

lemma pDerivRat_ofReal (x : ℝ) : pDerivRat (x : ℂ) = (pDerivReal x : ℂ) := by
  simp only [pDerivRat, pDerivReal, SRat, SReal]; push_cast; rfl

lemma qDerivRat_ofReal (x : ℝ) : qDerivRat (x : ℂ) = (qDerivReal x : ℂ) := by
  simp only [qDerivRat, qDerivReal, SRat, SReal]; push_cast; rfl

lemma selfConv_ofReal {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    harmonicSelfConv hFn gFn (x : ℂ) = ((pReal x + qReal x : ℝ) : ℂ) := by
  have hxc : (x : ℂ) ∈ unitDisk := by
    rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr hx
  simp only [harmonicSelfConv, hadamardSelfConv_hFn_eq hxc, hadamardSelfConv_gFn_eq hxc,
    pRat_ofReal, qRat_ofReal, Complex.star_def, Complex.conj_ofReal]
  push_cast; rfl

lemma phiReal_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => pReal t + qReal t) (pDerivReal x + qDerivReal x) x := by
  have hxc : (x : ℂ) ∈ unitDisk := by
    rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr hx
  have hp : HasDerivAt (fun t : ℝ => (pRat (t : ℂ)).re) (pDerivReal x) x := by
    have h := (pRat_hasStrictDerivAt hxc).hasDerivAt.real_of_complex
    rwa [pDerivRat_ofReal, Complex.ofReal_re] at h
  have hq : HasDerivAt (fun t : ℝ => (qRat (t : ℂ)).re) (qDerivReal x) x := by
    have h := (qRat_hasStrictDerivAt hxc).hasDerivAt.real_of_complex
    rwa [qDerivRat_ofReal, Complex.ofReal_re] at h
  have hsum := hp.fun_add hq
  have hfn : (fun t : ℝ => (pRat (t : ℂ)).re + (qRat (t : ℂ)).re) =
      fun t : ℝ => pReal t + qReal t := by
    ext t; simp [pRat_ofReal, qRat_ofReal]
  rwa [hfn] at hsum

lemma jacobian_selfConv_zero :
    jacobian (hadamardSelfConv hFn) (hadamardSelfConv gFn) 0 = 1 := by
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  rw [jacobian, deriv_hadamardSelfConv_hFn h0, deriv_hadamardSelfConv_gFn h0]
  simp [pDerivRat, qDerivRat, SRat]

lemma pDerivReal_z0 :
    pDerivReal (-99 / 100) =
      1411825379564416121814976271319775744 / 147349614855835341688100716184539515625 := by
  norm_num [pDerivReal, SReal, AVal, BVal, aVal, bVal, c1Val, c2Val, cm1Val, deltaVal]

lemma qDerivReal_z0 :
    qDerivReal (-99 / 100) =
      -(3104754232120332969252294302108693184 / 147349614855835341688100716184539515625) := by
  norm_num [qDerivReal, SReal, DVal, CVal, aVal, bVal, c1Val, c2Val, cm1Val, deltaVal]

lemma pDeriv_add_qDeriv_z0_neg : pDerivReal (-99 / 100) + qDerivReal (-99 / 100) < 0 := by
  rw [pDerivReal_z0, qDerivReal_z0]
  norm_num

lemma pDeriv_z0_pos : 0 < pDerivReal (-99 / 100) := by
  rw [pDerivReal_z0]
  norm_num

lemma jacobian_selfConv_z0_neg :
    jacobian (hadamardSelfConv hFn) (hadamardSelfConv gFn) (-99 / 100 : ℂ) < 0 := by
  have hz0 : (-99 / 100 : ℂ) ∈ unitDisk := by
    rw [unitDisk, Metric.mem_ball, dist_zero_right]
    have : (-99 / 100 : ℂ) = ((-99 / 100 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [jacobian, deriv_hadamardSelfConv_hFn hz0, deriv_hadamardSelfConv_gFn hz0]
  have hcast : (-99 / 100 : ℂ) = ((-99 / 100 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, pDerivRat_ofReal, qDerivRat_ofReal, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have h1 := pDeriv_z0_pos
  have h2 := pDeriv_add_qDeriv_z0_neg
  nlinarith

theorem selfConv_counterexample_main :
    let f := fFn
    let F := harmonicSelfConv hFn gFn
    (InKH0 f hFn gFn ∧ BoundedImage f) ∧
    IsHarmonicOn F unitDisk ∧
    jacobian (hadamardSelfConv hFn) (hadamardSelfConv gFn) 0 = 1 ∧
    jacobian (hadamardSelfConv hFn) (hadamardSelfConv gFn) (-99 / 100 : ℂ) < 0 ∧
    (∃ ξ ∈ Ioo (-99 / 100 : ℝ) 0,
      (ξ : ℂ) ∈ unitDisk ∧
      jacobian (hadamardSelfConv hFn) (hadamardSelfConv gFn) (ξ : ℂ) = 0 ∧
      ¬ LocallyInjectiveAt F (ξ : ℂ)) ∧
    ¬ LocallyUnivalentOn F unitDisk ∧
    ¬ Set.InjOn F unitDisk ∧
    ¬ (∃ p' q', InKH F p' q') := by
  dsimp only
  have hKH0 := fFn_inKH0
  have hHarm := selfConv_harmonic
  have hJ0 := jacobian_selfConv_zero
  have hJz0 := jacobian_selfConv_z0_neg
  let phi : ℝ → ℝ := fun x => pReal x + qReal x
  have hcont : ContinuousOn phi (Icc (-99 / 100 : ℝ) 0) := by
    intro x hx
    have hxoo : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (phiReal_hasDerivAt hxoo).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-99 / 100 : ℝ) ≤ 0)) hcont
  have hξ_ne_left : ξ ≠ -99 / 100 := by
    intro heq
    subst heq
    have hd : HasDerivAt phi (pDerivReal (-99 / 100) + qDerivReal (-99 / 100)) (-99 / 100) :=
      phiReal_hasDerivAt ⟨by norm_num, by norm_num⟩
    have hlt := pDeriv_add_qDeriv_z0_neg
    have htend : Tendsto (fun t => (phi t - phi (-99 / 100)) / (t - (-99 / 100)))
        (𝓝[>] (-99 / 100)) (𝓝 (pDerivReal (-99 / 100) + qDerivReal (-99 / 100))) := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE (-99 / 100))
      exact ht.congr (fun t => slope_def_field phi (-99 / 100) t)
    have hev : ∀ᶠ t in 𝓝[>] (-99 / 100), (phi t - phi (-99 / 100)) / (t - (-99 / 100)) < 0 :=
      htend (Iio_mem_nhds hlt)
    have hev2 : ∀ᶠ t in 𝓝[>] (-99 / 100), t ∈ Icc (-99 / 100 : ℝ) 0 := by
      have hio : Ioo (-99 / 100 : ℝ) 0 ∈ 𝓝[>] (-99 / 100) :=
        Ioo_mem_nhdsGT (by norm_num)
      exact Filter.mem_of_superset hio Ioo_subset_Icc_self
    obtain ⟨t, ht1, ht2, ht3⟩ := (hev.and (hev2.and self_mem_nhdsWithin)).exists
    have hpos : 0 < t - (-99 / 100) := sub_pos.mpr ht3
    have hneg : phi t - phi (-99 / 100) < 0 :=
      (div_neg_iff.mp ht1).elim (fun h => by linarith) (fun h => h.1)
    have hmin_t : phi (-99 / 100) ≤ phi t := hξ_min ht2
    linarith
  have hξ_ne_right : ξ ≠ 0 := by
    intro heq
    subst heq
    have hd : HasDerivAt phi (pDerivReal 0 + qDerivReal 0) 0 :=
      phiReal_hasDerivAt ⟨by norm_num, by norm_num⟩
    have hgt : 0 < pDerivReal 0 + qDerivReal 0 := by
      norm_num [pDerivReal, qDerivReal, SReal]
    have htend : Tendsto (fun t => (phi t - phi 0) / (t - 0))
        (𝓝[<] 0) (𝓝 (pDerivReal 0 + qDerivReal 0)) := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE 0)
      exact ht.congr (fun t => slope_def_field phi 0 t)
    have hev : ∀ᶠ t in 𝓝[<] 0, 0 < (phi t - phi 0) / (t - 0) :=
      htend (Ioi_mem_nhds hgt)
    have hev2 : ∀ᶠ t in 𝓝[<] 0, t ∈ Icc (-99 / 100 : ℝ) 0 := by
      have hio : Ioo (-99 / 100 : ℝ) 0 ∈ 𝓝[<] 0 :=
        Ioo_mem_nhdsLT (by norm_num)
      exact Filter.mem_of_superset hio Ioo_subset_Icc_self
    obtain ⟨t, ht1, ht2, ht3⟩ := (hev.and (hev2.and self_mem_nhdsWithin)).exists
    have hneg_t : t - 0 < 0 := sub_neg.mpr ht3
    have hneg : phi t - phi 0 < 0 := by
      rcases div_pos_iff.mp ht1 with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
    have hmin_t : phi 0 ≤ phi t := hξ_min ht2
    linarith
  have hξ_Ioo : ξ ∈ Ioo (-99 / 100 : ℝ) 0 :=
    ⟨lt_of_le_of_ne hξ_mem.1 hξ_ne_left.symm, lt_of_le_of_ne hξ_mem.2 hξ_ne_right⟩
  have hξ_Ioo1 : ξ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hξ_Ioo.1], by linarith [hξ_Ioo.2]⟩
  have hξ_disk : (ξ : ℂ) ∈ unitDisk := by
    rw [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr hξ_Ioo1
  have hlocmin : IsLocalMin phi ξ := by
    rw [IsLocalMin, IsMinFilter]
    have hio : Ioo (-99 / 100 : ℝ) 0 ∈ 𝓝 ξ := isOpen_Ioo.mem_nhds hξ_Ioo
    exact Filter.mem_of_superset hio fun t ht => hξ_min (Ioo_subset_Icc_self ht)
  have hderiv_zero : pDerivReal ξ + qDerivReal ξ = 0 :=
    hlocmin.hasDerivAt_eq_zero (phiReal_hasDerivAt hξ_Ioo1)
  have hJξ : jacobian (hadamardSelfConv hFn) (hadamardSelfConv gFn) (ξ : ℂ) = 0 := by
    rw [jacobian, deriv_hadamardSelfConv_hFn hξ_disk, deriv_hadamardSelfConv_gFn hξ_disk,
      pDerivRat_ofReal, qDerivRat_ofReal, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    calc
      pDerivReal ξ ^ 2 - qDerivReal ξ ^ 2
        = (pDerivReal ξ + qDerivReal ξ) * (pDerivReal ξ - qDerivReal ξ) := by ring
      _ = 0 := by rw [hderiv_zero, zero_mul]
  have hnot_loc : ¬ LocallyInjectiveAt (harmonicSelfConv hFn gFn) (ξ : ℂ) := by
    rintro ⟨ε, hε, hinj⟩
    let δ : ℝ := min (ε / 2) (min (ξ - (-99 / 100)) (0 - ξ))
    have hδ_pos : 0 < δ := by
      simp only [δ, lt_min_iff, sub_pos]
      exact ⟨half_pos hε, hξ_Ioo.1, hξ_Ioo.2⟩
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hL_mem : ξ - δ ∈ Icc (-99 / 100 : ℝ) 0 := by
      have h1 : δ ≤ ξ - (-99 / 100) := (min_le_right _ _).trans (min_le_left _ _)
      constructor <;> linarith [hξ_Ioo.2]
    have hR_mem : ξ + δ ∈ Icc (-99 / 100 : ℝ) 0 := by
      have h2 : δ ≤ 0 - ξ := (min_le_right _ _).trans (min_le_right _ _)
      constructor <;> linarith [hξ_Ioo.1]
    have hin_ball : ∀ t : ℝ, t ∈ Icc (ξ - δ) (ξ + δ) →
        (t : ℂ) ∈ Metric.ball (ξ : ℂ) ε ∧ t ∈ Ioo (-1 : ℝ) 1 := by
      intro t ht
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_lt]
        constructor <;> linarith [ht.1, ht.2, hδ_lt_ε]
      · exact ⟨by linarith [ht.1, hL_mem.1], by linarith [ht.2, hR_mem.2]⟩
    have hminL : phi ξ ≤ phi (ξ - δ) := hξ_min hL_mem
    have hminR : phi ξ ≤ phi (ξ + δ) := hξ_min hR_mem
    have hfind : ∃ x₁ x₂ : ℝ, x₁ ∈ Icc (ξ - δ) (ξ + δ) ∧ x₂ ∈ Icc (ξ - δ) (ξ + δ) ∧
        x₁ ≠ x₂ ∧ phi x₁ = phi x₂ := by
      by_cases hL : phi (ξ - δ) = phi ξ
      · exact ⟨ξ - δ, ξ, ⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩,
          by linarith, hL⟩
      · by_cases hR : phi (ξ + δ) = phi ξ
        · exact ⟨ξ, ξ + δ, ⟨by linarith, by linarith⟩, ⟨by linarith, le_rfl⟩,
            by linarith, hR.symm⟩
        · have hLgt : phi ξ < phi (ξ - δ) := lt_of_le_of_ne hminL (Ne.symm hL)
          have hRgt : phi ξ < phi (ξ + δ) := lt_of_le_of_ne hminR (Ne.symm hR)
          let y : ℝ := (phi ξ + min (phi (ξ - δ)) (phi (ξ + δ))) / 2
          have hy_gt : phi ξ < y := by
            have hmin_lt : phi ξ < min (phi (ξ - δ)) (phi (ξ + δ)) := lt_min hLgt hRgt
            dsimp only [y]
            linarith
          have hy_leL : y ≤ phi (ξ - δ) := by
            have hml : min (phi (ξ - δ)) (phi (ξ + δ)) ≤ phi (ξ - δ) := min_le_left _ _
            dsimp only [y]
            linarith
          have hy_leR : y ≤ phi (ξ + δ) := by
            have hmr : min (phi (ξ - δ)) (phi (ξ + δ)) ≤ phi (ξ + δ) := min_le_right _ _
            dsimp only [y]
            linarith
          have hcontL : ContinuousOn phi (Icc (ξ - δ) ξ) :=
            hcont.mono fun t ht => ⟨by linarith [ht.1, hL_mem.1], by linarith [ht.2, hξ_Ioo.2]⟩
          have hcontR : ContinuousOn phi (Icc ξ (ξ + δ)) :=
            hcont.mono fun t ht => ⟨by linarith [ht.1, hξ_Ioo.1], by linarith [ht.2, hR_mem.2]⟩
          obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc' (by linarith : ξ - δ ≤ ξ) hcontL
            ⟨hy_gt.le, hy_leL⟩
          obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc (by linarith : ξ ≤ ξ + δ) hcontR
            ⟨hy_gt.le, hy_leR⟩
          have hx₁_ne : x₁ ≠ ξ := fun h => by rw [h] at hx₁_eq; linarith
          have hx₂_ne : x₂ ≠ ξ := fun h => by rw [h] at hx₂_eq; linarith
          have hx₁_lt : x₁ < ξ := lt_of_le_of_ne hx₁_mem.2 hx₁_ne
          have hx₂_gt : ξ < x₂ := lt_of_le_of_ne hx₂_mem.1 hx₂_ne.symm
          exact ⟨x₁, x₂, ⟨hx₁_mem.1, by linarith [hx₁_mem.2]⟩,
            ⟨by linarith [hx₂_mem.1], hx₂_mem.2⟩, by linarith, hx₁_eq.trans hx₂_eq.symm⟩
    obtain ⟨x₁, x₂, hx₁_sub, hx₂_sub, hne, hpeq⟩ := hfind
    obtain ⟨hb₁, hIoo₁⟩ := hin_ball x₁ hx₁_sub
    obtain ⟨hb₂, hIoo₂⟩ := hin_ball x₂ hx₂_sub
    have hFeq : harmonicSelfConv hFn gFn (x₁ : ℂ) = harmonicSelfConv hFn gFn (x₂ : ℂ) := by
      dsimp only [phi] at hpeq
      rw [selfConv_ofReal hIoo₁, selfConv_ofReal hIoo₂, hpeq]
    have hc_eq := hinj hb₁ hb₂ hFeq
    exact hne (Complex.ofReal_injective hc_eq)
  have hnot_loc_un : ¬ LocallyUnivalentOn (harmonicSelfConv hFn gFn) unitDisk :=
    fun h => hnot_loc (h (ξ : ℂ) hξ_disk)
  have hnot_inj : ¬ Set.InjOn (harmonicSelfConv hFn gFn) unitDisk := by
    intro hinj
    apply hnot_loc
    refine ⟨1 - ‖(ξ : ℂ)‖, ?_, ?_⟩
    · have : ‖(ξ : ℂ)‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hξ_disk
      linarith
    · refine hinj.mono ?_
      intro z hz
      rw [unitDisk, Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      calc
        ‖z‖ = ‖(z - (ξ : ℂ)) + (ξ : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (ξ : ℂ)‖ + ‖(ξ : ℂ)‖ := norm_add_le _ _
        _ < 1 := by linarith
  have hnot_inKH : ¬ (∃ p' q', InKH (harmonicSelfConv hFn gFn) p' q') := by
    rintro ⟨p', q', hK⟩
    exact hnot_inj hK.univalent
  exact ⟨hKH0, hHarm, hJ0, hJz0, ⟨ξ, hξ_Ioo, hξ_disk, hJξ, hnot_loc⟩,
    hnot_loc_un, hnot_inj, hnot_inKH⟩

end DorffCounterexample
