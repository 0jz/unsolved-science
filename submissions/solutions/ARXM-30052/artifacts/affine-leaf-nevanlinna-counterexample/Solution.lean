import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-!
A counterexample to Problem 8.2 of arXiv:1807.05640v1.
We use the affine chart of the projective line [1:z:0]. Its Fubini–Study
area density is `fsDensity` up to a positive constant, which cancels in
the mass-normalized current.
-/

namespace HolomorphicFoliation
open MeasureTheory Filter Set
open scoped ContDiff Topology

noncomputable section

def field (p : ℂ × ℂ) : ℂ × ℂ :=
  (1, Complex.exp p.1 * p.2)

def leaf (z : ℂ) : ℂ × ℂ := (z, 0)

def flowBox (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1, Complex.exp (-Complex.exp p.1) * p.2)

def flowBoxInv (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1, Complex.exp (Complex.exp p.1) * p.2)

theorem field_holomorphic (p : ℂ × ℂ) : AnalyticAt ℂ field p := by
  unfold field
  exact analyticAt_const.prod ((analyticAt_cexp.comp analyticAt_fst).mul analyticAt_snd)

theorem flowBox_holomorphic (p : ℂ × ℂ) : AnalyticAt ℂ flowBox p := by
  unfold flowBox
  exact analyticAt_fst.prod
    ((analyticAt_cexp.comp (analyticAt_cexp.comp analyticAt_fst).neg).mul
      analyticAt_snd)

theorem flowBoxInv_holomorphic (p : ℂ × ℂ) : AnalyticAt ℂ flowBoxInv p := by
  unfold flowBoxInv
  exact analyticAt_fst.prod
    ((analyticAt_cexp.comp (analyticAt_cexp.comp analyticAt_fst)).mul
      analyticAt_snd)

theorem flowBox_inverse :
    Function.LeftInverse flowBoxInv flowBox ∧ Function.RightInverse flowBoxInv flowBox := by
  constructor <;> intro p <;>
    simp [flowBox, flowBoxInv, ← mul_assoc, ← Complex.exp_add]

theorem flowBox_straightens (p : ℂ × ℂ) :
    fderiv ℂ flowBox p (field p) = (1, 0) := by
  have h₁ := (Complex.hasDerivAt_exp p.1).comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜 := ℂ) (p := p))
  have h₂ := (Complex.hasDerivAt_exp (-Complex.exp p.1)).comp_hasFDerivAt p h₁.neg
  have h := (hasFDerivAt_fst (𝕜 := ℂ) (p := p)).prodMk
    (h₂.mul (hasFDerivAt_snd (𝕜 := ℂ) (p := p)))
  change HasFDerivAt flowBox _ p at h
  rw [h.fderiv]
  simp [field, mul_comm, mul_assoc]

theorem leaf_is_horizontal_axis :
    Set.range (flowBox ∘ leaf) = {p : ℂ × ℂ | p.2 = 0} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    simp [flowBox, leaf]
  · intro hp
    exact ⟨p.1, Prod.ext rfl (by simpa [flowBox, leaf] using hp.symm)⟩

private def restrictToLine : MvPolynomial (Fin 2) ℂ →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 1)

private theorem eval_restrictToLine (P : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    (restrictToLine P).eval z = MvPolynomial.eval (fun i => if i = 0 then z else 1) P := by
  have h : (Polynomial.evalRingHom z).comp restrictToLine =
      MvPolynomial.eval (fun i => if i = 0 then z else 1) := by
    rw [restrictToLine, MvPolynomial.comp_eval₂Hom]
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp only [MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      split_ifs <;> simp
  exact DFunLike.congr_fun h P

private theorem constant_of_no_roots (p : Polynomial ℂ) (h : ∀ z, p.eval z ≠ 0) :
    ∃ c : ℂ, p = Polynomial.C c := by
  have hdeg : p.degree = 0 := by
    by_contra hn
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hn
    exact h z hz
  exact ⟨_, Polynomial.eq_C_of_natDegree_eq_zero
    (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hdeg.le)⟩

/-- Even allowing an arbitrary scalar function, no polynomial vector field
can be multiplied by it to give this field. -/
theorem no_polynomial_factorization :
    ¬ ∃ (P Q : MvPolynomial (Fin 2) ℂ) (h : ℂ × ℂ → ℂ),
      ∀ p, field p = h p •
        (MvPolynomial.eval (fun i => if i = 0 then p.1 else p.2) P,
         MvPolynomial.eval (fun i => if i = 0 then p.1 else p.2) Q) := by
  rintro ⟨P, Q, h, H⟩
  have hp (z : ℂ) : h (z, 1) * (restrictToLine P).eval z = 1 := by
    simpa [field, eval_restrictToLine] using (congrArg Prod.fst (H (z, 1))).symm
  have hq (z : ℂ) : h (z, 1) * (restrictToLine Q).eval z = Complex.exp z := by
    simpa [field, eval_restrictToLine] using (congrArg Prod.snd (H (z, 1))).symm
  obtain ⟨a, ha⟩ := constant_of_no_roots (restrictToLine P) (fun z hn => by
    have hzero := hp z
    simp [hn] at hzero)
  obtain ⟨b, hb⟩ := constant_of_no_roots (restrictToLine Q) (fun z hn =>
    Complex.exp_ne_zero z (by simpa [hn] using (hq z).symm))
  simp only [ha, Polynomial.eval_C] at hp
  simp only [hb, Polynomial.eval_C] at hq
  have ha0 : a ≠ 0 := by
    intro hzero
    simpa [hzero] using hp 0
  have hh (z : ℂ) : h (z, 1) = a⁻¹ := by
    simpa [one_div] using (eq_div_iff ha0).2 (hp z)
  have he : Complex.exp 1 = Complex.exp 0 := by
    rw [← hq 1, ← hq 0, hh 1, hh 0]
  have hre := congrArg Complex.re he
  rw [← Complex.ofReal_one, ← Complex.ofReal_zero, ← Complex.ofReal_exp,
    ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact (Real.exp_lt_exp.mpr zero_lt_one).ne hre.symm

/-- Fubini–Study density on the affine chart, with the constant omitted. -/
def fsDensity (z : ℂ) : ℝ := ((1 + ‖z‖ ^ 2) ^ 2)⁻¹

private theorem fs_pos (z : ℂ) : 0 < fsDensity z := by
  unfold fsDensity
  positivity

private theorem fs_le_one (z : ℂ) : fsDensity z ≤ 1 := by
  have h : 1 ≤ (1 + ‖z‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖z‖, sq_nonneg (‖z‖ ^ 2)]
  exact inv_le_one_of_one_le₀ h

private theorem fs_continuous : Continuous fsDensity := by
  unfold fsDensity
  exact (by fun_prop : Continuous fun z : ℂ => (1 + ‖z‖ ^ 2) ^ 2).inv₀
    (fun z => by positivity)

private theorem fs_integrable : Integrable fsDensity := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4)
    (by norm_num [Complex.finrank_real_complex])
  convert h using 1
  ext z
  have hr : (- (4 : ℝ) / 2) = -2 := by norm_num
  rw [hr, Real.rpow_neg (by positivity), Real.rpow_two]
  rfl

private def negativeLog (z : ℂ) : ℝ := max 0 (-Real.log ‖z‖)

private theorem negativeLog_measurable : Measurable negativeLog := by
  unfold negativeLog
  fun_prop

private theorem negativeLog_integrable : Integrable negativeLog := by
  have h : IntegrableOn negativeLog (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure ℂ))
      (α := 1) (C := 1) (by norm_num [Complex.finrank_real_complex])
      (by norm_num [Complex.finrank_real_complex]) ?_
      negativeLog_measurable.aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ negativeLog z from le_max_left 0 _),
      one_mul, Real.rpow_neg_one]
    by_cases hz : z = 0
    · simp [hz, negativeLog]
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hlog
      exact max_le (inv_nonneg.mpr hpos.le) (by linarith)
  have hind := h.integrable_indicator measurableSet_ball
  convert hind using 1
  ext z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [indicator_of_mem hz]
  · rw [indicator_of_notMem hz]
    have hz' : 1 ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact max_eq_left (neg_nonpos.mpr (Real.log_nonneg hz'))

/-- The positive logarithmic weight on the covering plane. The convention
at zero is immaterial for the Lebesgue integral. -/
def logWeight (r : ℝ) (z : ℂ) : ℝ := max 0 (Real.log (r / ‖z‖))

def currentValue (r : ℝ) (g : ℂ → ℝ) : ℝ :=
  (∫ z : ℂ, logWeight r z * (fsDensity z * g z)) /
    (∫ z : ℂ, logWeight r z * fsDensity z)

private def scaledWeight (r : ℝ) (z : ℂ) : ℝ := max 0 (1 - Real.log ‖z‖ / Real.log r)

private theorem scaledWeight_le {r : ℝ} (hr : 1 ≤ Real.log r) (z : ℂ) :
    scaledWeight r z ≤ 1 + negativeLog z := by
  have hh : 0 < Real.log r := by linarith
  have hnonneg : 0 ≤ negativeLog z := le_max_left _ _
  have hdiv : -Real.log ‖z‖ / Real.log r ≤ negativeLog z := by
    apply (div_le_iff₀ hh).2
    exact (le_max_right 0 _).trans (le_mul_of_one_le_right hnonneg hr)
  apply max_le (by linarith)
  rw [neg_div] at hdiv
  linarith

private theorem scaledWeight_tendsto (z : ℂ) :
    Tendsto (fun r : ℝ => scaledWeight r z) atTop (𝓝 1) := by
  have h := Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (Real.log ‖z‖)
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simpa [scaledWeight, div_eq_mul_inv] using
    (tendsto_const_nhds (x := (0 : ℝ))).max h'

private theorem scaled_integral_limit {g : ℂ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ z, ‖g z‖ ≤ C) :
    Tendsto (fun r : ℝ => ∫ z : ℂ, scaledWeight r z * (fsDensity z * g z))
      atTop (𝓝 (∫ z : ℂ, fsDensity z * g z)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z : ℂ => C * (fsDensity z + negativeLog z))
  · apply Eventually.of_forall
    intro r
    unfold scaledWeight
    exact (measurable_const.max (measurable_const.sub
      ((Real.measurable_log.comp continuous_norm.measurable).div measurable_const)) |>.mul
        (fs_continuous.measurable.mul hg)).aestronglyMeasurable
  · filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with r hr
    apply Eventually.of_forall
    intro z
    have hw : 0 ≤ scaledWeight r z := le_max_left _ _
    have hn : 0 ≤ negativeLog z := le_max_left _ _
    have hd := (fs_pos z).le
    rw [norm_mul, norm_mul, Real.norm_eq_abs (scaledWeight r z), abs_of_nonneg hw,
      Real.norm_eq_abs (fsDensity z), abs_of_nonneg hd]
    calc
      scaledWeight r z * (fsDensity z * ‖g z‖)
          ≤ scaledWeight r z * (fsDensity z * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound z) hd) hw
      _ ≤ (1 + negativeLog z) * (fsDensity z * C) :=
        mul_le_mul_of_nonneg_right (scaledWeight_le hr z) (mul_nonneg hd hC)
      _ = C * (fsDensity z + negativeLog z * fsDensity z) := by ring
      _ ≤ C * (fsDensity z + negativeLog z) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_right hn (fs_le_one z)) _) hC
  · exact (fs_integrable.add negativeLog_integrable).const_mul C
  · exact Eventually.of_forall (fun z => by
      simpa only [one_mul] using (scaledWeight_tendsto z).mul_const (fsDensity z * g z))

private theorem log_div_cancel (r : ℝ) (hr : 1 < r) (z : ℂ) (hz : z ≠ 0) :
    logWeight r z = Real.log r * scaledWeight r z := by
  have hl := Real.log_pos hr
  have h : Real.log r * (1 - Real.log ‖z‖ / Real.log r) =
      Real.log r - Real.log ‖z‖ := by field_simp
  rw [logWeight, Real.log_div (by linarith) (norm_ne_zero_iff.mpr hz),
    scaledWeight, mul_max_of_nonneg _ _ hl.le, mul_zero, h]

private theorem currentValue_eq_scaled (r : ℝ) (hr : 1 < r) (g : ℂ → ℝ) :
    currentValue r g =
      (∫ z : ℂ, scaledWeight r z * (fsDensity z * g z)) /
        (∫ z : ℂ, scaledWeight r z * fsDensity z) := by
  have hz : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by
    have h := (Set.countable_singleton (0 : ℂ)).ae_notMem (volume : Measure ℂ)
    simpa only [Set.mem_singleton_iff] using h
  have h (f : ℂ → ℝ) :
      (∫ z : ℂ, logWeight r z * f z) = Real.log r * ∫ z : ℂ, scaledWeight r z * f z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hz] with z hzero
    rw [log_div_cancel r hr z hzero, mul_assoc]
  unfold currentValue
  rw [h, h, mul_div_mul_left _ _ (Real.log_pos hr).ne']

theorem limit_for_bounded_tests {g : ℂ → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ z, ‖g z‖ ≤ C) :
    Tendsto (fun r : ℝ => currentValue r g) atTop
      (𝓝 ((∫ z : ℂ, fsDensity z * g z) / (∫ z : ℂ, fsDensity z))) := by
  have hden : 0 < ∫ z : ℂ, fsDensity z :=
    integral_pos_of_integrable_nonneg_ne_zero fs_continuous fs_integrable
      (fun z => (fs_pos z).le) (fs_pos 0).ne'
  have hdenLim := scaled_integral_limit (g := fun _ => 1)
    measurable_const zero_le_one (fun _ => by simp)
  simp only [mul_one] at hdenLim
  refine ((scaled_integral_limit hg hC hbound).div hdenLim hden.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  exact (currentValue_eq_scaled r hr g).symm

def affineTest (z : ℂ) : ℝ := Real.smoothTransition (1 - Complex.normSq z)

theorem affineTest_smooth : ContDiff ℝ ∞ affineTest := by
  unfold affineTest
  have h : ContDiff ℝ ∞ (fun z : ℂ => 1 - Complex.normSq z) := by
    change ContDiff ℝ ∞ (fun z : ℂ =>
      1 - (Complex.reCLM z * Complex.reCLM z + Complex.imCLM z * Complex.imCLM z))
    fun_prop
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp h

theorem affineTest_vanishes_off_unit_disc {z : ℂ} (hz : 1 ≤ ‖z‖) :
    affineTest z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [← Complex.sq_norm]
  nlinarith

theorem positive_mass_in_affine_chart :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun r : ℝ => currentValue r affineTest) atTop (𝓝 L) := by
  have hnonneg (z : ℂ) : 0 ≤ affineTest z := Real.smoothTransition.nonneg _
  have hb (z : ℂ) : ‖affineTest z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg z)]
    exact Real.smoothTransition.le_one _
  have hc := fs_continuous.mul affineTest_smooth.continuous
  have hi : Integrable (fun z : ℂ => fsDensity z * affineTest z) := by
    refine fs_integrable.mono' hc.aestronglyMeasurable ?_
    exact Eventually.of_forall (fun z => by
      rw [norm_mul, Real.norm_eq_abs (fsDensity z), abs_of_pos (fs_pos z)]
      exact mul_le_of_le_one_right (fs_pos z).le (hb z))
  have hnum : 0 < ∫ z : ℂ, fsDensity z * affineTest z := by
    apply integral_pos_of_integrable_nonneg_ne_zero (x := 0) hc hi
    · exact fun z => mul_nonneg (fs_pos z).le (hnonneg z)
    · simpa [affineTest, Real.smoothTransition.one] using (fs_pos 0).ne'
  have hden : 0 < ∫ z : ℂ, fsDensity z :=
    integral_pos_of_integrable_nonneg_ne_zero fs_continuous fs_integrable
      (fun z => (fs_pos z).le) (fs_pos 0).ne'
  exact ⟨_, div_pos hnum hden, limit_for_bounded_tests affineTest_smooth.continuous.measurable
    zero_le_one hb⟩

end
end HolomorphicFoliation
