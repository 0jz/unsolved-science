import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

open MeasureTheory Set Complex
open scoped ENNReal

namespace RammProblem32

def side : Set ℝ := Ioo 0 1

def box : Set (ℝ × ℝ) := side ×ˢ side

def domain : Set (ℝ × ℝ) := Ioo (-1) 2 ×ˢ Ioo (-1) 2

theorem box_isOpen : IsOpen box := isOpen_Ioo.prod isOpen_Ioo

theorem domain_isOpen : IsOpen domain := isOpen_Ioo.prod isOpen_Ioo

theorem domain_isBounded : Bornology.IsBounded domain :=
  (Metric.isBounded_Ioo (-1 : ℝ) 2).prod (Metric.isBounded_Ioo (-1 : ℝ) 2)

theorem domain_isConnected : IsConnected domain := by
  apply ((convex_Ioo (𝕜 := ℝ) (-1 : ℝ) 2).prod (convex_Ioo (𝕜 := ℝ) (-1 : ℝ) 2)).isConnected
  have h : (-1 : ℝ) < 2 := by norm_num
  exact (nonempty_Ioo.mpr h).prod (nonempty_Ioo.mpr h)

theorem closure_box_subset_domain : closure box ⊆ domain := by
  have hsub : closure box ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    closure_minimal (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      (isClosed_Icc.prod isClosed_Icc)
  have hside : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := by
    intro x hx
    exact ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  exact hsub.trans (Set.prod_mono hside hside)

noncomputable def sideVolume : Measure ℝ := volume.restrict side

noncomputable def boxVolume : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict box

noncomputable def domainVolume : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict domain

theorem boxVolume_eq_prod : boxVolume = sideVolume.prod sideVolume :=
  (Measure.prod_restrict side side).symm

theorem domainVolume_restrict_box : domainVolume.restrict box = boxVolume :=
  Measure.restrict_restrict_of_subset (subset_closure.trans closure_box_subset_domain)

instance : IsFiniteMeasure sideVolume := by
  apply isFiniteMeasure_restrict.mpr
  simp [side, Real.volume_Ioo]

instance : IsFiniteMeasure boxVolume := by
  rw [boxVolume_eq_prod]
  infer_instance

instance : IsFiniteMeasure domainVolume := by
  apply isFiniteMeasure_restrict.mpr
  rw [domain, Measure.prod_prod]
  simp only [Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

noncomputable def density : ℝ × ℝ → ℂ := box.indicator (fun _ => 1)

theorem density_memLp : MemLp density 2 domainVolume :=
  (memLp_const 1).indicator box_isOpen.measurableSet.nullMeasurableSet

theorem density_tsupport : tsupport density = closure box := by
  simp [tsupport, density, Function.support]

theorem density_compactSupport : HasCompactSupport density := by
  rw [HasCompactSupport, density_tsupport]
  exact ((Metric.isBounded_Ioo (0 : ℝ) 1).prod (Metric.isBounded_Ioo (0 : ℝ) 1)).isCompact_closure

theorem density_supported_in_domain : tsupport density ⊆ domain := by
  rw [density_tsupport]
  exact closure_box_subset_domain

theorem boxVolume_univ : boxVolume univ = 1 := by
  rw [boxVolume_eq_prod, ← univ_prod_univ, Measure.prod_prod]
  simp [sideVolume, side, Real.volume_Ioo]

def horizontal : Submodule ℂ (ℂ × ℂ) := (LinearMap.inl ℂ ℂ ℂ).range

def vertical : Submodule ℂ (ℂ × ℂ) := (LinearMap.inr ℂ ℂ ℂ).range

theorem mem_horizontal (z : ℂ × ℂ) : z ∈ horizontal ↔ z.2 = 0 := by
  change (∃ a : ℂ, (a, 0) = z) ↔ z.2 = 0
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h
    exact ⟨z.1, Prod.ext rfl h.symm⟩

theorem mem_vertical (z : ℂ × ℂ) : z ∈ vertical ↔ z.1 = 0 := by
  change (∃ b : ℂ, (0, b) = z) ↔ z.1 = 0
  constructor
  · rintro ⟨b, rfl⟩
    rfl
  · intro h
    exact ⟨z.2, Prod.ext h.symm rfl⟩

theorem axes_complementary : IsCompl horizontal vertical :=
  LinearMap.isCompl_range_inl_inr

noncomputable def intervalTransform (z : ℂ) : ℂ :=
  ∫ x : ℝ, exp (I * z * x) ∂sideVolume

noncomputable def phase (z : ℂ × ℂ) (x : ℝ × ℝ) : ℂ :=
  exp (I * (z.1 * x.1 + z.2 * x.2))

noncomputable def transform (z : ℂ × ℂ) : ℂ :=
  ∫ x : ℝ × ℝ, density x * phase z x ∂domainVolume

theorem density_mul_phase (z : ℂ × ℂ) (x : ℝ × ℝ) :
    density x * phase z x = box.indicator (phase z) x := by
  by_cases hx : x ∈ box <;> simp [density, hx]

theorem transform_integrable (z : ℂ × ℂ) :
    Integrable (fun x : ℝ × ℝ => density x * phase z x) domainVolume := by
  have continuousPhase : Continuous (phase z) := by
    unfold phase
    fun_prop
  have hIntegral : Integrable (phase z) domainVolume :=
    (continuousPhase.continuousOn.integrableOn_compact
      domain_isBounded.isCompact_closure).mono_set subset_closure
  simpa only [density_mul_phase] using hIntegral.indicator box_isOpen.measurableSet

theorem transform_eq_integral_box (z : ℂ × ℂ) :
    transform z = ∫ x, phase z x ∂boxVolume := by
  simp [transform, density_mul_phase, integral_indicator box_isOpen.measurableSet,
    domainVolume_restrict_box]

theorem transform_at_zero : transform 0 = 1 := by
  simp [transform_eq_integral_box, phase, integral_const, measureReal_def, boxVolume_univ]

theorem density_nonzero : ¬ density =ᵐ[domainVolume] (0 : ℝ × ℝ → ℂ) := by
  intro h
  have hIntegral : transform 0 = 0 := by
    simpa [transform, phase] using (integral_congr_ae h)
  exact one_ne_zero (transform_at_zero.symm.trans hIntegral)

theorem transform_factors (z : ℂ × ℂ) :
    transform z = intervalTransform z.1 * intervalTransform z.2 := by
  unfold intervalTransform
  rw [transform_eq_integral_box, boxVolume_eq_prod]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [phase, mul_add, exp_add, mul_assoc]

noncomputable def translated (p : vertical) (z : horizontal) : ℂ :=
  transform (z.val + p.val)

theorem translated_factors (p : vertical) (z : horizontal) :
    translated p z = intervalTransform z.val.1 * intervalTransform p.val.2 := by
  have hz := (mem_horizontal z.val).mp z.property
  have hp := (mem_vertical p.val).mp p.property
  simp [translated, transform_factors, hz, hp]

theorem translate_family_not_independent (p : Fin 2 → vertical) :
    ¬ LinearIndependent ℂ (fun j => translated (p j)) := by
  intro independent
  rcases linearIndependent_fin2.mp independent with ⟨nonzero, not_smul⟩
  by_cases h : intervalTransform (p 1).val.2 = 0
  · apply nonzero
    funext z
    simp [translated_factors, h]
  · apply not_smul (intervalTransform (p 0).val.2 / intervalTransform (p 1).val.2)
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, translated_factors]
    field_simp

/-- The translate-selection assertion already fails for two shifts in dimension two. -/
theorem no_independent_pair :
    ¬ ∃ p : Fin 2 → vertical, LinearIndependent ℂ (fun j => translated (p j)) := by
  rintro ⟨p, hp⟩
  exact translate_family_not_independent p hp

theorem no_independent_family {M : ℕ} (hM : 2 ≤ M) :
    ¬ ∃ p : Fin M → vertical, LinearIndependent ℂ (fun j => translated (p j)) := by
  rintro ⟨p, hp⟩
  let inclusion := Fin.castLEEmb hM
  exact no_independent_pair ⟨p ∘ inclusion, hp.comp inclusion inclusion.injective⟩

end RammProblem32
