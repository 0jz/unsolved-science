import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace LiteralNoise
noncomputable section

open Filter MeasureTheory
open scoped Interval Topology

/-- The expectation on the two-point space with masses p and 1-p. -/
def mean (p : ℝ) (f : Bool → ℝ) : ℝ :=
  p * f true + (1-p) * f false

def law (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1-p) • Measure.dirac false

theorem law_probability {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (law p) := by
  constructor
  simp [law, ← ENNReal.ofReal_add hp (by linarith : 0 ≤ 1-p)]

theorem integral_law {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    (∫ ω, f ω ∂law p) = mean p f := by
  unfold law
  have ht : Integrable f (Measure.dirac true) := integrable_dirac (by simp)
  have hf : Integrable f (Measure.dirac false) := integrable_dirac (by simp)
  rw [integral_add_measure (ht.smul_measure ENNReal.ofReal_ne_top)
    (hf.smul_measure ENNReal.ofReal_ne_top)]
  simp [mean, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1-p),
    smul_eq_mul]

/-- A two-point process that is constant in time. On the full discrete sample
space, every value is measurable for the constant full filtration. -/
def noise (A : ℝ) (_ : ℝ) (ω : Bool) : ℝ :=
  if ω then A else -1/A

/-- The exact delay equation printed as (1.1), including the integral term. -/
def Solves (a₀ a₁ b σ h : ℝ) (ξ x : ℝ → Bool → ℝ) : Prop :=
  ∀ t > -h, ∀ ω, x (t+h) ω =
    a₀ * x t ω + a₁ * x (t-h) ω +
    b * (∫ s in t-h..t, x s ω) + σ * x t ω * ξ (t+h) ω

theorem twoPointMoments {A : ℝ} (hA : A ≠ 0) :
    let p := 1 / (1 + A^2)
    0 < p ∧ p < 1 ∧
    (∀ t, mean p (noise A t) = 0) ∧
    (∀ t, mean p (fun ω => (noise A t ω)^2) = 1) := by
  have hA2 : 0 < A^2 := sq_pos_of_ne_zero hA
  have hden : 0 < 1 + A^2 := by linarith
  refine ⟨by positivity, (div_lt_one hden).2 (by linarith), ?_, ?_⟩
  · intro t
    simp [mean, noise]
    field_simp
    ring
  · intro t
    simp [mean, noise]
    field_simp
    ring

def exponentialBranch (rate c t : ℝ) (ω : Bool) : ℝ :=
  if ω then c * Real.exp (rate*t) else 0

theorem integral_scaled_exp {rate : ℝ} (hrate : rate ≠ 0) (c u v : ℝ) :
    (∫ s in u..v, c * Real.exp (rate*s)) =
      (c/rate) * (Real.exp (rate*v) - Real.exp (rate*u)) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.exp hrate,
    integral_exp, smul_eq_mul]
  ring

theorem solves_of_characteristic {a₀ a₁ b σ h rate A : ℝ} (hrate : rate ≠ 0)
    (characteristic :
      Real.exp (rate*h) = a₀ + a₁ * Real.exp (-(rate*h)) +
        b * ((1-Real.exp (-(rate*h)))/rate) + σ * A) (c : ℝ) :
    Solves a₀ a₁ b σ h (noise A) (exponentialBranch rate c) := by
  intro t _ ω
  cases ω with
  | false =>
      simp [exponentialBranch]
  | true =>
      simp only [exponentialBranch, noise, ite_true]
      rw [integral_scaled_exp hrate]
      rw [show rate*(t+h) = rate*t+rate*h by ring, Real.exp_add,
        show rate*(t-h) = rate*t+(-(rate*h)) by ring, Real.exp_add, characteristic]
      ring

theorem positiveGap (a₀ a₁ b : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ rate : ℝ, 0 < rate ∧
      0 < Real.exp (rate*h) - a₀ - a₁ * Real.exp (-(rate*h)) -
        b * ((1-Real.exp (-(rate*h)))/rate) := by
  let s : ℝ := |a₀|+|a₁|+|b|+1
  let rate : ℝ := s/h+1
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hrate : 1 ≤ rate := by dsimp [rate]; linarith [div_nonneg hs hh.le]
  have hratepos : 0 < rate := by linarith
  refine ⟨rate, hratepos, ?_⟩
  have hprod : rate*h = s+h := by
    dsimp [rate]
    field_simp
  have ht : Real.exp (-(rate*h)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hte : 0 ≤ Real.exp (-(rate*h)) := (Real.exp_pos _).le
  have hr₀ : 0 ≤ (1-Real.exp (-(rate*h)))/rate := div_nonneg (by linarith) hratepos.le
  have hr₁ : (1-Real.exp (-(rate*h)))/rate ≤ 1 :=
    (div_le_one hratepos).2 (by linarith)
  have ha : a₁ * Real.exp (-(rate*h)) ≤ |a₁| :=
    (mul_le_mul_of_nonneg_right (le_abs_self a₁) hte).trans
      (mul_le_of_le_one_right (abs_nonneg a₁) ht)
  have hb : b * ((1-Real.exp (-(rate*h)))/rate) ≤ |b| :=
    (mul_le_mul_of_nonneg_right (le_abs_self b) hr₀).trans
      (mul_le_of_le_one_right (abs_nonneg b) hr₁)
  have he := Real.add_one_le_exp (rate*h)
  rw [hprod] at he ⊢
  dsimp [s] at he ⊢
  rw [hprod] at ha hb
  linarith [le_abs_self a₀]

/-- For every nonzero noise coefficient, the printed marginal moments permit
a stationary adapted law under which arbitrarily small histories fail
mean-square stability. The equation is verified at every real time t > -h. -/
theorem no_uniform_mean_square_stability (a₀ a₁ b : ℝ) {σ h : ℝ}
    (hσ : σ ≠ 0) (hh : 0 < h) :
    ∃ p : ℝ, ∃ ξ : ℝ → Bool → ℝ,
      0 < p ∧ p < 1 ∧
      (∀ t u ω, ξ t ω = ξ u ω) ∧
      (∀ t, mean p (ξ t) = 0) ∧
      (∀ t, mean p (fun ω => (ξ t ω)^2) = 1) ∧
      ∀ δ > 0, ∃ x : ℝ → Bool → ℝ,
        Solves a₀ a₁ b σ h ξ x ∧
        (∀ ω, Continuous (fun t => x t ω)) ∧
        (∀ t ∈ Set.Icc (-2*h) 0, mean p (fun ω => (x t ω)^2) ≤ δ/2) ∧
        Tendsto (fun t => mean p (fun ω => (x t ω)^2)) atTop atTop := by
  obtain ⟨rate, hrate, hgap⟩ := positiveGap a₀ a₁ b hh
  let A : ℝ := (Real.exp (rate*h) - a₀ - a₁ * Real.exp (-(rate*h)) -
        b * ((1-Real.exp (-(rate*h)))/rate))/σ
  have hA : A ≠ 0 := div_ne_zero (ne_of_gt hgap) hσ
  have hcharacteristic : Real.exp (rate*h) = a₀ + a₁ * Real.exp (-(rate*h)) +
        b * ((1-Real.exp (-(rate*h)))/rate) + σ * A := by
    dsimp [A]
    field_simp
    ring
  let p := 1/(1+A^2)
  obtain ⟨hp, hp1, hm, hv⟩ := twoPointMoments hA
  refine ⟨p, noise A, hp, hp1, fun _ _ _ => rfl, hm, hv, ?_⟩
  intro δ hδ
  let c := Real.sqrt (δ/2)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc₂ : c^2 = δ/2 := Real.sq_sqrt (by positivity)
  refine ⟨exponentialBranch rate c, solves_of_characteristic hrate.ne' hcharacteristic c, ?_, ?_, ?_⟩
  · intro ω
    cases ω <;> simp [exponentialBranch] <;> fun_prop
  · intro t ht
    have htrate : rate*t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hrate.le ht.2
    have he : Real.exp (rate*t) ≤ 1 := Real.exp_le_one_iff.mpr htrate
    have hbound : 0 ≤ c * Real.exp (rate*t) := by positivity
    have hco : c * Real.exp (rate*t) ≤ c := mul_le_of_le_one_right hc.le he
    have hsq : (c * Real.exp (rate*t))^2 ≤ c^2 := pow_le_pow_left₀ hbound hco 2
    simp only [mean, exponentialBranch, ite_true, Bool.false_eq_true, ite_false,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    calc
      p * (c * Real.exp (rate*t))^2 ≤ p * (δ/2) := mul_le_mul_of_nonneg_left (hc₂ ▸ hsq) hp.le
      _ ≤ δ/2 := mul_le_of_le_one_left (by positivity) hp1.le
  · have he : ∀ t : ℝ, mean p (fun ω => (exponentialBranch rate c t ω)^2) =
        (p*c^2) * Real.exp ((2*rate)*t) := by
      intro t
      simp [mean, exponentialBranch, pow_two, show 2*rate*t = rate*t+rate*t by ring, Real.exp_add]
      ring
    simp_rw [he]
    exact (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2*rate))).const_mul_atTop (by positivity)

/-- Measure-theoretic form of the obstruction under (1.1)–(1.2). The
constant full filtration makes the noise and histories adapted. -/
theorem literal_noise_counterexample (a₀ a₁ b : ℝ) {σ h : ℝ}
    (hσ : σ ≠ 0) (hh : 0 < h) :
    ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ ∃ ξ : ℝ → Bool → ℝ,
      (∀ t, Measurable (ξ t)) ∧
      (∀ t u ω, ξ t ω = ξ u ω) ∧
      (∀ t, (∫ ω, ξ t ω ∂μ) = 0) ∧
      (∀ t, (∫ ω, (ξ t ω)^2 ∂μ) = 1) ∧
      ∀ δ > 0, ∃ x : ℝ → Bool → ℝ,
        Solves a₀ a₁ b σ h ξ x ∧
        (∀ t, Measurable (x t)) ∧
        (∀ ω, Continuous (fun t => x t ω)) ∧
        (∀ t ∈ Set.Icc (-2*h) 0, (∫ ω, (x t ω)^2 ∂μ) ≤ δ/2) ∧
        Tendsto (fun t => ∫ ω, (x t ω)^2 ∂μ) atTop atTop := by
  obtain ⟨p, ξ, hp, hp1, hconstant, hm, hv, hsol⟩ := no_uniform_mean_square_stability a₀ a₁ b hσ hh
  have he := integral_law hp.le hp1.le
  refine ⟨law p, law_probability hp.le hp1.le, ξ, fun t => measurable_of_finite _,
    hconstant, ?_, ?_, ?_⟩
  · simpa only [he] using hm
  · simpa only [he] using hv
  · intro δ hδ
    obtain ⟨x, hs, hc, hi, ht⟩ := hsol δ hδ
    exact ⟨x, hs, fun t => measurable_of_finite _, hc, by simpa only [he] using hi,
      by simpa only [he] using ht⟩

end

end LiteralNoise
