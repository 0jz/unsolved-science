import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

open scoped BigOperators ContDiff
open Set

namespace PeriodicShear

noncomputable section

set_option maxHeartbeats 800000

abbrev Axis := Fin 3
abbrev Space := EuclideanSpace ℝ Axis
abbrev Velocity := Space → ℝ → Space
abbrev Pressure := Space → ℝ → ℝ
abbrev Profile := ℝ → ℝ → ℝ

def unit (i : Axis) : Space := EuclideanSpace.single i 1

def timeDomain : Set ℝ := Ici 0

def spacetime : Set (Space × ℝ) := univ ×ˢ timeDomain

def spatialDerivative (i : Axis) (g : Space → ℝ) (x : Space) : ℝ :=
  deriv (fun s : ℝ => g (x + s • unit i)) 0

def laplacian (g : Space → ℝ) (x : Space) : ℝ :=
  ∑ j : Axis, spatialDerivative j (spatialDerivative j g) x

/-- Fefferman's periodic unforced equations, including periodic pressure. -/
structure PeriodicSolution (ν : ℝ) (u₀ : Space → Space) (u : Velocity)
    (p : Pressure) : Prop where
  velocitySmooth : ContDiffOn ℝ ∞ (Function.uncurry u) spacetime
  pressureSmooth : ContDiffOn ℝ ∞ (Function.uncurry p) spacetime
  momentum : ∀ x t, 0 ≤ t → ∀ i,
    derivWithin (fun s => u x s i) timeDomain t +
      (∑ j : Axis, u x t j * spatialDerivative j (fun y => u y t i) x) =
    ν * laplacian (fun y => u y t i) x - spatialDerivative i (fun y => p y t) x
  incompressible : ∀ x t, 0 ≤ t → (∑ i : Axis, spatialDerivative i (fun y => u y t i) x) = 0
  initial : ∀ x, u x 0 = u₀ x
  velocityPeriodic : ∀ x j t, 0 ≤ t → u (x + unit j) t = u x t
  pressurePeriodic : ∀ x j t, 0 ≤ t → p (x + unit j) t = p x t

/-- The unidirectional shear ansatz. Velocity points along axis 0, varies along axis 1. -/
def shear (w : Profile) : Velocity := fun x t => w (x 1) t • unit 0

/-- A smooth unit-periodic solution of the scalar heat equation. -/
structure PeriodicHeat (ν : ℝ) (w : Profile) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry w)
  heat : ∀ x t, deriv (w x) t = ν * deriv (deriv (fun y => w y t)) x
  periodic : ∀ x t, w (x + 1) t = w x t

private theorem axis_at (j i : Axis) : unit j i = if i = j then 1 else 0 := by
  simp [unit, PiLp.single_apply, eq_comm]

private theorem shear_component (w : Profile) (x : Space) (t : ℝ) (i : Axis) :
    shear w x t i = if i = 0 then w (x 1) t else 0 := by
  simp only [shear, PiLp.smul_apply, smul_eq_mul, axis_at]
  split <;> simp

private theorem partial_const (j : Axis) (r : ℝ) :
    spatialDerivative j (fun _ => r) = fun _ => 0 := by
  funext x
  simp [spatialDerivative]

private theorem partial_profile (j : Axis) (f : ℝ → ℝ) :
    spatialDerivative j (fun x => f (x 1)) =
      (if j = 1 then fun x => deriv f (x 1) else fun _ => 0) := by
  funext x
  by_cases h : j = 1
  · subst j
    simp [spatialDerivative, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axis_at,
      deriv_comp_const_add]
  · rw [ite_eq_right h]
    simp [spatialDerivative, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axis_at, Ne.symm h]

private theorem laplacian_profile (f : ℝ → ℝ) (x : Space) :
    laplacian (fun y => f (y 1)) x = deriv (deriv f) (x 1) := by
  rw [laplacian, Fin.sum_univ_three]
  rw [partial_profile 0 f, partial_profile 1 f, partial_profile 2 f]
  simp [partial_const, partial_profile 1 (deriv f)]

/-- The convection term vanishes because it points along an invariant direction. -/
theorem shear_convection (w : Profile) (x : Space) (t : ℝ) (i : Axis) :
    (∑ j : Axis, shear w x t j * spatialDerivative j (fun y => shear w y t i) x) = 0 := by
  have hpartial : spatialDerivative 0 (fun y => shear w y t i) x = 0 := by
    by_cases hi : i = 0
    · subst i
      simp only [shear_component, ite_true]
      rw [partial_profile 0 (fun y => w y t)]
      norm_num
    · simp [shear_component, hi, partial_const]
  have hvel1 : shear w x t 1 = 0 := by
    simp [shear_component, show (1 : Axis) ≠ 0 by decide]
  have hvel2 : shear w x t 2 = 0 := by
    simp [shear_component, show (2 : Axis) ≠ 0 by decide]
  rw [Fin.sum_univ_three, hvel1, hvel2, hpartial]
  ring

/-- A scalar heat solution lifts to a global smooth, unforced periodic 3D Navier–Stokes flow. -/
theorem heat_lifts_to_periodic_navier_stokes {ν : ℝ} {w : Profile} (h : PeriodicHeat ν w) :
    PeriodicSolution ν (fun x => shear w x 0) (shear w) 0 := by
  have ht (x : ℝ) : ContDiff ℝ ∞ (w x) :=
    h.smooth.comp (contDiff_const.prodMk contDiff_id)
  constructor
  · have hparam : ContDiff ℝ ∞ (fun r : Space × ℝ => (r.1 1, r.2)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Axis)).contDiff.comp contDiff_fst).prodMk
        contDiff_snd
    exact ((h.smooth.comp hparam).smul contDiff_const).contDiffOn
  · change ContDiffOn ℝ ∞ (fun _ : Space × ℝ => (0 : ℝ)) spacetime
    exact contDiff_const.contDiffOn
  · intro x t htime i
    rw [shear_convection w x t i]
    change derivWithin (fun s => shear w x s i) timeDomain t + 0 =
      ν * laplacian (fun y => shear w y t i) x - spatialDerivative i (fun _ => 0) x
    rw [partial_const]
    simp only [add_zero, sub_zero, shear_component]
    by_cases hi : i = 0
    · subst i
      simp only [ite_true]
      rw [laplacian_profile (fun y => w y t)]
      have ht' := ((ht (x 1)).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
        (s := timeDomain)
      exact (ht'.derivWithin (uniqueDiffOn_Ici 0 t htime)).trans (h.heat (x 1) t)
    · simp [hi, laplacian, partial_const]
  · intro x t _
    rw [Fin.sum_univ_three]
    simp only [shear_component, ite_true]
    have h1 : (1 : Axis) ≠ 0 := by decide
    have h2 : (2 : Axis) ≠ 0 := by decide
    simp [h1, h2, partial_const, partial_profile 0 (fun y => w y t)]
  · intro x
    rfl
  · intro x j t _
    change w ((x + unit j) 1) t • unit 0 = w (x 1) t • unit 0
    by_cases hj : j = 1
    · subst j
      simp [PiLp.add_apply, axis_at, h.periodic]
    · simp [PiLp.add_apply, axis_at, Ne.symm hj]
  · intro x j t _
    rfl

def frequency (n : ℕ) : ℝ := n * (2 * Real.pi)

/-- Arbitrary real sine and cosine amplitudes and integral spatial frequency. -/
def mode (k a b z : ℝ) : ℝ := a * Real.sin (k*z) + b * Real.cos (k*z)

private theorem mode_deriv (k a b z : ℝ) :
    HasDerivAt (mode k a b) (a * (Real.cos (k*z) * k) + b * (-Real.sin (k*z) * k)) z := by
  have h : HasDerivAt (fun y => k * y) k z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul k
  exact (h.sin.const_mul a).add (h.cos.const_mul b)

private theorem mode_second (k a b z : ℝ) :
    HasDerivAt (deriv (mode k a b)) (-(k^2) * mode k a b z) z := by
  have hd : deriv (mode k a b) =
      fun y => a * (Real.cos (k*y) * k) + b * (-Real.sin (k*y) * k) := by
    funext y
    exact (mode_deriv k a b y).deriv
  rw [hd]
  have h : HasDerivAt (fun y => k * y) k z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul k
  have hs := ((h.cos.mul_const k).const_mul a).add
    ((h.sin.neg.mul_const k).const_mul b)
  convert hs using 1
  unfold mode
  ring

def heatFactor (ν k t : ℝ) : ℝ := Real.exp (-ν * k^2 * t)

private theorem heatFactor_deriv (ν k t : ℝ) :
    HasDerivAt (heatFactor ν k) (-ν * k^2 * heatFactor ν k t) t := by
  have h : HasDerivAt (fun s => (-ν * k^2) * s) (-ν * k^2) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-ν * k^2)
  rw [mul_comm (-ν * k^2)]
  exact h.exp

def wave (ν : ℝ) (n : ℕ) (a b : ℝ) : Profile :=
  fun z t => heatFactor ν (frequency n) t * mode (frequency n) a b z

theorem wave_solves_heat (ν : ℝ) (n : ℕ) (a b : ℝ) :
    PeriodicHeat ν (wave ν n a b) := by
  let k := frequency n
  constructor
  · have ht : ContDiff ℝ ∞ (fun r : ℝ × ℝ => heatFactor ν k r.2) :=
      ((contDiff_const.mul contDiff_snd :
        ContDiff ℝ ∞ (fun r : ℝ × ℝ => (-ν * k^2) * r.2)).exp)
    have hx : ContDiff ℝ ∞ (fun r : ℝ × ℝ => k * r.1) :=
      contDiff_const.mul contDiff_fst
    have hmode : ContDiff ℝ ∞ (fun r : ℝ × ℝ => mode k a b r.1) :=
      ((contDiff_const.mul hx.sin).add (contDiff_const.mul hx.cos))
    exact ht.mul hmode
  · intro x t
    have ht := (heatFactor_deriv ν k t).mul_const (mode k a b x)
    have hs : deriv (fun y => wave ν n a b y t) =
        fun y => heatFactor ν k t * deriv (mode k a b) y := by
      funext y
      have hd := mode_deriv k a b y
      exact ((hd.differentiableAt.hasDerivAt.const_mul (heatFactor ν k t))).deriv
    rw [hs]
    change deriv (fun s => heatFactor ν k s * mode k a b x) t =
      ν * deriv (fun y => heatFactor ν k t * deriv (mode k a b) y) x
    rw [ht.deriv, ((mode_second k a b x).const_mul (heatFactor ν k t)).deriv]
    ring
  · intro x t
    have harg : k * (x + 1) = k * x + n * (2 * Real.pi) := by
      unfold k frequency
      ring
    change heatFactor ν k t * (a * Real.sin (k*(x+1)) + b * Real.cos (k*(x+1))) =
      heatFactor ν k t * (a * Real.sin (k*x) + b * Real.cos (k*x))
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

theorem PeriodicHeat.sum {ι : Type*} (s : Finset ι) {ν : ℝ} {w : ι → Profile}
    (h : ∀ i ∈ s, PeriodicHeat ν (w i)) :
    PeriodicHeat ν (fun x t => ∑ i ∈ s, w i x t) := by
  have hx (t) (i) (hi : i ∈ s) : ContDiff ℝ ∞ (fun y => w i y t) :=
    (h i hi).smooth.comp (contDiff_id.prodMk contDiff_const)
  have ht (x) (i) (hi : i ∈ s) : ContDiff ℝ ∞ (w i x) :=
    (h i hi).smooth.comp (contDiff_const.prodMk contDiff_id)
  constructor
  · exact ContDiff.sum (fun i hi => (h i hi).smooth)
  · intro x t
    have hsum : deriv (fun y => ∑ i ∈ s, w i y t) =
        (fun y => ∑ i ∈ s, deriv (fun z => w i z t) y) := by
      funext y
      exact deriv_fun_sum (fun i hi => (hx t i hi).differentiable (by simp) y)
    have hdiff (i) (hi : i ∈ s) :
        Differentiable ℝ (deriv (fun y => w i y t)) :=
      ((hx t i hi).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)).differentiable_deriv_two
    rw [deriv_fun_sum (fun i hi => (ht x i hi).differentiable (by simp) t), hsum,
      deriv_fun_sum (fun i hi => hdiff i hi x), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).heat x t
  · intro x t
    exact Finset.sum_congr rfl fun i hi => (h i hi).periodic x t

def initialProfile {ι : Type*} (s : Finset ι) (n : ι → ℕ) (a b : ι → ℝ)
    (z : ℝ) : ℝ :=
  ∑ i ∈ s, mode (frequency (n i)) (a i) (b i) z

/-- Global regularity for every finite Fourier shear without smallness hypotheses. -/
theorem global_regular_finite_fourier_shear {ι : Type*} (s : Finset ι)
    (ν : ℝ) (_hν : 0 < ν) (n : ι → ℕ) (a b : ι → ℝ) :
    ∃ u : Velocity, PeriodicSolution ν
      (fun x => initialProfile s n a b (x 1) • unit 0) u 0 := by
  let w : Profile := fun x t => ∑ i ∈ s, wave ν (n i) (a i) (b i) x t
  have hw : PeriodicHeat ν w :=
    PeriodicHeat.sum s (fun i _ => wave_solves_heat ν (n i) (a i) (b i))
  refine ⟨shear w, ?_⟩
  have hzero : (fun x => shear w x 0) = fun x => initialProfile s n a b (x 1) • unit 0 := by
    funext x
    simp [shear, w, wave, initialProfile, heatFactor]
  rw [← hzero]
  exact heat_lifts_to_periodic_navier_stokes hw

/-- The named initial-data assumption for the conditional regularity theorem. -/
def FiniteFourierUnidirectionalShear (u₀ : Space → Space) : Prop :=
  ∃ (s : Finset ℕ) (n : ℕ → ℕ) (a b : ℕ → ℝ),
    u₀ = fun x => initialProfile s n a b (x 1) • unit 0

/-- Global regularity under the finite Fourier unidirectional shear assumption. -/
theorem conditional_global_regularity {ν : ℝ} (hν : 0 < ν) {u₀ : Space → Space}
    (h : FiniteFourierUnidirectionalShear u₀) :
    ∃ u : Velocity, PeriodicSolution ν u₀ u 0 := by
  obtain ⟨s, n, a, b, rfl⟩ := h
  exact global_regular_finite_fourier_shear s ν hν n a b

end

end PeriodicShear
