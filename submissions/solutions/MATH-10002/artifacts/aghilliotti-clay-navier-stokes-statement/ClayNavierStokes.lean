import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-!
# Coordinate formulation of Fefferman's four Clay alternatives

Source: https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf
The statement includes the appended periodic-pressure erratum.
-/

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal

namespace ClayNavierStokes

noncomputable section

abbrev Axis := Fin 3
abbrev Space := EuclideanSpace ℝ Axis
abbrev InitialVelocity := Space → Space
abbrev Velocity := Space → ℝ → Space
abbrev Pressure := Space → ℝ → ℝ

def timeDomain : Set ℝ := Ici 0

def spacetime : Set (Space × ℝ) := univ ×ˢ timeDomain

def axis (i : Axis) : Space := EuclideanSpace.single i 1

/-- A coordinate derivative obtained by moving along the indicated unit direction. -/
def spatialPartial (i : Axis) (g : Space → ℝ) (x : Space) : ℝ :=
  deriv (fun s : ℝ => g (x + s • axis i)) 0

/-- Repeated coordinate derivatives in a fixed order, with one count per axis. -/
def multiPartial (α : Axis → ℕ) (g : Space → ℝ) : Space → ℝ :=
  (spatialPartial 2)^[α 2] ((spatialPartial 1)^[α 1] ((spatialPartial 0)^[α 0] g))

def laplacian (g : Space → ℝ) (x : Space) : ℝ :=
  ∑ j : Axis, spatialPartial j (spatialPartial j g) x

def divergence (u : InitialVelocity) (x : Space) : ℝ :=
  ∑ j : Axis, spatialPartial j (fun y => u y j) x

/-- Fefferman's equation (8) for a scalar or vector field on the covering space. -/
def unitPeriodic {α : Type*} (g : Space → α) : Prop :=
  ∀ x j, g (x + axis j) = g x

structure SmoothInitial (u₀ : InitialVelocity) : Prop where
  smooth : ContDiff ℝ ∞ u₀
  incompressible : ∀ x, divergence u₀ x = 0

/-- Conditions (2) at the initial time and (4) on the whole space. -/
structure SpaceInitial (u₀ : InitialVelocity) : Prop extends SmoothInitial u₀ where
  rapidDecay : ∀ (α : Axis → ℕ) (k : ℕ), ∃ C : ℝ, ∀ x i,
    |multiPartial α (fun y => u₀ y i) x| ≤ C / (1 + ‖x‖) ^ k

structure PeriodicInitial (u₀ : InitialVelocity) : Prop extends SmoothInitial u₀ where
  periodic : unitPeriodic u₀

/-- The time derivatives in the forcing hypotheses are one-sided at zero. -/
def mixedForcePartial (f : Velocity) (α : Axis → ℕ) (m : ℕ) (i : Axis)
    (x : Space) (t : ℝ) : ℝ :=
  multiPartial α (fun y => iteratedDerivWithin m (fun s => f y s i) timeDomain t) x

/-- Condition (5), including all mixed derivative orders. -/
structure SpaceForce (f : Velocity) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry f) spacetime
  rapidDecay : ∀ (α : Axis → ℕ) (m k : ℕ), ∃ C : ℝ, ∀ x t, 0 ≤ t → ∀ i,
    |mixedForcePartial f α m i x t| ≤ C / (1 + ‖x‖ + t) ^ k

/-- Conditions (8) and (9), with spatial periods and rapid temporal decay. -/
structure PeriodicForce (f : Velocity) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry f) spacetime
  periodic : ∀ t, 0 ≤ t → unitPeriodic (fun x => f x t)
  rapidDecay : ∀ (α : Axis → ℕ) (m k : ℕ), ∃ C : ℝ, ∀ x t, 0 ≤ t → ∀ i,
    |mixedForcePartial f α m i x t| ≤ C / (1 + t) ^ k

/-- Equations (1) to (3), with joint smoothness up to the initial boundary. -/
structure SmoothSolution (ν : ℝ) (u₀ : InitialVelocity) (f u : Velocity)
    (p : Pressure) : Prop where
  velocitySmooth : ContDiffOn ℝ ∞ (Function.uncurry u) spacetime
  pressureSmooth : ContDiffOn ℝ ∞ (Function.uncurry p) spacetime
  momentum : ∀ x t, 0 ≤ t → ∀ i,
    derivWithin (fun s => u x s i) timeDomain t +
      (∑ j : Axis, u x t j * spatialPartial j (fun y => u y t i) x) =
    ν * laplacian (fun y => u y t i) x - spatialPartial i (fun y => p y t) x +
      f x t i
  incompressible : ∀ x t, 0 ≤ t → divergence (fun y => u y t) x = 0
  initial : ∀ x, u x 0 = u₀ x

/-- Extended nonnegative integration makes the bound exclude infinite energy. -/
def energy (u : Velocity) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Space, ENNReal.ofReal (‖u x t‖ ^ 2) ∂volume

structure SpaceSolution (ν : ℝ) (u₀ : InitialVelocity) (f u : Velocity)
    (p : Pressure) : Prop extends SmoothSolution ν u₀ f u p where
  boundedEnergy : ∃ C : ℝ≥0, ∀ t, 0 ≤ t → energy u t < (C : ℝ≥0∞)

structure PeriodicSolution (ν : ℝ) (u₀ : InitialVelocity) (f u : Velocity)
    (p : Pressure) : Prop extends SmoothSolution ν u₀ f u p where
  velocityPeriodic : ∀ t, 0 ≤ t → unitPeriodic (fun x => u x t)
  pressurePeriodic : ∀ t, 0 ≤ t → unitPeriodic (fun x => p x t)

/-- Alternative (A), global unforced smooth solutions on all of space. -/
def AlternativeA : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀, SpaceInitial u₀ →
    ∃ u p, SpaceSolution ν u₀ 0 u p

/-- Alternative (B), global unforced smooth solutions on the three-torus. -/
def AlternativeB : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀, PeriodicInitial u₀ →
    ∃ u p, PeriodicSolution ν u₀ 0 u p

/-- Alternative (C), admissible forced data with no global bounded-energy solution. -/
def AlternativeC : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ u₀ f, SpaceInitial u₀ ∧ SpaceForce f ∧
    ¬ ∃ u p, SpaceSolution ν u₀ f u p

/-- Alternative (D), admissible forced periodic data with no global periodic solution. -/
def AlternativeD : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ u₀ f, PeriodicInitial u₀ ∧ PeriodicForce f ∧
    ¬ ∃ u p, PeriodicSolution ν u₀ f u p

/-- The prize statement asks for a proof of one of the four alternatives. -/
def ClayStatement : Prop := AlternativeA ∨ AlternativeB ∨ AlternativeC ∨ AlternativeD

private theorem spatialPartial_const (i : Axis) (c : ℝ) :
    spatialPartial i (fun _ => c) = (fun _ => 0) := by
  funext x
  simp [spatialPartial]

private theorem laplacian_const (c : ℝ) (x : Space) :
    laplacian (fun _ => c) x = 0 := by
  simp [laplacian, spatialPartial_const]

private theorem divergence_const (v : Space) (x : Space) :
    divergence (fun _ => v) x = 0 := by
  simp [divergence, spatialPartial_const]

private theorem multiPartial_zero (α : Axis → ℕ) :
    multiPartial α (fun _ => 0) = (fun _ => 0) := by
  rw [multiPartial, Function.iterate_fixed (spatialPartial_const 0 0),
    Function.iterate_fixed (spatialPartial_const 1 0),
    Function.iterate_fixed (spatialPartial_const 2 0)]

theorem zero_space_initial : SpaceInitial 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact contDiff_const
  · intro x
    exact divergence_const 0 x
  · intro α k
    refine ⟨0, fun x i => ?_⟩
    change |multiPartial α (fun _ => 0) x| ≤ 0 / (1 + ‖x‖) ^ k
    simp [multiPartial_zero]

theorem zero_periodic_initial : PeriodicInitial 0 :=
  ⟨zero_space_initial.toSmoothInitial, fun _ _ => rfl⟩

private theorem mixedForcePartial_zero (α : Axis → ℕ) (m : ℕ) (i : Axis)
    (x : Space) (t : ℝ) : mixedForcePartial 0 α m i x t = 0 := by
  have ht : (fun _ : Space => iteratedDerivWithin m (fun _ : ℝ => (0 : ℝ)) timeDomain t) =
      (fun _ => 0) := by
    funext y
    simp
  change multiPartial α (fun _ => iteratedDerivWithin m (fun _ : ℝ => (0 : ℝ))
    timeDomain t) x = 0
  rw [ht, multiPartial_zero]

theorem zero_space_force : SpaceForce 0 := by
  constructor
  · change ContDiffOn ℝ ∞ (fun _ : Space × ℝ => (0 : Space)) spacetime
    exact contDiff_const.contDiffOn
  · intro α m k
    exact ⟨0, by simp [mixedForcePartial_zero]⟩

theorem zero_periodic_force : PeriodicForce 0 := by
  refine ⟨zero_space_force.smooth, fun _ _ _ _ => rfl, ?_⟩
  intro α m k
  exact ⟨0, by simp [mixedForcePartial_zero]⟩

theorem zero_smooth_solution (ν : ℝ) : SmoothSolution ν 0 0 0 0 := by
  constructor
  · change ContDiffOn ℝ ∞ (fun _ : Space × ℝ => (0 : Space)) spacetime
    exact contDiff_const.contDiffOn
  · change ContDiffOn ℝ ∞ (fun _ : Space × ℝ => (0 : ℝ)) spacetime
    exact contDiff_const.contDiffOn
  · intro x t _ i
    simp [laplacian_const, spatialPartial_const]
  · intro x t _
    simp [divergence_const]
  · intro x
    rfl

/-- The whole-space solution predicate admits the zero solution and finite energy. -/
theorem zero_space_solution (ν : ℝ) : SpaceSolution ν 0 0 0 0 := by
  refine ⟨zero_smooth_solution ν, ⟨1, ?_⟩⟩
  intro t _
  simp [energy]

/-- Spatially constant acceleration and an affine pressure check the erratum. -/
def driftVelocity : Velocity := fun _ t => t • axis 0

def driftPressure : Pressure := fun x _ => -(x 0)

theorem drift_satisfies_smooth_equations (ν : ℝ) :
    SmoothSolution ν 0 0 driftVelocity driftPressure := by
  constructor
  · have h : ContDiff ℝ ∞ (fun z : Space × ℝ => z.2 • axis 0) :=
      contDiff_snd.smul contDiff_const
    exact h.contDiffOn
  · have h : ContDiff ℝ ∞ (fun z : Space × ℝ => -(z.1 0)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Axis)).contDiff.comp contDiff_fst).neg
    exact h.contDiffOn
  · intro x t ht i
    have htime : HasDerivAt (fun s : ℝ => s * axis 0 i) (axis 0 i) t := by
      simpa using (hasDerivAt_id t).mul_const (axis 0 i)
    have htime' := htime.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)
    have hpressure : spatialPartial i (fun y => driftPressure y t) x = -(axis i 0) := by
      simp only [spatialPartial, driftPressure, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hline : HasDerivAt (fun s : ℝ => s * axis i 0) (axis i 0) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (axis i 0)
      exact ((hline.const_add (x 0)).neg).deriv
    have haxis : axis i 0 = axis 0 i := by
      by_cases hi : i = 0
      · simp [hi]
      · simp [axis, hi, Ne.symm hi]
    simp only [driftVelocity, PiLp.smul_apply, smul_eq_mul, timeDomain, htime', spatialPartial_const,
      laplacian_const, hpressure, haxis, Pi.zero_apply, PiLp.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, zero_sub, neg_neg]
  · intro x t _
    exact divergence_const (t • axis 0) x
  · intro x
    simp [driftVelocity]

theorem drift_velocity_unit_periodic (t : ℝ) :
    unitPeriodic (fun x => driftVelocity x t) := by
  intro x i
  rfl

theorem drift_pressure_not_unit_periodic (t : ℝ) :
    ¬ unitPeriodic (fun x => driftPressure x t) := by
  intro h
  have htest := h (0 : Space) (0 : Axis)
  norm_num [driftPressure, axis, PiLp.single_apply] at htest

/-- Requiring periodic velocity alone admits a smooth solution rejected by the erratum. -/
theorem periodic_pressure_is_a_separate_condition (ν : ℝ) :
    SmoothSolution ν 0 0 driftVelocity driftPressure ∧
      (∀ t, 0 ≤ t → unitPeriodic (fun x => driftVelocity x t)) ∧
      ¬ PeriodicSolution ν 0 0 driftVelocity driftPressure := by
  refine ⟨drift_satisfies_smooth_equations ν, fun t _ => drift_velocity_unit_periodic t, ?_⟩
  intro h
  exact drift_pressure_not_unit_periodic 0 (h.pressurePeriodic 0 le_rfl)

end

end ClayNavierStokes
