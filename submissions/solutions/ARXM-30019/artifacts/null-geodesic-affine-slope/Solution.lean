import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# A negative answer to Question 9.2.1 of arXiv:1308.5417v3

`U` represents the auxiliary unit tangent sphere bundle, and `metric u` is the
semi-Riemannian squared length of `u`. Thus the unit null directions are the
zero locus of `metric`. Each complete null geodesic is represented by its unit
direction and positive auxiliary speed at every affine parameter value.

The geometric input to the proof is the chain rule for the contraction of a
one-form with geodesic velocity. See `SOLUTION.md` for its coordinate derivation.
-/

namespace ARXM30019

/-- Unit direction and auxiliary speed of a nonconstant complete null geodesic. -/
structure NullTrajectory (D : Type*) where
  direction : ℝ → D
  speed : ℝ → ℝ
  speed_pos : ∀ t, 0 < speed t

/-- Contraction of the one-form with the full velocity. -/
def NullTrajectory.evaluate {D : Type*} (γ : NullTrajectory D) (η : D → ℝ) (t : ℝ) : ℝ :=
  γ.speed t * η (γ.direction t)

/-- Local-coordinate derivative of the contraction along an affinely parametrized
geodesic. `B` differentiates the covector coefficients and `Γ` gives the Christoffel
symbols at the point. The coordinate acceleration is `-Γ(v,v)`. -/
theorem geodesic_contraction_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ → E →L[ℝ] ℝ} {v : ℝ → E} {t s : ℝ} {u : E}
    (B : E →L[ℝ] E →L[ℝ] ℝ) (Γ : E →L[ℝ] E →L[ℝ] E)
    (hα : HasDerivAt α (B (v t)) t)
    (hv : HasDerivAt v (-Γ (v t) (v t)) t) (hscale : v t = s • u) :
    HasDerivAt (fun x => α x (v x)) (s ^ 2 * (B u u - α t (Γ u u))) t := by
  apply (hα.clm_apply hv).congr_deriv
  rw [hscale]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, map_neg]
  ring

/-- If all contractions are affine, the geodesic launched at a direction minimizing
`|q|` has constant contraction. -/
theorem exists_constant_evaluation {D G : Type*} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    (γ : G → NullTrajectory D) (η q : D → ℝ) (hη : Continuous η) (hq : Continuous q)
    (starts : ∀ d, ∃ j, (γ j).direction 0 = d ∧ (γ j).speed 0 = 1)
    (hderiv : ∀ j t, HasDerivAt ((γ j).evaluate η) ((γ j).speed t ^ 2 * q ((γ j).direction t)) t)
    (haffine : ∀ j, ∃ a b : ℝ, ∀ t, (γ j).evaluate η t = a * t + b) :
    ∃ j b, ∀ t, (γ j).evaluate η t = b := by
  obtain ⟨d, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hq.abs.continuousOn
  obtain ⟨j, hdir, hunit⟩ := starts d
  obtain ⟨a, b, hab⟩ := haffine j
  have hfun : (γ j).evaluate η = fun t => a * t + b := funext hab
  have hslope (t : ℝ) : (γ j).speed t ^ 2 * q ((γ j).direction t) = a := by
    have hd := hderiv j t
    rw [hfun] at hd
    have haff : HasDerivAt (fun x : ℝ => a * x + b) a t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul a).add_const b)
    exact hd.unique haff
  have ha : q d = a := by simpa [hdir, hunit] using hslope 0
  have ha0 : a = 0 := by
    by_contra hne
    have hspeed (t : ℝ) : (γ j).speed t ≤ 1 := by
      have hlow : |a| ≤ |q ((γ j).direction t)| := by
        rw [← ha]
        exact hmin (Set.mem_univ _)
      have hscaled : (γ j).speed t ^ 2 * |q ((γ j).direction t)| = |a| := by
        rw [← abs_of_nonneg (sq_nonneg ((γ j).speed t)), ← abs_mul, hslope]
      have hsq : (γ j).speed t ^ 2 ≤ 1 := by
        apply le_of_mul_le_mul_right _ (abs_pos.mpr hne)
        calc
          (γ j).speed t ^ 2 * |a| ≤ (γ j).speed t ^ 2 * |q ((γ j).direction t)| :=
            mul_le_mul_of_nonneg_left hlow (sq_nonneg _)
          _ = 1 * |a| := by rw [hscaled, one_mul]
      exact (sq_le_sq₀ ((γ j).speed_pos t).le zero_le_one).mp (by simpa only [one_pow] using hsq)
    obtain ⟨dMax, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hη.abs.continuousOn
    let C : ℝ := |η dMax|
    have hbound (t : ℝ) : |(γ j).evaluate η t| ≤ C := by
      rw [NullTrajectory.evaluate, abs_mul, abs_of_pos ((γ j).speed_pos t)]
      calc
        (γ j).speed t * |η ((γ j).direction t)| ≤ 1 * |η ((γ j).direction t)| :=
          mul_le_mul_of_nonneg_right (hspeed t) (abs_nonneg _)
        _ ≤ C := by
          rw [one_mul]
          exact hmax (Set.mem_univ _)
    let t := (C + 1 - b) / a
    have hvalue : (γ j).evaluate η t = C + 1 := by
      rw [hab]
      dsimp [t]
      field_simp [hne]
      <;> ring
    have hle : C + 1 ≤ C := by
      rw [← hvalue]
      exact (le_abs_self _).trans (hbound t)
    linarith
  exact ⟨j, b, fun t => by simpa [ha0] using hab t⟩

/-- Question 9.2.1, with null vectors encoded as unit directions and speed.
Every unit null direction must be realized at time zero by a complete trajectory. -/
theorem no_universal_nonzero_slope {U G : Type*} [TopologicalSpace U] [CompactSpace U]
    (metric : U → ℝ) (hmetric : Continuous metric)
    [Nonempty {u : U // metric u = 0}]
    (γ : G → NullTrajectory {u : U // metric u = 0})
    (η q : U → ℝ) (hη : Continuous η) (hq : Continuous q)
    (starts : ∀ d, ∃ j, (γ j).direction 0 = d ∧ (γ j).speed 0 = 1)
    (hderiv : ∀ j t, HasDerivAt ((γ j).evaluate (fun u => η u.val))
      ((γ j).speed t ^ 2 * q ((γ j).direction t).val) t) :
    ¬ (∀ j, ∃ a b : ℝ, a ≠ 0 ∧ ∀ t, (γ j).evaluate (fun u => η u.val) t = a * t + b) := by
  intro h
  have hclosed : IsClosed {u : U | metric u = 0} := isClosed_eq hmetric continuous_const
  letI : CompactSpace {u : U // metric u = 0} := isCompact_iff_compactSpace.mp hclosed.isCompact
  obtain ⟨j, c, hc⟩ := exists_constant_evaluation γ (η ∘ Subtype.val) (q ∘ Subtype.val)
    (hη.comp continuous_subtype_val) (hq.comp continuous_subtype_val) starts hderiv
    (fun j => by
      obtain ⟨a, b, _, hab⟩ := h j
      exact ⟨a, b, hab⟩)
  obtain ⟨a, b, ha, hab⟩ := h j
  have h0 := (hab 0).symm.trans (hc 0)
  have h1 := (hab 1).symm.trans (hc 1)
  apply ha
  linarith

end ARXM30019
