import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace StripCost

noncomputable def horizontalNorm (c x : ℝ) := Real.sqrt (c+x^2)

theorem norm_derivative {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (horizontalNorm c) (x / horizontalNorm c x) x := by
  have hp : 0 < c+x^2 := by positivity
  have h := (((hasDerivAt_id x).pow 2).const_add c).sqrt hp.ne'
  unfold horizontalNorm
  convert h using 1 <;> simp <;> ring

noncomputable def cost (x : ℝ) :=
  horizontalNorm 4 (1-x) + Real.exp (horizontalNorm 1 x) - 1

theorem cost_derivative (x : ℝ) : HasDerivAt cost
    (-(1-x)/horizontalNorm 4 (1-x) + Real.exp (horizontalNorm 1 x) *
       (x/horizontalNorm 1 x)) x := by
  have hsub : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
    exact (hasDerivAt_id x).const_sub (1:ℝ)
  have h := (((norm_derivative (c:=4) (by norm_num) (1-x)).comp x hsub).add
    (norm_derivative (c:=1) (by norm_num) x).exp).sub_const 1
  unfold cost
  convert h using 1 <;> simp [Function.comp_def] <;> ring

/-- Applied to the real algebraic numbers, 'avoidsExp' is the classical
Hermite--Lindemann theorem. This lemma isolates its exact use. -/
theorem outside_field (K : Subfield ℝ)
    (closedSqrt : ∀ y ∈ K, Real.sqrt y ∈ K)
    (avoidsExp : ∀ y ∈ K, 0 < y → Real.exp y ∉ K)
    (x : ℝ) (hx : 0 < x)
    (stationary : -(1-x)/horizontalNorm 4 (1-x) +
      Real.exp (horizontalNorm 1 x)*(x/horizontalNorm 1 x) = 0) : x ∉ K := by
  intro hxK
  have hK : 1-x ∈ K := K.sub_mem K.one_mem hxK
  have hrK : horizontalNorm 1 x ∈ K :=
    closedSqrt _ (K.add_mem K.one_mem (K.pow_mem hxK 2))
  have htwo : (2:ℝ) ∈ K := by convert K.add_mem K.one_mem K.one_mem using 1 <;> norm_num
  have hfour : (4:ℝ) ∈ K := by convert K.add_mem htwo htwo using 1 <;> norm_num
  have hsK : horizontalNorm 4 (1-x) ∈ K :=
    closedSqrt _ (K.add_mem hfour (K.pow_mem hK 2))
  have hr : 0 < horizontalNorm 1 x := by unfold horizontalNorm; positivity
  have hs : 0 < horizontalNorm 4 (1-x) := by unfold horizontalNorm; positivity
  apply avoidsExp _ hrK hr
  have heq : Real.exp (horizontalNorm 1 x) =
      ((1-x)*horizontalNorm 1 x)/(x*horizontalNorm 4 (1-x)) := by
    field_simp [hs.ne', hr.ne', hx.ne'] at stationary ⊢
    linarith
  rw [heq]
  exact K.div_mem (K.mul_mem hK hrK) (K.mul_mem hxK hsK)

end StripCost
