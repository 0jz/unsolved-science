import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

namespace TransportKrylov

/-- Entry (n,j) is the j-th weighted moment of the n-th orbit vector.
The two recurrences are integration by parts for compactly supported data. -/
theorem moment_vanishing (M : ℕ → ℕ → ℂ) (m : ℕ)
    (base : ∀ j < m, M 0 j = 0)
    (degreeZero : ∀ n, M (n+1) 0 = 0)
    (step : ∀ n j, M (n+1) (j+1) = (j+1 : ℕ) * M n j) :
    ∀ n j, j < m → M n j = 0 := by
  intro n
  induction n with
  | zero => exact base
  | succ n ih =>
    intro j hj
    cases j with
    | zero => exact degreeZero n
    | succ j =>
      rw [step, ih j (by omega), mul_zero]

/-- Separating one bounded functional excludes the inverse from the entire
norm closure of the polynomial orbit. -/
theorem excludes_closed_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (orbit : ℕ → E) (f : E) (L : E →L[ℂ] ℂ)
    (vanish : ∀ n, L (orbit n) = 0) (detect : L f ≠ 0) :
    f ∉ (Submodule.span ℂ (Set.range orbit)).topologicalClosure := by
  have inKer : Submodule.span ℂ (Set.range orbit) ≤ L.toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact vanish n
  have closedKer : IsClosed (L.toLinearMap.ker : Set E) :=
    isClosed_eq L.continuous (continuous_const : Continuous (fun _ : E => (0 : ℂ)))
  intro hf
  exact detect ((Submodule.span ℂ (Set.range orbit)).topologicalClosure_minimal inKer closedKer hf)

end TransportKrylov
