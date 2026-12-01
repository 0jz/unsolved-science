import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace InvariantSubspaceAudit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def invariant (T : E →L[ℂ] E) (V : Submodule ℂ E) : Prop :=
  ∀ x ∈ V, T x ∈ V

def HasInvariantSubspace (T : E →L[ℂ] E) : Prop :=
  ∃ V : Submodule ℂ E, ⊥ < V ∧ V < ⊤ ∧ IsClosed (V : Set E) ∧ invariant T V

theorem complex_line (T : ℂ →L[ℂ] ℂ) : ¬ HasInvariantSubspace T := by
  rintro ⟨V, h₀, h₁, _⟩
  rcases eq_bot_or_eq_top V with h | h
  · exact h₀.ne h.symm
  · exact h₁.ne h

theorem zero_space [Subsingleton E] (T : E →L[ℂ] E) : ¬ HasInvariantSubspace T := by
  rintro ⟨V, h₀, _⟩
  exact h₀.ne (Subsingleton.elim _ _)

theorem finite_dimensional [FiniteDimensional ℂ E] (hd : 2 ≤ Module.finrank ℂ E)
    (T : E →L[ℂ] E) : HasInvariantSubspace T := by
  have := Module.nontrivial_of_finrank_pos (R := ℂ) (M := E) (by omega)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T.toLinearMap
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  let V := Submodule.span ℂ ({x} : Set E)
  have hdim : Module.finrank ℂ V = 1 := finrank_span_singleton hx.2
  refine ⟨V, bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_,
    V.isClosed_of_finiteDimensional, ?_⟩
  · intro h
    rw [h, finrank_bot] at hdim
    omega
  · intro h
    rw [h, finrank_top] at hdim
    omega
  · intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have he : T x = μ • x := hx.apply_eq_smul
    rw [map_smul, he]
    exact V.smul_mem _ (V.smul_mem _ (Submodule.subset_span (Set.mem_singleton x)))

open TopologicalSpace in
theorem nonseparable (hE : ¬ SeparableSpace E) (T : E →L[ℂ] E) :
    HasInvariantSubspace T := by
  cases subsingleton_or_nontrivial E with
  | inl h => exact (hE inferInstance).elim
  | inr h =>
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    let orbit : ℕ → E := fun n => (T : E → E)^[n] x
    let S := Submodule.span ℂ (Set.range orbit)
    let V := S.topologicalClosure
    have hxS : x ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have hmap : S ≤ S.comap T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      exact Submodule.subset_span ⟨n + 1, Function.iterate_succ_apply' _ n x⟩
    refine ⟨V, bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_,
      S.isClosed_topologicalClosure, ?_⟩
    · intro hbot
      have hxV : x ∈ V := S.le_topologicalClosure hxS
      rw [hbot] at hxV
      exact hx hxV
    · intro htop
      have hs : IsSeparable (V : Set E) :=
        (Set.countable_range orbit).isSeparable.span.closure
      rw [htop, Submodule.top_coe] at hs
      exact hE (isSeparable_univ_iff.mp hs)
    · have hm : Set.MapsTo T (S : Set E) S := fun _ hy => hmap hy
      exact fun _ hy => hm.closure T.continuous hy

end InvariantSubspaceAudit
