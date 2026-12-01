import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith

namespace GreedyExtensionRanks

/-- A letter cannot take nested target sets to nonnested preimages. -/
theorem incompatible_steps {Q : Type*} (f g : Q → Q) (S T U V : Set Q)
    (nested : S ⊆ T) (first : f ⁻¹' S=U) (second : g ⁻¹' T=V)
    (witness : ∃ x, x∈U ∧ x∉V) : f≠g := by
  intro eq
  subst g
  obtain ⟨x,hx,hv⟩ := witness
  rw [← first] at hx
  rw [← second] at hv
  exact hv (nested hx)

theorem alphabet_bound {I A Q : Type*} [Fintype I] [Fintype A]
    [LinearOrder I] (letter : I → A) (act : A → Q → Q) (S U : I → Set Q)
    (nested : ∀ i j, i<j → S i ⊆ S j)
    (step : ∀ i, (act (letter i)) ⁻¹' (S i) = U i)
    (witness : ∀ i j, i<j → ∃ x, x∈U i ∧ x∉U j) :
    Fintype.card I ≤ Fintype.card A := by
  apply Fintype.card_le_of_injective letter
  intro i j eq
  rcases lt_trichotomy i j with hij | hij | hji
  · exact False.elim ((incompatible_steps _ _ _ _ _ _ (nested i j hij)
      (step i) (step j) (witness i j hij)) (congrArg act eq))
  · exact hij
  · exact False.elim ((incompatible_steps _ _ _ _ _ _ (nested j i hji)
      (step j) (step i) (witness j i hji)) (congrArg act eq.symm))

theorem defect_accounting (oldSize doubled missing : ℕ)
    (hd : doubled ≤ 1) (hm : missing ≤ oldSize) :
    oldSize+doubled-missing ≤ oldSize+1 := by omega

theorem cube_count {X P : Type*} [Fintype X] [Fintype P]
    (pivot : X → P) (inj : Function.Injective pivot) :
    Fintype.card X ≤ Fintype.card P := Fintype.card_le_of_injective pivot inj

end GreedyExtensionRanks
