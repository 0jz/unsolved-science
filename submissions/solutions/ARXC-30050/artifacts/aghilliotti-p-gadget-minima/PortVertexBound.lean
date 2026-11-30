import Mathlib.Data.Finset.Card

namespace PGadget

abbrev Adj := ℕ → ℕ → Prop

def perfect (V : Finset ℕ) (G : Adj) : Prop :=
  ∃ f : ℕ → ℕ, ∀ v ∈ V, f v ∈ V ∧ f v ≠ v ∧ G v (f v) ∧ f (f v) = v

theorem port_vertex_bound (V P : Finset ℕ) (G : Adj) (hPV : P ⊆ V)
    (hz : 2 ≤ P.card)
    (hTwo : ∀ Q : Finset ℕ, Q ⊆ P → Q.card = 2 → perfect (V \ Q) G)
    (hFour : ∀ Q : Finset ℕ, Q ⊆ P → Q.card = 4 → ¬perfect (V \ Q) G) :
    2 * P.card - 2 ≤ V.card := by
  classical
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hz
  obtain ⟨f, hf⟩ := hTwo Q hQP hQcard
  have hInt : ∀ v ∈ P \ Q, f v ∈ V \ P := by
    intro v hv
    obtain ⟨hvP, hvQ⟩ := Finset.mem_sdiff.mp hv
    have hvV : v ∈ V \ Q := Finset.mem_sdiff.mpr ⟨hPV hvP, hvQ⟩
    obtain ⟨hfv, hfvne, hfve, hffv⟩ := hf v hvV
    obtain ⟨hfvV, hfvQ⟩ := Finset.mem_sdiff.mp hfv
    refine Finset.mem_sdiff.mpr ⟨hfvV, ?_⟩
    intro hfvP
    let R := insert v (insert (f v) Q)
    have hRP : R ⊆ P := by
      intro w hw
      have hm : w = v ∨ w = f v ∨ w ∈ Q := by simpa [R] using hw
      rcases hm with h | h | h
      · exact h.symm ▸ hvP
      · exact h.symm ▸ hfvP
      · exact hQP h
    have hvNot : v ∉ insert (f v) Q := by
      simp [hvQ, Ne.symm hfvne]
    have hRcard : R.card = 4 := by
      dsimp [R]
      rw [Finset.card_insert_of_notMem hvNot, Finset.card_insert_of_notMem hfvQ, hQcard]
    apply hFour R hRP hRcard
    refine ⟨f, ?_⟩
    intro w hw
    obtain ⟨hwV,hwR⟩ := Finset.mem_sdiff.mp hw
    have hwQ : w ∉ Q := by
      intro hwQ
      exact hwR (by simp [R, hwQ])
    obtain ⟨hfw, hfwne, hfwe, hffw⟩ := hf w (Finset.mem_sdiff.mpr ⟨hwV,hwQ⟩)
    refine ⟨?_,hfwne,hfwe,hffw⟩
    obtain ⟨hfwV,hfwQ⟩ := Finset.mem_sdiff.mp hfw
    apply Finset.mem_sdiff.mpr
    refine ⟨hfwV, ?_⟩
    intro hfwR
    have h : f w = v ∨ f w = f v ∨ f w ∈ Q := by simpa [R] using hfwR
    rcases h with h | h | h
    · have hEq : w = f v := hffw.symm.trans (congrArg f h)
      exact hwR (by simp [R,hEq])
    · have hEq : w = v := hffw.symm.trans ((congrArg f h).trans hffv)
      exact hwR (by simp [R,hEq])
    · exact hfwQ h
  have hinj : Set.InjOn f ↑(P \ Q) := by
    intro a ha b hb hab
    obtain ⟨haP,haQ⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbP,hbQ⟩ := Finset.mem_sdiff.mp hb
    have hfa := (hf a (Finset.mem_sdiff.mpr ⟨hPV haP,haQ⟩)).2.2.2
    have hfb := (hf b (Finset.mem_sdiff.mpr ⟨hPV hbP,hbQ⟩)).2.2.2
    exact hfa.symm.trans ((congrArg f hab).trans hfb)
  have himage : (P \ Q).image f ⊆ V \ P := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact hInt v hv
  have hcard := Finset.card_le_card himage
  rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset hQP,
      Finset.card_sdiff_of_subset hPV, hQcard] at hcard
  have hpos : P.card ≤ V.card := Finset.card_le_card hPV
  omega

#print axioms port_vertex_bound

end PGadget
