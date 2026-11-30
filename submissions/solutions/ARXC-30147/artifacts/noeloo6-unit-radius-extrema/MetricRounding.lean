import Mathlib.Data.Finset.Card

namespace UnitMetricGraph

/-- The finite incidence step in rounding a unit cover.
The metric argument supplies the two endpoint hypotheses. -/
theorem sharp_rounding {V : Type*} [DecidableEq V] (edge : V → V → Prop)
    (loopless : ∀ v, ¬ edge v v) (T : Finset V) (p q : ℕ)
    (size : T.card ≤ 2*p+q) (positive : 0 < p+q)
    (meets : ∀ a b, edge a b → a ∈ T ∨ b ∈ T)
    (allEnds : q = 0 → ∀ a b, edge a b → a ∈ T ∧ b ∈ T) :
    ∃ U : Finset V, U.card < 2*(p+q) ∧
      ∀ a b, edge a b → a ∈ U ∨ b ∈ U := by
  by_cases small : T.card < 2*(p+q)
  · exact ⟨T, small, meets⟩
  have hq : q = 0 := by omega
  have hpos : 0 < T.card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  refine ⟨T.erase v, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hv]
    omega
  · intro a b hab
    obtain ⟨ha, hb⟩ := allEnds hq a b hab
    by_cases hav : a = v
    · right
      apply Finset.mem_erase.mpr
      refine ⟨?_, hb⟩
      intro hbv
      subst a
      subst b
      exact loopless v hab
    · exact Or.inl (Finset.mem_erase.mpr ⟨hav, ha⟩)

/-- Sharp packing ratio once disjoint supports and the independent set of
vertex centres (augmented by an interior endpoint) have been established. -/
theorem packing_count (n p q independence : ℕ) (hn : 2 ≤ n)
    (supports : 2*p+q ≤ n) (vertices : q ≤ independence)
    (extra : 0 < p → q+1 ≤ independence) :
    p+q ≤ (n/2)*independence := by
  have h : 1 ≤ n/2 := by omega
  by_cases hp : p = 0
  · have hh := Nat.mul_le_mul_right independence h
    simp only [Nat.one_mul] at hh
    omega
  · have hi := extra (by omega)
    have hq := Nat.mul_le_mul_right q h
    have hm := Nat.mul_le_mul_left (n/2) hi
    simp only [Nat.one_mul, Nat.mul_add, Nat.mul_one] at hq hm
    omega

end UnitMetricGraph
