import Lean

/-!
For Problem 1.1 of arXiv:2411.10046v1, this file checks the simultaneous
recoloring lemma and the universal length inequalities used in SOLUTION.md.
The extremal-coloring deductions and the rainbow matching theorem are used
in the written proof outside this file.
-/

namespace ARXM30134

def BlueBound {V : Type} (adj : V → V → Prop) (red : V → Prop) : Prop :=
  ∀ ⦃v u w⦄, ¬ red v → ¬ red u → ¬ red w → adj v u → adj v w → u = w

def RedSupport {V : Type} (adj : V → V → Prop) (red : V → Prop) : Prop :=
  ∀ v, red v → ∃ u, adj v u ∧ red u

def Recolor {V : Type} (red centers switches : V → Prop) (v : V) : Prop :=
  (red v ∧ ¬ centers v) ∨ switches v

theorem simultaneousSwitch {V : Type} {adj : V → V → Prop}
    {red centers switches : V → Prop}
    (symmetric : ∀ ⦃v u⦄, adj v u → adj u v)
    (centersSeeRed : ∀ ⦃v u⦄, centers v → adj v u → red u)
    (centersBound : ∀ ⦃v u w⦄, centers v → centers u → centers w →
      adj v u → adj v w → u = w)
    (oldBlue : BlueBound adj red)
    (survivingSupport : ∀ v, red v → ¬ centers v →
      (∃ u, adj v u ∧ red u ∧ ¬ centers u) ∨ (∃ u, adj v u ∧ switches u))
    (switchSupport : ∀ v, switches v → ∃ u, adj v u ∧ red u ∧ ¬ centers u) :
    BlueBound adj (Recolor red centers switches) ∧
      RedSupport adj (Recolor red centers switches) := by
  classical
  have centerOfBlue {v : V} (hNew : ¬ Recolor red centers switches v)
      (hOld : red v) : centers v := by
    exact Classical.byContradiction (fun h => hNew (Or.inl ⟨hOld, h⟩))
  refine ⟨?_, ?_⟩
  · intro v u w hv hu hw hvu hvw
    by_cases hCenter : centers v
    · exact centersBound hCenter
        (centerOfBlue hu (centersSeeRed hCenter hvu))
        (centerOfBlue hw (centersSeeRed hCenter hvw)) hvu hvw
    · have hvOld : ¬ red v := fun h => hv (Or.inl ⟨h, hCenter⟩)
      have huOld : ¬ red u := fun h =>
        hvOld (centersSeeRed (centerOfBlue hu h) (symmetric hvu))
      have hwOld : ¬ red w := fun h =>
        hvOld (centersSeeRed (centerOfBlue hw h) (symmetric hvw))
      exact oldBlue hvOld huOld hwOld hvu hvw
  · intro v hv
    rcases hv with ⟨hRed, hCenter⟩ | hSwitch
    · rcases survivingSupport v hRed hCenter with ⟨u, hvu, hu, huc⟩ | ⟨u, hvu, hu⟩
      · exact ⟨u, hvu, Or.inl ⟨hu, huc⟩⟩
      · exact ⟨u, hvu, Or.inr hu⟩
    · obtain ⟨u, hvu, hu, huc⟩ := switchSupport v hSwitch
      exact ⟨u, hvu, Or.inl ⟨hu, huc⟩⟩

theorem terminalShort (n : Nat) (hn : n < 8) :
    n + 3 ≤ 13 := by omega

theorem terminalOneBlock (n offset : Nat) (hmin : 8 ≤ n)
    (hmax : n < 16) (hoff : offset < 8) :
    (n - 8) / 2 + offset + 2 ≤ 13 ∧
      (n - 8 - (n - 8) / 2) + (7 - offset) + 2 ≤ 13 := by omega

theorem terminalEndBlock (offset : Nat) (hoff : offset < 8) :
    offset + 2 ≤ 13 ∧ (7 - offset) + 2 ≤ 13 := by omega

theorem betweenBlocks (left right remainder : Nat)
    (hleft : left < 8) (hright : right < 8) (hrem : remainder < 8) :
    (7 - left) + remainder + right + 1 ≤ 22 := by omega

theorem untouchedCycle (n : Nat) (hn : n < 8) :
    n + 1 ≤ 22 := by omega

theorem oneBlockCycle (n : Nat) (hn : n < 16) :
    n ≤ 22 := by omega

theorem pathThroughSwitch (left right : Nat) (hl : left ≤ 13) (hr : right ≤ 13) :
    left + 2 + right ≤ 28 := by omega

end ARXM30134
