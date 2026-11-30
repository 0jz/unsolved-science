import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
The square-root decision variant of arXiv:1607.05819v2, §5(5).
The reduction takes a graph given by its vertex type and a list of endpoint pairs.
-/

namespace PolycyclicSquareRoot

abbrev Bit := ZMod 2
abbrev Bits := Bit × Bit

def colorTest (a : Bits) : Bit :=
  a.1 * a.1 + a.2 * a.2 + a.1 * a.2

theorem colorTest_eq_one_iff : ∀ a : Bits, colorTest a = 1 ↔ a ≠ 0 := by
  decide

abbrev Color := {a : Bits // a ≠ 0}

theorem color_card : Fintype.card Color = 3 := by decide

noncomputable def colorEquiv : Color ≃ Fin 3 := Fintype.equivFinOfCardEq color_card

variable {V E : Type*}

/-- Each constraint is either a vertex or an edge. Its two bits are the
vertex value or the difference of the endpoint values, respectively. -/
def readRow (ends : E → V × V) (x : V → Bits) : V ⊕ E → Bits
  | .inl v => x v
  | .inr e => x (ends e).1 - x (ends e).2

private theorem readRow_zero (ends : E → V × V) (i : V ⊕ E) :
    readRow ends 0 i = 0 := by
  cases i <;> simp [readRow]

private theorem readRow_add (ends : E → V × V) (x y : V → Bits) (i : V ⊕ E) :
    readRow ends (x + y) i = readRow ends x i + readRow ends y i := by
  cases i <;> simp [readRow, add_sub_add_comm]

/-- The diagonal of this bilinear map implements the nonzero tests. -/
def twist (ends : E → V × V) (x y : V → Bits) : V ⊕ E → Bit := fun i =>
  let a := readRow ends x i
  let b := readRow ends y i
  a.1 * b.1 + a.2 * b.2 + a.1 * b.2

private theorem twist_zero_left (ends : E → V × V) (x : V → Bits) :
    twist ends 0 x = 0 := by
  funext i
  simp [twist, readRow_zero]

private theorem twist_zero_right (ends : E → V × V) (x : V → Bits) :
    twist ends x 0 = 0 := by
  funext i
  simp [twist, readRow_zero]

private theorem twist_add_left (ends : E → V × V) (x y z : V → Bits) :
    twist ends (x + y) z = twist ends x z + twist ends y z := by
  funext i
  simp only [twist, readRow_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

private theorem twist_add_right (ends : E → V × V) (x y z : V → Bits) :
    twist ends x (y + z) = twist ends x y + twist ends x z := by
  funext i
  simp only [twist, readRow_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

private theorem bit_cancel : ∀ a : Bit, a + a = 0 := by decide

private theorem bits_cancel (x : V → Bits) : x + x = 0 := by
  funext v
  exact Prod.ext (bit_cancel (x v).1) (bit_cancel (x v).2)

private theorem rowBits_cancel (z : V ⊕ E → Bit) : z + z = 0 := by
  funext i
  exact bit_cancel (z i)

/-- A central extension with the group law determined by the input graph. -/
@[ext] structure GraphGroup (ends : E → V × V) where
  vertexBits : V → Bits
  rowBits : V ⊕ E → Bit

variable (ends : E → V × V)

instance : Group (GraphGroup ends) where
  one := ⟨0, 0⟩
  mul g h := ⟨g.vertexBits + h.vertexBits, g.rowBits + h.rowBits +
    twist ends g.vertexBits h.vertexBits⟩
  inv g := ⟨g.vertexBits, g.rowBits + twist ends g.vertexBits g.vertexBits⟩
  mul_assoc g h k := by
    apply GraphGroup.ext
    · exact add_assoc _ _ _
    · change (_ + _ + twist ends _ _) + _ + twist ends (_ + _) _ =
        _ + (_ + _ + twist ends _ _) + twist ends _ (_ + _)
      rw [twist_add_left, twist_add_right]
      abel
  one_mul g := by
    apply GraphGroup.ext
    · exact zero_add _
    · change 0 + g.rowBits + twist ends 0 g.vertexBits = g.rowBits
      simp [twist_zero_left]
  mul_one g := by
    apply GraphGroup.ext
    · exact add_zero _
    · change g.rowBits + 0 + twist ends g.vertexBits 0 = g.rowBits
      simp [twist_zero_right]
  inv_mul_cancel g := by
    apply GraphGroup.ext
    · exact bits_cancel g.vertexBits
    · change g.rowBits + twist ends g.vertexBits g.vertexBits + g.rowBits +
        twist ends g.vertexBits g.vertexBits = 0
      rw [add_assoc, add_add_add_comm, rowBits_cancel, rowBits_cancel, zero_add]

def coordinateEquiv : GraphGroup ends ≃ (V → Bits) × (V ⊕ E → Bit) where
  toFun g := (g.vertexBits, g.rowBits)
  invFun p := ⟨p.1, p.2⟩

instance [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] :
    Fintype (GraphGroup ends) :=
  Fintype.ofEquiv _ (coordinateEquiv ends).symm

theorem group_card [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] :
    Fintype.card (GraphGroup ends) = 4 ^ Fintype.card V * 2 ^ (Fintype.card V + Fintype.card E) := by
  rw [Fintype.card_congr (coordinateEquiv ends), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_sum]
  rfl

theorem central_of_vertexBits_zero (g : GraphGroup ends) (hg : g.vertexBits = 0) :
    g ∈ Subgroup.center (GraphGroup ends) := by
  rw [Subgroup.mem_center_iff]
  intro h
  apply GraphGroup.ext
  · exact add_comm _ _
  · change h.rowBits + g.rowBits + twist ends h.vertexBits g.vertexBits =
      g.rowBits + h.rowBits + twist ends g.vertexBits h.vertexBits
    rw [hg, twist_zero_left, twist_zero_right, add_comm h.rowBits]

theorem commutator_central (g h : GraphGroup ends) :
    g * h * g⁻¹ * h⁻¹ ∈ Subgroup.center (GraphGroup ends) := by
  apply central_of_vertexBits_zero
  change g.vertexBits + h.vertexBits + g.vertexBits + h.vertexBits = 0
  rw [add_assoc, add_add_add_comm, bits_cancel, bits_cancel, zero_add]

theorem square_coordinates (g : GraphGroup ends) :
    g ^ 2 = ⟨0, twist ends g.vertexBits g.vertexBits⟩ := by
  rw [pow_two]
  apply GraphGroup.ext
  · exact bits_cancel g.vertexBits
  · change g.rowBits + g.rowBits + twist ends g.vertexBits g.vertexBits = _
    rw [rowBits_cancel, zero_add]

theorem fourth_power (g : GraphGroup ends) : g ^ 4 = 1 := by
  calc
    g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
    _ = 1 := by
      rw [square_coordinates ends g, square_coordinates]
      change (⟨0, twist ends 0 0⟩ : GraphGroup ends) = ⟨0, 0⟩
      rw [twist_zero_left]

/-- The central target has a 1 in every vertex and edge constraint. -/
def target : GraphGroup ends :=
  ⟨0, fun _ => 1⟩

/-- The root's first coordinates give a coloring and every coloring lifts to a root. -/
theorem squareRoot_iff_threeColoring :
    (∃ g : GraphGroup ends, g ^ 2 = target ends) ↔
      ∃ coloring : V → Fin 3, ∀ e : E, coloring (ends e).1 ≠ coloring (ends e).2 := by
  constructor
  · rintro ⟨g, hg⟩
    rw [square_coordinates] at hg
    have rowTest (i : V ⊕ E) : colorTest (readRow ends g.vertexBits i) = 1 :=
      congrArg (fun h : GraphGroup ends => h.rowBits i) hg
    let colors (v : V) : Color := ⟨g.vertexBits v, (colorTest_eq_one_iff _).mp (rowTest (.inl v))⟩
    refine ⟨fun v => colorEquiv (colors v), fun e he => ?_⟩
    have he' := congrArg Subtype.val (colorEquiv.injective he)
    exact (colorTest_eq_one_iff _).mp (rowTest (.inr e)) (sub_eq_zero.mpr he')
  · rintro ⟨coloring, hcoloring⟩
    let colors (v : V) : Color := colorEquiv.symm (coloring v)
    let x (v : V) : Bits := (colors v).val
    refine ⟨⟨x, 0⟩, ?_⟩
    rw [square_coordinates]
    apply GraphGroup.ext
    · rfl
    · funext i
      change colorTest (readRow ends x i) = 1
      apply (colorTest_eq_one_iff _).mpr
      cases i with
      | inl v => exact (colors v).property
      | inr e =>
          intro hz
          apply hcoloring e
          exact colorEquiv.symm.injective (Subtype.ext (sub_eq_zero.mp hz))

end PolycyclicSquareRoot
