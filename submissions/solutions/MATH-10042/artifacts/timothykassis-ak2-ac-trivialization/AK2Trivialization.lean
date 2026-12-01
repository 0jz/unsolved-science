import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

namespace AC

abbrev Presentation (n : ℕ) := Fin n → FreeGroup (Fin n)

/-- The sign flag is true for the inverse. -/
def signed {G : Type*} [Group G] (g : G) (negative : Bool) : G :=
  if negative then g⁻¹ else g

inductive Move (n : ℕ) where
  | multiply (i j : Fin n) (distinct : i ≠ j) (negative : Bool)
  | invert (i : Fin n)
  | conjugate (i generator : Fin n) (negative : Bool)

def Move.act {n : ℕ} (move : Move n) (r : Presentation n) : Presentation n :=
  match move with
  | .multiply i j _ neg => Function.update r i (r i * signed (r j) neg)
  | .invert i => Function.update r i (r i)⁻¹
  | .conjugate i j neg =>
    let g := signed (FreeGroup.of j) neg
    Function.update r i (g * r i * g⁻¹)

def replay {n : ℕ} (r : Presentation n) (moves : List (Move n)) : Presentation n :=
  moves.foldl (fun current move => move.act current) r

def Reaches {n : ℕ} (r s : Presentation n) : Prop :=
  ∃ moves, replay r moves = s

def standard (n : ℕ) : Presentation n := FreeGroup.of

def ak2 : Presentation 2 :=
  let x := standard 2 0
  let y := standard 2 1
  fun i => if i = 0 then (x * y * x) * (y * x * y)⁻¹ else x ^ 2 * (y ^ 3)⁻¹

/-- The published chain with the braid relator in slot 0.
The three consecutive conjugations in the middle expand printed step 9. -/
def certificate : List (Move 2) :=
  let braidTimesPower : Move 2 := .multiply 0 1 (by decide) false
  let powerTimesBraid : Move 2 := .multiply 1 0 (by decide) false
  [.invert 1, braidTimesPower, .conjugate 0 0 true, .conjugate 0 1 true,
   .conjugate 1 0 true, powerTimesBraid, .conjugate 0 1 true, braidTimesPower,
   .conjugate 0 1 false, .conjugate 0 0 true, .conjugate 0 1 false,
   .invert 1, braidTimesPower, powerTimesBraid, powerTimesBraid, powerTimesBraid,
   .invert 1, braidTimesPower, braidTimesPower, .invert 0, .invert 1]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem ak2_replay : replay ak2 certificate = standard 2 := by
  funext i
  fin_cases i <;> decide

theorem ak2_reaches_standard : Reaches ak2 (standard 2) :=
  ⟨certificate, ak2_replay⟩

end AC
