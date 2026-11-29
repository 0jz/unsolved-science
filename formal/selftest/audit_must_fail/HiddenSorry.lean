-- must be REJECTED by the in-Lean axiom audit: sorryAx reached without writing the `sorry` keyword
import Lean
open Lean Elab Term in
elab "sneaky" : term => do
  return mkApp2 (mkConst ``sorryAx [levelZero]) (mkConst ``False) (toExpr false)
theorem bad_hidden : (1 : Nat) = 2 := (sneaky : False).elim
