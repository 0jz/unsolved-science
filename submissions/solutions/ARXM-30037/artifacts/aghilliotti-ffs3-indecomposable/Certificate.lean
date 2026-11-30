import Init

namespace FFS3

-- The primal vertices A, B, C, D, E, F, G, H, O are 0 through 8.
def faces : Array (List Nat) :=
  #[[0, 1, 2, 3], [1, 0, 5], [3, 2, 7], [0, 3, 7, 4], [2, 1, 5, 6],
    [4, 7, 8], [6, 5, 8], [5, 0, 4, 8], [7, 2, 6, 8]]

def quadrilaterals : List (Nat × List Nat) :=
  [(0, [0, 1, 7, 3]), (5, [1, 7, 6, 4]), (8, [7, 6, 8, 5]),
   (7, [2, 8, 5, 3]), (2, [0, 2, 8, 4])]

def columns : List Nat := [0, 1, 6, 5, 2]

def incident (vertex : Nat) : List Nat :=
  (List.range 9).filter (fun column => faces[column]!.contains vertex)

def commonVertices (i j : Nat) : Nat :=
  (faces[i]!.filter (fun vertex => faces[j]!.contains vertex)).length

def cyclicOrder (row : Nat × List Nat) : Bool :=
  row.2.length == 4 &&
    (incident row.1).length == 4 &&
    (incident row.1).all row.2.contains &&
    (List.range 4).all (fun i =>
      (List.range 4).all (fun j =>
        if i == j then true
        else commonVertices row.2[i]! row.2[j]! == (if (i + j) % 2 == 1 then 2 else 1)))

def rowSign (row : List Nat) (column : Nat) : Int :=
  ((row.zip [1, -1, 1, -1]).find? (fun entry => entry.1 == column)).map Prod.snd |>.getD 0

def hasCancellation (multipliers : List Int) (column : Nat) : Bool :=
  let terms := (quadrilaterals.zip multipliers).map (fun (row, multiple) =>
    multiple * rowSign row.2 column)
  terms.all (· == 0) || (terms.contains 1 && terms.contains (-1))

def possibleSigns : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => [-1, 0, 1].flatMap (fun s => (possibleSigns n).map (s :: ·))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem finiteCertificate :
    quadrilaterals.all cyclicOrder = true ∧
    ((List.range 9).filter (fun vertex => (incident vertex).length == 4)).length = 5 ∧
    columns.all (fun column =>
      (quadrilaterals.filter (fun row => row.2.contains column)).length == 2) = true ∧
    (possibleSigns 5).all (fun multipliers =>
      multipliers.all (· == 0) || !(columns.all (hasCancellation multipliers))) = true := by
  decide +kernel

#print axioms finiteCertificate

end FFS3
