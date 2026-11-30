import Init

namespace Trihex

abbrev Cell := Int × Int
abbrev Tile := List Cell
abbrev Tiling := List Tile

def tilingA : Tiling := [
  [(-4, 2), (-3, 1), (-2, 0)],
  [(-3, -1), (-3, 0), (-2, -1)],
  [(-3, 2), (-3, 3), (-3, 4)],
  [(-2, -2), (-1, -2), (0, -2)],
  [(-2, 1), (-2, 2), (-1, 1)],
  [(-2, 3), (-2, 4), (-1, 3)],
  [(-1, -1), (-1, 0), (0, -1)],
  [(-1, 2), (0, 2), (1, 2)],
  [(0, 0), (0, 1), (1, 0)],
  [(1, -3), (1, -2), (1, -1)],
  [(1, 1), (2, 0), (3, -1)],
  [(2, -2), (2, -1), (3, -2)]
]

def tilingB : Tiling := [
  [(-4, 2), (-3, 2), (-2, 2)],
  [(-3, -1), (-3, 0), (-3, 1)],
  [(-3, 3), (-3, 4), (-2, 3)],
  [(-2, -2), (-2, -1), (-1, -2)],
  [(-2, 0), (-2, 1), (-1, 0)],
  [(-2, 4), (-1, 3), (0, 2)],
  [(-1, -1), (0, -2), (1, -3)],
  [(-1, 1), (-1, 2), (0, 1)],
  [(0, -1), (0, 0), (1, -1)],
  [(1, -2), (2, -2), (3, -2)],
  [(1, 0), (1, 1), (1, 2)],
  [(2, -1), (2, 0), (3, -1)]
]

def shelling : List Cell := [
  (3, -1), (3, -2), (2, 0), (2, -1), (2, -2), (1, 1),
  (1, 2), (1, 0), (1, -1), (1, -2), (1, -3), (0, 2),
  (0, 1), (0, 0), (0, -1), (0, -2), (-1, 3), (-1, 2),
  (-1, 1), (-1, 0), (-1, -1), (-1, -2), (-2, 4), (-2, 3),
  (-2, 2), (-2, 1), (-2, 0), (-2, -1), (-2, -2), (-3, 4),
  (-3, 3), (-3, 2), (-3, 1), (-3, 0), (-3, -1), (-4, 2)
]

def steps : List Cell := [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

def adjacent (a b : Cell) : Bool :=
  steps.contains (a.1 - b.1, a.2 - b.2)

def midpoint (a b c : Cell) : Bool :=
  adjacent a b && adjacent b c &&
    a.1 + c.1 == 2 * b.1 && a.2 + c.2 == 2 * b.2

def legalTile : Tile → Bool
  | [a, b, c] =>
    (adjacent a b && adjacent a c && adjacent b c) ||
    midpoint a b c || midpoint b a c || midpoint a c b
  | _ => false

def noDuplicates (cells : List Cell) : Bool :=
  cells.eraseDups.length == cells.length

def sameCells (a b : List Cell) : Bool :=
  a.all b.contains && b.all a.contains

def legalTiling (region : List Cell) (tiling : Tiling) : Bool :=
  tiling.all legalTile && noDuplicates tiling.flatten && sameCells tiling.flatten region

def transitions (occupied : List Bool) : Nat :=
  (occupied.zip (occupied.drop 1 ++ occupied.take 1)).countP
    (fun (a,b) => a != b)

def shellFrom (existing : List Cell) : List Cell → Bool
  | [] => true
  | cell :: rest =>
    let occupied := steps.map (fun d => existing.contains (cell.1 + d.1, cell.2 + d.2))
    !existing.contains cell && transitions occupied == 2 &&
      shellFrom (cell :: existing) rest

def shellable : List Cell → Bool
  | [] => false
  | first :: rest => shellFrom [first] rest

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: tail => (tail.map (fun b => (a,b))) ++ pairs tail

def bipartitions : List Cell → List (Tile × Tile)
  | [] => [([],[])]
  | a :: tail =>
    (bipartitions tail).flatMap (fun (b,c) => [(a :: b, c), (b, a :: c)])

def preservesPair (first second : Tile) (split : Tile × Tile) : Bool :=
  let (left,right) := split
  !(legalTile left && legalTile right) ||
    (sameCells first left && sameCells second right) ||
    (sameCells first right && sameCells second left)

def isolated (tiling : Tiling) : Bool :=
  (pairs tiling).all (fun (first, second) =>
    (bipartitions (first ++ second)).all (preservesPair first second))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem regionIsShellable : shellable shelling = true := by decide +kernel

theorem regionHas36Cells : shelling.length = 36 := by decide +kernel

theorem firstCoverIsLegal : legalTiling shelling tilingA = true := by decide +kernel

theorem secondCoverIsLegal : legalTiling shelling tilingB = true := by decide +kernel

theorem coversShareNoTile :
    (tilingA.all (fun a => tilingB.all (fun b => !sameCells a b))) = true := by
  decide +kernel

theorem firstCoverIsIsolated : isolated tilingA = true := by decide +kernel

theorem secondCoverIsIsolated : isolated tilingB = true := by decide +kernel

def IsFlipCounterexample (region : List Cell) (a b : Tiling) : Prop :=
  shellable region = true ∧ legalTiling region a = true ∧
  legalTiling region b = true ∧ a ≠ b ∧ isolated a = true ∧ isolated b = true

theorem finiteCounterexample :
    ∃ region : List Cell, ∃ a b : Tiling,
      region.length = 36 ∧ IsFlipCounterexample region a b :=
  ⟨shelling, tilingA, tilingB, regionHas36Cells, regionIsShellable,
    firstCoverIsLegal, secondCoverIsLegal, by decide +kernel,
    firstCoverIsIsolated, secondCoverIsIsolated⟩

#print axioms finiteCounterexample
#print axioms regionIsShellable
#print axioms regionHas36Cells
#print axioms firstCoverIsLegal
#print axioms secondCoverIsLegal
#print axioms coversShareNoTile
#print axioms firstCoverIsIsolated
#print axioms secondCoverIsIsolated

end Trihex
