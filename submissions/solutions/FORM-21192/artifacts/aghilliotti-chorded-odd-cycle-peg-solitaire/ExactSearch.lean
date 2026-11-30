import Lean
set_option maxRecDepth 4096
set_option maxHeartbeats 0

namespace PegSolitaire

def neighbors (n c v : Nat) : List Nat :=
  [(v + n - 1) % n, (v + 1) % n] ++
  (if v = 0 then [c] else if v = c then [0] else [])

def moves (n c : Nat) : List (Nat × Nat × Nat) :=
  (List.range n).flatMap fun y =>
  (neighbors n c y).flatMap fun x =>
  (neighbors n c y).filterMap fun z =>
  if x = z then none else some (x, y, z)

def low (n : Nat) : Nat := (1 <<< n) - 1

def on (n x : Nat) : Nat :=
  let block := 1 <<< x
  ((low (1 <<< n)) / ((1 <<< block) + 1)) <<< block

def offset (states src dst : Nat) : Nat :=
  if src ≤ dst then states <<< (dst - src) else states >>> (src - dst)

def successorMasks (n c : Nat) : List (Nat × Nat × Nat) :=
  (moves n c).map fun (x,y,z) =>
    (on n x &&& on n y &&& (low (1 <<< n) ^^^ on n z),
      (1 <<< x) + (1 <<< y), 1 <<< z)

def layer (masks : List (Nat × Nat × Nat)) (states : Nat) : Nat :=
  masks.foldl (fun union (mask, remove, add) => union ||| offset (states &&& mask) remove add) 0

def iterateStates (f : Nat → Nat) : Nat → Nat → Nat
  | 0, states => states
  | steps + 1, states => iterateStates f steps (f states)

def search (n c hole : Nat) : Nat :=
  let masks := successorMasks n c
  iterateStates (layer masks) (n - 2) (1 <<< (low n - (1 <<< hole)))

/-- No configuration remains after the 17 necessary jumps from hole 9. -/
theorem hole9 : search 19 8 9 = 0 := by decide +kernel

/-- The reflected initial hole at vertex 18 has the same obstruction. -/
theorem hole18 : search 19 8 18 = 0 := by decide +kernel

/-- With initial hole 8 the remaining configurations are single pegs at 12 or 15. -/
theorem hole8 : search 19 8 8 = (1 <<< (1 <<< 12)) ||| (1 <<< (1 <<< 15)) := by
  decide +kernel
end PegSolitaire
