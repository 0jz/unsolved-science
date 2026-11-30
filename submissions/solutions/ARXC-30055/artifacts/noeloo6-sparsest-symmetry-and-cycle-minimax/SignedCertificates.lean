import Mathlib.Data.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SignedCertificates

/-- Fraction-free elimination on the leading pivot, retaining the trailing block. -/
def step (a : Array (Array Int)) (previous : Int) : Array (Array Int) := Id.run do
  let indices := List.range (a.size - 1)
  return (indices.map fun i => (indices.map fun j =>
    (a[0]![0]! * a[i+1]![j+1]! - a[i+1]![0]! * a[0]![j+1]!) / previous).toArray).toArray

def minors : Nat → Array (Array Int) → Int → List Int
  | 0, _, _ => []
  | n+1, a, previous => a[0]![0]! :: minors n (step a previous) a[0]![0]!

def tabulate (n : Nat) (f : Nat → Nat → Int) : Array (Array Int) :=
  ((List.range n).map fun i => ((List.range n).map (f i)).toArray).toArray

/-- Four triangles 012,234,456,678 with their signs on the long edges. -/
def chainEdge (signs : Array Int) (i j : Nat) : Int :=
  let a := min i j
  let b := max i j
  if b == a+1 then 1 else if b == a+2 && a % 2 == 0 then signs[a/2]! else 0

def shifted (signs : Array Int) (direction : Int) : Array (Array Int) :=
  tabulate 9 fun i j => if i == j then 13 else direction * 5 * chainEdge signs i j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem four_triangle_separation :
    minors 9 (shifted #[1,-1,1,-1] (-1)) 1 =
      [13,144,972,9036,82368,844884,3728592,27349596,198963648] ∧
    minors 9 (shifted #[1,-1,1,-1] 1) 1 =
      [13,144,1472,15536,82368,682384,5646592,56346096,198963648] ∧
    minors 9 (shifted #[1,1,-1,-1] (-1)) 1 =
      [13,144,972,9036,10368,-91116,-2121408,-25300404,-269036352] := by decide

/-- Central triangle 012, with one additional triangle attached at each vertex. -/
def flowerEdge (signs : Array Int) (i j : Nat) : Int :=
  let a := min i j
  let b := max i j
  if a == b then 0 else if b < 3 then 1 else
    let hub := (b-3)/2
    if a == hub then (if (b-3)%2 == 0 then 1 else signs[hub]!)
    else if a == b-1 && (b-3)%2 == 1 then 1 else 0

def flowerMinors (signs : Array Int) (direction : Int) : List Int :=
  minors 9 (tabulate 9 fun i j => if i == j then 8 else direction*3*flowerEdge signs i j) 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
/-- Up to permuting the petals, testing the spectral radius at 8/3 singles out one signing. -/
theorem flower_separation :
  (flowerMinors #[-1,-1,-1] 1).all (fun t => 0 < t) = true ∧
  (flowerMinors #[-1,-1,-1] (-1)).all (fun t => 0 < t) = true ∧
  (flowerMinors #[1,-1,-1] (-1)).any (fun t => t < 0) = true ∧
  (flowerMinors #[1,1,-1] (-1)).any (fun t => t < 0) = true ∧
  (flowerMinors #[1,1,1] (-1)).any (fun t => t < 0) = true := by decide

/-- Exponential growth beats the quadratic bound for the path-polynomial gap. -/
theorem path_gap (p : ℕ → ℝ) (base : (4:ℝ) * 3^2 < 9*p 3)
    (growth : ∀ n : ℕ, 3 ≤ n → 2*p n ≤ p (n+1)) :
    ∀ k : ℕ, 4*((k:ℝ)+3)^2 < 9*p (k+3) := by
  intro k
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hp := growth (k+3) (by omega)
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    have step : 4*((k:ℝ)+1+3)^2 < 8*((k:ℝ)+3)^2 := by nlinarith [sq_nonneg (k:ℝ)]
    change 4*((k:ℝ)+1+3)^2 < 9*p (k+3+1)
    linarith

/-- The order-fifteen graph from Mandal’s Corollary 3.7, in its four-block order. -/
def part (i : Nat) : Nat := if i<1 then 0 else if i<6 then 1 else if i<11 then 2 else 3

def originalEdge (i j : Nat) : Bool :=
  let a := min (part i) (part j)
  let b := max (part i) (part j)
  (a == 0 && b == 1) || (a == 0 && b == 3) || (a == 2 && b == 3)

def finalPart (i : Nat) : Nat := if part i == 3 then 0 else part i

def switched (i j : Nat) : Bool := xor (originalEdge i j) (xor (i < 6) (j < 6))

set_option maxRecDepth 4000 in
theorem regular_switch :
    (List.range 15).all (fun i => (List.range 15).all fun j =>
      switched i j == (finalPart i != finalPart j)) = true ∧
    (List.range 15).all (fun i => ((List.range 15).filter (switched i)).length == 10) = true := by decide

/-- The common size is forced by the diagonal of B² = uB - vI, for v ≠ 0. -/
theorem equal_sizes (n u v a b : ℝ) (hv : v ≠ 0)
    (ha : n*a = u*a-v) (hb : n*b = u*b-v) : a=b := by
  have h : (n-u)*(a-b) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with e|e
  · have eq : n=u := sub_eq_zero.mp e
    subst n
    exfalso
    exact hv (by linarith)
  · exact sub_eq_zero.mp e

/-- The two Schur complements at an unsigned baseline have opposite signs. -/
theorem bouquet_test (f d : ℝ) (h : f = 0) :
    (f-d ≤ 0 ∨ f+d ≤ 0) ∧ ((0 ≤ f-d ∧ 0 ≤ f+d) ↔ d=0) := by
  subst f
  constructor
  · rcases le_total d 0 with hd|hd
    · right; linarith
    · left; linarith
  · constructor
    · intro ⟨hl,hr⟩; linarith
    · intro hd; subst d; constructor <;> linarith

/-- Factor the book graph's two-dimensional Schur numerator. -/
theorem book_factor (x m t : ℝ) :
    (x^2-m)^2-(x+t)^2 = (x^2-x-(m+t))*(x^2+x-(m-t)) := by ring

end SignedCertificates
