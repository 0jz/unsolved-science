import Std

/-!
# A boundary-signature test for weighted perfect-matching substitutions

At a boundary of size `b`, a mask in `Fin (2^b)` records the vertices to be
covered on one side. The complementary mask records the vertices to be covered
on the other side. A signature gives the weight sum of the interior matchings
for each mask. The contraction below sums over all compatible mask pairs.

The algebraic test works over any semiring, allowing, for example, rational
edge weights. Its necessity uses just the unit-weight tests concentrated on
one mask. In graph applications these tests are realized by pendant edges.
-/

namespace BoundarySignature
open Lean.Grind

variable {R : Type} [Semiring R]

/-- Sum indexed by all `Fin n`, with the head and tail separated. -/
def sumOver : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => f 0 + sumOver n (fun i => f i.succ)

private theorem sumOver_zero (n : Nat) : sumOver n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumOver, ih, Semiring.add_zero]

private theorem sumOver_scale (n : Nat) (c : R) (f : Fin n → R) :
    sumOver n (fun i => c * f i) = c * sumOver n f := by
  induction n with
  | zero => simp only [sumOver, Semiring.mul_zero]
  | succ n ih => simp only [sumOver, ih, Semiring.left_distrib]

private theorem sumOver_single (n : Nat) (f : Fin n → R) (target : Fin n) :
    sumOver n (fun i => if i = target then f i else 0) = f target := by
  induction n with
  | zero => exact target.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) target
    · simp [sumOver, Fin.succ_ne_zero, sumOver_zero, Semiring.add_zero]
    · have hz : (0 : Fin (n+1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      have hzero (x : R) : 0 + x = x := (Semiring.add_comm 0 x).trans (Semiring.add_zero x)
      simpa [sumOver, hz, hzero] using ih (fun i => f i.succ) j

/-- A mask numbers the subsets by their binary representations. -/
abbrev Mask (b : Nat) := Fin (2 ^ b)

abbrev Signature (b : Nat) (R : Type) := Mask b → R

/-- `s.rev = 2^b - 1 - s` complements every bit of a `b`-bit mask. -/
def contract {b : Nat} (inside outside : Signature b R) : R :=
  sumOver (2 ^ b) (fun s => inside s * outside s.rev)

/-- The signature of a probe which forces a single exterior coverage mask. -/
def probe {b : Nat} (target : Mask b) : Signature b R :=
  fun s => if s = target then 1 else 0

/-- A complementary probe recovers one interior boundary entry. -/
theorem contract_probe {b : Nat} (inside : Signature b R) (target : Mask b) :
    contract inside (probe target.rev) = inside target := by
  unfold contract probe
  have h (s : Mask b) :
      inside s * (if s.rev = target.rev then 1 else 0) =
        (if s = target then inside s else 0) := by
    by_cases hs : s = target <;> simp [hs, Semiring.mul_one, Semiring.mul_zero]
  simp only [h, sumOver_single]

/-- A scalar change in all exterior contractions is equivalent to entrywise
proportionality by that scalar. No cancellation or invertibility is needed. -/
theorem universalSubstitution_iff {b : Nat} (before after : Signature b R) (c : R) :
    (∀ exterior : Signature b R, contract before exterior = c * contract after exterior) ↔
      (∀ s : Mask b, before s = c * after s) := by
  constructor
  · intro hall s
    simpa only [contract_probe] using hall (probe s.rev)
  · intro h exterior
    unfold contract
    simp only [h, Semiring.mul_assoc, sumOver_scale]

/-- For any class of permitted exteriors containing the single-mask probes, the
same criterion is necessary and sufficient. The class can be restricted to
signatures realized by actual graphs. -/
theorem realizableSubstitution_iff {b : Nat} (before after : Signature b R) (c : R)
    (allowed : Signature b R → Prop) (hasProbe : ∀ t, allowed (probe t)) :
    (∀ exterior, allowed exterior → contract before exterior = c * contract after exterior) ↔
      (∀ s : Mask b, before s = c * after s) := by
  constructor
  · intro hall s
    simpa only [contract_probe] using hall (probe s.rev) (hasProbe s.rev)
  · intro h exterior _
    exact (universalSubstitution_iff before after c).mpr h exterior

#print axioms contract_probe
#print axioms universalSubstitution_iff
#print axioms realizableSubstitution_iff
end BoundarySignature


namespace MatchingGluing

/-- The two restrictions of a global perfect matching must each cover their own
interior once and partition the boundary vertices between them.
Degrees here count incidence of the edges selected in each restriction. -/
theorem coverage_iff_boundary_partition
    {L R B : Type} (leftInterior : L → Nat) (rightInterior : R → Nat)
    (leftBoundary rightBoundary : B → Nat) :
    ((∀ u, leftInterior u = 1) ∧ (∀ u, rightInterior u = 1) ∧
      (∀ v, leftBoundary v + rightBoundary v = 1)) ↔
    ∃ belongsToLeft : B → Bool,
      (∀ u, leftInterior u = 1) ∧ (∀ u, rightInterior u = 1) ∧
      (∀ v, leftBoundary v = if belongsToLeft v then 1 else 0) ∧
      (∀ v, rightBoundary v = if belongsToLeft v then 0 else 1) := by
  constructor
  · rintro ⟨hLeft, hRight, hBoundary⟩
    refine ⟨fun v => leftBoundary v == 1, hLeft, hRight, ?_, ?_⟩
    · intro v
      have h := hBoundary v
      by_cases hOne : leftBoundary v = 1
      · simp [hOne]
      · have hZero : leftBoundary v = 0 := by omega
        simp [hZero]
    · intro v
      have h := hBoundary v
      by_cases hOne : leftBoundary v = 1
      · have hZero : rightBoundary v = 0 := by omega
        simp [hOne, hZero]
      · have hZero : leftBoundary v = 0 := by omega
        have hRightOne : rightBoundary v = 1 := by omega
        simp [hZero, hRightOne]
  · rintro ⟨belongsToLeft, hLeft, hRight, hAtLeft, hAtRight⟩
    refine ⟨hLeft, hRight, ?_⟩
    intro v
    cases h : belongsToLeft v <;> simp [hAtLeft v, hAtRight v, h]

theorem left_boundary_determines_pattern {B : Type} (deg : B → Nat) (a b : B → Bool)
    (ha : ∀ v, deg v = if a v then 1 else 0)
    (hb : ∀ v, deg v = if b v then 1 else 0) : a = b := by
  funext v
  have h := (ha v).symm.trans (hb v)
  cases hA : a v <;> cases hB : b v <;> simp_all

/-- Product weights of all possible pairs of local matching choices. -/
def pairingWeights (left right : List Rat) : List Rat :=
  left.flatMap fun x => right.map (x * ·)

private theorem sum_scaled (x : Rat) (ys : List Rat) :
    (ys.map (x * ·)).sum = x * ys.sum := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp [ih, Rat.mul_add]

theorem pairingWeights_sum (left right : List Rat) :
    (pairingWeights left right).sum = left.sum * right.sum := by
  induction left with
  | nil => simp [pairingWeights]
  | cons x xs ih =>
    simp [pairingWeights, List.sum_append, sum_scaled,
      show (xs.flatMap (fun x => right.map (x * ·))).sum = xs.sum * right.sum from ih,
      Rat.add_mul]

/-- Grouping the glued matching choices by their unique terminal pattern
reduces their total weight to the product of the two local traces per pattern. -/
theorem grouped_weights_sum {S : Type} (states : List S) (left right : S → List Rat) :
    (states.flatMap fun state => pairingWeights (left state) (right state)).sum =
    (states.map fun state => (left state).sum * (right state).sum).sum := by
  induction states with
  | nil => simp
  | cons state states ih => simp [List.sum_append, pairingWeights_sum, ih]

#print axioms coverage_iff_boundary_partition
#print axioms left_boundary_determines_pattern
#print axioms grouped_weights_sum

end MatchingGluing
