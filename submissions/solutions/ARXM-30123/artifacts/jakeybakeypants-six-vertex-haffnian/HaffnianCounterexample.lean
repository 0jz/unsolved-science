import Std

namespace HaffnianCounterexample

abbrev Edge := Nat × Nat
abbrev Matching := List Edge

/-- Each undirected edge has exactly one representative, with smaller endpoint first. -/
def edges : List Edge :=
  (List.range 6).flatMap fun u =>
    ((List.range 6).filter (u < ·)).map fun v => (u, v)

/-- Order-preserving selections of exactly the requested size. -/
def selections : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: rest, k + 1 =>
      ((selections rest k).map (a :: ·)) ++ selections rest (k + 1)

def incident (u : Nat) (e : Edge) : Bool :=
  e.1 == u || e.2 == u

/-- A selection of three edges is a perfect matching when every vertex occurs once. -/
def coversOnce (m : Matching) : Bool :=
  (List.range 6).all fun u => (m.filter (incident u)).length == 1

def isPerfectMatching (m : Matching) : Bool :=
  m.length == 3 && m.all (· ∈ edges) && coversOnce m

def perfectMatchings : List Matching :=
  (selections edges 3).filter coversOnce

def crosses (e : Edge) : Bool :=
  (e.1 < 3 && 3 ≤ e.2) || (e.2 < 3 && 3 ≤ e.1)

def oneCrossing : List Matching :=
  perfectMatchings.filter fun m => (m.filter crosses).length == 1

/-- Entry numerators of the proposed matrix with denominator 9. -/
def splitWeight (u v : Nat) : Nat :=
  if u == v then 0 else if crosses (u, v) then 1 else 3

/-- Entry numerators of the uniform matrix with denominator 5. -/
def uniformWeight (u v : Nat) : Nat := if u == v then 0 else 1

def incidenceCount (ms : List Matching) (u v : Nat) : Nat :=
  (ms.filter fun m => (u, v) ∈ m || (v, u) ∈ m).length

/-- Each product will be divided by the cube of the entry denominator. -/
def hafnianNumerator (weight : Nat → Nat → Nat) : Nat :=
  (perfectMatchings.map fun m => (m.map fun e => weight e.1 e.2).prod).sum

theorem perfectMatchingCount : perfectMatchings.length = 15 := by decide +kernel

theorem oneCrossingCount : oneCrossing.length = 9 := by decide +kernel

theorem oneCrossingCovers : oneCrossing.all isPerfectMatching = true := by decide +kernel

theorem incidenceTable :
    (List.range 6).all (fun u =>
      (List.range 6).all fun v => incidenceCount oneCrossing u v == splitWeight u v) = true := by
  decide +kernel

theorem entryMultiplicity (u v : Nat) (hu : u < 6) (hv : v < 6) :
    incidenceCount oneCrossing u v = splitWeight u v := by
  have hRow := (List.all_eq_true.mp incidenceTable) u (List.mem_range.mpr hu)
  have hEntry := (List.all_eq_true.mp hRow) v (List.mem_range.mpr hv)
  exact beq_iff_eq.mp hEntry

theorem splitNumerator : hafnianNumerator splitWeight = 87 := by decide +kernel

theorem uniformNumerator : hafnianNumerator uniformWeight = 15 := by decide +kernel

theorem rationalGap :
    (hafnianNumerator uniformWeight : Rat) / 5 ^ 3 -
      (hafnianNumerator splitWeight : Rat) / 9 ^ 3 = (4 : Rat) / 6075 := by
  rw [splitNumerator, uniformNumerator]
  decide +kernel

/-- The split matrix belongs to the polytope by the explicit average of matchings.
After multiplication by the positive common denominator its hafnian is smaller. -/
theorem counterexample :
    ∃ ms : List Matching,
      ms.length = 9 ∧
      ms.all isPerfectMatching = true ∧
      (∀ u v : Nat, u < 6 → v < 6 → incidenceCount ms u v = splitWeight u v) ∧
      hafnianNumerator splitWeight * 5 ^ 3 < hafnianNumerator uniformWeight * 9 ^ 3 := by
  refine ⟨oneCrossing, oneCrossingCount, oneCrossingCovers, entryMultiplicity, ?_⟩
  rw [splitNumerator, uniformNumerator]
  decide +kernel

#print axioms perfectMatchingCount
#print axioms entryMultiplicity
#print axioms splitNumerator
#print axioms uniformNumerator
#print axioms rationalGap
#print axioms counterexample

end HaffnianCounterexample
