import Init

namespace GutinKim

abbrev Edge := Nat × Nat

def pairs : List Nat → List Edge
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ pairs xs

def inducedEdges (vertices : List Nat) (edges : List Edge) : List Edge :=
  edges.filter (fun (a,b) => vertices.contains a && vertices.contains b)

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (sublists xs).flatMap (fun t => [t,x :: t])

def covers (vertices : List Nat) (matching : List Edge) : Bool :=
  let endpoints := matching.flatMap (fun (a,b) => [a,b])
  endpoints.eraseDups.length == endpoints.length &&
    endpoints.all vertices.contains && vertices.all endpoints.contains

def perfect (vertices : List Nat) (edges : List Edge) : Bool :=
  (sublists (inducedEdges vertices edges)).any (covers vertices)

def satisfies (ports vertices : List Nat) (edges : List Edge) : Bool :=
  ports.eraseDups.length == ports.length && ports.all vertices.contains &&
    perfect vertices edges &&
    (sublists ports).all (fun removed =>
      let survivors := vertices.filter (fun v => !removed.contains v)
      if survivors.isEmpty then true
      else if removed.length == 2 then perfect survivors edges
      else if removed.length >= 3 then !perfect survivors edges
      else true)

def four : List Nat := [0,1,2,3]

theorem printedAxiomsPermitFourVertexFourPortGadget :
    four.length = 4 ∧ (pairs four).length = 6 ∧
    satisfies four four (pairs four) = true := by decide +kernel

theorem thisGadgetDoesNotAllowTheIntendedMatchingInterpretation :
    perfect [] (pairs four) = true := by decide +kernel

def xpFourVertices : List Nat := [0,1,2,3,4,5]

def xpFourEdges : List Edge :=
  [(0,1),(2,4),(0,4),(1,4),(3,5),(0,5),(1,5)]

theorem literalConjectureFailsAtFourPorts :
    satisfies four four (pairs four) = true ∧
    satisfies four xpFourVertices xpFourEdges = true ∧
    four.length < xpFourVertices.length ∧
    (pairs four).length < xpFourEdges.length := by decide +kernel

#print axioms literalConjectureFailsAtFourPorts
#print axioms printedAxiomsPermitFourVertexFourPortGadget
#print axioms thisGadgetDoesNotAllowTheIntendedMatchingInterpretation

end GutinKim
