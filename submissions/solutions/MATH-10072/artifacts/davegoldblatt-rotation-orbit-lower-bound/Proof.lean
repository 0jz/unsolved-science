import Mathlib

namespace FourSymbolSuperpermutation
def shift (p : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (p.2.1,p.2.2.1,p.1,p.2.2.2)
theorem three_steps (p : ℕ × ℕ × ℕ × ℕ) : shift (shift (shift p)) = p := rfl

def witness : List ℕ := [1,2,3,4,1,2,3,1,4,2,3,1,2,4,3,1,2,1,3,4,2,1,3,2,4,1,3,2,1,4,3,2,1]
set_option maxRecDepth 10000 in
theorem upper_bound : witness.length = 33 ∧
    ((List.range 4).all (fun a => (List.range 4).all (fun b => (List.range 4).all (fun c =>
    (List.range 4).all (fun d => a == b || a == c || a == d || b == c || b == d ||
    c == d || (List.range 30).any (fun i => (witness.drop i).take 4 ==
    [a+1,b+1,c+1,d+1])))))) = true := by decide
end FourSymbolSuperpermutation
