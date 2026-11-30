import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel

namespace AutoparallelLeaves

/-- The commutator of infinitesimal congruences is the congruence generator
of the matrix commutator. The right-hand factors may be arbitrary. -/
theorem action_bracket {R : Type*} [Ring R] (a b u v x : R) :
    a*(b*x+x*v)+(b*x+x*v)*u - (b*(a*x+x*u)+(a*x+x*u)*v) =
    (a*b-b*a)*x + x*(v*u-u*v) := by
  simp only [mul_add, add_mul, sub_mul, mul_sub, mul_assoc]
  abel

def diagonal : Matrix (Fin 3) (Fin 3) ℤ := !![1,0,0; 0,0,0; 0,0,-1]
def coupling : Matrix (Fin 3) (Fin 3) ℤ := !![0,1,0; 1,0,0; 0,0,0]
def bracket (a b : Matrix (Fin 3) (Fin 3) ℤ) := a*b-b*a

set_option maxHeartbeats 500000 in
theorem higher_obstruction :
    bracket (bracket diagonal coupling) coupling =
      !![2,0,0; 0,-2,0; 0,0,0] := by decide

end AutoparallelLeaves
