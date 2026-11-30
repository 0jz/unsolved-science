import Mathlib

namespace AffineFourCubes
def cubeClass (r : Fin 3) : ZMod 9 := if r=0 then 0 else if r=1 then 1 else -1

theorem cube_residue : ∀ x : Fin 9, (x.val : ZMod 9)^3 = cubeClass ⟨x.val%3, Nat.mod_lt _ (by decide)⟩ := by decide

theorem forbidden_slopes : ∀ a b c d : Fin 3,
    cubeClass a + cubeClass b + cubeClass c + cubeClass d = 0 →
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
    (a.val^2+b.val^2+c.val^2+d.val^2)%3 ≠ 0 := by decide

theorem equalSigns : ∀ a b c d : Fin 3,
    let s := cubeClass a + cubeClass b + cubeClass c + cubeClass d
    (s = 4 ∨ s = 5) → a=b ∧ b=c ∧ c=d ∧ a≠0 := by decide

theorem shift_coeff (a b c d w x y z t : ℤ) (cubic : a^3+b^3+c^3+d^3=0)
    (quadratic : a^2*w+b^2*x+c^2*y+d^2*z=0) :
    a^2*(a*t+w)+b^2*(b*t+x)+c^2*(c*t+y)+d^2*(d*t+z)=0 := by
  linear_combination t*cubic + quadratic
end AffineFourCubes
