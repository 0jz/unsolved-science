import Mathlib

namespace PaleyCurve
theorem factorization {R : Type*} [CommRing R] (a x y : R) :
    (2*x+a-2*y)*(2*x+a+2*y)-a^2 = 4*(x*(x+a)-y^2) := by ring
theorem inverse {F : Type*} [Field F] (h : (2:F) ≠ 0) (a u v : F) :
    let x := (u+v-2*a)/4
    let y := (v-u)/4
    (2*x+a-2*y,2*x+a+2*y) = (u,v) := by
  dsimp
  have h4 : (4:F) ≠ 0 := by convert mul_ne_zero h h using 1 <;> ring
  ext <;> field_simp <;> ring
end PaleyCurve
