import Mathlib

namespace FifthPowerRepresentation
theorem completed_square {R : Type*} [CommRing R] (x y : R) :
    16*(x^5+y^5) + 4*(x+y)^5 =
      5*(x+y)*((x+y)^2+(y-x)^2)^2 := by ring
theorem sum_factor {R : Type*} [CommRing R] (x y : R) :
    x^5+y^5 = (x+y)*(x^4-x^3*y+x^2*y^2-x*y^3+y^4) := by ring
theorem converse (x y S : ℤ) (h : 16*S + 4*(x+y)^5 =
    5*(x+y)*((x+y)^2+(y-x)^2)^2) : S = x^5+y^5 := by
  linarith [completed_square x y]
end FifthPowerRepresentation
