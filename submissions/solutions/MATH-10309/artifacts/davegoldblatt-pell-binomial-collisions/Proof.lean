import Mathlib

namespace PascalPell
theorem advance (x u : ℤ) (h : x^2-5*u^2 = -4) :
    (161*x+360*u)^2-5*(72*x+161*u)^2 = -4 := by linear_combination h
theorem discriminant (k m : ℤ) :
    m*(m-1)=(m+k+1)*(k+2) ↔ (2*m-k-3)^2=5*k^2+18*k+17 := by
  constructor <;> intro h <;> nlinarith
theorem norm (k u : ℤ) : u^2=5*k^2+18*k+17 ↔ (5*k+9)^2-5*u^2 = -4 := by
  constructor <;> intro h <;> nlinarith
end PascalPell
