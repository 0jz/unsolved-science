import Mathlib

namespace WilsonCorrection
theorem product_first_order {R : Type*} [CommRing R] (p : R) (hp : p*p=0)
    (l : List R) : (l.map (fun x => 1-p*x)).prod = 1-p*l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
    linear_combination a*l.sum*hp
theorem paired_term {R : Type*} [CommRing R] (p i inv : R) (h : i*inv=1) :
    i*(p-i) = -i^2*(1-p*inv) := by linear_combination -p*i*h
end WilsonCorrection
