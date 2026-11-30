import Mathlib

namespace LehmerLastFactor
theorem extension (P q h f : ℤ) (hq : q ≠ 1) (hh : P-1=(q-1)*h) :
    f*(q-1) ∣ P*q-1 ↔ f ∣ P+h := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    have he : (q-1)*(P+h-f*k)=0 := by linear_combination hk - hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hq))
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    linear_combination (q-1)*hk + hh
end LehmerLastFactor
