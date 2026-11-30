import Mathlib

namespace CosetPartition
theorem no_single_nonmultiple (p total a rest : ℕ)
    (he : a + rest = total) (ht : p ∣ total) (hr : p ∣ rest) : p ∣ a := by
  exact (Nat.dvd_add_iff_left hr).2 (he ▸ ht)
end CosetPartition
