import Mathlib

namespace FortunateWindow
theorem prime_of_window (m q : ℕ) (hm : 1 < m) (hw : m < q^2)
    (hf : ∀ r, Nat.Prime r → r ∣ m → q ≤ r) : Nat.Prime m := by
  by_contra hc
  have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hc
  have hq := hf m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
  nlinarith
theorem exclusion (P m r : ℕ) (h : Nat.Prime (P+m)) (hr : Nat.Prime r)
    (hP : r ∣ P) (hs : r < P+m) : ¬ r ∣ m := by
  intro hm
  have he := (Nat.dvd_prime h).mp (dvd_add hP hm)
  rcases he with h1 | h2
  · exact hr.ne_one h1
  · omega
end FortunateWindow
