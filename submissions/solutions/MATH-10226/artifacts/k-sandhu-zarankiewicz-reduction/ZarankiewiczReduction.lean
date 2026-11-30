import Mathlib

namespace ZarankiewiczReduction

def halfProd (m : ℕ) : ℕ := (m / 2) * ((m - 1) / 2)
def Z (m n : ℕ) : ℕ := halfProd m * halfProd n

theorem Z_comm (m n : ℕ) : Z m n = Z n m := by
  simp [Z, Nat.mul_comm]

theorem halfProd_even (k : ℕ) : halfProd (2 * k) = k * (k - 1) := by
  cases k with
  | zero => simp [halfProd]
  | succ k => simp [halfProd]; omega

theorem halfProd_odd (k : ℕ) : halfProd (2 * k + 1) = k * k := by
  simp [halfProd]
  omega

theorem Z_eq_zero_of_le_two {m n : ℕ} (h : m ≤ 2 ∨ n ≤ 2) : Z m n = 0 := by
  rcases h with h | h
  · interval_cases m <;> simp [Z, halfProd]
  · interval_cases n <;> simp [Z, halfProd]

theorem Z_three_three : Z 3 3 = 1 := by decide

theorem zarankiewicz_double_counting_even (k n : ℕ) (hk : 2 ≤ k) :
    (2 * k - 2) * Z (2 * k) n = (2 * k) * Z (2 * k - 1) n := by
  have he : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [he, Z, Z, halfProd_even, halfProd_odd]
  have hk1 : k - 1 + 1 = k := by omega
  have hk2 : 2 * k - 2 = 2 * (k - 1) := by omega
  rw [hk2]
  nlinarith

theorem kleitman_odd_to_even_step (cr : ℕ → ℕ → ℕ) (k n : ℕ) (hk : 2 ≤ k)
    (hstep : (2 * k - 2) * cr (2 * k) n ≥ (2 * k) * cr (2 * k - 1) n)
    (hodd : cr (2 * k - 1) n ≥ Z (2 * k - 1) n) :
    cr (2 * k) n ≥ Z (2 * k) n := by
  have h := zarankiewicz_double_counting_even k n hk
  have hp : 0 < 2 * k - 2 := by omega
  have hm := Nat.mul_le_mul_left (2 * k) hodd
  nlinarith

theorem kleitman_symmetric_even_step (cr : ℕ → ℕ → ℕ) (m k : ℕ) (hk : 2 ≤ k)
    (hstep : (2 * k - 2) * cr m (2 * k) ≥ (2 * k) * cr m (2 * k - 1))
    (hodd : cr m (2 * k - 1) ≥ Z m (2 * k - 1)) :
    cr m (2 * k) ≥ Z m (2 * k) := by
  have h := kleitman_odd_to_even_step (fun a b => cr b a) k m hk hstep (by simpa [Z_comm] using hodd)
  simpa [Z_comm] using h

theorem K33_nonplanar_euler : ¬ (9 : ℕ) ≤ 2 * 6 - 4 := by omega

theorem euler_bipartite_difference (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    m * n - (2 * (m + n) - 4) = (m - 2) * (n - 2) := by
  have h1 : m - 2 + 2 = m := by omega
  have h2 : n - 2 + 2 = n := by omega
  have h3 : 2 * (m + n) - 4 + 4 = 2 * (m+n) := by omega
  have h : 2 * (m + n) - 4 ≤ m * n := by
    nlinarith [Nat.zero_le ((m-2)*(n-2))]
  have h4 : m * n - (2 * (m+n) - 4) + (2 * (m+n)-4) = m*n := Nat.sub_add_cancel h
  nlinarith


theorem kleitman_reduction_to_odd_odd (cr : ℕ → ℕ → ℕ)
    (hleft : ∀ m n, 4 ≤ m → (m - 2) * cr m n ≥ m * cr (m - 1) n)
    (hright : ∀ m n, 4 ≤ n → (n - 2) * cr m n ≥ n * cr m (n - 1))
    (hodd : ∀ m n, 3 ≤ m → 3 ≤ n → m % 2 = 1 → n % 2 = 1 → cr m n ≥ Z m n)
    (m n : ℕ) : cr m n ≥ Z m n := by
  by_cases hm : m ≤ 2
  · rw [Z_eq_zero_of_le_two (Or.inl hm)]; omega
  by_cases hn : n ≤ 2
  · rw [Z_eq_zero_of_le_two (Or.inr hn)]; omega
  have hm3 : 3 ≤ m := by omega
  have hn3 : 3 ≤ n := by omega
  have left_odd : ∀ n, 3 ≤ n → n % 2 = 1 → cr m n ≥ Z m n := by
    intro n hn3 hno
    by_cases hmo : m % 2 = 1
    · exact hodd m n hm3 hn3 hmo hno
    · have he : 2 * (m / 2) = m := by omega
      have hk : 2 ≤ m / 2 := by omega
      have hm4 : 4 ≤ m := by omega
      have hp : 3 ≤ m - 1 := by omega
      have ho : (m - 1) % 2 = 1 := by omega
      have hs := hleft m n hm4
      have hb := hodd (m - 1) n hp hn3 ho hno
      rw [← he]
      apply kleitman_odd_to_even_step cr (m / 2) n hk
      · simpa [he] using hs
      · simpa [he] using hb
  by_cases hno : n % 2 = 1
  · exact left_odd n hn3 hno
  · have he : 2 * (n / 2) = n := by omega
    have hk : 2 ≤ n / 2 := by omega
    have hn4 : 4 ≤ n := by omega
    have hp : 3 ≤ n - 1 := by omega
    have ho : (n - 1) % 2 = 1 := by omega
    have hs := hright m n hn4
    have hb := left_odd (n - 1) hp ho
    rw [← he]
    apply kleitman_symmetric_even_step cr m (n / 2) hk
    · simpa [he] using hs
    · simpa [he] using hb

theorem halfProd_eq_sum_choose (m : ℕ) :
    halfProd m = (m / 2).choose 2 + ((m + 1) / 2).choose 2 := by
  have hdiv : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
  have hmod : m % 2 < 2 := Nat.mod_lt _ (by omega)
  have hchoose (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    have h := Nat.mod_add_div (k * (k - 1)) 2
    have heven : (k * (k - 1)) % 2 = 0 := by
      have hk := Nat.mod_lt k (by omega : 0 < 2)
      have hk' := Nat.mod_lt (k - 1) (by omega : 0 < 2)
      by_cases he : k % 2 = 0
      · simp [Nat.mul_mod, he]
      · have hh : (k - 1) % 2 = 0 := by omega
        simp [Nat.mul_mod, hh]
    omega
  by_cases he : m % 2 = 0
  · have hm : m = 2 * (m / 2) := by omega
    have ha : (m + 1) / 2 = m / 2 := by omega
    rw [ha]
    conv_lhs => rw [hm, halfProd_even]
    have h := hchoose (m / 2)
    omega
  · have hm : m = 2 * (m / 2) + 1 := by omega
    have ha : (m + 1) / 2 = m / 2 + 1 := by omega
    rw [ha]
    conv_lhs => rw [hm, halfProd_odd]
    have h := hchoose (m / 2)
    have h' := hchoose (m / 2 + 1)
    have hk : m / 2 + 1 - 1 = m / 2 := by omega
    rw [hk] at h'
    by_cases hz : m / 2 = 0
    · simp [hz]
    · have hkpos : m / 2 - 1 + 1 = m / 2 := by omega
      nlinarith

/-- Each pair of two-element endpoint sets specifies the unique inversion. -/
def quadrantCrossings (a b : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin a)).powersetCard 2).product
    ((Finset.univ : Finset (Fin b)).powersetCard 2)).card

theorem quadrantCrossings_eq (a b : ℕ) :
    quadrantCrossings a b = a.choose 2 * b.choose 2 := by
  simp [quadrantCrossings]

theorem zarankiewicz_drawing_crossings (m n : ℕ) :
    quadrantCrossings (m / 2) (n / 2) +
    quadrantCrossings (m / 2) ((n + 1) / 2) +
    quadrantCrossings ((m + 1) / 2) (n / 2) +
    quadrantCrossings ((m + 1) / 2) ((n + 1) / 2) = Z m n := by
  simp only [quadrantCrossings_eq, Z, halfProd_eq_sum_choose]
  ring

theorem euler_crossing_lower_bound (m n c : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : m * n ≤ (2 * (m + n) - 4) + c) :
    (m - 2) * (n - 2) ≤ c := by
  have hdiff := euler_bipartite_difference m n hm hn
  omega

end ZarankiewiczReduction
