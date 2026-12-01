import Mathlib

namespace UnitFractions

def Sol (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

theorem scale {d k : ℕ} (hd : Sol d) (hk : 0 < k) : Sol (d * k) := by
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := hd
  refine ⟨x*k,y*k,z*k, by positivity, by positivity, by positivity, ?_⟩
  push_cast
  simp only [← div_div, ← add_div, h]

theorem primes_suffice :
    (∀ n ≥ 2, Sol n) ↔ ∀ p : ℕ, p.Prime → Sol p := by
  constructor
  · exact fun h p hp => h p hp.two_le
  · intro h n hn
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact scale (h p hp) (by by_contra! h0; simp [show k = 0 by omega] at hn)

private theorem fromProduct {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z)
    (h : 4*x*y*z = n*(y*z+x*z+x*y)) : Sol n := by
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  have eq : (4 : ℚ)*x*y*z = n*(y*z+x*z+x*y) := by exact_mod_cast h
  field_simp
  linarith only [eq]

private theorem class2_0 (k : ℕ) (hk : 0 < k) : Sol (2*k+0) := by
  apply fromProduct (x := (k)) (y := (2*k)) (z := (2*k)) <;> first | positivity | ring

private theorem class3_0 (k : ℕ) (hk : 0 < k) : Sol (3*k+0) := by
  apply fromProduct (x := (k)) (y := (6*k)) (z := (6*k)) <;> first | positivity | ring

private theorem class5_0 (k : ℕ) (hk : 0 < k) : Sol (5*k+0) := by
  apply fromProduct (x := (2*k)) (y := (5*k)) (z := (10*k)) <;> first | positivity | ring

private theorem class7_0 (k : ℕ) (hk : 0 < k) : Sol (7*k+0) := by
  apply fromProduct (x := (2*k)) (y := (28*k)) (z := (28*k)) <;> first | positivity | ring

private theorem class3_2 (k : ℕ) : Sol (3*k+2) := by
  apply fromProduct (x := (k+1)) (y := ((3*k+2))) (z := ((3*k+2)*(k+1))) <;> first | positivity | ring

private theorem class4_3 (k : ℕ) : Sol (4*k+3) := by
  apply fromProduct (x := (k+1)) (y := (2*(4*k+3)*(k+1))) (z := (2*(4*k+3)*(k+1))) <;> first | positivity | ring

private theorem class8_5 (k : ℕ) : Sol (8*k+5) := by
  apply fromProduct (x := (2*(k+1))) (y := ((8*k+5)*(k+1))) (z := (2*(8*k+5)*(k+1))) <;> first | positivity | ring

private theorem class20_13 (k : ℕ) : Sol (20*k+13) := by
  apply fromProduct (x := (2*(3*k+2))) (y := (10*(3*k+2))) (z := (5*(20*k+13)*(3*k+2))) <;> first | positivity | ring

private theorem class20_17 (k : ℕ) : Sol (20*k+17) := by
  apply fromProduct (x := (5*(k+1))) (y := (2*(20*k+17)*(k+1))) (z := (10*(20*k+17)*(k+1))) <;> first | positivity | ring

private theorem class7_3 (k : ℕ) : Sol (7*k+3) := by
  apply fromProduct (x := (2*k+1)) (y := (2*(7*k+3))) (z := (2*(7*k+3)*(2*k+1))) <;> first | positivity | ring

private theorem class7_5 (k : ℕ) : Sol (7*k+5) := by
  apply fromProduct (x := (2*(k+1))) (y := (2*(7*k+5))) (z := ((7*k+5)*(k+1))) <;> first | positivity | ring

private theorem class7_6 (k : ℕ) : Sol (7*k+6) := by
  apply fromProduct (x := (2*(k+1))) (y := (2*(7*k+6))) (z := (2*(7*k+6)*(k+1))) <;> first | positivity | ring

def Exceptional (n : ℕ) : Prop :=
  n % 840 = 1 ∨ n % 840 = 121 ∨ n % 840 = 169 ∨ n % 840 = 289 ∨ n % 840 = 361 ∨ n % 840 = 529

set_option maxRecDepth 4096 in
private theorem cover : ∀ i : Fin 840,
    i.val % 2 = 0 ∨ i.val % 3 = 0 ∨ i.val % 5 = 0 ∨ i.val % 7 = 0 ∨ i.val % 3 = 2 ∨ i.val % 4 = 3 ∨ i.val % 8 = 5 ∨ i.val % 20 = 13 ∨ i.val % 20 = 17 ∨ i.val % 7 = 3 ∨ i.val % 7 = 5 ∨ i.val % 7 = 6 ∨
    Exceptional i.val := by unfold Exceptional; decide

theorem outside_exceptional (n : ℕ) (hn : 2 ≤ n) (he : ¬ Exceptional n) : Sol n := by
  have h := cover ⟨n % 840, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd _ (show 2 ∣ 840 by decide), Nat.mod_mod_of_dvd _ (show 3 ∣ 840 by decide), Nat.mod_mod_of_dvd _ (show 4 ∣ 840 by decide), Nat.mod_mod_of_dvd _ (show 5 ∣ 840 by decide), Nat.mod_mod_of_dvd _ (show 7 ∣ 840 by decide), Nat.mod_mod_of_dvd _ (show 8 ∣ 840 by decide), Nat.mod_mod_of_dvd _ (show 20 ∣ 840 by decide)] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · convert class2_0 (n / 2) (by omega) using 1; omega
  · convert class3_0 (n / 3) (by omega) using 1; omega
  · convert class5_0 (n / 5) (by omega) using 1; omega
  · convert class7_0 (n / 7) (by omega) using 1; omega
  · convert class3_2 (n / 3) using 1; omega
  · convert class4_3 (n / 4) using 1; omega
  · convert class8_5 (n / 8) using 1; omega
  · convert class20_13 (n / 20) using 1; omega
  · convert class20_17 (n / 20) using 1; omega
  · convert class7_3 (n / 7) using 1; omega
  · convert class7_5 (n / 7) using 1; omega
  · convert class7_6 (n / 7) using 1; omega
  · exact (he (by simpa [Exceptional] using h)).elim

theorem exceptional_primes_suffice :
    (∀ n ≥ 2, Sol n) ↔ ∀ p : ℕ, p.Prime → Exceptional p → Sol p := by
  rw [primes_suffice]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp
    by_cases he : Exceptional p
    · exact h p hp he
    · exact outside_exceptional p hp.two_le he

theorem through_1680 (n : ℕ) (hn : 2 ≤ n) (hmax : n ≤ 1680) : Sol n := by
  by_cases he : Exceptional n
  · unfold Exceptional at he
    have h : n = 121 ∨ n = 169 ∨ n = 289 ∨ n = 361 ∨ n = 529 ∨ n = 841 ∨ n = 961 ∨ n = 1009 ∨ n = 1129 ∨ n = 1201 ∨ n = 1369 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨31, 1254, 427614, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨44, 1066, 304876, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨73, 7038, 8734158, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨92, 4750, 4151500, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨133, 23460, 71764140, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨211, 59160, 362000040, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨242, 33232, 124653232, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨253, 85096, 1974822872, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨285, 29260, 99103620, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨306, 15980, 172727820, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨346, 32005, 2368370, by decide, by decide, by decide, by norm_num⟩
  · exact outside_exceptional n hn he

end UnitFractions
