import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic

namespace LonelyRunner

/-- Distance on the unit circle from the origin. -/
noncomputable def gap (x : ℝ) : ℝ := |x - round x|

private theorem strip {x r : ℝ} (m : ℤ) (hl : (m : ℝ) + r ≤ x)
    (hu : x ≤ (m : ℝ) + 1 - r) : r ≤ gap x := by
  unfold gap
  rcases le_or_gt (round x) m with h | h
  · have h' : (round x : ℝ) ≤ m := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have h' : (m : ℝ) + 1 ≤ round x := by exact_mod_cast (show m + 1 ≤ round x by omega)
    exact le_trans (by linarith) (neg_le_abs _)

theorem one (a : ℝ) (ha : 0 < a) : ∃ t : ℝ, 0 < t ∧ 1/2 ≤ gap (t*a) := by
  refine ⟨1/(2*a), by positivity, strip 0 ?_ ?_⟩ <;> push_cast <;> field_simp <;> linarith

private theorem twoOrdered (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ t : ℝ, 0 < t ∧ 1/3 ≤ gap (t*a) ∧ 1/3 ≤ gap (t*b) := by
  have hs : 0 < a+b := by linarith
  let m : ℤ := ⌈(a+b)/(3*a)⌉
  have hl := Int.le_ceil ((a+b)/(3*a))
  have hu := Int.ceil_lt_add_one ((a+b)/(3*a))
  change _ ≤ (m : ℝ) at hl
  change (m : ℝ) < _ at hu
  have hpos : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hl
  have hlo := (div_le_iff₀ (by positivity : 0 < 3*a)).mp hl
  have hhi : (m : ℝ)*(3*a) ≤ 2*(a+b) := by
    by_cases h : 2*a ≤ b
    · have h' : (m : ℝ)-1 < (a+b)/(3*a) := by linarith
      have := (lt_div_iff₀ (by positivity : 0 < 3*a)).mp h'
      nlinarith
    · have hm : m ≤ 1 := Int.ceil_le.mpr (by push_cast; apply (div_le_iff₀ (by positivity)).mpr; linarith)
      have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast hm
      nlinarith [mul_le_mul_of_nonneg_right hm' ha.le]
  let t := (m : ℝ)/(a+b)
  have hsum : t*a + t*b = m := by dsimp [t]; field_simp
  have h1 : 1/3 ≤ t*a := by dsimp [t]; rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith
  have h2 : t*a ≤ 2/3 := by dsimp [t]; rw [div_mul_eq_mul_div, div_le_iff₀ hs]; linarith
  refine ⟨t, div_pos hpos hs, strip 0 (by push_cast; linarith) (by push_cast; linarith),
    strip (m-1) (by push_cast; linarith) (by push_cast; linarith)⟩

theorem two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ 1/3 ≤ gap (t*a) ∧ 1/3 ≤ gap (t*b) := by
  rcases le_total a b with h | h
  · exact twoOrdered a b ha h
  · obtain ⟨t, ht, hb', ha'⟩ := twoOrdered b a hb h
    exact ⟨t, ht, ha', hb'⟩

theorem consecutive_upper (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ∃ v : ℕ, 0 < v ∧ v ≤ n ∧ gap (t*v) ≤ 1/((n : ℝ)+1) := by
  simpa [gap, mul_comm] using Real.exists_nat_abs_mul_sub_round_le t hn

theorem consecutive_attain (n v : ℕ) (hv : 0 < v) (h : v ≤ n) :
    1/((n : ℝ)+1) ≤ gap ((1/((n : ℝ)+1))*v) := by
  have h1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have h2 : (v : ℝ) ≤ n := by exact_mod_cast h
  apply strip 0 <;> push_cast <;> field_simp <;> linarith

private def Three (a b c : ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ 1/4 ≤ gap (t*a) ∧ 1/4 ≤ gap (t*b) ∧ 1/4 ≤ gap (t*c)

private theorem rotate {a b c : ℕ} (h : Three a b c) : Three b c a := by
  obtain ⟨t, ht, ha, hb, hc⟩ := h
  exact ⟨t, ht, hb, hc, ha⟩

private theorem swap {a b c : ℕ} (h : Three a b c) : Three b a c := by
  obtain ⟨t, ht, ha, hb, hc⟩ := h
  exact ⟨t, ht, hb, ha, hc⟩

private theorem periodic (x : ℝ) (m : ℤ) : gap (x+m) = gap x := by
  simp [gap, round_add_intCast]

private theorem even_shift {v : ℕ} (h : v % 2 = 0) (t : ℝ) :
    gap ((t+1/2)*v) = gap (t*v) := by
  let q : ℕ := v/2
  have hv : v = 2*q := by dsimp [q]; omega
  convert periodic (t*v) (q : ℤ) using 2 <;> push_cast <;>
    nlinarith [show (v : ℝ) = 2*(q : ℝ) by exact_mod_cast hv]

private theorem odd_shift {v : ℕ} (h : v % 2 = 1) (t : ℝ) (m : ℤ)
    (hl : (m : ℝ)-1/4 ≤ t*v) (hu : t*v ≤ (m : ℝ)+1/4) :
    1/4 ≤ gap ((t+1/2)*v) := by
  let q : ℕ := v/2
  have hv : v = 2*q+1 := by dsimp [q]; omega
  have he : (v : ℝ) = 2*(q : ℝ)+1 := by exact_mod_cast hv
  apply strip (m + (q : ℤ)) <;> push_cast <;> nlinarith

private theorem flip {v : ℕ} (h : v % 2 = 1) (t : ℝ) :
    1/4 ≤ gap (t*v) ∨ 1/4 ≤ gap ((t+1/2)*v) := by
  by_cases H : 1/4 ≤ gap (t*v)
  · exact Or.inl H
  · have H' := abs_lt.mp (lt_of_not_ge H : |t*v - round (t*v)| < 1/4)
    exact Or.inr (odd_shift h t (round (t*v)) (by linarith [H'.1]) (by linarith [H'.2]))

private theorem oneOdd {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ea : a%2=0) (eb : b%2=0) (oc : c%2=1) : Three a b c := by
  obtain ⟨t, ht, A, B⟩ := two a b (by positivity) (by positivity)
  rcases flip oc t with C | C
  · exact ⟨t, ht, by linarith, by linarith, C⟩
  · exact ⟨t+1/2, by positivity, by rw [even_shift ea]; linarith,
      by rw [even_shift eb]; linarith, C⟩

private theorem boundary {x : ℝ} (m : ℤ) (h : 4*x = 2*(m : ℝ)+1) :
    1/4 ≤ gap x := by
  have hl : 2*(m/2) ≤ m := by omega
  have hu : m ≤ 2*(m/2)+1 := by omega
  have hl' : 2*((m/2 : ℤ) : ℝ) ≤ m := by exact_mod_cast hl
  have hu' : (m : ℝ) ≤ 2*((m/2 : ℤ) : ℝ)+1 := by exact_mod_cast hu
  apply strip (m/2) <;> linarith

/-- The two odd speeds are ordered, and the last speed is even. -/
private theorem oddPair {a b c : ℕ} (hab : a ≤ b) (hc : 0 < c)
    (oa : a%2=1) (ob : b%2=1) (ec : c%2=0) : Three a b c := by
  have C : (0 : ℝ) < c := by positivity
  have AB : (a : ℝ) ≤ b := by exact_mod_cast hab
  by_cases h : b ≤ c
  · let t : ℝ := 1/(4*c)
    have ht : 0 < t := by dsimp [t]; positivity
    have tc : t*c = 1/4 := by dsimp [t]; field_simp
    have BC : (b : ℝ) ≤ c := by exact_mod_cast h
    have hb := mul_le_mul_of_nonneg_left BC ht.le
    have ha := mul_le_mul_of_nonneg_left AB ht.le
    refine ⟨t+1/2, by positivity, odd_shift oa t 0 ?_ ?_, odd_shift ob t 0 ?_ ?_, ?_⟩
    · push_cast; linarith [show 0 ≤ t*a by positivity]
    · push_cast; linarith
    · push_cast; linarith [show 0 ≤ t*b by positivity]
    · push_cast; linarith
    · rw [even_shift ec, tc]; exact strip 0 (by norm_num) (by norm_num)
  · have CB : (c : ℝ) < b := by exact_mod_cast (Nat.lt_of_not_ge h)
    have B : (0 : ℝ) < b := lt_trans C CB
    -- Choose the first odd quarter of the faster odd runner in the even runner's window.
    let m : ℤ := ⌈((b : ℝ)/c-1)/2⌉
    let t : ℝ := (2*(m : ℝ)+1)/(4*b)
    have ml := Int.le_ceil (((b : ℝ)/c-1)/2)
    have mu := Int.ceil_lt_add_one (((b : ℝ)/c-1)/2)
    change _ ≤ (m : ℝ) at ml
    change (m : ℝ) < _ at mu
    have low : (b : ℝ)/c ≤ 2*(m : ℝ)+1 := by linarith
    have high : 2*(m : ℝ)+1 < (b : ℝ)/c+2 := by linarith
    have lo := (div_le_iff₀ C).mp low
    have hi := (lt_div_iff₀ C).mp (show 2*(m : ℝ)-1 < (b : ℝ)/c by linarith)
    have ht : 0 < t := div_pos (lt_of_lt_of_le (by positivity) low) (by positivity)
    have tc : 1/4 ≤ gap (t*c) := by
      apply strip 0 <;> dsimp [t] <;> rw [div_mul_eq_mul_div] <;>
        first | apply (le_div_iff₀ (by positivity)).mpr | apply (div_le_iff₀ (by positivity)).mpr
      all_goals push_cast; nlinarith
    have tb : 4*(t*b) = 2*(m : ℝ)+1 := by dsimp [t]; field_simp
    rcases flip oa t with A | A
    · exact ⟨t, ht, A, boundary m tb, tc⟩
    · refine ⟨t+1/2, by positivity, A, boundary (m+b) ?_, by rwa [even_shift ec]⟩
      push_cast; linarith only [tb]

theorem three (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ 1/4 ≤ gap (t*a) ∧ 1/4 ≤ gap (t*b) ∧ 1/4 ≤ gap (t*c) := by
  change Three a b c
  have pair : ∀ {x y z : ℕ}, 0 < z → x%2=1 → y%2=1 → z%2=0 → Three x y z := by
    intro x y z hz ox oy ez
    rcases le_total x y with h | h
    · exact oddPair h hz ox oy ez
    · exact swap (oddPair h hz oy ox ez)
  rcases Nat.mod_two_eq_zero_or_one a with ea | oa <;>
    rcases Nat.mod_two_eq_zero_or_one b with eb | ob <;>
    rcases Nat.mod_two_eq_zero_or_one c with ec | oc
  · obtain ⟨t, ht, A, B, C⟩ := three (a/2) (b/2) (c/2) (by omega) (by omega) (by omega)
    have half (v : ℕ) (e : v%2=0) : t/2*v = t*(↑(v/2) : ℝ) := by
      have hv : v = 2*(v/2) := by omega
      have H : (v : ℝ) = 2*(↑(v/2) : ℝ) := by exact_mod_cast hv
      rw [H]; ring
    exact ⟨t/2, by positivity, (half a ea) ▸ A, (half b eb) ▸ B, (half c ec) ▸ C⟩
  · exact oneOdd ha hb ea eb oc
  · exact rotate (oneOdd hc ha ec ea ob)
  · exact rotate (rotate (pair ha ob oc ea))
  · exact rotate (rotate (oneOdd hb hc eb ec oa))
  · exact rotate (pair hb oc oa eb)
  · exact pair hc oa ob ec
  · have good (v : ℕ) (h : v%2=1) : 1/4 ≤ gap ((1/2 : ℝ)*v) := by
      simpa using odd_shift h 0 0 (by norm_num) (by norm_num)
    exact ⟨1/2, by norm_num, good a oa, good b ob, good c oc⟩
termination_by a

end LonelyRunner
