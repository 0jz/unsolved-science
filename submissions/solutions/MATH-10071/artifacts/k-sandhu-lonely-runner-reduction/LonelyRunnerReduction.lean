import Mathlib

namespace LonelyRunnerReduction

noncomputable def torusDist (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

theorem torusDist_nonneg (x : ℝ) : 0 ≤ torusDist x := by
  unfold torusDist
  exact le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

theorem torusDist_le_half (x : ℝ) : torusDist x ≤ 1 / 2 := by
  unfold torusDist
  rcases le_total (Int.fract x) (1 / 2) with h | h
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

theorem torusDist_add_int (x : ℝ) (m : ℤ) : torusDist (x + m) = torusDist x := by
  simp [torusDist]

theorem torusDist_le_abs_sub_int (x : ℝ) (m : ℤ) : torusDist x ≤ |x - m| := by
  rw [torusDist, ← abs_sub_round_eq_min]
  exact round_le x m

theorem exists_int_torusDist_eq (x : ℝ) : ∃ m : ℤ, torusDist x = |x - m| := by
  exact ⟨round x, (abs_sub_round_eq_min x).symm⟩

theorem torusDist_neg (x : ℝ) : torusDist (-x) = torusDist x := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_int_torusDist_eq x
    rw [hm]
    have h := torusDist_le_abs_sub_int (-x) (-m)
    have he : -x - ((-m : ℤ) : ℝ) = -(x - m) := by push_cast; ring
    rwa [he, abs_neg] at h
  · obtain ⟨m, hm⟩ := exists_int_torusDist_eq (-x)
    rw [hm]
    have h := torusDist_le_abs_sub_int x (-m)
    have he : x - ((-m : ℤ) : ℝ) = -(-x - m) := by push_cast; ring
    rwa [he, abs_neg] at h

theorem torusDist_ge_iff (x δ : ℝ) : δ ≤ torusDist x ↔ δ ≤ Int.fract x ∧ Int.fract x ≤ 1 - δ := by
  simp only [torusDist, le_min_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

def LonelyAt {k : ℕ} (v : Fin k → ℝ) (i : Fin k) (t : ℝ) : Prop :=
  ∀ j : Fin k, j ≠ i → (1 : ℝ) / k ≤ torusDist (t * (v j - v i))

def LonelyReduced {n : ℕ} (w : Fin n → ℝ) (t : ℝ) : Prop :=
  ∀ j : Fin n, (1 : ℝ) / (n + 1) ≤ torusDist (t * w j)

theorem frame_shift_reduction {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (t : ℝ) :
    LonelyAt v i t ↔ LonelyReduced (fun j : Fin n => v (i.succAbove j) - v i) t := by
  simp only [LonelyAt, LonelyReduced, Nat.cast_add, Nat.cast_one]
  constructor
  · intro h j
    exact h (i.succAbove j) (Fin.succAbove_ne i j)
  · intro h j hj
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hj
    exact h z

theorem abs_speed_reduction {n : ℕ} (w : Fin n → ℝ) (t : ℝ) :
    LonelyReduced (fun j => |w j|) t ↔ LonelyReduced w t := by
  unfold LonelyReduced
  have h (j : Fin n) : torusDist (t * |w j|) = torusDist (t * w j) := by
    rcases le_total 0 (w j) with hj | hj
    · rw [abs_of_nonneg hj]
    · rw [abs_of_nonpos hj, mul_neg, torusDist_neg]
  simp only [h]

theorem scale_reduction {n : ℕ} (w : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    (∃ t : ℝ, 0 < t ∧ LonelyReduced (fun j => c * w j) t) ↔
    (∃ t : ℝ, 0 < t ∧ LonelyReduced w t) := by
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t * c, mul_pos ht hc, ?_⟩
    simpa only [LonelyReduced, mul_assoc] using h
  · rintro ⟨t, ht, h⟩
    refine ⟨t / c, div_pos ht hc, ?_⟩
    simpa only [LonelyReduced, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hc)] using h

theorem lonely_runner_n1 (w : Fin 1 → ℝ) (hw : w 0 ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ LonelyReduced w t := by
  let t : ℝ := 1 / (2 * |w 0|)
  have hp : 0 < |w 0| := abs_pos.mpr hw
  have ht : 0 < t := by dsimp [t]; positivity
  have hprod : t * |w 0| = 1 / 2 := by
    dsimp [t]
    field_simp
  refine ⟨t, ht, (abs_speed_reduction w t).mp ?_⟩
  intro j
  have : j = 0 := Subsingleton.elim _ _
  subst j
  rw [hprod]
  have hf : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr (by norm_num)
  norm_num [torusDist, hf]

theorem standard_speeds_lonely (n : ℕ) (hn : 1 ≤ n) :
    LonelyReduced (fun j : Fin n => (j.1 + 1 : ℝ)) (1 / (n + 1 : ℝ)) := by
  intro j
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hj : (j.1 : ℝ) + 1 ≤ n := by
    exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ (1 / (n + 1 : ℝ)) * (j.1 + 1) := by positivity
  have hq1 : (1 / (n + 1 : ℝ)) * (j.1 + 1) < 1 := by
    rw [one_div, inv_mul_lt_one₀ hn0]
    linarith
  rw [torusDist_ge_iff, Int.fract_eq_self.mpr ⟨hq0, hq1⟩]
  constructor <;> field_simp <;> nlinarith

private theorem dist_of_window (x : ℝ) (m : ℤ)
    (hl : (m : ℝ) + 1 / 3 ≤ x) (hu : x ≤ (m : ℝ) + 2 / 3) :
    (1 : ℝ) / 3 ≤ torusDist x := by
  have h0 : (0 : ℝ) ≤ x - m := by linarith
  have h1 : x - m < 1 := by linarith
  have hf : Int.fract (x - m) = x - m := Int.fract_eq_self.mpr ⟨h0, h1⟩
  have hd : torusDist (x - m) = torusDist x := by
    simpa only [sub_eq_add_neg, ← Int.cast_neg] using torusDist_add_int x (-m)
  rw [← hd, torusDist_ge_iff, hf]
  constructor <;> linarith

theorem lonely_runner_n2 (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ t : ℝ, 0 < t ∧ (1 : ℝ) / 3 ≤ torusDist (t * a) ∧
      (1 : ℝ) / 3 ≤ torusDist (t * b) := by
  have hb : 0 < b := by linarith
  by_cases h : b < 2 * a
  · refine ⟨1 / (3 * a), by positivity, ?_, ?_⟩
    · apply dist_of_window _ 0 <;> push_cast <;> field_simp <;> linarith
    · apply dist_of_window _ 0 <;> push_cast <;> field_simp <;> linarith
  · let r : ℝ := b / (3 * a)
    let m : ℤ := ⌊r⌋
    have hr0 : 2 / 3 ≤ r := by
      dsimp [r]
      rw [le_div_iff₀ (by positivity : 0 < 3 * a)]
      linarith
    have hfloor : (m : ℝ) ≤ r := Int.floor_le r
    have hceil : r < (m : ℝ) + 1 := Int.lt_floor_add_one r
    have hr : b = 3 * a * r := by dsimp [r]; field_simp
    let y : ℝ := if r ≤ (m : ℝ) + 2 / 3 then max r ((m : ℝ) + 1 / 3) else (m : ℝ) + 4 / 3
    have hyr : r ≤ y := by
      dsimp [y]
      split_ifs with hh
      · exact le_max_left _ _
      · linarith
    have hyupper : y ≤ r + 2 / 3 := by
      dsimp [y]
      split_ifs with hh
      · exact max_le (by linarith) (by linarith)
      · linarith
    have hy2r : y ≤ 2 * r := by linarith
    have hypos : 0 < y := by linarith
    have hywindow : ∃ z : ℤ, (z : ℝ) + 1 / 3 ≤ y ∧ y ≤ (z : ℝ) + 2 / 3 := by
      dsimp [y]
      split_ifs with hh
      · exact ⟨m, le_max_right _ _, max_le hh (by linarith)⟩
      · refine ⟨m + 1, ?_, ?_⟩ <;> push_cast <;> linarith
    refine ⟨y / b, div_pos hypos hb, ?_, ?_⟩
    · apply dist_of_window _ 0 <;> push_cast
      · rw [div_mul_eq_mul_div, le_div_iff₀ hb]
        nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hyr)]
      · rw [div_mul_eq_mul_div, div_le_iff₀ hb]
        nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hy2r)]
    · obtain ⟨z, hz1, hz2⟩ := hywindow
      apply dist_of_window _ z
      · simpa [div_mul_cancel₀ _ (ne_of_gt hb)] using hz1
      · simpa [div_mul_cancel₀ _ (ne_of_gt hb)] using hz2

theorem standard_speeds_tight (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ∃ j : Fin n, torusDist (t * (j.1 + 1 : ℝ)) ≤ 1 / (n + 1 : ℝ) := by
  obtain ⟨k, hk0, hkn, hk⟩ := Real.exists_nat_abs_mul_sub_round_le t (by omega : 0 < n)
  refine ⟨⟨k - 1, by omega⟩, ?_⟩
  have he : k - 1 + 1 = k := by omega
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast he
  rw [hcast, mul_comm]
  exact (torusDist_le_abs_sub_int _ _).trans hk

private theorem dist_of_window_gen (x δ : ℝ) (hδ0 : 0 < δ) (m : ℤ)
    (hl : (m : ℝ) + δ ≤ x) (hu : x ≤ (m : ℝ) + 1 - δ) :
    δ ≤ torusDist x := by
  have h0 : (0 : ℝ) ≤ x - m := by linarith
  have h1 : x - m < 1 := by linarith
  have hf : Int.fract (x - m) = x - m := Int.fract_eq_self.mpr ⟨h0, h1⟩
  have hd : torusDist (x - m) = torusDist x := by
    simpa only [sub_eq_add_neg, ← Int.cast_neg] using torusDist_add_int x (-m)
  rw [← hd, torusDist_ge_iff, hf]
  constructor <;> linarith

/-- Lacunary (geometric-growth) Lonely Runner Theorem for all `n ≥ 2`:
    if positive real speeds satisfy `w_{i+1} ≥ (2n / (n - 1)) * w_i` (in particular
    `w_{i+1} ≥ 4 * w_i` for `n ≥ 2`, or `w_{i+1} ≥ 3 * w_i` for `n ≥ 3`), then a
    nested-interval construction yields a positive lonely time `t > 0`. -/
theorem lonely_runner_lacunary {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ)
    (hw0 : 0 < w ⟨0, by omega⟩)
    (hlac : ∀ i : Fin n, ∀ h : i.1 + 1 < n,
      (2 * n : ℝ) / (n - 1 : ℝ) * w i ≤ w ⟨i.1 + 1, h⟩) :
    ∃ t : ℝ, 0 < t ∧ LonelyReduced w t := by
  set δ : ℝ := 1 / (n + 1 : ℝ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn_add_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_half : 2 * δ < 1 := by
    dsimp [δ]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [mul_one_div, div_lt_one hn_add_pos]
    linarith
  have hratio_pos : (0 : ℝ) < (2 * n : ℝ) / (n - 1 : ℝ) := by positivity
  have hw_pos : ∀ k : ℕ, ∀ hk : k < n, 0 < w ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact hw0
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hprev := ih hk'
      have hstep := hlac ⟨k, hk'⟩ hk
      exact lt_of_lt_of_le (mul_pos hratio_pos hprev) hstep
  have hratio_id : (1 - 2 * δ) * ((2 * n : ℝ) / (n - 1 : ℝ)) = 2 - 2 * δ := by
    dsimp [δ]
    field_simp [ne_of_gt hn_add_pos, ne_of_gt hn1_pos]
    ring
  have hnested : ∀ k : ℕ, ∀ hk : k < n,
      ∃ m : ℤ,
        0 < ((m : ℝ) + δ) / w ⟨k, hk⟩ ∧
        ∀ t : ℝ, ((m : ℝ) + δ) / w ⟨k, hk⟩ ≤ t → t ≤ ((m : ℝ) + 1 - δ) / w ⟨k, hk⟩ →
          ∀ j : Fin n, j.1 ≤ k → δ ≤ torusDist (t * w j) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨0, ?_, ?_⟩
      · simp only [Int.cast_zero, zero_add]
        exact div_pos hδ0 (hw_pos 0 hk)
      · intro t ht1 ht2 j hj
        have hj0 : j = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
        rw [hj0]
        have hwk := hw_pos 0 hk
        apply dist_of_window_gen _ δ hδ0 0
        · simp only [Int.cast_zero, zero_add]
          exact (div_le_iff₀ hwk).mp (by simpa using ht1)
        · simp only [Int.cast_zero, zero_add]
          exact (le_div_iff₀ hwk).mp (by simpa using ht2)
    | succ k ih =>
      intro hk1
      have hk : k < n := by omega
      obtain ⟨m, hm_pos, hm_ok⟩ := ih hk
      set wk := w ⟨k, hk⟩
      set wk1 := w ⟨k + 1, hk1⟩
      have hwk : 0 < wk := hw_pos k hk
      have hwk1 : 0 < wk1 := hw_pos (k + 1) hk1
      set lo : ℝ := ((m : ℝ) + δ) / wk
      set hi : ℝ := ((m : ℝ) + 1 - δ) / wk
      let m' : ℤ := ⌈lo * wk1 - δ⌉
      have hle_ceil : lo * wk1 - δ ≤ (m' : ℝ) := Int.le_ceil _
      have hceil_lt : (m' : ℝ) < lo * wk1 - δ + 1 := Int.ceil_lt_add_one _
      have hlo_le : lo ≤ ((m' : ℝ) + δ) / wk1 := by
        rw [le_div_iff₀ hwk1]
        linarith
      have hgap : 2 - 2 * δ ≤ (hi - lo) * wk1 := by
        have hsub : hi - lo = (1 - 2 * δ) / wk := by
          dsimp [lo, hi]; ring
        rw [hsub, div_mul_eq_mul_div, le_div_iff₀ hwk]
        have hstep : (2 * n : ℝ) / (n - 1 : ℝ) * wk ≤ wk1 := hlac ⟨k, hk⟩ hk1
        have h12 : 0 ≤ 1 - 2 * δ := by linarith
        calc (2 - 2 * δ) * wk
            = (1 - 2 * δ) * ((2 * n : ℝ) / (n - 1 : ℝ) * wk) := by
              rw [← mul_assoc, hratio_id]
          _ ≤ (1 - 2 * δ) * wk1 := mul_le_mul_of_nonneg_left hstep h12
      have hhi_le : ((m' : ℝ) + 1 - δ) / wk1 ≤ hi := by
        rw [div_le_iff₀ hwk1]
        linarith
      refine ⟨m', lt_of_lt_of_le hm_pos hlo_le, ?_⟩
      intro t ht1 ht2 j hj
      by_cases hjk : j.1 ≤ k
      · exact hm_ok t (le_trans hlo_le ht1) (le_trans ht2 hhi_le) j hjk
      · have hj_eq : j = ⟨k + 1, hk1⟩ := Fin.ext (by dsimp; omega)
        rw [hj_eq]
        apply dist_of_window_gen _ δ hδ0 m'
        · exact (div_le_iff₀ hwk1).mp ht1
        · exact (le_div_iff₀ hwk1).mp ht2
  obtain ⟨m, hm_pos, hm_ok⟩ := hnested (n - 1) (by omega)
  have hwn : 0 < w ⟨n - 1, by omega⟩ := hw_pos (n - 1) (by omega)
  refine ⟨((m : ℝ) + δ) / w ⟨n - 1, by omega⟩, hm_pos, ?_⟩
  intro j
  refine hm_ok _ (le_refl _) ?_ j (by omega)
  exact div_le_div_of_nonneg_right (by linarith) hwn.le

end LonelyRunnerReduction








