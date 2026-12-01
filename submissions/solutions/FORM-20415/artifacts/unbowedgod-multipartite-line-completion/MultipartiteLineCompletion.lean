import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Order.Lattice.Nat

/-!
# Line completion numbers of complete multipartite graphs

Source: J. Bagga, L. Beineke, "New results and open problems in line graphs", AKCE Int. J. Graphs
Comb. 19(3) (2022), 182-190, doi 10.1080/09728600.2022.2093146, Section 3.

* `conjecture1` ... `conjecture8`: the eight tripartite conjectures of Section 3, for every `k`.
* `beta_even`, `beta_odd_equal`: Theorems 3.8 and 3.9 in the `n`-partite case, for every `n`
  (the closing conjecture of the paper).
* `beta_le_balanced`, `beta_nearly_equal`: a Turan-type upper bound for every `r`, and the exact
  value when part sizes differ by at most one.
* `superLineGraph_eq_top_iff`, `lc_completeMultipartite`: `lc(K_r) = beta r + 1`, from the
  definition of the super line graph.

Not answered here: Open Problems 1 and 2 of the paper (recognition algorithms), and `beta` for
general odd/mixed part sizes.
-/

open Finset

namespace LineCompletion

/-- Number of edges of the complete `n`-partite graph with part sizes `a`. -/
def e2 {n : ℕ} (a : Fin n → ℕ) : ℕ := ∑ i, ∑ j, if i < j then a i * a j else 0

/-- `β(r₁,…,rₙ)`: the maximum over `0 ≤ a ≤ r` of the smaller of `e2 a` and `e2 (r - a)`. -/
def beta {n : ℕ} (r : Fin n → ℕ) : ℕ :=
  (Fintype.piFinset fun i => range (r i + 1)).sup fun a => min (e2 a) (e2 fun i => r i - a i)

section basic
variable {n : ℕ}

lemma le_beta {r a : Fin n → ℕ} {m : ℕ} (ha : ∀ i, a i ≤ r i) (h₁ : m ≤ e2 a)
    (h₂ : m ≤ e2 fun i => r i - a i) : m ≤ beta r :=
  (le_min h₁ h₂).trans <| Finset.le_sup (f := fun a => min (e2 a) (e2 fun i => r i - a i))
    (Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le (ha i)))

lemma beta_le {r : Fin n → ℕ} {m : ℕ}
    (h : ∀ a b : Fin n → ℕ, (∀ i, a i + b i = r i) → m < e2 a → e2 b ≤ m) : beta r ≤ m := by
  refine Finset.sup_le fun a ha => ?_
  have ha' : ∀ i, a i ≤ r i := fun i =>
    Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 ha i))
  rcases le_or_gt (e2 a) m with hm | hm
  · exact (min_le_left _ _).trans hm
  · exact (min_le_right _ _).trans (h a _ (fun i => Nat.add_sub_cancel' (ha' i)) hm)

/-- `Σ_{i<j} v_i v_j` over the integers. -/
def q2 (v : Fin n → ℤ) : ℤ := ∑ i, ∑ j, if i < j then v i * v j else 0

lemma two_q2 (v : Fin n → ℤ) : 2 * q2 v + ∑ i, v i ^ 2 = (∑ i, v i) ^ 2 := by
  have h1 : q2 v = ∑ i, ∑ j, if j < i then v i * v j else 0 := by
    unfold q2; rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [mul_comm]
  have h2 : ∑ i, v i ^ 2 = ∑ i, ∑ j, if i = j then v i * v j else 0 := by
    simp [sq]
  rw [two_mul]
  nth_rw 2 [h1]
  rw [h2]
  unfold q2
  rw [sq, sum_mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

lemma e2_cast (a : Fin n → ℕ) : (e2 a : ℤ) = q2 fun i => (a i : ℤ) := by
  simp [e2, q2]

lemma two_e2 (a : Fin n → ℕ) :
    2 * (e2 a : ℤ) + ∑ i, (a i : ℤ) ^ 2 = (∑ i, (a i : ℤ)) ^ 2 := by
  rw [e2_cast]; exact two_q2 _

/-- Balanced vectors maximise `e2` for a given sum, and the maximum is monotone in the sum. -/
lemma e2_le_balanced {a t : Fin n → ℕ} {q : ℕ} (ht : ∀ i, t i = q ∨ t i = q + 1)
    (hs : ∑ i, a i ≤ ∑ i, t i) : e2 a ≤ e2 t := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : e2 a = 0 := by
      unfold e2
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right ?_
      have hi := i.2; have hj := j.2
      rw [Fin.lt_def]; omega
    omega
  have hta : ∑ i, (t i : ℤ) ^ 2 = (2 * q + 1) * ∑ i, (t i : ℤ) - n * (q * (q + 1)) := by
    have : ∀ i, (t i : ℤ) ^ 2 = (2 * q + 1) * (t i : ℤ) - q * (q + 1) := fun i => by
      rcases ht i with h | h <;> rw [h] <;> push_cast <;> ring
    rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, ← mul_sum]
    simp
  have haa : (2 * q + 1) * ∑ i, (a i : ℤ) - n * (q * (q + 1)) ≤ ∑ i, (a i : ℤ) ^ 2 := by
    have : ∀ i, (2 * q + 1) * (a i : ℤ) - q * (q + 1) ≤ (a i : ℤ) ^ 2 := fun i => by
      have h : 0 ≤ ((a i : ℤ) - q) * ((a i : ℤ) - q - 1) := by
        rcases le_or_gt (a i : ℤ) q with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      nlinarith
    calc _ = ∑ i, ((2 * q + 1) * (a i : ℤ) - q * (q + 1)) := by
            rw [sum_sub_distrib, ← mul_sum]; simp
      _ ≤ _ := sum_le_sum fun i _ => this i
  have e1 := two_e2 a
  have e2' := two_e2 t
  have hs' : ∑ i, (a i : ℤ) ≤ ∑ i, (t i : ℤ) := by exact_mod_cast hs
  have hT : 2 * (q : ℤ) ≤ ∑ i, (t i : ℤ) := by
    have h1 : ∑ _i : Fin n, (q : ℤ) ≤ ∑ i, (t i : ℤ) :=
      sum_le_sum fun i _ => by rcases ht i with h | h <;> omega
    have h2 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    simp at h1
    nlinarith
  have hsq : 0 ≤ ∑ i, (a i : ℤ) ^ 2 := sum_nonneg fun i _ => by positivity
  have hS0 : 0 ≤ ∑ i, (a i : ℤ) := sum_nonneg fun i _ => by positivity
  generalize ∑ i, (a i : ℤ) = s at *
  generalize ∑ i, (t i : ℤ) = T at *
  generalize ∑ i, (a i : ℤ) ^ 2 = sq at *
  generalize ∑ i, (t i : ℤ) ^ 2 = tq at *
  have key : (e2 a : ℤ) ≤ e2 t := by
    rcases hS0.eq_or_lt with h0 | h0
    · subst h0
      nlinarith
    · rcases hs'.eq_or_lt with h | h
      · subst h; linarith
      · nlinarith [mul_nonneg (show 0 ≤ T - s by omega) (show 0 ≤ T + s - 2 * q - 1 by omega)]
  exact_mod_cast key

/-- Upper bound: `β(r) ≤ e2 t` for a balanced vector `t` of sum `⌊Σr/2⌋`
(that is, `β(r)` is at most the Turán number `t_n(⌊Σr/2⌋)`). -/
theorem beta_le_balanced {r t : Fin n → ℕ} {q : ℕ} (ht : ∀ i, t i = q ∨ t i = q + 1)
    (hs : ∑ i, t i = (∑ i, r i) / 2) : beta r ≤ e2 t := by
  refine beta_le fun a b hab hlt => ?_
  have hsum : ∑ i, a i + ∑ i, b i = ∑ i, r i := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => hab i
  rcases Nat.lt_or_ge (∑ i, t i) (∑ i, a i) with h | h
  · exact e2_le_balanced ht (by omega)
  · exact absurd (e2_le_balanced ht h) (by omega)

/-- **Parts differing by at most one.** If every part has size `m` or `m + 1`, then `β(r) = e2 t`
for every balanced vector `t` of sum `⌊Σr/2⌋`. -/
theorem beta_nearly_equal {r t : Fin n → ℕ} {m q : ℕ} (hr : ∀ i, r i = m ∨ r i = m + 1)
    (ht : ∀ i, t i = q ∨ t i = q + 1) (hs : ∑ i, t i = (∑ i, r i) / 2) : beta r = e2 t := by
  refine le_antisymm (beta_le_balanced ht hs) ?_
  obtain ⟨P, hPO, hPc⟩ := exists_subset_card_eq
    (s := univ.filter fun i => r i % 2 = 1) (n := #(univ.filter fun i => r i % 2 = 1) / 2)
    (Nat.div_le_self _ _)
  have hP : ∀ i ∈ P, r i % 2 = 1 := fun i hi => (mem_filter.1 (hPO hi)).2
  set a : Fin n → ℕ := fun i => r i / 2 + if i ∈ P then 1 else 0 with ha
  have har : ∀ i, a i ≤ r i := fun i => by
    by_cases h : i ∈ P
    · have := hP i h; simp only [ha, h, ite_true]; omega
    · simp only [ha, h, ite_false]; omega
  have hsa : ∑ i, a i = ∑ i, r i / 2 + #P := by
    simp [ha, sum_add_distrib]
  have hsr : ∑ i, r i = 2 * ∑ i, r i / 2 + #(univ.filter fun i => r i % 2 = 1) := by
    rw [card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  have hsb : ∑ i, a i + ∑ i, (r i - a i) = ∑ i, r i := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => Nat.add_sub_cancel' (har i)
  have hq : ∃ q', (∀ i, a i = q' ∨ a i = q' + 1) ∧ ∀ i, r i - a i = q' ∨ r i - a i = q' + 1 := by
    refine ⟨m / 2, fun i => ?_, fun i => ?_⟩
    all_goals
      by_cases h : i ∈ P
      · have := hP i h; simp only [ha, h, ite_true]; rcases hr i with h' | h' <;> omega
      · simp only [ha, h, ite_false]
        rcases hr i with h' | h' <;> omega
  obtain ⟨q', hqa, hqb⟩ := hq
  exact le_beta har (e2_le_balanced hqa (by omega)) (e2_le_balanced hqb (by omega))

/-- **Theorem 3.9 in the n-partite case**: all `n` parts of size `2k+1`. The optimum takes `k + 1`
vertices in `⌊n/2⌋` of the parts and `k` in the others. -/
theorem beta_odd_equal (n k : ℕ) :
    beta (fun _ : Fin n => 2 * k + 1) = e2 fun i : Fin n => if i.val < n / 2 then k + 1 else k := by
  refine beta_nearly_equal (m := 2 * k + 1) (q := k) (fun _ => .inl rfl)
    (fun i => by split_ifs <;> simp) ?_
  have h1 : ∀ i : Fin n, (if i.val < n / 2 then k + 1 else k) = k + if i.val < n / 2 then 1 else 0 :=
    fun i => by split_ifs <;> rfl
  have h2 : ∑ i : Fin n, (if i.val < n / 2 then 1 else 0) = n / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < n / 2 then 1 else 0) n, ← card_filter,
      show (range n).filter (· < n / 2) = range (n / 2) by ext; simp; omega, card_range]
  rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, h2]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [show n * (2 * k + 1) = 2 * (n * k) + n by ring]
  omega

/-- Closed form of the value in `beta_odd_equal`, with `u = ⌊n/2⌋`:
`2β = (nk+u)² - (u(k+1)² + (n-u)k²)`. -/
theorem beta_odd_equal_closed (n k : ℕ) :
    2 * (beta (fun _ : Fin n => 2 * k + 1) : ℤ)
      = (n * k + (n / 2 : ℕ)) ^ 2 - ((n / 2 : ℕ) * (k + 1) ^ 2 + (n - (n / 2 : ℕ)) * k ^ 2) := by
  rw [beta_odd_equal]
  have h := two_e2 fun i : Fin n => if i.val < n / 2 then k + 1 else k
  have h2 : ∑ i : Fin n, (if i.val < n / 2 then (1 : ℤ) else 0) = (n / 2 : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < n / 2 then (1 : ℤ) else 0) n, sum_boole,
      show (range n).filter (· < n / 2) = range (n / 2) by ext; simp; omega, card_range]
  have h3 : ∑ i : Fin n, (((if i.val < n / 2 then k + 1 else k : ℕ)) : ℤ)
      = n * k + (n / 2 : ℕ) := by
    rw [← h2, sum_congr rfl fun i _ => show (((if i.val < n / 2 then k + 1 else k : ℕ)) : ℤ)
      = k + if i.val < n / 2 then (1 : ℤ) else 0 by split_ifs <;> push_cast <;> ring,
      sum_add_distrib]
    simp
  have h4 : ∑ i : Fin n, (((if i.val < n / 2 then k + 1 else k : ℕ)) : ℤ) ^ 2
      = (n / 2 : ℕ) * (k + 1) ^ 2 + (n - (n / 2 : ℕ)) * k ^ 2 := by
    rw [sum_congr rfl fun i _ => show (((if i.val < n / 2 then k + 1 else k : ℕ)) : ℤ) ^ 2
      = k ^ 2 + (2 * k + 1) * if i.val < n / 2 then (1 : ℤ) else 0 by
        split_ifs <;> push_cast <;> ring, sum_add_distrib, ← mul_sum, h2]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h3, h4] at h
  linarith

/-- **Theorem 3.8 in the n-partite case**: if every part has even size `2aᵢ`, halving every part is
optimal, whatever the `aᵢ` are. -/
theorem beta_even (a : Fin n → ℕ) : beta (fun i => 2 * a i) = e2 a := by
  refine le_antisymm (beta_le fun b c hbc hlt => ?_)
    (le_beta (fun i => by omega) le_rfl
      (le_of_eq (by congr 1; ext i; omega)))
  by_contra hc
  rw [not_le] at hc
  -- deviation from the halving
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℤ, ∀ i, x i = (b i : ℤ) - a i := ⟨_, fun _ => rfl⟩
  have hbx : ∀ i, (b i : ℤ) = a i + x i := fun i => by rw [hx]; ring
  have hcx : ∀ i, (c i : ℤ) = a i - x i := fun i => by
    have := hbc i; rw [hx]; omega
  have hxa : ∀ i, |x i| ≤ a i := fun i => by
    have h1 := hcx i; have h2 := hbx i
    rw [abs_le]; constructor <;> omega
  -- `Q(x) ≤ Q(a)`
  have hQ : q2 x ≤ q2 fun i => (a i : ℤ) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split_ifs
    · calc x i * x j ≤ |x i * x j| := le_abs_self _
        _ = |x i| * |x j| := abs_mul _ _
        _ ≤ a i * a j := mul_le_mul (hxa i) (hxa j) (abs_nonneg _) (by positivity)
    · exact le_rfl
  have ea := two_q2 fun i => (a i : ℤ)
  have ex := two_q2 x
  have eb := two_e2 b
  have ec := two_e2 c
  have eA := e2_cast a
  simp only [hbx, hcx, add_sq, sub_sq, sum_add_distrib, sum_sub_distrib] at eb ec
  have hm : ∑ i, 2 * (a i : ℤ) * x i = 2 * ∑ i, (a i : ℤ) * x i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [hm] at eb ec
  -- the vector `X·a - A·x` has sum zero, so `Q ≤ 0` there
  have hCS : 0 ≤ ∑ i, ((∑ j, x j) * a i - (∑ j, (a j : ℤ)) * x i) ^ 2 :=
    sum_nonneg fun i _ => sq_nonneg _
  have hCS' : ∀ Y Z : ℤ, ∑ i, (Y * a i - Z * x i) ^ 2
      = Y ^ 2 * ∑ i, (a i : ℤ) ^ 2 - 2 * Y * Z * ∑ i, (a i : ℤ) * x i + Z ^ 2 * ∑ i, x i ^ 2 := by
    intro Y Z
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hCS'] at hCS
  have hA : 0 ≤ ∑ i, (a i : ℤ) := sum_nonneg fun i _ => by positivity
  have hx2 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hlt' : (e2 a : ℤ) < e2 b := by exact_mod_cast hlt
  have hc' : (e2 a : ℤ) < e2 c := by exact_mod_cast hc
  rw [eA] at hlt' hc'
  generalize (∑ i, (a i : ℤ)) = A at *
  generalize (∑ i, x i) = X at *
  generalize (∑ i, (a i : ℤ) * x i) = M at *
  generalize (∑ i, (a i : ℤ) ^ 2) = s at *
  generalize (∑ i, x i ^ 2) = t at *
  generalize (q2 fun i => (a i : ℤ)) = Qa at *
  generalize q2 x = Qx at *
  -- with `B = A X - M`: `-Qx < B < Qx`
  have hB1 : A * X - M < Qx := by nlinarith
  have hB2 : -(A * X - M) < Qx := by nlinarith
  have hQx : 0 < Qx := by linarith
  have hX2 : 0 < X ^ 2 := by nlinarith
  have hmain : (X ^ 2 + A ^ 2) * Qx ≤ X * A * (A * X - M) := by
    have h1 : X ^ 2 * Qa + A ^ 2 * Qx ≤ X * A * (A * X - M) := by
      have hs : s = A ^ 2 - 2 * Qa := by linarith
      have ht : t = X ^ 2 - 2 * Qx := by linarith
      subst hs ht
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hQ hX2.le]
  have hfin : X * A * (A * X - M) ≤ |X| * A * Qx := by
    rcases le_total 0 X with h | h
    · rw [abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_left hB1.le (mul_nonneg h hA)
    · rw [abs_of_nonpos h]
      nlinarith [mul_le_mul_of_nonneg_left hB2.le (mul_nonneg (neg_nonneg.2 h) hA)]
  have h5 : (|X| ^ 2 + A ^ 2) * Qx ≤ |X| * A * Qx := by rw [sq_abs]; linarith
  have h6 : |X| ^ 2 + A ^ 2 ≤ |X| * A := le_of_mul_le_mul_right h5 hQx
  have h7 : 0 < |X| ^ 2 := by rw [sq_abs]; exact hX2
  nlinarith [sq_nonneg (|X| - A), sq_nonneg (|X|), sq_nonneg A]

end basic

/-! ### The eight tripartite conjectures of Section 3 -/

section tripartite

lemma e2_three (a b c : ℕ) : e2 ![a, b, c] = a * b + a * c + b * c := by
  simp [e2, Fin.sum_univ_three]

/-- `β(r,s,t)` as displayed in the paper: the maximum over `0 ≤ a ≤ r`, `0 ≤ b ≤ s`, `0 ≤ c ≤ t`
of `min {ab+ac+bc, a'b'+a'c'+b'c'}` with `a' = r - a`, `b' = s - b`, `c' = t - c`. -/
theorem beta_three (r s t : ℕ) :
    IsGreatest {m | ∃ a b c a' b' c', a + a' = r ∧ b + b' = s ∧ c + c' = t ∧
      m = min (a * b + a * c + b * c) (a' * b' + a' * c' + b' * c')} (beta ![r, s, t]) := by
  constructor
  · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup
      (Fintype.piFinset fun i => range ((![r, s, t] : Fin 3 → ℕ) i + 1))
      ⟨fun _ => 0, Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.succ_pos _)⟩
      (fun a => min (e2 a) (e2 fun i => ![r, s, t] i - a i))
    have h := fun i => mem_range.1 (Fintype.mem_piFinset.1 ha i)
    have h0 : a 0 < r + 1 := h 0
    have h1 : a 1 < s + 1 := h 1
    have h2 : a 2 < t + 1 := h 2
    refine ⟨a 0, a 1, a 2, r - a 0, s - a 1, t - a 2, by omega, by omega, by omega, ?_⟩
    have e : beta ![r, s, t] = min (e2 a) (e2 fun i => ![r, s, t] i - a i) := he
    rw [e, ← e2_three, ← e2_three]
    congr 2 <;> (ext i; fin_cases i <;> rfl)
  · rintro m ⟨a, b, c, a', b', c', rfl, rfl, rfl, rfl⟩
    refine le_beta (a := ![a, b, c]) (fun i => by fin_cases i <;> simp) ?_ ?_
    · rw [e2_three]; exact min_le_left _ _
    · rw [show (fun i => (![a + a', b + b', c + c'] : Fin 3 → ℕ) i - ![a, b, c] i) = ![a', b', c']
        by ext i; fin_cases i <;> simp, e2_three]
      exact min_le_right _ _

lemma beta3_le {r s t q a b c : ℕ} (ha : a = q ∨ a = q + 1) (hb : b = q ∨ b = q + 1)
    (hc : c = q ∨ c = q + 1) (hs : a + b + c = (r + s + t) / 2) :
    beta ![r, s, t] ≤ a * b + a * c + b * c := by
  rw [← e2_three]
  refine beta_le_balanced (q := q) (fun i => ?_) ?_
  · fin_cases i <;> simpa
  · simpa [Fin.sum_univ_three] using hs

lemma le_beta3 {r s t m : ℕ} (a b c a' b' c' : ℕ) (hr : a + a' = r) (hs : b + b' = s)
    (ht : c + c' = t) (h₁ : m ≤ a * b + a * c + b * c) (h₂ : m ≤ a' * b' + a' * c' + b' * c') :
    m ≤ beta ![r, s, t] :=
  (le_min h₁ h₂).trans ((beta_three r s t).2 ⟨a, b, c, a', b', c', hr, hs, ht, rfl⟩)

theorem conjecture1 (k : ℕ) : beta ![2 * k, 2 * k, 2 * k] = 3 * k ^ 2 := by
  refine le_antisymm ((beta3_le (q := k) (a := k) (b := k) (c := k) (by simp) (by simp) (by simp)
    (by omega)).trans (by nlinarith)) (le_beta3 k k k k k k ?_ ?_ ?_ ?_ ?_)
  all_goals first | omega | nlinarith

theorem conjecture2 (k : ℕ) : beta ![2 * k, 2 * k, 2 * k + 1] = 3 * k ^ 2 := by
  refine le_antisymm ((beta3_le (q := k) (a := k) (b := k) (c := k) (by simp) (by simp) (by simp)
    (by omega)).trans (by nlinarith)) (le_beta3 k k k k k (k + 1) ?_ ?_ ?_ ?_ ?_)
  all_goals first | omega | nlinarith

theorem conjecture3 (k : ℕ) : beta ![2 * k, 2 * k + 1, 2 * k + 2] = 3 * k ^ 2 + 2 * k := by
  refine le_antisymm ((beta3_le (q := k) (a := k) (b := k) (c := k + 1) (by simp) (by simp)
    (by simp) (by omega)).trans (by nlinarith))
    (le_beta3 k k (k + 1) k (k + 1) (k + 1) ?_ ?_ ?_ ?_ ?_)
  all_goals first | omega | nlinarith

theorem conjecture4 (k : ℕ) :
    beta ![2 * k, 2 * k + 1, 2 * k + 1] = beta ![2 * k, 2 * k + 1, 2 * k + 2]
    ∧ beta ![2 * k, 2 * k + 1, 2 * k + 1] = 3 * k ^ 2 + 2 * k := by
  have h : beta ![2 * k, 2 * k + 1, 2 * k + 1] = 3 * k ^ 2 + 2 * k := by
    refine le_antisymm ((beta3_le (q := k) (a := k) (b := k) (c := k + 1) (by simp) (by simp)
      (by simp) (by omega)).trans (by nlinarith))
      (le_beta3 k k (k + 1) k (k + 1) k ?_ ?_ ?_ ?_ ?_)
    all_goals first | omega | nlinarith
  exact ⟨h.trans (conjecture3 k).symm, h⟩

theorem conjecture5 (k : ℕ) :
    beta ![2 * k + 1, 2 * k + 2, 2 * k + 2] = 3 * k ^ 2 + 4 * k + 1 := by
  refine le_antisymm ((beta3_le (q := k) (a := k) (b := k + 1) (c := k + 1) (by simp) (by simp)
    (by simp) (by omega)).trans (by nlinarith))
    (le_beta3 k (k + 1) (k + 1) (k + 1) (k + 1) (k + 1) ?_ ?_ ?_ ?_ ?_)
  all_goals first | omega | nlinarith

theorem conjecture6 (k : ℕ) :
    beta ![2 * k + 1, 2 * k + 2, 2 * k + 3] = 3 * k ^ 2 + 6 * k + 2 := by
  apply le_antisymm
  · obtain ⟨a, b, c, a', b', c', ha, hb, hc, hm⟩ :=
      (beta_three (2 * k + 1) (2 * k + 2) (2 * k + 3)).1
    rw [hm]
    by_contra hcon
    rw [not_le, lt_min_iff] at hcon
    obtain ⟨h1, h2⟩ := hcon
    -- each side needs at least `3k+3` vertices, so both have exactly `3k+3`
    have bound : ∀ x y z : ℕ, 3 * k ^ 2 + 6 * k + 2 < x * y + x * z + y * z →
        3 * k + 3 ≤ x + y + z := fun x y z h => by
      by_contra hlt
      have hs : x + y + z ≤ 3 * k + 2 := by omega
      have hs2 : (x + y + z) * (x + y + z) ≤ (3 * k + 2) * (3 * k + 2) := Nat.mul_le_mul hs hs
      have h3 : 3 * (x * y + x * z + y * z) ≤ (x + y + z) * (x + y + z) := by
        zify
        linarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((x : ℤ) - z), sq_nonneg ((y : ℤ) - z)]
      linarith
    have b1 := bound _ _ _ h1
    have b2 := bound _ _ _ h2
    have hsum : a + b + c = 3 * k + 3 := by omega
    -- hence `a = b = c = k + 1`
    zify at h1 h2 hsum ha hb hc
    obtain ⟨x, hx⟩ : ∃ x : ℤ, x = a - (k + 1) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℤ, y = b - (k + 1) := ⟨_, rfl⟩
    have hA : (a : ℤ) = k + 1 + x := by linarith
    have hB : (b : ℤ) = k + 1 + y := by linarith
    have hC : (c : ℤ) = k + 1 - x - y := by linarith
    have hA' : (a' : ℤ) = k - x := by linarith
    have hB' : (b' : ℤ) = k + 1 - y := by linarith
    have hC' : (c' : ℤ) = k + 2 + x + y := by linarith
    rw [hA, hB, hC] at h1
    rw [hA', hB', hC'] at h2
    have h3 : x ^ 2 + x * y + y ^ 2 ≤ 0 := by
      have : x ^ 2 + x * y + y ^ 2 < 1 := by linarith
      omega
    have hx0 : x = 0 := by
      have : x ^ 2 ≤ 0 := by linarith [sq_nonneg (x + 2 * y)]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg x))
    subst hx0
    have hy0 : y = 0 := by
      have : y ^ 2 ≤ 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg y))
    subst hy0
    linarith
  · refine le_beta3 k (k + 1) (k + 2) (k + 1) (k + 1) (k + 1) ?_ ?_ ?_ ?_ ?_
    all_goals first | omega | nlinarith

theorem conjecture7 (k : ℕ) :
    beta ![2 * k + 1, 2 * k + 1, 2 * k + 2] = beta ![2 * k + 1, 2 * k + 2, 2 * k + 2]
    ∧ beta ![2 * k + 1, 2 * k + 1, 2 * k + 2] = 3 * k ^ 2 + 4 * k + 1 := by
  have h : beta ![2 * k + 1, 2 * k + 1, 2 * k + 2] = 3 * k ^ 2 + 4 * k + 1 := by
    refine le_antisymm ((beta3_le (q := k) (a := k) (b := k + 1) (c := k + 1) (by simp) (by simp)
      (by simp) (by omega)).trans (by nlinarith))
      (le_beta3 k (k + 1) (k + 1) (k + 1) k (k + 1) ?_ ?_ ?_ ?_ ?_)
    all_goals first | omega | nlinarith
  exact ⟨h.trans (conjecture5 k).symm, h⟩

theorem conjecture8 (k : ℕ) :
    beta ![2 * k + 1, 2 * k + 1, 2 * k + 1] = beta ![2 * k, 2 * k + 1, 2 * k + 2]
    ∧ beta ![2 * k, 2 * k + 1, 2 * k + 2] = beta ![2 * k, 2 * k + 1, 2 * k + 1]
    ∧ beta ![2 * k + 1, 2 * k + 1, 2 * k + 1] = 3 * k ^ 2 + 2 * k := by
  have h : beta ![2 * k + 1, 2 * k + 1, 2 * k + 1] = 3 * k ^ 2 + 2 * k := by
    refine le_antisymm ((beta3_le (q := k) (a := k) (b := k) (c := k + 1) (by simp) (by simp)
      (by simp) (by omega)).trans (by nlinarith))
      (le_beta3 k k (k + 1) (k + 1) (k + 1) k ?_ ?_ ?_ ?_ ?_)
    all_goals first | omega | nlinarith
  exact ⟨h.trans (conjecture3 k).symm, (conjecture4 k).1.symm, h⟩

end tripartite

/-! ### The line completion number of complete multipartite graphs -/

section graph

/-- The super line graph of index `p`: vertices are the sets of `p` edges of `G`; two distinct sets
are adjacent if some edge of one is adjacent to (distinct from, and sharing an end with) some edge
of the other. -/
def superLineGraph {V : Type*} (G : SimpleGraph V) (p : ℕ) :
    SimpleGraph {S : Finset (Sym2 V) // (∀ e ∈ S, e ∈ G.edgeSet) ∧ #S = p} :=
  SimpleGraph.fromRel fun S T => ∃ e ∈ S.1, ∃ f ∈ T.1, e ≠ f ∧ ∃ v, v ∈ e ∧ v ∈ f

lemma superLineGraph_adj {V : Type*} {G : SimpleGraph V} {p : ℕ}
    {S T : {S : Finset (Sym2 V) // (∀ e ∈ S, e ∈ G.edgeSet) ∧ #S = p}} :
    (superLineGraph G p).Adj S T ↔
      S ≠ T ∧ ∃ e ∈ S.1, ∃ f ∈ T.1, e ≠ f ∧ ∃ v, v ∈ e ∧ v ∈ f := by
  rw [superLineGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, Or.inl⟩
  rintro (h | ⟨e, he, f, hf, hne, v, hv, hv'⟩)
  · exact h
  · exact ⟨f, hf, e, he, hne.symm, v, hv', hv⟩

/-- The line completion number: the least `p ≥ 1` for which the super line graph of index `p` is
complete. -/
noncomputable def lc {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {p | 1 ≤ p ∧ superLineGraph G p = ⊤}

variable {n : ℕ} {r : Fin n → ℕ}

/-- The complete multipartite graph with parts of sizes `r 0, …, r (n-1)`. -/
abbrev K (r : Fin n → ℕ) : SimpleGraph (Σ i, Fin (r i)) :=
  SimpleGraph.completeMultipartiteGraph fun i => Fin (r i)

/-- How many vertices of `U` lie in each part. -/
def cnt (U : Finset (Σ i, Fin (r i))) (i : Fin n) : ℕ := #(U.filter fun v => v.1 = i)

/-- The edges of `K r` with both ends in `U`. -/
def inside (U : Finset (Σ i, Fin (r i))) : Finset (Sym2 (Σ i, Fin (r i))) :=
  ((U ×ˢ U).filter fun p => p.1.1 < p.2.1).image fun p => s(p.1, p.2)

lemma mem_inside {U : Finset (Σ i, Fin (r i))} {e : Sym2 (Σ i, Fin (r i))} :
    e ∈ inside U ↔ e ∈ (K r).edgeSet ∧ ∀ v ∈ e, v ∈ U := by
  induction e using Sym2.ind with
  | _ v w =>
    simp only [inside, mem_image, mem_filter, mem_product, Prod.exists, Sym2.eq_iff,
      SimpleGraph.mem_edgeSet, Sym2.mem_iff, SimpleGraph.comap_adj, SimpleGraph.top_adj]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hlt.ne, by rintro x (rfl | rfl) <;> assumption⟩
      · exact ⟨hlt.ne', by rintro x (rfl | rfl) <;> assumption⟩
    · rintro ⟨hne, h⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨v, w, ⟨⟨h v (.inl rfl), h w (.inr rfl)⟩, hlt⟩, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨w, v, ⟨⟨h w (.inr rfl), h v (.inl rfl)⟩, hlt⟩, .inr ⟨rfl, rfl⟩⟩

lemma sum_fst (U : Finset (Σ i, Fin (r i))) (f : Fin n → ℕ) :
    ∑ v ∈ U, f v.1 = ∑ i, cnt U i * f i := by
  rw [← sum_fiberwise U (fun v => v.1) (fun v => f v.1)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, smul_eq_mul, cnt]

lemma card_inside (U : Finset (Σ i, Fin (r i))) : #(inside U) = e2 (cnt U) := by
  rw [inside, card_image_of_injOn]
  · rw [card_filter, sum_product, e2]
    rw [sum_fst U fun i => ∑ w ∈ U, if i < w.1 then 1 else 0]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_fst U fun j => if i < j then 1 else 0, mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h' he
    have h1 : a.1 < b.1 := (mem_filter.1 (mem_coe.1 h)).2
    have h2 : c.1 < d.1 := (mem_filter.1 (mem_coe.1 h')).2
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h1 h2.not_gt

lemma cnt_univ (i : Fin n) : cnt (univ : Finset (Σ i, Fin (r i))) i = r i := by
  have : (univ.filter fun v : Σ i, Fin (r i) => v.1 = i)
      = univ.map (Function.Embedding.sigmaMk i) := by
    ext ⟨j, x⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.sigmaMk_apply]
    constructor
    · rintro rfl; exact ⟨x, rfl⟩
    · rintro ⟨y, hy⟩; exact (Sigma.mk.inj_iff.1 hy).1.symm
  rw [cnt, this, card_map, card_univ, Fintype.card_fin]

lemma e2_mono {a b : Fin n → ℕ} (h : ∀ i, a i ≤ b i) : e2 a ≤ e2 b :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => by
    split_ifs
    · exact Nat.mul_le_mul (h i) (h j)
    · exact le_rfl

lemma le_beta_of_disjoint {U W : Finset (Σ i, Fin (r i))} (h : Disjoint U W) {p : ℕ}
    (hU : p ≤ #(inside U)) (hW : p ≤ #(inside W)) : p ≤ beta r := by
  have hsum : ∀ i, cnt U i + cnt W i ≤ r i := fun i => by
    rw [← cnt_univ (r := r) i, cnt, cnt, cnt,
      ← card_union_of_disjoint (disjoint_filter_filter h), ← filter_union]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  rw [card_inside] at hU hW
  exact le_beta (fun i => by have := hsum i; omega) hU
    (hW.trans (e2_mono fun i => by have := hsum i; omega))

open Classical in
/-- The vertices used by the edges of `S` that are not in `T`, together with one chosen end `P e`
of each common edge `e`. -/
noncomputable def side (S T : Finset (Sym2 (Σ i, Fin (r i))))
    (P : Sym2 (Σ i, Fin (r i)) → Σ i, Fin (r i)) : Finset (Σ i, Fin (r i)) :=
  univ.filter fun v => (∃ e ∈ S, e ∉ T ∧ v ∈ e) ∨ ∃ e ∈ S, e ∈ T ∧ v = P e

lemma mem_side {S T : Finset (Sym2 (Σ i, Fin (r i)))}
    {P : Sym2 (Σ i, Fin (r i)) → Σ i, Fin (r i)} {v : Σ i, Fin (r i)} :
    v ∈ side S T P ↔ (∃ e ∈ S, e ∉ T ∧ v ∈ e) ∨ ∃ e ∈ S, e ∈ T ∧ v = P e := by
  simp [side]

lemma card_le_inside {S T : Finset (Sym2 (Σ i, Fin (r i)))}
    (hS : ∀ e ∈ S, e ∈ (K r).edgeSet)
    (hna : ∀ e ∈ S, ∀ f ∈ T, ∀ v, v ∈ e → v ∈ f → e = f)
    {P R : Sym2 (Σ i, Fin (r i)) → Σ i, Fin (r i)}
    (hP : ∀ e ∈ S, e ∈ T → P e ∈ e) (hPR : ∀ e ∈ S, e ∈ T → (P e).1 ≠ (R e).1)
    (hR : ∀ e ∈ S, e ∈ T → ∃ f ∈ S, f ∉ T ∧ R e ∈ f) :
    #S ≤ #(inside (side S T P)) := by
  refine card_le_card_of_injOn (fun e => if e ∈ T then s(P e, R e) else e) ?_ ?_
  · intro e he
    have he : e ∈ S := he
    rw [mem_coe, mem_inside]
    by_cases hT : e ∈ T
    · simp only [hT, ite_true]
      refine ⟨by simpa using hPR e he hT, ?_⟩
      intro v hv
      rw [mem_side]
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact .inr ⟨e, he, hT, rfl⟩
      · exact .inl (hR e he hT)
    · simp only [hT, ite_false]
      exact ⟨hS e he, fun v hv => mem_side.2 (.inl ⟨e, he, hT, hv⟩)⟩
  · intro e he e' he' heq
    have he : e ∈ S := he
    have he' : e' ∈ S := he'
    by_cases hT : e ∈ T <;> by_cases hT' : e' ∈ T
    · simp only [hT, hT', ite_true] at heq
      rcases Sym2.eq_iff.1 heq with ⟨h, -⟩ | ⟨h, -⟩
      · exact hna e he e' hT' (P e) (hP e he hT) (h ▸ hP e' he' hT')
      · obtain ⟨f, hf, hfT, hfR⟩ := hR e' he' hT'
        have hfe := hna f hf e hT (P e) (h ▸ hfR) (hP e he hT)
        exact absurd (hfe ▸ hT) hfT
    · simp only [hT, hT', ite_true, ite_false] at heq
      have hm : P e ∈ e' := heq ▸ Sym2.mem_mk_left _ _
      have hee := hna e' he' e hT (P e) hm (hP e he hT)
      exact absurd (hee ▸ hT) hT'
    · simp only [hT, hT', ite_true, ite_false] at heq
      have hm : P e' ∈ e := heq ▸ Sym2.mem_mk_left _ _
      have hee := hna e he e' hT' (P e') hm (hP e' he' hT')
      exact absurd (hee ▸ hT') hT
    · simpa only [hT, hT', ite_false] using heq

/-- If two distinct sets of `p` edges of `K r` are non-adjacent in the super line graph, then
`p ≤ β(r)` (the two sets may share edges). -/
lemma le_beta_of_not_adj {S T : Finset (Sym2 (Σ i, Fin (r i)))}
    (hS : ∀ e ∈ S, e ∈ (K r).edgeSet) (hT : ∀ e ∈ T, e ∈ (K r).edgeSet) (hST : S ≠ T)
    (hc : #S = #T) (hna : ∀ e ∈ S, ∀ f ∈ T, ∀ v, v ∈ e → v ∈ f → e = f) : #S ≤ beta r := by
  obtain ⟨e₀, he₀, he₀T⟩ : ∃ e ∈ S, e ∉ T := by
    by_contra h
    push Not at h
    exact hST (eq_of_subset_of_card_le h hc.ge)
  obtain ⟨f₀, hf₀, hf₀S⟩ : ∃ e ∈ T, e ∉ S := by
    by_contra h
    push Not at h
    exact hST (eq_of_subset_of_card_le h hc.le).symm
  induction e₀ using Sym2.ind with
  | _ x x' =>
  induction f₀ using Sym2.ind with
  | _ u u' =>
  have hu : u.1 ≠ u'.1 := by simpa using hT _ hf₀
  have hex : ∀ e, e ∈ S → e ∈ T → ∃ P Q R : Σ i, Fin (r i), P ∈ e ∧ Q ∈ e ∧ P ≠ Q ∧ P.1 ≠ x.1 ∧
      R ∈ s(u, u') ∧ Q.1 ≠ R.1 := by
    intro e he _
    have hadj := hS e he
    induction e using Sym2.ind with
    | _ p q =>
    have hpq : p.1 ≠ q.1 := by simpa using hadj
    have hne : p ≠ q := fun h => hpq (by rw [h])
    have hRex : ∀ z : Σ i, Fin (r i), ∃ R, R ∈ s(u, u') ∧ z.1 ≠ R.1 := fun z => by
      by_cases hz : z.1 = u.1
      · exact ⟨u', Sym2.mem_mk_right _ _, fun h => hu (hz.symm.trans h)⟩
      · exact ⟨u, Sym2.mem_mk_left _ _, hz⟩
    by_cases hp : p.1 = x.1
    · obtain ⟨R, hR, hR'⟩ := hRex p
      exact ⟨q, p, R, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, hne.symm,
        fun h => hpq (hp.trans h.symm), hR, hR'⟩
    · obtain ⟨R, hR, hR'⟩ := hRex q
      exact ⟨p, q, R, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, hne, hp, hR, hR'⟩
  have : Nonempty (Σ i, Fin (r i)) := ⟨x⟩
  choose! P Q R hP hQ hPQ hPx hR hQR using hex
  refine le_beta_of_disjoint (U := side S T P) (W := side T S Q) ?_ ?_ ?_
  · rw [disjoint_left]
    intro v hv hv'
    rcases mem_side.1 hv with ⟨e, he, heT, hve⟩ | ⟨e, he, heT, hve⟩ <;>
      rcases mem_side.1 hv' with ⟨f, hf, hfS, hvf⟩ | ⟨f, hf, hfS, hvf⟩
    · exact hfS (hna e he f hf v hve hvf ▸ he)
    · exact heT (hna e he f hf v hve (hvf ▸ hQ f hfS hf) ▸ hf)
    · exact hfS (hna e he f hf v (hve ▸ hP e he heT) hvf ▸ he)
    · have hef := hna e he f hf v (hve ▸ hP e he heT) (hvf ▸ hQ f hfS hf)
      rw [← hef] at hvf
      exact hPQ e he heT (hve.symm.trans hvf)
  · exact card_le_inside (R := fun _ => x) hS hna hP hPx
      fun e he heT => ⟨_, he₀, he₀T, Sym2.mem_mk_left _ _⟩
  · rw [hc]
    exact card_le_inside (R := R) hT (fun e he f hf v hv hv' => (hna f hf e he v hv' hv).symm)
      (fun e he heS => hQ e heS he) (fun e he heS => hQR e heS he)
      fun e he heS => ⟨_, hf₀, hf₀S, hR e heS he⟩

/-- **The super line graph of index `p ≥ 1` of a complete multipartite graph is complete exactly
when `p > β(r)`.** -/
theorem superLineGraph_eq_top_iff (r : Fin n → ℕ) {p : ℕ} (hp : 1 ≤ p) :
    superLineGraph (K r) p = ⊤ ↔ beta r < p := by
  constructor
  · intro htop
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup
      (Fintype.piFinset fun i => range (r i + 1))
      ⟨fun _ => 0, Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.succ_pos _)⟩
      (fun a => min (e2 a) (e2 fun i => r i - a i))
    have ha' : ∀ i, a i ≤ r i := fun i =>
      Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 ha i))
    have he' : beta r = min (e2 a) (e2 fun i => r i - a i) := he
    obtain ⟨U, hU⟩ : ∃ U : Finset (Σ i, Fin (r i)), ∀ v, v ∈ U ↔ v.2.val < a v.1 :=
      ⟨univ.filter fun v => v.2.val < a v.1, fun v => by simp⟩
    obtain ⟨W, hW⟩ : ∃ W : Finset (Σ i, Fin (r i)), ∀ v, v ∈ W ↔ ¬ v.2.val < a v.1 :=
      ⟨univ.filter fun v => ¬ v.2.val < a v.1, fun v => by simp⟩
    have hcU : ∀ i, cnt U i = a i := fun i => by
      have : (U.filter fun v => v.1 = i)
          = (univ.filter fun x : Fin (r i) => x.val < a i).map (Function.Embedding.sigmaMk i) := by
        ext ⟨j, x⟩
        simp only [hU, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.sigmaMk_apply]
        constructor
        · rintro ⟨h, rfl⟩; exact ⟨x, h, rfl⟩
        · rintro ⟨y, hy, hxy⟩
          obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hxy
          exact ⟨(eq_of_heq h) ▸ hy, rfl⟩
      rw [cnt, this, card_map, card_filter,
        Fin.sum_univ_eq_sum_range (fun x => if x < a i then 1 else 0) (r i), ← card_filter,
        show (range (r i)).filter (· < a i) = range (a i) by
          ext x; have := ha' i; simp; omega, card_range]
    have hcW : ∀ i, cnt W i = r i - a i := fun i => by
      have h1 : cnt U i + cnt W i = r i := by
        have hd : Disjoint U W := disjoint_left.2 fun v hv hv' => (hW v).1 hv' ((hU v).1 hv)
        have hu : U ∪ W = univ := by
          ext v
          simp only [mem_union, hU, hW, mem_univ, iff_true]
          exact em _
        rw [← cnt_univ (r := r) i, ← hu, cnt, cnt, cnt, filter_union,
          card_union_of_disjoint (disjoint_filter_filter hd)]
      have := hcU i
      omega
    obtain ⟨S, hSU, hSc⟩ := exists_subset_card_eq (s := inside U) (n := p) (by
      rw [card_inside, funext hcU]; exact hle.trans (he'.le.trans (min_le_left _ _)))
    obtain ⟨T, hTW, hTc⟩ := exists_subset_card_eq (s := inside W) (n := p) (by
      rw [card_inside, funext hcW]; exact hle.trans (he'.le.trans (min_le_right _ _)))
    have hdis : ∀ e ∈ S, ∀ f ∈ T, ∀ v, v ∈ e → v ∈ f → False := fun e he f hf v hv hv' =>
      (hW v).1 ((mem_inside.1 (hTW hf)).2 v hv') ((hU v).1 ((mem_inside.1 (hSU he)).2 v hv))
    have hadj : (superLineGraph (K r) p).Adj
        ⟨S, fun e he => (mem_inside.1 (hSU he)).1, hSc⟩
        ⟨T, fun e he => (mem_inside.1 (hTW he)).1, hTc⟩ := by
      rw [htop, SimpleGraph.top_adj]
      intro h
      have hST : S = T := congrArg Subtype.val h
      obtain ⟨e, he⟩ : S.Nonempty := card_pos.1 (by omega)
      induction e using Sym2.ind with
      | _ v w => exact hdis _ he _ (hST ▸ he) v (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    obtain ⟨-, e, he, f, hf, -, v, hv, hv'⟩ := superLineGraph_adj.1 hadj
    exact hdis e he f hf v hv hv'
  · intro hlt
    ext S T
    rw [SimpleGraph.top_adj, superLineGraph_adj]
    refine ⟨fun h => h.1, fun hne => ⟨hne, ?_⟩⟩
    by_contra hno
    have hle := le_beta_of_not_adj S.2.1 T.2.1 (fun h => hne (Subtype.ext h))
      (S.2.2.trans T.2.2.symm) fun e he f hf v hv hv' => by
        by_contra hef
        exact hno ⟨e, he, f, hf, hef, v, hv, hv'⟩
    rw [S.2.2] at hle
    omega

/-- `lc(K_{r₁,…,rₙ}) = β(r₁,…,rₙ) + 1`. -/
theorem lc_completeMultipartite (r : Fin n → ℕ) : lc (K r) = beta r + 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨by omega, (superLineGraph_eq_top_iff r (by omega)).2 (by omega)⟩
  · refine le_csInf ⟨beta r + 1, by omega, (superLineGraph_eq_top_iff r (by omega)).2 (by omega)⟩ ?_
    rintro p ⟨hp, htop⟩
    exact (superLineGraph_eq_top_iff r hp).1 htop

/-- Line completion number of a complete `n`-partite graph with all parts even. -/
theorem lc_even (a : Fin n → ℕ) : lc (K fun i => 2 * a i) = e2 a + 1 := by
  rw [lc_completeMultipartite, beta_even]

/-- Line completion number of the complete `n`-partite graph with all parts of size `2k+1`. -/
theorem lc_odd_equal (n k : ℕ) : lc (K fun _ : Fin n => 2 * k + 1)
    = e2 (fun i : Fin n => if i.val < n / 2 then k + 1 else k) + 1 := by
  rw [lc_completeMultipartite, beta_odd_equal]

/-- Sanity check on a concrete graph: `lc(K_{2,2,2}) = 4`. -/
example : lc (K ![2, 2, 2]) = 4 := by
  rw [lc_completeMultipartite, show (![2, 2, 2] : Fin 3 → ℕ) = ![2 * 1, 2 * 1, 2 * 1] from rfl,
    conjecture1]
  norm_num

end graph
end LineCompletion
