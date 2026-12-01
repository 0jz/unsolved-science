import Mathlib

/-!
# Barker sequences (MATH-10025): what is provable, fully checked

Everything here is classical mathematics; the Barker conjecture itself is NOT proved.

* `odd_length`        Turyn-Storer 1961 (proof: Schmidt-Willms 2015, with a shortened key lemma)
* `even_four_dvd`, `even_square`  classical: even length > 2 is `4N^2`
* `even_prime_factor` Eliahou-Kervaire-Saffari 1990: no prime factor 3 mod 4
* `even_N_odd`        Turyn 1965: `N` is odd
* `even_prime_power`  Turyn-type bound (implies `N` is not a prime power)
* `classification`    for `1 ≤ n < 16900`: a Barker sequence exists iff n ∈ {1,2,3,4,5,7,11,13}
* `conjecture_equiv`  the catalog's "equivalently, none has even length greater than 4"
* `circulant_hadamard` reduction to the circulant Hadamard conjecture (MATH-10024)
-/

open Finset

namespace Barker


/-- The aperiodic autocorrelation at shift `k` of the first `n` terms of `a`:
`C_k = ∑_{i=0}^{n-1-k} a_i a_{i+k}`. -/
def C (n : ℕ) (a : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ range (n - k), a i * a (i + k)

/-- `a_0, …, a_{n-1}` is a Barker sequence of length `n`: all entries are `±1` and
`|C_k| ≤ 1` for `1 ≤ k < n`.  (Only the first `n` values of `a` matter.) -/
def IsBarker (n : ℕ) (a : ℕ → ℤ) : Prop :=
  (∀ i < n, a i = 1 ∨ a i = -1) ∧ ∀ k, 1 ≤ k → k < n → |C n a k| ≤ 1

/-- There is a Barker sequence of length `n`. -/
def HasBarker (n : ℕ) : Prop := ∃ a, IsBarker n a

/-! ### Mod 4 bookkeeping -/

lemma C_zero {n : ℕ} {a : ℕ → ℤ} (h : ∀ i < n, a i = 1 ∨ a i = -1) : C n a 0 = n := by
  unfold C
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ))]
  · simp
  · intro i hi
    rcases h i (by simpa using hi) with h | h <;> simp [h]

/-- A product of signs is a sign. -/
lemma prod_sign (m : ℕ) (x : ℕ → ℤ) (h : ∀ i < m, x i = 1 ∨ x i = -1) :
    (∏ i ∈ range m, x i) = 1 ∨ (∏ i ∈ range m, x i) = -1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ]
    rcases ih (fun i hi => h i (by omega)) with h1 | h1 <;>
      rcases h m (by omega) with h2 | h2 <;> simp [h1, h2]

/-- `∑ x_i ≡ ∏ x_i + m - 1 (mod 4)` for signs `x_i`. -/
lemma sum_mod_four (m : ℕ) (x : ℕ → ℤ) (h : ∀ i < m, x i = 1 ∨ x i = -1) :
    (4 : ℤ) ∣ (∑ i ∈ range m, x i) - (∏ i ∈ range m, x i) - m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun i hi => h i (by omega))
    have hp := prod_sign m x (fun i hi => h i (by omega))
    rw [prod_range_succ, sum_range_succ]
    push_cast
    rcases hp with h1 | h1 <;> rcases h m (by omega) with h2 | h2 <;>
      rw [h1] at ih' <;> rw [h1, h2] <;> omega

lemma sign_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with h | h <;> rcases hy with h' | h' <;> simp [h, h']

/-- `C_k ≡ n - k (mod 2)`. -/
lemma C_parity {n : ℕ} {a : ℕ → ℤ} (h : ∀ i < n, a i = 1 ∨ a i = -1) {k : ℕ} (hk : k ≤ n) :
    (2 : ℤ) ∣ C n a k - (n - k) := by
  have hs : ∀ i < n - k, a i * a (i + k) = 1 ∨ a i * a (i + k) = -1 := fun i hi =>
    sign_mul (h i (by omega)) (h (i + k) (by omega))
  have h1 := sum_mod_four (n - k) (fun i => a i * a (i + k)) hs
  have h2 := prod_sign (n - k) (fun i => a i * a (i + k)) hs
  unfold C
  rcases h2 with h2 | h2 <;> rw [h2] at h1 <;> omega

/-- The classical congruence `C_k + C_{n-k} ≡ n (mod 4)`. -/
lemma C_add_mod_four {n : ℕ} {a : ℕ → ℤ} (h : ∀ i < n, a i = 1 ∨ a i = -1) {k : ℕ}
    (hk : k ≤ n) : (4 : ℤ) ∣ C n a k + C n a (n - k) - n := by
  have e1 : ∀ m, m ≤ n → (4 : ℤ) ∣ C n a m -
      (∑ i ∈ range (n - m), a i - ∑ i ∈ range (n - m), a (i + m)) - (n - m : ℕ) := by
    intro m hm
    have : (C n a m - (∑ i ∈ range (n - m), a i - ∑ i ∈ range (n - m), a (i + m)) - (n - m : ℕ))
        = ∑ i ∈ range (n - m), (a i * a (i + m) - (a i - a (i + m)) - 1) := by
      simp [C, sum_sub_distrib]
    rw [this]
    apply Finset.dvd_sum
    intro i hi
    have hi := mem_range.1 hi
    rcases h i (by omega) with h1 | h1 <;> rcases h (i + m) (by omega) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  have e2 : ∀ m, m ≤ n → (4 : ℤ) ∣ C n a m -
      (∑ i ∈ range (n - m), a (i + m) - ∑ i ∈ range (n - m), a i) - (n - m : ℕ) := by
    intro m hm
    have : (C n a m - (∑ i ∈ range (n - m), a (i + m) - ∑ i ∈ range (n - m), a i) - (n - m : ℕ))
        = ∑ i ∈ range (n - m), (a i * a (i + m) - (a (i + m) - a i) - 1) := by
      simp [C, sum_sub_distrib]
    rw [this]
    apply Finset.dvd_sum
    intro i hi
    have hi := mem_range.1 hi
    rcases h i (by omega) with h1 | h1 <;> rcases h (i + m) (by omega) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  have h1 := e1 k hk
  have h2 := e2 (n - k) (by omega)
  have s1 : ∑ i ∈ range n, a i = ∑ i ∈ range (n - k), a i + ∑ i ∈ range k, a (i + (n - k)) := by
    conv_lhs => rw [show n = (n - k) + k by omega, sum_range_add]
    simp [add_comm]
  have s2 : ∑ i ∈ range n, a i = ∑ i ∈ range k, a i + ∑ i ∈ range (n - k), a (i + k) := by
    conv_lhs => rw [show n = k + (n - k) by omega, sum_range_add]
    simp [add_comm]
  rw [show n - (n - k) = k by omega] at h2
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd⟩ := h2
  have hcast : ((n - k : ℕ) : ℤ) = n - k := by push_cast [Nat.cast_sub hk]; ring
  rw [hcast] at hc
  exact ⟨c + d, by linarith⟩

/-! ### Odd length (Turyn–Storer 1961, following Schmidt–Willms 2015) -/

/-- Lemma 2(i): `a_i a_{n-1-i} ≡ n - 2i (mod 4)` for odd `n`. -/
lemma odd_symm {n : ℕ} {a : ℕ → ℤ} (hB : IsBarker n a) (hn : n % 2 = 1) {i : ℕ} (hi : i < n) :
    (4 : ℤ) ∣ a i * a (n - 1 - i) - (n - 2 * i) := by
  obtain ⟨h, hC⟩ := hB
  have hmod : ∀ u, 1 ≤ u → u ≤ n → (4 : ℤ) ∣ C n a u - (if u % 2 = 1 then 0 else (n : ℤ)) := by
    intro u h1 h2
    rcases eq_or_lt_of_le h2 with rfl | h2
    · simp [C, hn]
    have hk1 := hC u h1 h2
    have hk2 := hC (n - u) (by omega) (by omega)
    have hp1 := C_parity h (k := u) (by omega)
    have hp2 := C_parity h (k := n - u) (by omega)
    have hs := C_add_mod_four h (k := u) (by omega)
    rw [abs_le] at hk1 hk2
    split_ifs <;> omega
  have hmod' : ∀ m, m ≤ n → (4 : ℤ) ∣ C n a (n - m) - (if m % 2 = 1 then (n : ℤ) else 0) := by
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hm'
    · simp [C_zero h, hn]
    have := hmod (n - m) (by omega) (by omega)
    split_ifs at this ⊢ <;> omega
  set x : ℕ → ℤ := fun i => a i * a (n - 1 - i) with hx
  have hprod : ∀ m, m ≤ n → (∏ i ∈ range m, a i * a (i + (n - m))) = ∏ i ∈ range m, x i := by
    intro m hm
    simp only [hx, prod_mul_distrib]
    congr 1
    rw [← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    congr 1
    omega
  have hQ : ∀ m, m ≤ n → (4 : ℤ) ∣ (if m % 2 = 1 then (n : ℤ) else 0) -
      (∏ i ∈ range m, x i) - m + 1 := by
    intro m hm
    have h1 := sum_mod_four m (fun i => a i * a (i + (n - m)))
      (fun i hi => sign_mul (h i (by omega)) (h _ (by omega)))
    simp only [hprod m hm] at h1
    have h2 := hmod' m hm
    unfold C at h2
    rw [show n - (n - m) = m by omega] at h2
    omega
  have hxs : ∀ i < n, x i = 1 ∨ x i = -1 := fun i hi => sign_mul (h i hi) (h _ (by omega))
  have q1 := hQ i (by omega)
  have q2 := hQ (i + 1) (by omega)
  rw [prod_range_succ] at q2
  have p1 := prod_sign i x (fun j hj => hxs j (by omega))
  have p2 := hxs i hi
  change (4 : ℤ) ∣ x i - (n - 2 * i)
  rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rw [p1] at q1 <;> rw [p1, p2] at q2 <;>
    rw [p2] <;> split_ifs at q1 q2 <;> omega

/-- Alternating self-convolution. -/
def altConv (a : ℕ → ℤ) (m : ℕ) : ℤ := ∑ i ∈ range m, (-1) ^ i * (a i * a (m - 1 - i))

/-- For odd `n` and odd `m < n`: `∑_{i<m} (-1)^i a_i a_{m-1-i} = 1`. -/
lemma odd_T {n : ℕ} {a : ℕ → ℤ} (hB : IsBarker n a) (hn : n % 2 = 1) {m : ℕ} (hm : m < n)
    (hm2 : m % 2 = 1) : altConv a m = 1 := by
  obtain ⟨h, hC⟩ := id hB
  have hn0 := odd_symm hB hn (i := 0) (by omega)
  set e : ℤ := a 0 * a (n - 1 - 0) with he
  have hes : e = 1 ∨ e = -1 := sign_mul (h _ (by omega)) (h _ (by omega))
  have key : C n a (n - m) = e * altConv a m := by
    unfold C altConv
    rw [show n - (n - m) = m by omega, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    have h1 := odd_symm hB hn (i := m - 1 - i) (by omega)
    rw [show n - 1 - (m - 1 - i) = i + (n - m) by omega] at h1
    have h2 : a (m - 1 - i) * a (i + (n - m)) = e * (-1) ^ i := by
      have s1 := sign_mul (h (m - 1 - i) (by omega)) (h (i + (n - m)) (by omega))
      rcases Nat.even_or_odd i with hev | hod
      · rw [hev.neg_one_pow]
        have := Nat.even_iff.1 hev
        rcases s1 with s1 | s1 <;> rcases hes with hes | hes <;> rw [s1] at h1 ⊢ <;>
          rw [hes] at hn0 ⊢ <;> omega
      · rw [hod.neg_one_pow]
        have := Nat.odd_iff.1 hod
        rcases s1 with s1 | s1 <;> rcases hes with hes | hes <;> rw [s1] at h1 ⊢ <;>
          rw [hes] at hn0 ⊢ <;> omega
    have h3 : a (m - 1 - i) * a (m - 1 - i) = 1 := by
      rcases h (m - 1 - i) (by omega) with q | q <;> simp [q]
    have h4 : a (i + (n - m)) = e * (-1) ^ i * a (m - 1 - i) := by
      rw [← h2]; linear_combination (-a (i + (n - m))) * h3
    rw [h4]; ring
  have hs := C_add_mod_four h (k := n - m) (by omega)
  have hp1 := C_parity h (k := n - m) (by omega)
  have hp2 := C_parity h (k := m) (by omega)
  rw [show n - (n - m) = m by omega] at hs
  have hk1 := hC m (by omega) (by omega)
  have hk2 := hC (n - m) (by omega) (by omega)
  rw [abs_le] at hk1 hk2
  have hCe : C n a (n - m) = e := by
    rcases hes with q | q <;> rw [q] at hn0 ⊢ <;> omega
  rw [hCe] at key
  rcases hes with q | q <;> rw [q] at key <;> omega

/-- Lemma 2(ii): for odd `n`, `1 ≤ u`, `2u+1 < n`: `a_{u-1} a_u = a_{2u-1} a_{2u}`. -/
lemma odd_double {n : ℕ} {a : ℕ → ℤ} (hB : IsBarker n a) (hn : n % 2 = 1) {u : ℕ} (hu : 1 ≤ u)
    (hun : 2 * u + 1 < n) : a (u - 1) * a u = a (2 * u - 1) * a (2 * u) := by
  obtain ⟨h, -⟩ := id hB
  -- the half product
  have hz : ∀ t, 2 * t + 1 < n → (∏ i ∈ range t, a i * a (2 * t - i)) = 1 := by
    intro t ht
    have hT := odd_T hB hn (m := 2 * t + 1) ht (by omega)
    unfold altConv at hT
    have split : ∑ i ∈ range (2 * t + 1), (-1 : ℤ) ^ i * (a i * a (2 * t + 1 - 1 - i)) =
        2 * (∑ i ∈ range t, (-1 : ℤ) ^ i * (a i * a (2 * t - i))) + (-1) ^ t * (a t * a t) := by
      rw [show 2 * t + 1 = t + (1 + t) by omega, sum_range_add, sum_range_add, two_mul]
      have r : ∑ i ∈ range t, (-1 : ℤ) ^ (t + (1 + i)) * (a (t + (1 + i)) *
          a (t + (1 + t) - 1 - (t + (1 + i)))) =
          ∑ i ∈ range t, (-1 : ℤ) ^ i * (a i * a (t + t - i)) := by
        rw [← sum_range_reflect]
        refine sum_congr rfl fun j hj => ?_
        have hj := mem_range.1 hj
        rw [show t + (1 + (t - 1 - j)) = 2 * t - j by omega,
          show t + (1 + t) - 1 - (2 * t - j) = j by omega,
          show t + t - j = 2 * t - j by omega]
        have : (-1 : ℤ) ^ (2 * t - j) = (-1) ^ j := by
          have h1 : (-1 : ℤ) ^ (2 * t - j) * (-1) ^ j = 1 := by
            rw [← pow_add, show 2 * t - j + j = 2 * t by omega, pow_mul]; simp
          rcases neg_one_pow_eq_or ℤ j with q | q <;> rw [q] at h1 ⊢ <;> linarith
        rw [this]; ring
      rw [r]
      have l : ∑ i ∈ range t, (-1 : ℤ) ^ i * (a i * a (t + (1 + t) - 1 - i)) =
          ∑ i ∈ range t, (-1 : ℤ) ^ i * (a i * a (t + t - i)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [show t + (1 + t) - 1 - j = t + t - j by omega]
      rw [l]
      simp only [sum_range_one, add_zero]
      rw [show t + (1 + t) - 1 - t = t by omega]
      ring_nf
    rw [split] at hT
    have hsq : a t * a t = 1 := by rcases h t (by omega) with q | q <;> simp [q]
    rw [hsq] at hT
    have hsgn : ∀ i < t, a i * a (2 * t - i) = 1 ∨ a i * a (2 * t - i) = -1 := fun i hi =>
      sign_mul (h i (by omega)) (h _ (by omega))
    have hm := sum_mod_four t (fun i => a i * a (2 * t - i)) hsgn
    have hpr := prod_sign t (fun i => a i * a (2 * t - i)) hsgn
    have hy : ∀ s, (∀ i < s, a i * a (2 * t - i) = 1 ∨ a i * a (2 * t - i) = -1) →
        (4 : ℤ) ∣ ∑ i ∈ range s, (-1 : ℤ) ^ i * (a i * a (2 * t - i)) -
        ∑ i ∈ range s, a i * a (2 * t - i) - s * (s - 1) := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        intro hs
        have ih := ih (fun i hi => hs i (by omega))
        rw [sum_range_succ, sum_range_succ]
        have : ((s + 1 : ℕ) : ℤ) * ((s + 1 : ℕ) - 1) = s * (s - 1) + 2 * s := by push_cast; ring
        rw [this]
        rcases Nat.even_or_odd s with hev | hod
        · rw [hev.neg_one_pow]
          have := Nat.even_iff.1 hev
          omega
        · rw [hod.neg_one_pow]
          have := Nat.odd_iff.1 hod
          rcases hs s (by omega) with q | q <;> rw [q] <;> omega
    have hy := hy t hsgn
    obtain ⟨w, hw⟩ : ∃ w, t = 4 * w ∨ t = 4 * w + 1 ∨ t = 4 * w + 2 ∨ t = 4 * w + 3 :=
      ⟨t / 4, by omega⟩
    have hsg : (-1 : ℤ) ^ t = if t % 2 = 0 then 1 else -1 := by
      rcases Nat.even_or_odd t with q | q
      · rw [q.neg_one_pow, ite_eq_left (Nat.even_iff.1 q)]
      · rw [q.neg_one_pow, ite_eq_right (by have := Nat.odd_iff.1 q; omega)]
    rw [hsg] at hT
    have hqq : (4 : ℤ) ∣ (t : ℤ) * (t - 1) - (if t % 4 = 0 ∨ t % 4 = 1 then 0 else 2) := by
      rcases hw with q | q | q | q
      · rw [ite_eq_left (by omega), q]; exact ⟨w * (4 * w - 1), by push_cast; ring⟩
      · rw [ite_eq_left (by omega), q]; exact ⟨w * (4 * w + 1), by push_cast; ring⟩
      · rw [ite_eq_right (by omega), q]; exact ⟨4 * w * w + 3 * w, by push_cast; ring⟩
      · rw [ite_eq_right (by omega), q]; exact ⟨4 * w * w + 5 * w + 1, by push_cast; ring⟩
    generalize (t : ℤ) * (t - 1) = tt at hy hqq
    generalize (∏ i ∈ range t, a i * a (2 * t - i)) = P at hm hpr ⊢
    generalize (∑ i ∈ range t, a i * a (2 * t - i)) = S at hm hy
    generalize (∑ i ∈ range t, (-1 : ℤ) ^ i * (a i * a (2 * t - i))) = Y at hT hy
    rcases hw with q | q | q | q <;> subst q <;> split_ifs at hT hqq <;> omega
  -- the full product
  have hD : ∀ t, 2 * t + 1 < n → (∏ i ∈ range (2 * t + 1), a i) = a t := by
    intro t ht
    have := hz t ht
    rw [prod_mul_distrib] at this
    rw [show 2 * t + 1 = t + (1 + t) by omega, prod_range_add, prod_range_add]
    have r : ∏ i ∈ range t, a (t + (1 + i)) = ∏ i ∈ range t, a (2 * t - i) := by
      rw [← prod_range_reflect]
      refine prod_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      congr 1
      omega
    rw [r]
    simp only [prod_range_one, add_zero]
    linear_combination a t * this
  have h1 := hD (u - 1) (by omega)
  have h2 := hD u hun
  rw [show 2 * u + 1 = (2 * (u - 1) + 1) + 1 + 1 by omega, prod_range_succ, prod_range_succ, h1,
    show 2 * (u - 1) + 1 = 2 * u - 1 by omega,
    show 2 * (u - 1) + 2 = 2 * u by omega] at h2
  have hsq : a (u - 1) * a (u - 1) = 1 := by rcases h (u - 1) (by omega) with q | q <;> simp [q]
  linear_combination (a (2 * u - 1) * a (2 * u)) * hsq - a (u - 1) * h2


/-- First difference (with `d_0 = a_0`). -/
def d (a : ℕ → ℤ) (i : ℕ) : ℤ := a i - (if i = 0 then 0 else a (i - 1))

/-- `[x^v] ((1-x)a(x))((1+x)a(-x))`. -/
lemma T_diff (a : ℕ → ℤ) (w : ℕ) :
    ∑ i ∈ range (w + 3), (-1) ^ i * (d a i * d a (w + 2 - i)) = altConv a (w + 3) - altConv a (w + 1) := by
  set s : ℕ → ℤ := fun i => if i = 0 then 0 else a (i - 1) with hs
  have e : ∀ i, d a i = a i - s i := fun i => rfl
  have s0 : s 0 = 0 := rfl
  have ss : ∀ i, s (i + 1) = a i := fun i => by simp [hs]
  have h2 : ∑ i ∈ range (w + 3), (-1 : ℤ) ^ i * (s i * a (w + 2 - i)) = - altConv a (w + 2) := by
    rw [sum_range_succ', s0, altConv, ← sum_neg_distrib]
    simp only [zero_mul, mul_zero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [ss, show w + 2 - (i + 1) = w + 2 - 1 - i by omega]; ring
  have h3 : ∑ i ∈ range (w + 3), (-1 : ℤ) ^ i * (a i * s (w + 2 - i)) = altConv a (w + 2) := by
    rw [sum_range_succ, altConv, Nat.sub_self, s0]
    simp only [mul_zero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [show w + 2 - i = (w + 2 - 1 - i) + 1 by omega, ss]
  have h4 : ∑ i ∈ range (w + 3), (-1 : ℤ) ^ i * (s i * s (w + 2 - i)) = - altConv a (w + 1) := by
    rw [sum_range_succ', s0, sum_range_succ, altConv, ← sum_neg_distrib,
      show w + 2 - (w + 1 + 1) = 0 by omega, s0]
    simp only [zero_mul, mul_zero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [ss, show w + 2 - (i + 1) = (w + 1 - 1 - i) + 1 by omega, ss]; ring
  have h1 : ∑ i ∈ range (w + 3), (-1 : ℤ) ^ i * (a i * a (w + 2 - i)) = altConv a (w + 3) := rfl
  have : ∀ i, (-1 : ℤ) ^ i * (d a i * d a (w + 2 - i)) =
      (-1 : ℤ) ^ i * (a i * a (w + 2 - i)) - (-1 : ℤ) ^ i * (s i * a (w + 2 - i))
      - (-1 : ℤ) ^ i * (a i * s (w + 2 - i)) + (-1 : ℤ) ^ i * (s i * s (w + 2 - i)) := by
    intro i; rw [e, e]; ring
  simp only [this, sum_add_distrib, sum_sub_distrib, h1, h2, h3, h4]
  ring

lemma ne_iff {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x ≠ y ↔ x * y = -1 := by
  rcases hx with q | q <;> rcases hy with q' | q' <;> rw [q, q'] <;> norm_num

/-- In odd length there is a sign change at `c` iff there is none at `n - c`. -/
lemma odd_change {n : ℕ} {a : ℕ → ℤ} (hB : IsBarker n a) (hn : n % 2 = 1) {c c' : ℕ}
    (hc : 1 ≤ c) (hcn : c < n) (hcc : c + c' = n) :
    a c ≠ a (c - 1) ↔ a c' = a (c' - 1) := by
  obtain ⟨h, -⟩ := id hB
  have h1 := odd_symm hB hn hcn
  have h2 := odd_symm hB hn (i := c - 1) (by omega)
  rw [show n - 1 - c = c' - 1 by omega] at h1
  rw [show n - 1 - (c - 1) = c' by omega] at h2
  rcases h c hcn with p | p <;> rcases h (c - 1) (by omega) with q | q <;>
    rcases h c' (by omega) with r | r <;> rcases h (c' - 1) (by omega) with s | s <;>
    rw [p, s] at h1 <;> rw [q, r] at h2 <;> simp [p, q, r, s] <;> omega

/-- Core of the odd case: a Barker sequence of odd length `n > 5` starting with two equal
entries has length 7, 11 or 13. -/
lemma odd_core {n : ℕ} {a : ℕ → ℤ} (hB : IsBarker n a) (hn : n % 2 = 1) (h5 : 5 < n)
    (h01 : a 1 = a 0) : n = 7 ∨ n = 11 ∨ n = 13 := by
  obtain ⟨h, -⟩ := id hB
  have hch := fun {c c' : ℕ} (h1 : 1 ≤ c) (h2 : c < n) (h3 : c + c' = n) =>
    odd_change hB hn h1 h2 h3
  have hdb := fun {u : ℕ} (h1 : 1 ≤ u) (h2 : 2 * u + 1 < n) => odd_double hB hn h1 h2
  -- doubling: change at u iff change at 2u
  have hdb' : ∀ u, 1 ≤ u → 2 * u + 1 < n → (a u ≠ a (u - 1) ↔ a (2 * u) ≠ a (2 * u - 1)) := by
    intro u h1 h2
    rw [ne_iff (h _ (by omega)) (h _ (by omega)), ne_iff (h _ (by omega)) (h _ (by omega)),
      mul_comm, hdb h1 h2, mul_comm]
  -- there is a change at n - 1
  have hlast : a (n - 1) ≠ a (n - 2) := by
    have := (hch (c := n - 1) (c' := 1) (by omega) (by omega) (by omega)).2 (by simpa using h01)
    rwa [show n - 1 - 1 = n - 2 by omega] at this
  have hex : ∃ c, 1 ≤ c ∧ c < n ∧ a c ≠ a (c - 1) :=
    ⟨n - 1, by omega, by omega, by rwa [show n - 1 - 1 = n - 2 by omega]⟩
  classical
  obtain ⟨p, ⟨hp1, hpn, hpc⟩, hpmin⟩ : ∃ p, (1 ≤ p ∧ p < n ∧ a p ≠ a (p - 1)) ∧
      ∀ c, 1 ≤ c → c < p → a c = a (c - 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun c h1 h2 => by
      have := Nat.find_min hex h2
      have h3 := (Nat.find_spec hex).2.1
      by_contra h4
      exact this ⟨h1, by omega, h4⟩⟩
  have hp2 : 2 ≤ p := by
    rcases Nat.lt_or_ge p 2 with hlt | hge
    · have : p = 1 := by omega
      subst this; exact absurd (by simpa using h01) hpc
    · exact hge
  -- the tail alternates, so n ≥ 2p - 1
  have hp_le : 2 * p ≤ n + 1 := by
    by_contra hcon
    have h1 := hpmin ((n - 1) / 2) (by omega) (by omega)
    have h2 := hpmin ((n + 1) / 2) (by omega) (by omega)
    exact ((hch (c := (n - 1) / 2) (c' := (n + 1) / 2) (by omega) (by omega) (by omega)).2 h2) h1
  have hpodd : p % 2 = 1 := by
    by_contra hcon
    obtain ⟨u, rfl⟩ : ∃ u, p = 2 * u := ⟨p / 2, by omega⟩
    exact (hdb' u (by omega) (by omega)).2 hpc (hpmin u (by omega) (by omega))
  have hp3 : 3 ≤ p := by omega
  have hlast2 : a (n - 2) ≠ a (n - 2 - 1) :=
    (hch (c := n - 2) (c' := 2) (by omega) (by omega) (by omega)).2 (hpmin 2 (by omega) (by omega))
  have hex2 : ∃ c, 1 ≤ c ∧ c < n ∧ a c ≠ a (c - 1) ∧ ¬ p ∣ c := by
    by_cases hd : p ∣ n - 1
    · refine ⟨n - 2, by omega, by omega, hlast2, fun hd2 => ?_⟩
      have := (Nat.dvd_sub hd hd2)
      rw [show n - 1 - (n - 2) = 1 by omega] at this
      have := Nat.le_of_dvd (by omega) this
      omega
    · exact ⟨n - 1, by omega, by omega, by rwa [show n - 1 - 1 = n - 2 by omega], hd⟩
  obtain ⟨q, ⟨hq1, hqn, hqc, hqp⟩, hqmin⟩ : ∃ q, (1 ≤ q ∧ q < n ∧ a q ≠ a (q - 1) ∧ ¬ p ∣ q) ∧
      ∀ c, 1 ≤ c → c < q → a c ≠ a (c - 1) → p ∣ c :=
    ⟨Nat.find hex2, Nat.find_spec hex2, fun c h1 h2 h3 => by
      have := Nat.find_min hex2 h2
      have h4 := (Nat.find_spec hex2).2.1
      by_contra h5
      exact this ⟨h1, by omega, h3, h5⟩⟩
  have hpq : p < q := by
    by_contra hcon
    have : q ≠ p := fun h => hqp (h ▸ dvd_rfl)
    exact hqc (hpmin q hq1 (by omega))
  -- Lemma 3: n ≥ 2q - 3
  have hL3 : 2 * q ≤ n + 3 := by
    by_contra hcon
    have e1 : p ∣ (n - 1) / 2 ∨ p ∣ (n + 1) / 2 := by
      by_cases hc : a ((n + 1) / 2) = a ((n + 1) / 2 - 1)
      · exact Or.inl (hqmin _ (by omega) (by omega) ((hch (by omega) (by omega) (by omega)).2 hc))
      · exact Or.inr (hqmin _ (by omega) (by omega) hc)
    have e2 : p ∣ (n - 3) / 2 ∨ p ∣ (n + 3) / 2 := by
      by_cases hc : a ((n + 3) / 2) = a ((n + 3) / 2 - 1)
      · exact Or.inl (hqmin _ (by omega) (by omega) ((hch (by omega) (by omega) (by omega)).2 hc))
      · exact Or.inr (hqmin _ (by omega) (by omega) hc)
    have aux : ∀ x y, p ∣ x → p ∣ y → x < y → y ≤ x + 2 → False := by
      intro x y hx hy hxy hyx
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hy hx)
      omega
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact aux _ _ e2 e1 (by omega) (by omega)
    · exact aux _ _ e1 e2 (by omega) (by omega)
    · exact aux _ _ e2 e1 (by omega) (by omega)
    · exact aux _ _ e1 e2 (by omega) (by omega)
  have hqodd : q % 2 = 1 := by
    by_contra hcon
    obtain ⟨u, rfl⟩ : ∃ u, q = 2 * u := ⟨q / 2, by omega⟩
    exact hqp ((hqmin u (by omega) (by omega)
      ((hdb' u (by omega) (by omega)).2 hqc)).mul_left 2)
  -- Lemma 4: n ≤ p + q + 1
  have hL4 : n ≤ p + q + 1 := by
    by_contra hcon
    obtain ⟨w, hw⟩ : ∃ w, p + q = w + 2 := ⟨p + q - 2, by omega⟩
    have hT := T_diff a w
    rw [odd_T hB hn (m := w + 3) (by omega) (by omega),
      odd_T hB hn (m := w + 1) (by omega) (by omega)] at hT
    have hd0 : ∀ c, 1 ≤ c → c < q → ¬ p ∣ c → d a c = 0 := by
      intro c h1 h2 h3
      have : a c = a (c - 1) := by
        by_contra h4; exact h3 (hqmin c h1 h2 h4)
      unfold d; rw [ite_eq_right (by omega), this, sub_self]
    have hnd : ¬ p ∣ w + 2 := by
      rw [← hw]; intro hd; exact hqp ((Nat.dvd_add_right dvd_rfl).1 hd)
    -- only i = 0, p, q, v contribute
    have hsub : ∑ i ∈ range (w + 3), (-1 : ℤ) ^ i * (d a i * d a (w + 2 - i)) =
        ∑ i ∈ ({0, p, q, w + 2} : Finset ℕ), (-1 : ℤ) ^ i * (d a i * d a (w + 2 - i)) := by
      symm
      apply sum_subset
      · intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rw [mem_range]; omega
      · intro i hi hi'
        have hi := mem_range.1 hi
        simp only [mem_insert, mem_singleton, not_or] at hi'
        obtain ⟨i0, ip, iq, iv⟩ := hi'
        by_cases hlt : i < q
        · by_cases hpi : p ∣ i
          · have hpi2 : ¬ p ∣ w + 2 - i := fun hd => hnd (by
              have := Nat.dvd_add hd hpi; rwa [show w + 2 - i + i = w + 2 by omega] at this)
            have : p ≤ i := Nat.le_of_dvd (by omega) hpi
            rw [hd0 (w + 2 - i) (by omega) (by omega) hpi2]; ring
          · rw [hd0 i (by omega) hlt hpi]; ring
        · have hlt2 : w + 2 - i < p := by omega
          have hpi2 : ¬ p ∣ w + 2 - i := fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega
          rw [hd0 (w + 2 - i) (by omega) (by omega) hpi2]; ring
    rw [hsub, sum_insert (by simp only [mem_insert, mem_singleton]; omega),
      sum_insert (by simp only [mem_insert, mem_singleton]; omega),
      sum_insert (by simp only [mem_singleton]; omega), sum_singleton,
      show w + 2 - p = q by omega, show w + 2 - q = p by omega, Nat.sub_self, Nat.sub_zero,
      (Nat.odd_iff.2 hpodd).neg_one_pow, (Nat.odd_iff.2 hqodd).neg_one_pow, pow_zero,
      (Nat.even_iff.2 (show (w + 2) % 2 = 0 by omega)).neg_one_pow] at hT
    have d0 : d a 0 = a 0 := by simp [d]
    have dp : d a p = a p - a (p - 1) := by unfold d; rw [ite_eq_right (by omega)]
    have dq : d a q = a q - a (q - 1) := by unfold d; rw [ite_eq_right (by omega)]
    have dv : d a (w + 2) = a (w + 2) - a (w + 1) := by
      unfold d; rw [ite_eq_right (by omega)]; rfl
    rw [d0, dp, dq, dv] at hT
    have sg : ∀ x y : ℤ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → x ≠ y → x - y = 2 ∨ x - y = -2 := by
      intro x y hx hy hne; omega
    have hP := sg _ _ (h p (by omega)) (h (p - 1) (by omega)) hpc
    have hQ := sg _ _ (h q (by omega)) (h (q - 1) (by omega)) hqc
    rcases hP with hP | hP <;> rcases hQ with hQ | hQ <;> rw [hP, hQ] at hT <;>
      rcases h 0 (by omega) with r | r <;> rw [r] at hT <;>
      rcases h (w + 2) (by omega) with s | s <;> rcases h (w + 1) (by omega) with t | t <;>
      rw [s, t] at hT <;> norm_num at hT
  -- final case analysis
  have hcases : q = p + 2 ∨ q = p + 4 := by omega
  have hsmall : ∀ c, c < p + 5 → 1 ≤ c → p ∣ c → 5 ≤ p → c = p := by
    intro c h1 h2 ⟨k, hk⟩ h5
    have : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · exfalso; nlinarith
    subst this; omega
  rcases hcases with rfl | rfl
  · -- q = p + 2
    have hdd : a (2 * (p - 1)) = a (2 * (p - 1) - 1) := by
      by_contra hcon
      exact (hdb' (p - 1) (by omega) (by omega)).2 hcon (hpmin _ (by omega) (by omega))
    have hn' : n = 2 * p + 1 ∨ n = 2 * p + 3 := by omega
    rcases hn' with rfl | rfl
    · have h3 : a 3 ≠ a (3 - 1) :=
        (hch (c := 3) (c' := 2 * (p - 1)) (by omega) (by omega) (by omega)).2 hdd
      by_cases hp : 3 < p
      · exact absurd (hpmin 3 (by omega) hp) h3
      · left; omega
    · have h5 : a 5 ≠ a (5 - 1) :=
        (hch (c := 5) (c' := 2 * (p - 1)) (by omega) (by omega) (by omega)).2 hdd
      by_cases hp : 5 < p
      · exact absurd (hpmin 5 (by omega) hp) h5
      · have : p = 3 ∨ p = 5 := by omega
        rcases this with rfl | rfl
        · exfalso
          have h6 := (hdb' 3 (by omega) (by omega)).1 hpc
          have h6' := (hch (c := 6) (c' := 3) (by omega) (by omega) (by omega)).1 h6
          exact hpc h6'
        · right; right; omega
  · -- q = p + 4
    have hn' : n = 2 * p + 5 := by omega
    by_cases hp : p = 3
    · right; left; omega
    · exfalso
      by_cases hc : a (p + 3) = a (p + 3 - 1)
      · have := hsmall _ (by omega) (by omega) (hqmin (p + 2) (by omega) (by omega)
          ((hch (by omega) (by omega) (by omega)).2 hc)) (by omega)
        omega
      · have := hsmall _ (by omega) (by omega) (hqmin (p + 3) (by omega) (by omega) hc) (by omega)
        omega

/-- Alternating the signs preserves the Barker property. -/
lemma IsBarker.alternate {n : ℕ} {a : ℕ → ℤ} (hB : IsBarker n a) :
    IsBarker n (fun i => (-1) ^ i * a i) := by
  refine ⟨fun i hi => ?_, fun k h1 h2 => ?_⟩
  · rcases neg_one_pow_eq_or ℤ i with q | q <;> rcases hB.1 i hi with r | r <;> simp [q, r]
  · have : C n (fun i => (-1) ^ i * a i) k = (-1) ^ k * C n a k := by
      unfold C
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have : (-1 : ℤ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
      simp only [pow_add]
      linear_combination ((-1) ^ k * a i * a (i + k)) * this
    rw [this, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hB.2 k h1 h2

/-- **Turyn–Storer theorem (1961)**: odd Barker lengths are `1, 3, 5, 7, 11, 13`. -/
theorem odd_length {n : ℕ} (hB : HasBarker n) (hn : n % 2 = 1) :
    n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 := by
  by_cases h5 : 5 < n
  · obtain ⟨a, ha⟩ := hB
    have : n = 7 ∨ n = 11 ∨ n = 13 := by
      by_cases h01 : a 1 = a 0
      · exact odd_core ha hn h5 h01
      · refine odd_core ha.alternate hn h5 ?_
        rcases ha.1 0 (by omega) with q | q <;> rcases ha.1 1 (by omega) with r | r <;>
          simp_all
    omega
  · omega


/-- For even `n > 2`: `4 ∣ n`. -/
theorem even_four_dvd {n : ℕ} (hB : HasBarker n) (hn : n % 2 = 0) (h2 : 2 < n) : 4 ∣ n := by
  obtain ⟨a, h, hC⟩ := hB
  have hs := C_add_mod_four h (k := 2) (by omega)
  have p1 := C_parity h (k := 2) (by omega)
  have p2 := C_parity h (k := n - 2) (by omega)
  have k1 := hC 2 (by omega) (by omega)
  have k2 := hC (n - 2) (by omega) (by omega)
  rw [abs_le] at k1 k2
  omega

/-- For even `n > 2` the even-shift autocorrelations vanish. -/
lemma even_C_even {n : ℕ} {a : ℕ → ℤ} (hB : IsBarker n a) (hn : n % 2 = 0) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) (hk2 : k % 2 = 0) : C n a k = 0 := by
  have p1 := C_parity hB.1 (k := k) (by omega)
  have k1 := hB.2 k hk hkn
  rw [abs_le] at k1
  omega

/-- For even `n > 2` all nontrivial periodic autocorrelations vanish. -/
lemma even_periodic {n : ℕ} {a : ℕ → ℤ} (hB : IsBarker n a) (hn : n % 2 = 0) (h2 : 2 < n) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) : C n a k + C n a (n - k) = 0 := by
  have h4 := even_four_dvd ⟨a, hB⟩ hn h2
  have hs := C_add_mod_four hB.1 (k := k) (by omega)
  have k1 := hB.2 k hk hkn
  have k2 := hB.2 (n - k) (by omega) (by omega)
  rw [abs_le] at k1 k2
  omega

/-- Expansion of `a(z) a(w)` when `z w = 1`. -/
lemma prod_expand {R : Type*} [CommRing R] (a : ℕ → ℤ) (z w : R) (hzw : z * w = 1) (n : ℕ) :
    (∑ i ∈ range n, (a i : R) * z ^ i) * (∑ i ∈ range n, (a i : R) * w ^ i) =
      (C n a 0 : R) + ∑ k ∈ Ico 1 n, (C n a k : R) * (z ^ k + w ^ k) := by
  induction n with
  | zero => simp [C]
  | succ n ih =>
    have hC : ∀ k ≤ n, C (n + 1) a k = C n a k + a (n - k) * a n := by
      intro k hk
      unfold C
      rw [show n + 1 - k = (n - k) + 1 by omega, sum_range_succ, show n - k + k = n by omega]
    have hlast : C n a n = 0 := by simp [C]
    have hR : ∑ k ∈ Ico 1 (n + 1), (C (n + 1) a k : R) * (z ^ k + w ^ k) =
        ∑ k ∈ Ico 1 n, (C n a k : R) * (z ^ k + w ^ k) +
        ∑ k ∈ Ico 1 (n + 1), ((a (n - k) : R) * a n) * (z ^ k + w ^ k) := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      have : ∑ k ∈ Ico 1 (n + 1), (C n a k : R) * (z ^ k + w ^ k) =
          ∑ k ∈ Ico 1 n, (C n a k : R) * (z ^ k + w ^ k) := by
        rw [sum_Ico_succ_top hpos, hlast]; simp
      rw [← this, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      have := mem_Ico.1 hk
      rw [hC k (by omega)]; push_cast; ring
    have hrefl : ∑ k ∈ Ico 1 (n + 1), ((a (n - k) : R) * a n) * (z ^ k + w ^ k) =
        ∑ i ∈ range n, ((a i : R) * a n) * (z ^ (n - i) + w ^ (n - i)) := by
      rw [sum_Ico_eq_sum_range, ← sum_range_reflect]
      simp only [Nat.add_sub_cancel]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [show 1 + (n - 1 - i) = n - i by omega, show n - (n - i) = i by omega]
    have hx : ∀ i ∈ range n, ((a i : R) * a n) * (z ^ (n - i) + w ^ (n - i)) =
        (a n : R) * w ^ n * ((a i : R) * z ^ i) + (a n : R) * z ^ n * ((a i : R) * w ^ i) := by
      intro i hi
      have hi := mem_range.1 hi
      have h1 : z ^ n * w ^ i = z ^ (n - i) := by
        conv_lhs => rw [show n = (n - i) + i by omega, pow_add, mul_assoc, ← mul_pow, hzw]
        simp
      have h2 : w ^ n * z ^ i = w ^ (n - i) := by
        conv_lhs => rw [show n = (n - i) + i by omega, pow_add, mul_assoc, ← mul_pow,
          mul_comm w z, hzw]
        simp
      rw [← h1, ← h2]; ring
    have hn : z ^ n * w ^ n = 1 := by rw [← mul_pow, hzw, one_pow]
    rw [sum_range_succ, sum_range_succ, hR, hrefl, sum_congr rfl hx, sum_add_distrib, ← mul_sum,
      ← mul_sum, hC 0 (by omega)]
    push_cast
    rw [Nat.sub_zero]
    linear_combination ih + ((a n : R) * a n) * hn

/-- Even Barker lengths `> 2` are perfect squares, hence of the form `4N²`. -/
theorem even_square {n : ℕ} (hB : HasBarker n) (hn : n % 2 = 0) (h2 : 2 < n) :
    ∃ N, n = 4 * N ^ 2 := by
  have h4 := even_four_dvd hB hn h2
  obtain ⟨a, ha⟩ := hB
  have hp := prod_expand (R := ℤ) a 1 1 (by norm_num) n
  simp only [one_pow, mul_one, Int.cast_id] at hp
  have hz : ∑ k ∈ Ico 1 n, C n a k * (1 + 1) = 0 := by
    have r : ∑ k ∈ Ico 1 n, C n a (n - k) = ∑ k ∈ Ico 1 n, C n a k := by
      have := sum_Ico_reflect (fun k => C n a k) 1 (m := n) (n := n) (by omega)
      rw [Nat.add_sub_cancel_left] at this
      exact this
    have : ∑ k ∈ Ico 1 n, (C n a k + C n a (n - k)) = 0 :=
      sum_eq_zero fun k hk => by
        have := mem_Ico.1 hk
        exact even_periodic ha hn h2 (by omega) (by omega)
    rw [sum_add_distrib, r] at this
    rw [← sum_mul]; linarith
  rw [hz, C_zero ha.1, add_zero] at hp
  set s := ∑ i ∈ range n, a i
  have hs : s.natAbs * s.natAbs = n := by
    zify; rw [abs_mul_abs_self]; exact hp
  have hev : 2 ∣ s.natAbs := by
    have : 2 ∣ s.natAbs * s.natAbs := by rw [hs]; omega
    rcases Nat.prime_two.dvd_mul.1 this with h | h <;> exact h
  obtain ⟨N, hN⟩ := hev
  exact ⟨N, by rw [← hs, hN]; ring⟩


open Polynomial in
/-- Over a field, `A A* + B B* = 0` with `A, B` of equal degree and nonzero constant term forces
`-1` to be a square. -/
lemma eks_poly {F : Type*} [Field F] (A B : F[X]) (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0)
    (hdeg : A.natDegree = B.natDegree) (h : A * A.reverse + B * B.reverse = 0) :
    ∃ c : F, c ^ 2 = -1 := by
  classical
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA
  have hB0 : B ≠ 0 := by rintro rfl; simp at hB
  obtain ⟨D, α, β, hD, rfl, rfl, hcop⟩ : ∃ D α β : F[X], D ≠ 0 ∧ A = D * α ∧ B = D * β ∧
      IsCoprime α β := by
    have hg : EuclideanDomain.gcd A B ≠ 0 := fun h => hA0 (EuclideanDomain.gcd_eq_zero_iff.1 h).1
    obtain ⟨α, hα⟩ := EuclideanDomain.gcd_dvd_left A B
    obtain ⟨β, hβ⟩ := EuclideanDomain.gcd_dvd_right A B
    have hab := EuclideanDomain.gcd_eq_gcd_ab A B
    generalize EuclideanDomain.gcd A B = g at hg hα hβ hab
    generalize EuclideanDomain.gcdA A B = s at hab
    generalize EuclideanDomain.gcdB A B = t at hab
    refine ⟨g, α, β, hg, hα, hβ, s, t, ?_⟩
    apply mul_left_cancel₀ hg
    rw [hα, hβ] at hab
    linear_combination -hab
  have hα : α ≠ 0 := right_ne_zero_of_mul hA0
  have hβ : β ≠ 0 := right_ne_zero_of_mul hB0
  rw [mul_coeff_zero] at hA hB
  have hα0 := right_ne_zero_of_mul hA
  have hβ0 := right_ne_zero_of_mul hB
  rw [natDegree_mul hD hα, natDegree_mul hD hβ] at hdeg
  have hdeg' : α.natDegree = β.natDegree := by omega
  rw [reverse_mul_of_domain, reverse_mul_of_domain] at h
  have hDr : D.reverse ≠ 0 := by simpa using hD
  have h1 : α * α.reverse = -(β * β.reverse) := by
    have : (D * D.reverse) * (α * α.reverse + β * β.reverse) = 0 := by linear_combination h
    have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero hD hDr)
    linear_combination this
  have hdvd : α ∣ β.reverse := by
    apply hcop.dvd_of_dvd_mul_left
    exact ⟨-α.reverse, by linear_combination h1⟩
  obtain ⟨γ, hγ⟩ := hdvd
  have hβr : β.reverse ≠ 0 := by simpa using hβ
  have hγ0 : γ ≠ 0 := by rintro rfl; simp at hγ; exact hβ hγ
  have hdr : β.reverse.natDegree = β.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero_of_constantCoeff_ne_zero]
    · simp
    · simpa using hβ0
  have hγd : γ.natDegree = 0 := by
    have := congrArg natDegree hγ
    rw [natDegree_mul hα hγ0] at this
    omega
  obtain ⟨c, rfl⟩ : ∃ c, γ = Polynomial.C c := ⟨_, eq_C_of_natDegree_eq_zero hγd⟩
  have h2 : α.reverse = -(β * Polynomial.C c) := by
    apply mul_left_cancel₀ hα
    rw [h1, hγ]; ring
  have e1 : β.leadingCoeff = α.coeff 0 * c := by
    have := congrArg (fun f : Polynomial F => f.coeff 0) hγ
    simpa [coeff_zero_reverse] using this
  have e2 : α.coeff 0 = -(β.leadingCoeff * c) := by
    have := congrArg leadingCoeff h2
    rw [reverse_leadingCoeff, leadingCoeff_neg, leadingCoeff_mul, leadingCoeff_C, trailingCoeff,
      natTrailingDegree_eq_zero_of_constantCoeff_ne_zero] at this
    · exact this
    · simpa using hα0
  refine ⟨c, ?_⟩
  have hl : β.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hβ
  apply mul_left_cancel₀ hl
  linear_combination e1 + c * e2

open Polynomial LaurentPolynomial in
/-- **Eliahou–Kervaire–Saffari**: an even Barker length `> 2` has no prime factor `≡ 3 (mod 4)`. -/
theorem even_prime_factor {n : ℕ} (hB : HasBarker n) (hn : n % 2 = 0) (h2 : 2 < n) {p : ℕ}
    (hp : p.Prime) (hpn : p ∣ n) : p % 4 ≠ 3 := by
  have := Fact.mk hp
  obtain ⟨a, ha⟩ := hB
  intro h3
  set F := ZMod p
  have hne : ∀ i < n, (a i : F) ≠ 0 := by
    intro i hi
    rcases ha.1 i hi with q | q <;> simp [q]
  -- the polynomial with sign twist
  let P : (ℕ → ℤ) → F[X] := fun b => ∑ i ∈ range n, Polynomial.C (b i : F) * X ^ i
  have hcoeff : ∀ b i, i < n → (P b).coeff i = (b i : F) := by
    intro b i hi
    simp only [P, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    simp [hi]
  have hdeg : ∀ b, (b (n - 1) : F) ≠ 0 → (P b).natDegree = n - 1 := by
    intro b hb
    apply le_antisymm
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      have := mem_range.1 hi
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · apply le_natDegree_of_ne_zero
      rw [hcoeff b (n - 1) (by omega)]; exact hb
  let a' : ℕ → ℤ := fun i => (-1) ^ i * a i
  have ha' : IsBarker n a' := ha.alternate
  have hne' : ∀ i < n, (a' i : F) ≠ 0 := by
    intro i hi
    rcases ha'.1 i hi with q | q <;> simp [q]
  have hC' : ∀ k, C n a' k = (-1) ^ k * C n a k := by
    intro k
    unfold C
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : (-1 : ℤ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    simp only [a', pow_add]
    linear_combination ((-1) ^ k * a i * a (i + k)) * this
  have key : P a * (P a).reverse + P a' * (P a').reverse = 0 := by
    apply Polynomial.toLaurent_injective
    rw [map_add, map_mul, map_mul, toLaurent_reverse, toLaurent_reverse,
      hdeg a (hne _ (by omega)), hdeg a' (hne' _ (by omega)), map_zero]
    have hL : ∀ b, toLaurent (P b) = ∑ i ∈ range n, ((b i : ℤ) : F[T;T⁻¹]) * (T 1) ^ i := by
      intro b
      simp only [P, map_sum, map_mul, map_pow, toLaurent_X, toLaurent_C]
      refine sum_congr rfl fun i _ => ?_
      simp
    have hI : ∀ b, invert (toLaurent (P b)) =
        ∑ i ∈ range n, ((b i : ℤ) : F[T;T⁻¹]) * (T (-1)) ^ i := by
      intro b
      rw [hL]
      simp [map_sum, map_mul]
    have hT : (T 1 : F[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
    have E1 := prod_expand a (T 1 : F[T;T⁻¹]) (T (-1)) hT n
    have E2 := prod_expand a' (T 1 : F[T;T⁻¹]) (T (-1)) hT n
    rw [← hL, ← hI] at E1 E2
    rw [← mul_assoc, ← mul_assoc, ← add_mul, E1, E2, C_zero ha.1, C_zero ha'.1]
    have hn0 : ((n : ℕ) : F[T;T⁻¹]) = 0 := by
      have : ((n : ℕ) : F) = 0 := (ZMod.natCast_eq_zero_iff n p).2 hpn
      rw [← map_natCast (LaurentPolynomial.C : F →+* F[T;T⁻¹]), this, map_zero]
    have : ∑ k ∈ Ico 1 n, ((C n a k : ℤ) : F[T;T⁻¹]) * ((T 1) ^ k + (T (-1)) ^ k) +
        ∑ k ∈ Ico 1 n, ((C n a' k : ℤ) : F[T;T⁻¹]) * ((T 1) ^ k + (T (-1)) ^ k) = 0 := by
      rw [← sum_add_distrib]
      apply sum_eq_zero
      intro k hk
      have hk := mem_Ico.1 hk
      rcases Nat.even_or_odd k with hev | hod
      · rw [hC', even_C_even ha hn (by omega) (by omega) (Nat.even_iff.1 hev)]; simp
      · rw [hC', hod.neg_one_pow]; push_cast; ring
    have hsum := this
    rw [show ((n : ℤ) : F[T;T⁻¹]) = 0 by rw [Int.cast_natCast]; exact hn0, zero_add, zero_add,
      hsum, zero_mul]
  obtain ⟨c, hc⟩ := eks_poly (P a) (P a') (by rw [hcoeff _ _ (by omega)]; exact hne _ (by omega))
    (by rw [hcoeff _ _ (by omega)]; exact hne' _ (by omega))
    (by rw [hdeg a (hne _ (by omega)), hdeg a' (hne' _ (by omega))]) key
  exact (ZMod.exists_sq_eq_neg_one_iff.1 ⟨c, by rw [← hc, sq]⟩) h3


/-- `f` on a finite additive group has perfect periodic autocorrelation with energy `E`. -/
def Perf {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (f : G → ℤ) (E : ℤ) : Prop :=
  ∀ v, ∑ x, f x * f (x + v) = if v = 0 then E else 0

/-- Sum over the fibres of a homomorphism. -/
def fold {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [DecidableEq H]
    (φ : G →+ H) (f : G → ℤ) (h : H) : ℤ := ∑ x with φ x = h, f x

lemma Perf.fold {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H]
    [Fintype H] [DecidableEq H] {f : G → ℤ} {E : ℤ} (hf : Perf f E) (φ : G →+ H) :
    Perf (fold φ f) E := by
  intro v
  have h1 : ∑ h, Barker.fold φ f h * Barker.fold φ f (h + v) =
      ∑ x, f x * Barker.fold φ f (φ x + v) := by
    have : ∀ h, Barker.fold φ f h * Barker.fold φ f (h + v) =
        ∑ x with φ x = h, f x * Barker.fold φ f (φ x + v) := by
      intro h
      conv_lhs => rw [Barker.fold, sum_mul]
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.1 hx).2]
    simp only [this]
    exact sum_fiberwise univ φ (fun x => f x * Barker.fold φ f (φ x + v))
  have h2 : ∀ x, Barker.fold φ f (φ x + v) = ∑ w with φ w = v, f (x + w) := by
    intro x
    unfold Barker.fold
    rw [sum_filter, sum_filter, ← Equiv.sum_comp (Equiv.addLeft x)]
    refine sum_congr rfl fun w _ => ?_
    simp
  rw [h1]
  simp only [h2, mul_sum]
  rw [sum_comm]
  simp only [hf _]
  rw [sum_filter]
  by_cases hv : v = 0
  · subst hv
    rw [sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [ite_eq_right hv]
    apply sum_eq_zero
    intro w _
    split_ifs with a b
    · subst b; simp at a; exact absurd a.symm hv
    · rfl
    · rfl

lemma card_fiber {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [Fintype H] [DecidableEq H] (φ : G →+ H) (hφ : Function.Surjective φ) (h : H) :
    Fintype.card G = Fintype.card H * #{x | φ x = h} := by
  have h1 : #(univ : Finset G) = ∑ b ∈ (univ : Finset H), #{x | φ x = b} :=
    card_eq_sum_card_fiberwise (fun _ _ => by simp)
  have h2 : ∀ b, #{x | φ x = b} = #{x | φ x = h} := by
    intro b
    obtain ⟨y, rfl⟩ := hφ b
    obtain ⟨z, rfl⟩ := hφ h
    refine card_bij' (fun x _ => x - y + z) (fun x _ => x - z + y) ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; simp [hx]
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; simp [hx]
    · intro x _; abel
    · intro x _; abel
  simp only [h2] at h1
  simpa using h1

/-! ### Cyclotomic input -/

lemma pow_dvd_of_conj {R : Type*} [CommRing R] [IsDomain R] {π : R} (hπ : Prime π) (τ : R ≃+* R)
    (hτ : Associated (τ π) π) (m : ℕ) : ∀ c : R, π ^ (2 * m) ∣ c * τ c → π ^ m ∣ c := by
  have hτ' : Associated π (τ.symm π) := by
    have := hτ.map (τ.symm : R ≃+* R)
    simpa using this
  induction m with
  | zero => simp
  | succ m ih =>
    intro c hc
    have h1 : π ∣ c := by
      rcases hπ.dvd_or_dvd ((dvd_pow_self π (by omega)).trans hc) with h | h
      · exact h
      · have := map_dvd (τ.symm : R ≃+* R) h
        rw [RingEquiv.symm_apply_apply] at this
        exact hτ'.dvd.trans this
    obtain ⟨d, rfl⟩ := h1
    rw [pow_succ']
    apply mul_dvd_mul_left
    apply ih
    obtain ⟨u, hu⟩ := hτ.symm
    rw [map_mul, ← hu, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add,
      show π * d * (π * ↑u * τ d) = (d * τ d * u) * π ^ 2 by ring] at hc
    have := (mul_dvd_mul_iff_right (pow_ne_zero 2 hπ.ne_zero)).1 hc
    exact (Units.dvd_mul_right).1 this

lemma zmod_sum {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n] (g : ZMod n → M) :
    ∑ x, g x = ∑ i ∈ range n, g (i : ZMod n) := by
  refine sum_nbij' (fun x => x.val) (fun i => (i : ZMod n)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact mem_range.2 (ZMod.val_lt x)
  · simp
  · intro x _; simp
  · intro i hi; exact ZMod.val_natCast_of_lt (mem_range.1 hi)
  · intro x _; simp

lemma sum_mod_block {R : Type*} [CommRing R] (z : R) (G : ℕ → R) (P t : ℕ) :
    ∑ j ∈ range (t * P), G (j % P) * z ^ j =
      (∑ i ∈ range t, (z ^ P) ^ i) * ∑ r ∈ range P, G r * z ^ r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, add_mul]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have := mem_range.1 hr
    rw [Nat.mul_add_mod_of_lt this, pow_add, ← pow_mul]
    ring

open NumberField in
/-- Auxiliary form over a given cyclotomic field. If `f : ℤ/p^{s+1} → ℤ` has perfect periodic autocorrelation
with energy divisible by `p^{2k}`, then `f` is `p^s`-periodic modulo `p^k`. -/
lemma perf_congr_aux {p s k : ℕ} [hp : Fact p.Prime] (K : Type) [Field K] [NumberField K]
    [hK : IsCyclotomicExtension {p ^ (s + 1)} ℚ K] {f : ZMod (p ^ (s + 1)) → ℤ} {E : ℤ}
    (hf : Perf f E) (hE : (p : ℤ) ^ (2 * k) ∣ E) (x : ZMod (p ^ (s + 1))) :
    (p : ℤ) ^ k ∣ f x - f (x + (p ^ s : ℕ)) := by
  classical
  let N := p ^ (s + 1)
  have hKN : IsCyclotomicExtension {N} ℚ K := hK
  let ζ : K := IsCyclotomicExtension.zeta N ℚ K
  have hζ : IsPrimitiveRoot ζ (p ^ (s + 1)) := IsCyclotomicExtension.zeta_spec N ℚ K
  have hirr : Irreducible (Polynomial.cyclotomic N ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (NeZero.pos N)
  let z : 𝓞 K := hζ.toInteger
  have hzprim : IsPrimitiveRoot z (p ^ (s + 1)) := hζ.toInteger_isPrimitiveRoot
  have hzN : z ^ N = 1 := hzprim.pow_eq_one
  -- complex conjugation
  let σ : K ≃ₐ[ℚ] K := (IsCyclotomicExtension.autEquivPow K hirr).symm (-1)
  have hσ : σ ζ * ζ = 1 := by
    have h1 : σ ζ = ζ ^ (((-1 : (ZMod N)ˣ) : ZMod N)).val :=
      IsCyclotomicExtension.autEquivPow_symm_apply_zeta K hirr (-1)
    rw [h1, ← pow_succ, hζ.pow_eq_one_iff_dvd]
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    simp [N]
  let τ : 𝓞 K ≃ₐ[ℤ] 𝓞 K := galRestrict ℤ ℚ K (𝓞 K) σ
  have hτz : τ z * z = 1 := by
    apply RingOfIntegers.ext
    have : ((τ z : 𝓞 K) : K) = σ ζ := algebraMap_galRestrict_apply ℤ σ z
    calc ((τ z * z : 𝓞 K) : K) = (τ z : K) * (z : K) := rfl
      _ = σ ζ * ζ := by rw [this]; rfl
      _ = ((1 : 𝓞 K) : K) := by rw [hσ]; rfl
  let w : 𝓞 K := τ z
  have hwz : z * w = 1 := by rw [mul_comm]; exact hτz
  -- the element c
  let c : 𝓞 K := ∑ x, (f x : 𝓞 K) * z ^ x.val
  have hτc : τ c = ∑ x, (f x : 𝓞 K) * w ^ x.val := by
    simp only [c, map_sum, map_mul, map_pow, map_intCast, w]
  have hpow : ∀ i j : ℕ, i % N = j % N → z ^ i = z ^ j := by
    intro i j hij
    rw [← Nat.div_add_mod i N, ← Nat.div_add_mod j N, pow_add, pow_add, pow_mul, pow_mul, hzN,
      one_pow, one_pow, hij]
  have hcc : c * τ c = (E : 𝓞 K) := by
    rw [hτc]
    simp only [c]
    rw [sum_mul_sum, sum_comm]
    have : ∀ y : ZMod N, ∑ x, (f x : 𝓞 K) * z ^ x.val * ((f y : 𝓞 K) * w ^ y.val) =
        ∑ v, ((f y * f (y + v) : ℤ) : 𝓞 K) * z ^ v.val := by
      intro y
      rw [← Equiv.sum_comp (Equiv.addLeft y)]
      refine sum_congr rfl fun v _ => ?_
      have e1 : z ^ (y + v).val = z ^ y.val * z ^ v.val := by
        rw [← pow_add]
        apply hpow
        rw [ZMod.val_add, Nat.mod_mod]
      have e2 : z ^ y.val * w ^ y.val = 1 := by rw [← mul_pow, hwz, one_pow]
      simp only [Equiv.coe_addLeft]
      rw [e1]
      push_cast
      linear_combination ((f (y + v) : 𝓞 K) * (f y : 𝓞 K) * z ^ v.val) * e2
    simp only [this]
    rw [sum_comm]
    simp only [← sum_mul, ← Int.cast_sum]
    rw [sum_congr rfl (fun v _ => by rw [hf v])]
    rw [sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  -- the prime π
  have hπ : Prime (z - 1) := hζ.zeta_sub_one_prime
  have hassoc : Associated (τ (z - 1)) (z - 1) := by
    have hu : IsUnit (-z) := (IsUnit.of_mul_eq_one w hwz).neg
    refine ⟨hu.unit, ?_⟩
    rw [map_sub, map_one, IsUnit.unit_spec]
    linear_combination -hτz
  have hpπ : Associated ((p : ℕ) : 𝓞 K) ((z - 1) ^ Module.finrank ℚ K) := by
    have h1 := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow p s hζ
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow] at h1
    simpa using Ideal.span_singleton_eq_span_singleton.1 h1
  set m := Module.finrank ℚ K
  have hpc : ((p : ℕ) : 𝓞 K) ^ k ∣ c := by
    have h1 : (z - 1) ^ (2 * (m * k)) ∣ c * τ c := by
      rw [hcc]
      have h2 : ((p : ℕ) : 𝓞 K) ^ (2 * k) ∣ (E : 𝓞 K) := by
        have := map_dvd (Int.castRingHom (𝓞 K)) hE
        simpa using this
      refine dvd_trans ?_ h2
      rw [show 2 * (m * k) = m * (2 * k) by ring, pow_mul]
      exact (hpπ.pow_pow).symm.dvd
    have h3 := pow_dvd_of_conj hπ τ.toRingEquiv hassoc (m * k) c h1
    rw [pow_mul] at h3
    exact (hpπ.pow_pow).dvd.trans h3
  -- coefficients
  let P := p ^ s
  have hP : 0 < P := pow_pos hp.out.pos s
  have hNP : N = p * P := by simp only [N, P, pow_succ]; ring
  let F : ℕ → ℤ := fun i => f (i : ZMod N)
  let D := (p - 1) * P
  have hDN : D + P = N := by
    rw [hNP]; simp only [D]
    have := hp.out.pos
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp; ring
  have hcF : c = ∑ j ∈ range D, ((F j - F (D + j % P) : ℤ) : 𝓞 K) * z ^ j := by
    have e1 : c = ∑ j ∈ range N, (F j : 𝓞 K) * z ^ j := by
      simp only [c]
      rw [zmod_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [ZMod.val_natCast_of_lt (mem_range.1 hi)]
    have geom : ∑ i ∈ range p, (z ^ P) ^ i = 0 := by
      have h1 : Polynomial.eval z (Polynomial.cyclotomic (p ^ (s + 1)) (𝓞 K)) = 0 :=
        (Polynomial.isRoot_cyclotomic_iff (n := p ^ (s + 1))).2 hzprim
      rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp.out] at h1
      simpa [Polynomial.eval_finsetSum] using h1
    have e2 : ∑ j ∈ range D, ((F (D + j % P) : ℤ) : 𝓞 K) * z ^ j =
        - ∑ r ∈ range P, (F (D + r) : 𝓞 K) * z ^ (D + r) := by
      rw [sum_mod_block z (fun r => ((F (D + r) : ℤ) : 𝓞 K)) P (p - 1)]
      have h3 : ∑ i ∈ range (p - 1), (z ^ P) ^ i = - z ^ D := by
        have := geom
        rw [show p = p - 1 + 1 by have := hp.out.pos; omega, sum_range_succ] at this
        rw [← pow_mul, mul_comm P] at this
        linear_combination this
      rw [h3, neg_mul, mul_sum]
      congr 1
      refine sum_congr rfl fun r _ => ?_
      rw [pow_add]; ring
    rw [e1, ← hDN, sum_range_add]
    push_cast
    simp only [sub_mul, sum_sub_distrib]
    rw [e2]; ring
  have hcoef : ∀ j < D, (p : ℤ) ^ k ∣ F j - F (D + j % P) := by
    intro j hj
    obtain ⟨g, hg⟩ := hpc
    let B := hζ.integralPowerBasis
    have hdim : B.dim = D := by
      rw [hζ.integralPowerBasis_dim, Nat.totient_prime_pow_succ hp.out, mul_comm]
    have hgen : B.gen = z := hζ.integralPowerBasis_gen
    have h1 : c = ∑ i : Fin B.dim, (F i - F (D + i % P)) • B.basis i := by
      have e0 : ∑ j ∈ range D, ((F j - F (D + j % P) : ℤ) : 𝓞 K) * z ^ j =
          ∑ j ∈ range B.dim, ((F j - F (D + j % P) : ℤ) : 𝓞 K) * z ^ j := by rw [hdim]
      have e3 := Fin.sum_univ_eq_sum_range
        (fun j => ((F j - F (D + j % P) : ℤ) : 𝓞 K) * z ^ j) B.dim
      rw [hcF, e0, ← e3]
      refine sum_congr rfl fun i _ => ?_
      rw [B.basis_eq_pow, hgen, zsmul_eq_mul]
    have h2 := B.basis.repr_sum_self (fun i : Fin B.dim => F i - F (D + i % P))
    rw [← h1] at h2
    have h3 := congrFun h2 ⟨j, by rw [hdim]; exact hj⟩
    simp only at h3
    rw [← h3, hg]
    have : ((p : ℕ) : 𝓞 K) ^ k * g = ((p : ℤ) ^ k) • g := by
      rw [zsmul_eq_mul]; push_cast; rfl
    rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  have hall : ∀ j, (p : ℤ) ^ k ∣ F j - F (D + j % P) := by
    have hlt : ∀ j < N, (p : ℤ) ^ k ∣ F j - F (D + j % P) := by
      intro j hj
      by_cases hjD : j < D
      · exact hcoef j hjD
      · have h1 : j % P = j - D := by
          obtain ⟨r, rfl⟩ : ∃ r, j = D + r := ⟨j - D, by omega⟩
          have hr : r < P := by omega
          simp only [D]
          rw [Nat.mul_add_mod_of_lt hr]; omega
        rw [h1, show D + (j - D) = j by omega, sub_self]
        exact dvd_zero _
    intro j
    have h1 := hlt (j % N) (Nat.mod_lt _ (NeZero.pos N))
    have h2 : F (j % N) = F j := by simp only [F]; rw [ZMod.natCast_mod]
    have h3 : j % N % P = j % P := Nat.mod_mod_of_dvd _ ⟨p, by rw [hNP]; ring⟩
    rwa [h2, h3] at h1
  have h1 := hall x.val
  have h2 := hall (x.val + P)
  rw [Nat.add_mod_right] at h2
  have h3 := dvd_sub h1 h2
  have e1 : F x.val = f x := by simp only [F]; rw [ZMod.natCast_zmod_val]
  have e2 : F (x.val + P) = f (x + (p ^ s : ℕ)) := by
    simp only [F]; rw [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [e1, e2] at h3
  simpa using h3

/-- **Key arithmetic lemma** (Turyn). If `f : ℤ/p^{s+1} → ℤ` has perfect periodic autocorrelation
with energy divisible by `p^{2k}`, then `f` is `p^s`-periodic modulo `p^k`. -/
lemma perf_congr {p s k : ℕ} [hp : Fact p.Prime] {f : ZMod (p ^ (s + 1)) → ℤ} {E : ℤ}
    (hf : Perf f E) (hE : (p : ℤ) ^ (2 * k) ∣ E) (x : ZMod (p ^ (s + 1))) :
    (p : ℤ) ^ k ∣ f x - f (x + (p ^ s : ℕ)) := by
  have : NeZero ((p ^ (s + 1) : ℕ) : ℚ) :=
    ⟨by exact_mod_cast pow_ne_zero (s + 1) hp.out.ne_zero⟩
  have : IsCyclotomicExtension {p ^ (s + 1)} ℚ (CyclotomicField (p ^ (s + 1)) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p ^ (s + 1)) ℚ
  have : NumberField (CyclotomicField (p ^ (s + 1)) ℚ) :=
    IsCyclotomicExtension.numberField {p ^ (s + 1)} ℚ _
  exact perf_congr_aux (CyclotomicField (p ^ (s + 1)) ℚ) hf hE x


/-- The periodic version of a finite sequence. -/
def cyc (n : ℕ) (a : ℕ → ℤ) : ZMod n → ℤ := fun x => a x.val

/-- An even Barker sequence of length `> 2` has perfect periodic autocorrelation, i.e. it is the
first row of a circulant Hadamard matrix. -/
lemma perf_of_barker {n : ℕ} [NeZero n] {a : ℕ → ℤ} (hB : IsBarker n a) (hn : n % 2 = 0)
    (h2 : 2 < n) : Perf (cyc n a) n := by
  intro v
  rw [zmod_sum]
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < n ∧ ((k : ℕ) : ZMod n) = v :=
    ⟨v.val, ZMod.val_lt v, ZMod.natCast_zmod_val v⟩
  have hval : ∀ i, cyc n a ((i : ℕ) : ZMod n) = a (i % n) := by
    intro i; simp only [cyc, ZMod.val_natCast]
  simp only [← Nat.cast_add, hval]
  have hkz : ((k : ℕ) : ZMod n) = 0 ↔ k = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    constructor
    · intro h; by_contra h0; have := Nat.le_of_dvd (by omega) h; omega
    · rintro rfl; exact dvd_zero _
  have hs : ∑ i ∈ range n, a (i % n) * a ((i + k) % n) = C n a k + ∑ j ∈ range k, a (n - k + j) * a j := by
    conv_lhs => rw [show range n = range ((n - k) + k) by rw [Nat.sub_add_cancel hk.le]]
    rw [sum_range_add]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [Nat.mod_eq_of_lt (by omega), show n - k + i + k = i + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  rw [hs]
  by_cases h0 : k = 0
  · rw [ite_eq_left (hkz.2 h0)]
    subst h0
    simp [C_zero hB.1]
  · rw [ite_eq_right (fun h => h0 (hkz.1 h)), ← even_periodic hB hn h2 (k := k) (by omega) hk]
    congr 1
    unfold C
    rw [Nat.sub_sub_self hk.le]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm, add_comm]

/-- Reduction `ℤ/M → ℤ/N` for `N ∣ M`. -/
def red {M N : ℕ} (h : N ∣ M) : ZMod M →+ ZMod N := (ZMod.castHom h (ZMod N)).toAddMonoidHom

lemma red_surj {M N : ℕ} (h : N ∣ M) : Function.Surjective (red h) :=
  ZMod.castHom_surjective h

lemma red_natCast {M N : ℕ} (h : N ∣ M) (i : ℕ) : red h (i : ZMod M) = i :=
  map_natCast (ZMod.castHom h (ZMod N)) i

/-- 2-adic descent. -/
lemma two_descent (r : ℕ) : ∀ (t : ℕ) (f : ZMod (2 ^ t) → ℤ) (M : ℤ), 1 ≤ r → r + 2 ≤ t →
    (∀ x, f x % 2 = 1) → M % 2 = 1 → Perf f (4 ^ r * M) → False := by
  induction r with
  | zero => intro t f M h; omega
  | succ r ih =>
    intro t f M _ ht hodd hM hf
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · -- base case: sum of at least 8 odd squares (a multiple of 8) equals 4M
      have h0 := hf 0
      simp only [add_zero, ite_true] at h0
      have h8 : (8 : ℤ) ∣ ∑ x, (f x * f x - 1) := by
        apply dvd_sum
        intro x _
        obtain ⟨y, hy⟩ : ∃ y, f x = 2 * y + 1 := ⟨f x / 2, by have := hodd x; omega⟩
        rw [hy]
        have : (2 : ℤ) ∣ y * (y + 1) := (Int.even_mul_succ_self y).two_dvd
        obtain ⟨q, hq⟩ := this
        exact ⟨q, by linear_combination 4 * hq⟩
      rw [sum_sub_distrib, h0] at h8
      simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h8
      have h9 : (8 : ℤ) ∣ ((2 ^ t : ℕ) : ℤ) := by
        obtain ⟨u, rfl⟩ : ∃ u, t = 3 + u := ⟨t - 3, by omega⟩
        rw [pow_add]; push_cast; exact ⟨2 ^ u, by ring⟩
      norm_num at h8 h9
      omega
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hc : ∀ x, (4 : ℤ) ∣ f x - f (x + (2 ^ s : ℕ)) := by
        intro x
        have h1 := perf_congr (p := 2) (k := r + 1) hf
          (by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; push_cast; exact dvd_mul_right _ _) x
        refine dvd_trans ?_ h1
        obtain ⟨u, rfl⟩ : ∃ u, r = u + 1 := ⟨r - 1, by omega⟩
        exact ⟨2 ^ u, by push_cast; ring⟩
      have hc' : ∀ (j : ℕ) x, (4 : ℤ) ∣ f x - f (x + (j * 2 ^ s : ℕ)) := by
        intro j
        induction j with
        | zero => intro x; simp
        | succ j ihj =>
          intro x
          have h1 := ihj x
          have h2 := hc (x + (j * 2 ^ s : ℕ))
          rw [add_assoc, ← Nat.cast_add, ← Nat.succ_mul] at h2
          have := dvd_add h1 h2
          simpa using this
      have hdvd : 2 ^ s ∣ 2 ^ (s + 1) := pow_dvd_pow 2 (by omega)
      let g := fold (red hdvd) f
      have hg : Perf g (4 ^ (r + 1) * M) := hf.fold _
      have hg2 : ∀ h, (4 : ℤ) ∣ g h - 2 := by
        intro h
        obtain ⟨y, rfl⟩ := red_surj hdvd h
        have hcard := card_fiber (red hdvd) (red_surj hdvd) (red hdvd y)
        rw [ZMod.card, ZMod.card] at hcard
        have hcard : 2 = _ := Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) s)
          ((pow_succ 2 s).symm.trans hcard)
        have h1 : (4 : ℤ) ∣ ∑ x with red hdvd x = red hdvd y, (f x - f y) := by
          apply dvd_sum
          intro x hx
          have hx := (mem_filter.1 hx).2
          have h2 : red hdvd (x - y) = 0 := by rw [map_sub, hx, sub_self]
          rw [← ZMod.natCast_zmod_val (x - y), red_natCast, ZMod.natCast_eq_zero_iff] at h2
          obtain ⟨j, hj⟩ := h2
          have h3 : x = y + (j * 2 ^ s : ℕ) := by
            rw [mul_comm, ← hj, ZMod.natCast_zmod_val]; abel
          rw [h3, dvd_sub_comm]
          exact hc' j y
        rw [sum_sub_distrib, sum_const, ← hcard] at h1
        change (4 : ℤ) ∣ g (red hdvd y) - 2 • f y at h1
        have := hodd y
        rw [two_nsmul] at h1
        omega
      refine ih s (fun x => g x / 2) M hr (by omega) (fun x => ?_) hM ?_
      · have := hg2 x; omega
      · intro v
        have h1 := hg v
        have h2 : ∀ x, g x = 2 * (g x / 2) := fun x => by have := hg2 x; omega
        have h3 : ∑ x, g x * g (x + v) = 4 * ∑ x, g x / 2 * (g (x + v) / 2) := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          conv_lhs => rw [h2 x, h2 (x + v)]
          ring
        rw [h3] at h1
        split_ifs at h1 ⊢
        · rw [pow_succ] at h1; linarith
        · linarith

/-- Entries of the folded sequence: parity and size. -/
lemma fold_bounds {n N F : ℕ} [NeZero n] [NeZero N] (hnF : n = N * F) (hd : N ∣ n) {a : ℕ → ℤ}
    (h : ∀ i < n, a i = 1 ∨ a i = -1) (x : ZMod N) :
    (2 : ℤ) ∣ fold (red hd) (cyc n a) x - F ∧ |fold (red hd) (cyc n a) x| ≤ F := by
  have hcard := card_fiber (red hd) (red_surj hd) x
  rw [ZMod.card, ZMod.card] at hcard
  have hcard : F = _ := Nat.eq_of_mul_eq_mul_left (NeZero.pos N) (hnF.symm.trans hcard)
  have hs : ∀ y, cyc n a y = 1 ∨ cyc n a y = -1 := fun y => h _ (ZMod.val_lt y)
  constructor
  · have h1 : (2 : ℤ) ∣ ∑ y with red hd y = x, (cyc n a y - 1) := by
      apply dvd_sum
      intro y _
      rcases hs y with q | q <;> rw [q] <;> norm_num
    rw [sum_sub_distrib, sum_const, ← hcard] at h1
    unfold fold
    simpa using h1
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ y ∈ ({y | red hd y = x} : Finset (ZMod n)), |cyc n a y| = 1 := by
      intro y _
      rcases hs y with q | q <;> rw [q] <;> norm_num
    rw [sum_congr rfl this, sum_const, ← hcard]
    simp

/-- **Turyn (1965)**: an even Barker length `n > 2` is `4N²` with `N` odd. -/
theorem even_N_odd {n : ℕ} (hB : HasBarker n) (hn : n % 2 = 0) (h2 : 2 < n) :
    ∃ N, n = 4 * N ^ 2 ∧ N % 2 = 1 := by
  obtain ⟨N, hN⟩ := even_square hB hn h2
  refine ⟨N, hN, ?_⟩
  by_contra hcon
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN; omega
  obtain ⟨e, m, hm, hNe⟩ := Nat.exists_eq_two_pow_mul_odd hN0
  have hm2 : m % 2 = 1 := Nat.odd_iff.1 hm
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · rw [pow_zero, one_mul] at hNe; omega
    · exact h
  have hnn : n = 2 ^ (2 * (e + 1)) * m ^ 2 := by
    rw [hN, hNe]; ring
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, ha⟩ := hB
  have hd : 2 ^ (2 * (e + 1)) ∣ n := ⟨m ^ 2, hnn⟩
  have hp := (perf_of_barker ha hn h2).fold (red hd)
  have hmm : ((m ^ 2 : ℕ) : ℤ) % 2 = 1 := by
    have : m ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hm2]
    omega
  have hE : ((n : ℕ) : ℤ) = 4 ^ (e + 1) * ((m ^ 2 : ℕ) : ℤ) := by
    rw [hnn, pow_mul]; push_cast; norm_num
  rw [hE] at hp
  refine two_descent (e + 1) (2 * (e + 1)) _ ((m ^ 2 : ℕ) : ℤ) (by omega) (by omega) (fun x => ?_)
    hmm hp
  have := (fold_bounds hnn hd ha.1 x).1
  omega

/-- **Turyn-type bound**: if `n` is an even Barker length `> 2`, `p` an odd prime and
`n = p^{2k} F`, then `p^k ≤ F`. -/
theorem even_prime_power {n : ℕ} (hB : HasBarker n) (hn : n % 2 = 0) (h2 : 2 < n) {p k F : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) (hnF : n = p ^ (2 * k) * F) : p ^ k ≤ F := by
  have := Fact.mk hp
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, ha⟩ := hB
  obtain ⟨s, hs⟩ : ∃ s, 2 * k = s + 1 := ⟨2 * k - 1, by omega⟩
  rw [hs] at hnF
  have hd : p ^ (s + 1) ∣ n := ⟨F, hnF⟩
  have hpf := (perf_of_barker ha hn h2).fold (red hd)
  set b := fold (red hd) (cyc n a) with hb
  have hbd := fold_bounds hnF hd ha.1
  by_contra hcon
  have hper : ∀ x, b (x + (p ^ s : ℕ)) = b x := by
    intro x
    have h1 := perf_congr (p := p) (k := k) hpf
      (by rw [hs, hnF]; push_cast; exact dvd_mul_right _ _) x
    have e1 := hbd x
    have e2 := hbd (x + (p ^ s : ℕ))
    rw [← hb] at e1 e2
    have h3 : (2 : ℤ) ∣ b x - b (x + (p ^ s : ℕ)) := by omega
    have hcop : IsCoprime (2 : ℤ) ((p : ℤ) ^ k) := by
      apply IsCoprime.pow_right
      have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
      exact_mod_cast Nat.isCoprime_iff_coprime.2 this
    have h4 := hcop.mul_dvd h3 h1
    have h5 : b x - b (x + (p ^ s : ℕ)) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h4
      have a1 := abs_le.1 e1.2
      have a2 := abs_le.1 e2.2
      have : (F : ℤ) < (p : ℤ) ^ k := by exact_mod_cast not_le.1 hcon
      rw [abs_lt]
      constructor <;> linarith
    omega
  have hv : ((p ^ s : ℕ) : ZMod (p ^ (s + 1))) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h
    omega
  have h1 := hpf ((p ^ s : ℕ))
  have h0 := hpf 0
  rw [ite_eq_right hv] at h1
  simp only [add_zero, ite_true] at h0
  simp only [hper] at h1
  rw [h0] at h1
  omega

/-- **Main restriction for even lengths.** If there is a Barker sequence of even length `n > 2`
then `n = 4N²` with `N` odd, every prime factor of `N` is `≡ 1 (mod 4)`, and `p^k ∣ N`
(`p` prime, `k ≥ 1`) implies `p^k ≤ 4 (N / p^k)²`; in particular `N` is not a prime power. -/
theorem even_length {n : ℕ} (hB : HasBarker n) (hn : n % 2 = 0) (h2 : 2 < n) :
    ∃ N, n = 4 * N ^ 2 ∧ N % 2 = 1 ∧ (∀ p, p.Prime → p ∣ N → p % 4 = 1) ∧
      ∀ p k M, p.Prime → 1 ≤ k → N = p ^ k * M → p ^ k ≤ 4 * M ^ 2 := by
  obtain ⟨N, hN, hodd⟩ := even_N_odd hB hn h2
  have hne2 : ∀ p, p ∣ N → p % 2 = 1 := by
    rintro p ⟨q, hq⟩
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · rw [hq, Nat.mul_mod, h] at hodd; simp at hodd
    · exact h
  refine ⟨N, hN, hodd, fun p hp hpN => ?_, fun p k M hp hk hpN => ?_⟩
  · have h1 := hne2 p hpN
    have h3 := even_prime_factor hB hn h2 hp (by rw [hN]; exact (dvd_pow hpN (by norm_num)).mul_left 4)
    omega
  · have h1 := hne2 p ((dvd_pow_self p (by omega)).trans ⟨M, hpN⟩)
    exact even_prime_power hB hn h2 hp (by rintro rfl; omega) hk (by rw [hN, hpN]; ring)


/-! ### Existence for the known lengths -/

/-- Decidable form on lists, used only to exhibit the known sequences. -/
lemma isBarker_of_list (l : List ℤ) (h1 : ∀ i < l.length, l.getD i 0 = 1 ∨ l.getD i 0 = -1)
    (h2 : ∀ k < l.length, 1 ≤ k → |C l.length (fun i => l.getD i 0) k| ≤ 1) :
    HasBarker l.length := ⟨_, h1, fun k a b => h2 k b a⟩

theorem has_1 : HasBarker 1 := isBarker_of_list [1] (by decide) (by decide)
theorem has_2 : HasBarker 2 := isBarker_of_list [1, 1] (by decide) (by decide)
theorem has_3 : HasBarker 3 := isBarker_of_list [1, 1, -1] (by decide) (by decide)
theorem has_4 : HasBarker 4 := isBarker_of_list [1, 1, 1, -1] (by decide) (by decide)
theorem has_5 : HasBarker 5 := isBarker_of_list [1, 1, 1, -1, 1] (by decide) (by decide)
theorem has_7 : HasBarker 7 :=
  isBarker_of_list [1, 1, 1, -1, -1, 1, -1] (by decide) (by decide)
theorem has_11 : HasBarker 11 :=
  isBarker_of_list [1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1] (by decide) (by decide)
theorem has_13 : HasBarker 13 :=
  isBarker_of_list [1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1] (by decide) (by decide)

/-! ### Main theorems -/

/-- An odd `N > 1` all of whose prime factors are `≡ 1 (mod 4)` and which satisfies the
prime-power bound is at least `65 = 5·13`. -/
lemma N_bound {N : ℕ} (h1 : 1 < N) (hp : ∀ p, p.Prime → p ∣ N → p % 4 = 1)
    (hk : ∀ p k M, p.Prime → 1 ≤ k → N = p ^ k * M → p ^ k ≤ 4 * M ^ 2) : 65 ≤ N := by
  by_contra hcon
  have hno : ∀ p, p.Prime → p % 4 ≠ 1 → ¬ p ∣ N := fun p h3 h4 h5 => h4 (hp p h3 h5)
  have n2 := hno 2 (by norm_num) (by norm_num)
  have n3 := hno 3 (by norm_num) (by norm_num)
  have n7 := hno 7 (by norm_num) (by norm_num)
  have n11 := hno 11 (by norm_num) (by norm_num)
  have n19 := hno 19 (by norm_num) (by norm_num)
  have n23 := hno 23 (by norm_num) (by norm_num)
  have n31 := hno 31 (by norm_num) (by norm_num)
  have n43 := hno 43 (by norm_num) (by norm_num)
  have n47 := hno 47 (by norm_num) (by norm_num)
  have n59 := hno 59 (by norm_num) (by norm_num)
  have hl : N = 5 ∨ N = 13 ∨ N = 17 ∨ N = 25 ∨ N = 29 ∨ N = 37 ∨ N = 41 ∨ N = 53 ∨ N = 61 := by
    clear hp hk hno
    have h65 : N < 65 := by omega
    clear hcon
    interval_cases N <;> omega
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (hk 5 1 1 (by norm_num) le_rfl (by norm_num)) (by norm_num)
  · exact absurd (hk 13 1 1 (by norm_num) le_rfl (by norm_num)) (by norm_num)
  · exact absurd (hk 17 1 1 (by norm_num) le_rfl (by norm_num)) (by norm_num)
  · exact absurd (hk 5 2 1 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (hk 29 1 1 (by norm_num) le_rfl (by norm_num)) (by norm_num)
  · exact absurd (hk 37 1 1 (by norm_num) le_rfl (by norm_num)) (by norm_num)
  · exact absurd (hk 41 1 1 (by norm_num) le_rfl (by norm_num)) (by norm_num)
  · exact absurd (hk 53 1 1 (by norm_num) le_rfl (by norm_num)) (by norm_num)
  · exact absurd (hk 61 1 1 (by norm_num) le_rfl (by norm_num)) (by norm_num)

/-- Even Barker lengths are `2`, `4` or at least `4·65² = 16900`
(length `0` is the degenerate empty sequence). -/
theorem even_bound {n : ℕ} (hB : HasBarker n) (hn : n % 2 = 0) (h0 : 0 < n) :
    n = 2 ∨ n = 4 ∨ 16900 ≤ n := by
  rcases Nat.lt_or_ge 2 n with h2 | h2
  · obtain ⟨N, hN, hodd, hp, hk⟩ := even_length hB hn h2
    rcases Nat.lt_or_ge 1 N with h1 | h1
    · right; right
      have := N_bound h1 hp hk
      rw [hN]; nlinarith
    · have : N = 1 := by omega
      subst this; right; left; omega
  · left; omega

/-- **Classification below 16900.** For `1 ≤ n < 16900` a Barker sequence of length `n` exists
iff `n ∈ {1,2,3,4,5,7,11,13}`. -/
theorem classification {n : ℕ} (h0 : 0 < n) (hn : n < 16900) :
    HasBarker n ↔ n ∈ ({1, 2, 3, 4, 5, 7, 11, 13} : Finset ℕ) := by
  constructor
  · intro hB
    simp only [mem_insert, mem_singleton]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have := even_bound hB h h0; omega
    · have := odd_length hB h; omega
  · intro h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [has_1, has_2, has_3, has_4, has_5, has_7, has_11, has_13]

/-- Structure of a hypothetical counterexample to the Barker conjecture. -/
theorem counterexample_form {n : ℕ} (hB : HasBarker n) (hn : 13 < n) :
    ∃ N, n = 4 * N ^ 2 ∧ 65 ≤ N ∧ N % 2 = 1 ∧ (∀ p, p.Prime → p ∣ N → p % 4 = 1) ∧
      ∀ p k M, p.Prime → 1 ≤ k → N = p ^ k * M → p ^ k ≤ 4 * M ^ 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨N, hN, hodd, hp, hk⟩ := even_length hB h (by omega)
    refine ⟨N, hN, N_bound ?_ hp hk, hodd, hp, hk⟩
    by_contra hcon
    have : N = 0 ∨ N = 1 := by omega
    rcases this with rfl | rfl <;> omega
  · have := odd_length hB h; omega

/-- **The catalog's "equivalently" is correct**: no Barker sequence has length `> 13` iff
none has even length `> 4`. -/
theorem conjecture_equiv :
    (∀ n, 13 < n → ¬ HasBarker n) ↔ (∀ n, n % 2 = 0 → 4 < n → ¬ HasBarker n) := by
  constructor
  · intro h n hn h4 hB
    rcases Nat.lt_or_ge 13 n with h13 | h13
    · exact h n h13 hB
    · have := even_bound hB hn (by omega); omega
  · intro h n hn hB
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · exact h n h2 (by omega) hB
    · have := odd_length hB h2; omega

/-! ### Sanity check: the definition agrees with the one on finite sequences -/

/-- `HasBarker` phrased with genuinely finite sequences `Fin n → {±1}`. -/
theorem hasBarker_iff_fin (n : ℕ) : HasBarker n ↔ ∃ a : Fin n → ℤˣ, ∀ k : ℕ, 1 ≤ k → k < n →
    |∑ i : Fin (n - k), ((a ⟨i, by omega⟩ : ℤˣ) : ℤ) * ((a ⟨i + k, by omega⟩ : ℤˣ) : ℤ)| ≤ 1 := by
  constructor
  · rintro ⟨a, h, hC⟩
    have hu : ∀ i : Fin n, IsUnit (a i) := fun i => Int.isUnit_iff.2 (h i i.2)
    refine ⟨fun i => (hu i).unit, fun k h1 h2 => ?_⟩
    have := hC k h1 h2
    unfold C at this
    rw [← Fin.sum_univ_eq_sum_range (fun i => a i * a (i + k))] at this
    simpa using this
  · rintro ⟨a, hC⟩
    refine ⟨fun i => if hi : i < n then ((a ⟨i, hi⟩ : ℤˣ) : ℤ) else 1, fun i hi => ?_,
      fun k h1 h2 => ?_⟩
    · simp only [hi, dite_true]
      exact Int.isUnit_iff.1 (a ⟨i, hi⟩).isUnit
    · have := hC k h1 h2
      unfold C
      rw [← Fin.sum_univ_eq_sum_range (fun i => (if hi : i < n then ((a ⟨i, hi⟩ : ℤˣ) : ℤ) else 1) *
        (if hi : i + k < n then ((a ⟨i + k, hi⟩ : ℤˣ) : ℤ) else 1))]
      convert this using 3 with i
      rw [dite_eq_left (show (i : ℕ) < n by omega), dite_eq_left (show (i : ℕ) + k < n by omega)]

/-- **Reduction to MATH-10024**: an even Barker sequence of length `n > 2` gives a circulant
Hadamard matrix of order `n`. -/
theorem circulant_hadamard {n : ℕ} [NeZero n] (hB : HasBarker n) (hn : n % 2 = 0) (h2 : 2 < n) :
    ∃ v : ZMod n → ℤ, (∀ x, v x = 1 ∨ v x = -1) ∧
      Matrix.circulant v * (Matrix.circulant v).transpose = (n : ℤ) • (1 : Matrix _ _ ℤ) := by
  obtain ⟨a, ha⟩ := hB
  refine ⟨cyc n a, fun x => ha.1 _ (ZMod.val_lt x), ?_⟩
  ext i j
  have hp := perf_of_barker ha hn h2 (j - i)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.circulant_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.subLeft i)] at hp
  simp only [Equiv.subLeft_apply] at hp
  have e : ∀ k, i - k + (j - i) = j - k := fun k => by abel
  simp only [e] at hp
  rw [hp]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right (fun h => hij (sub_eq_zero.1 h).symm), ite_eq_right hij, mul_zero]

end Barker
