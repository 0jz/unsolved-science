/-!
# ARXM-30079: Baseline Theorems, Loophole Witnesses, and Formal Target Statements

Formalization for ARXM-30079 (*On some open problems concerning perfect powers*,
Marco Ripà, arXiv:2205.10163v4) by `Jakeybakeypants`.

Uses only Lean 4 core (`Init`), with zero external dependencies, zero `sorry`,
zero `admit`, and zero custom axioms.

## Contents
1. Decimal concatenation (`digitLen`, `concatNat`, `concatList`), OEIS `A007908`,
   cyclic-shift concatenation (`InA001292`), and permutation concatenation (`InA352991`).
2. Trivial `n = 1` loophole witnesses showing that omitting `1 < n` makes both
   Kashihara's conjecture and Ripà's Conjecture 3.1 trivially false.
3. Complete, machine-checked proofs of the paper's analytic results:
   - `ripa_theorem_2_1`: for `m % 9 ∈ {2, 3, 5, 6}`, no permutation of `1..m`
     concatenated in base 10 is a perfect power `a ^ k` (`2 ≤ k`).
   - `kashihara_mod_nine_excluded`: cyclic specialization to `A001292`.
   - `ripa_corollary_2_2`: any perfect power formed from a permutation of `1..m`
     satisfies `n % 9 = 0 ∨ n % 9 = 1`.
   - `perfect_power_div_five_mod_100` and `perfect_power_mod_ten_six_tens_odd`
     (Remark 2.1).
4. Exact formal target statements `KashiharaConjecture` and `RipaConjecture3_1`
   for the remaining open problems (`m ≥ 448` for `A001292`, `m ≥ 22` for `A352991`).
-/

namespace ARXM30079

/-- Bounded structural helper for decimal digit length (`n / 10 < n` for `10 ≤ n`). -/
def digitLenAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n => if n < 10 then 1 else 1 + digitLenAux fuel (n / 10)

/-- Number of base-10 digits of a natural number (`0` has `1` digit). -/
def digitLen (n : Nat) : Nat :=
  digitLenAux n n

/-- Base-10 concatenation of `a` followed by `b`. -/
def concatNat (a b : Nat) : Nat :=
  a * 10 ^ digitLen b + b

/-- Base-10 concatenation of a list of natural numbers from left to right. -/
def concatList (xs : List Nat) : Nat :=
  xs.foldl concatNat 0

/-- Sum of a list of natural numbers. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- The list `[1, 2, ..., m]` underlying OEIS `A007908(m)`. -/
def a007908List : Nat → List Nat
  | 0 => []
  | m + 1 => a007908List m ++ [m + 1]

/-- `n` is a perfect power `a ^ k` with exponent `k ≥ 2`. -/
def IsPerfectPower (n : Nat) : Prop :=
  ∃ a k : Nat, 2 ≤ k ∧ a ^ k = n

/-- `ys` is a cyclic shift of `xs`. -/
def IsCyclicShift (xs ys : List Nat) : Prop :=
  ∃ pre suf : List Nat, xs = pre ++ suf ∧ ys = suf ++ pre

/-- `n` is a cyclic-shift concatenation of `[1, ..., m]` (member of OEIS `A001292`). -/
def InA001292From (m n : Nat) : Prop :=
  1 ≤ m ∧ ∃ ys : List Nat, IsCyclicShift (a007908List m) ys ∧ n = concatList ys

/-- `n` belongs to OEIS `A001292`. -/
def InA001292 (n : Nat) : Prop :=
  ∃ m : Nat, InA001292From m n

/-- `n` is a permutation concatenation of `[1, ..., m]` (member of OEIS `A352991`). -/
def InA352991From (m n : Nat) : Prop :=
  1 ≤ m ∧ ∃ ys : List Nat, List.Perm (a007908List m) ys ∧ n = concatList ys

/-- `n` belongs to OEIS `A352991`. -/
def InA352991 (n : Nat) : Prop :=
  ∃ m : Nat, InA352991From m n

/-- Loophole-free formal statement of Kashihara's open problem #30 (Part 2). -/
def KashiharaConjecture : Prop :=
  ∀ n : Nat, 1 < n → InA001292 n → ¬ IsPerfectPower n

/-- Loophole-free formal statement of Ripà's Conjecture 3.1 (arXiv:2205.10163v4). -/
def RipaConjecture3_1 : Prop :=
  ∀ n : Nat, 1 < n → InA352991 n → ∀ a k : Nat, 3 ≤ k → a ^ k ≠ n

-- Sanity checks on base-10 concatenation (kernel-reducible via `digitLenAux`)
example : concatList [1, 2, 3] = 123 := by decide
example : concatList [2, 3, 1] = 231 := by decide
example : concatList [10, 11, 1] = 10111 := by decide
example : concatList (a007908List 1) = 1 := by decide

-- ---------------------------------------------------------------------------
-- 1. List permutation and cyclic shift properties
-- ---------------------------------------------------------------------------

private theorem perm_cons_append (a : Nat) (pre suf : List Nat) :
    List.Perm (a :: (pre ++ suf)) (pre ++ a :: suf) := by
  induction pre with
  | nil => exact List.Perm.refl _
  | cons b pre ih =>
    have h1 : List.Perm (a :: b :: (pre ++ suf)) (b :: a :: (pre ++ suf)) :=
      List.Perm.swap b a (pre ++ suf)
    have h2 : List.Perm (b :: a :: (pre ++ suf)) (b :: (pre ++ a :: suf)) :=
      List.Perm.cons b ih
    exact List.Perm.trans h1 h2

private theorem perm_append_comm (pre suf : List Nat) :
    List.Perm (pre ++ suf) (suf ++ pre) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.append_nil]
    exact List.Perm.refl _
  | cons a pre ih =>
    simp only [List.cons_append]
    exact List.Perm.trans (List.Perm.cons a ih) (perm_cons_append a suf pre)

/-- Every cyclic shift is a permutation. -/
theorem isCyclicShift_perm {xs ys : List Nat} (h : IsCyclicShift xs ys) :
    List.Perm xs ys := by
  rcases h with ⟨pre, suf, rfl, rfl⟩
  exact perm_append_comm pre suf

/-- Inclusion `A001292 ⊆ A352991`. -/
theorem A001292_subset_A352991 {n : Nat} (h : InA001292 n) : InA352991 n := by
  rcases h with ⟨m, hm, ys, hcyc, hn⟩
  exact ⟨m, hm, ys, isCyclicShift_perm hcyc, hn⟩

/-- `sumList` is invariant under list permutation. -/
theorem sumList_perm {xs ys : List Nat} (h : List.Perm xs ys) :
    sumList xs = sumList ys := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp only [sumList]
    omega
  | swap x y l =>
    simp only [sumList]
    omega
  | trans _ _ ih1 ih2 => omega

private theorem sumList_append (xs ys : List Nat) :
    sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, sumList]
    omega
  | cons x xs ih =>
    simp only [List.cons_append, sumList]
    omega

/-- `2 * ∑_{j=1}^m j = m * (m + 1)`. -/
theorem two_mul_sumList_a007908 (m : Nat) :
    2 * sumList (a007908List m) = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [a007908List, sumList_append, sumList]
    have h2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega

-- ---------------------------------------------------------------------------
-- 2. Base-10 congruence modulo 9
-- ---------------------------------------------------------------------------

private theorem pow_ten_mod_nine (k : Nat) : 10 ^ k % 9 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem foldl_concatNat_mod_nine (xs : List Nat) (init : Nat) :
    xs.foldl concatNat init % 9 = (init + sumList xs) % 9 := by
  induction xs generalizing init with
  | nil =>
    simp only [List.foldl_nil, sumList, Nat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, sumList]
    rw [ih (concatNat init x)]
    have hstep : concatNat init x % 9 = (init + x) % 9 := by
      unfold concatNat
      rw [Nat.add_mod, Nat.mul_mod, pow_ten_mod_nine, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod (concatNat init x), hstep, ← Nat.add_mod, Nat.add_assoc]

/-- Any base-10 concatenation of a list of integers is congruent mod 9 to its sum. -/
theorem concatList_mod_nine (xs : List Nat) :
    concatList xs % 9 = sumList xs % 9 := by
  unfold concatList
  rw [foldl_concatNat_mod_nine, Nat.zero_add]

/-- Every member of `A352991` coming from `[1..m]` is congruent mod 9 to `m*(m+1)/2`. -/
theorem a352991_mod_nine {m n : Nat} (h : InA352991From m n) :
    n % 9 = (m * (m + 1) / 2) % 9 := by
  rcases h with ⟨_, ys, hperm, rfl⟩
  rw [concatList_mod_nine, ← sumList_perm hperm]
  have hsum : sumList (a007908List m) = m * (m + 1) / 2 := by
    have h2 := two_mul_sumList_a007908 m
    omega
  rw [hsum]

-- ---------------------------------------------------------------------------
-- 3. Triangular number residues mod 9
-- ---------------------------------------------------------------------------

private theorem mul_succ_eighteen (q r : Nat) :
    (18 * q + r) * (18 * q + r + 1) =
      2 * (9 * (q * (18 * q + 2 * r + 1))) + r * (r + 1) := by
  have hlhs : (18 * q + r) * (18 * q + r + 1) =
      324 * (q * q) + 36 * (q * r) + 18 * q + r * r + r := by
    have hqq : (18 * q) * (18 * q) = 324 * (q * q) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm q 18 q, ← Nat.mul_assoc]
    have hrq : r * (18 * q) = 18 * (q * r) := by
      rw [Nat.mul_comm r (18 * q), Nat.mul_assoc]
    have hqr : (18 * q) * r = 18 * (q * r) := by
      rw [Nat.mul_assoc]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    rw [hqq, hrq, hqr]
    omega
  have hrhs : 2 * (9 * (q * (18 * q + 2 * r + 1))) + r * (r + 1) =
      324 * (q * q) + 36 * (q * r) + 18 * q + r * r + r := by
    have hqq : 2 * (9 * (q * (18 * q))) = 324 * (q * q) := by
      rw [Nat.mul_left_comm q 18 q, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hqr : 2 * (9 * (q * (2 * r))) = 36 * (q * r) := by
      rw [Nat.mul_left_comm q 2 r, ← Nat.mul_assoc, ← Nat.mul_assoc]
    simp only [Nat.mul_add, Nat.mul_one]
    rw [hqq, hqr]
    omega
  rw [hlhs, hrhs]

private theorem triangular_mod_nine_reduce (m : Nat) :
    (m * (m + 1) / 2) % 9 = ((m % 18) * ((m % 18) + 1) / 2) % 9 := by
  have hm : m = 18 * (m / 18) + m % 18 := by
    have := Nat.div_add_mod m 18
    omega
  have hmul :
      m * (m + 1) =
        2 * (9 * ((m / 18) * (18 * (m / 18) + 2 * (m % 18) + 1))) + (m % 18) * ((m % 18) + 1) := by
    conv => lhs; rw [hm]
    exact mul_succ_eighteen (m / 18) (m % 18)
  have hdiv :
      m * (m + 1) / 2 =
        9 * ((m / 18) * (18 * (m / 18) + 2 * (m % 18) + 1)) + (m % 18) * ((m % 18) + 1) / 2 := by
    rw [hmul]
    omega
  rw [hdiv]
  omega

private theorem mod18_excluded_aux :
    ∀ x : Nat, x < 18 →
      (((x * (x + 1) / 2) % 9 = 3 ∨ (x * (x + 1) / 2) % 9 = 6) ↔
        (x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 5 ∨ x % 9 = 6))
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | 5, _ => by decide
  | 6, _ => by decide
  | 7, _ => by decide
  | 8, _ => by decide
  | 9, _ => by decide
  | 10, _ => by decide
  | 11, _ => by decide
  | 12, _ => by decide
  | 13, _ => by decide
  | 14, _ => by decide
  | 15, _ => by decide
  | 16, _ => by decide
  | 17, _ => by decide
  | n + 18, h => by omega

private theorem mod18_allowed_aux :
    ∀ x : Nat, x < 18 →
      ¬ (x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 5 ∨ x % 9 = 6) →
        ((x * (x + 1) / 2) % 9 = 0 ∨ (x * (x + 1) / 2) % 9 = 1)
  | 0, _, _ => by decide
  | 1, _, _ => by decide
  | 2, _, h => by exfalso; exact h (Or.inl rfl)
  | 3, _, h => by exfalso; exact h (Or.inr (Or.inl rfl))
  | 4, _, _ => by decide
  | 5, _, h => by exfalso; exact h (Or.inr (Or.inr (Or.inl rfl)))
  | 6, _, h => by exfalso; exact h (Or.inr (Or.inr (Or.inr rfl)))
  | 7, _, _ => by decide
  | 8, _, _ => by decide
  | 9, _, _ => by decide
  | 10, _, _ => by decide
  | 11, _, h => by exfalso; exact h (Or.inl rfl)
  | 12, _, h => by exfalso; exact h (Or.inr (Or.inl rfl))
  | 13, _, _ => by decide
  | 14, _, h => by exfalso; exact h (Or.inr (Or.inr (Or.inl rfl)))
  | 15, _, h => by exfalso; exact h (Or.inr (Or.inr (Or.inr rfl)))
  | 16, _, _ => by decide
  | 17, _, _ => by decide
  | n + 18, h, _ => by omega

private theorem mod18_mod9 (m : Nat) : (m % 18) % 9 = m % 9 := by omega

/-- Exact characterization of the 4/9 excluded residue classes modulo 9. -/
theorem triangular_mod_nine_excluded_iff (m : Nat) :
    ((m * (m + 1) / 2) % 9 = 3 ∨ (m * (m + 1) / 2) % 9 = 6) ↔
      (m % 9 = 2 ∨ m % 9 = 3 ∨ m % 9 = 5 ∨ m % 9 = 6) := by
  rw [triangular_mod_nine_reduce, ← mod18_mod9 m]
  exact mod18_excluded_aux (m % 18) (Nat.mod_lt m (by decide))

/-- The remaining 5/9 residue classes satisfy `m*(m+1)/2 ≡ 0 or 1 (mod 9)`. -/
theorem triangular_mod_nine_allowed (m : Nat)
    (h : ¬ (m % 9 = 2 ∨ m % 9 = 3 ∨ m % 9 = 5 ∨ m % 9 = 6)) :
    (m * (m + 1) / 2) % 9 = 0 ∨ (m * (m + 1) / 2) % 9 = 1 := by
  rw [triangular_mod_nine_reduce]
  rw [← mod18_mod9 m] at h
  exact mod18_allowed_aux (m % 18) (Nat.mod_lt m (by decide)) h

-- ---------------------------------------------------------------------------
-- 4. Perfect-power valuation / modular barriers
-- ---------------------------------------------------------------------------

private theorem mul_mod_zero_left_two {x y : Nat} (hy : y ≠ 0) (hy_lt : y < 2)
    (hx_lt : x < 2) (h : (x * y) % 2 = 0) : x = 0 := by
  have hx : x = 0 ∨ x = 1 := by omega
  have hy1 : y = 1 := by omega
  rcases hx with rfl | rfl
  · rfl
  · subst hy1; exact absurd h (by decide)

private theorem mul_mod_zero_left_three {x y : Nat} (hy : y ≠ 0) (hy_lt : y < 3)
    (hx_lt : x < 3) (h : (x * y) % 3 = 0) : x = 0 := by
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy' : y = 1 ∨ y = 2 := by omega
  rcases hx with rfl | rfl | rfl
  · rfl
  · rcases hy' with rfl | rfl <;> exact absurd h (by decide)
  · rcases hy' with rfl | rfl <;> exact absurd h (by decide)

private theorem mul_mod_zero_left_five {x y : Nat} (hy : y ≠ 0) (hy_lt : y < 5)
    (hx_lt : x < 5) (h : (x * y) % 5 = 0) : x = 0 := by
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  have hy' : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rcases hy' with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
  · rcases hy' with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
  · rcases hy' with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
  · rcases hy' with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)

private theorem prime_dvd_of_dvd_pow (p : Nat) (hp : p = 2 ∨ p = 3 ∨ p = 5)
    {a k : Nat} (h : (a ^ k) % p = 0) : a % p = 0 := by
  induction k with
  | zero =>
    rw [Nat.pow_zero] at h
    rcases hp with rfl | rfl | rfl <;> exact absurd h (by decide)
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod] at h
    by_cases ha : a % p = 0
    · exact ha
    · have hk : a ^ k % p = 0 := by
        rcases hp with rfl | rfl | rfl
        · exact mul_mod_zero_left_two ha (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h
        · exact mul_mod_zero_left_three ha (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h
        · exact mul_mod_zero_left_five ha (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h
      exact ih hk

private theorem sq_dvd_pow_of_dvd {p a k : Nat} (ha : a % p = 0) (hk : 2 ≤ k) :
    (a ^ k) % (p * p) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h1 : a = p * (a / p) := by
    have := Nat.div_add_mod a p
    omega
  have hpow : a ^ (j + 2) = a ^ j * (a * a) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
  rw [hpow, Nat.mul_mod]
  have ha2 : (a * a) % (p * p) = 0 := by
    conv => lhs; arg 1; rw [h1]
    have hmul : (p * (a / p)) * (p * (a / p)) = (p * p) * ((a / p) * (a / p)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [hmul]
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_mul_right (p * p) ((a / p) * (a / p)))
  rw [ha2, Nat.mul_zero, Nat.zero_mod]

/-- No integer congruent to `3` or `6` modulo `9` is a perfect power `a ^ k` (`2 ≤ k`). -/
theorem not_perfect_power_of_mod_nine_three_or_six {n : Nat}
    (hmod : n % 9 = 3 ∨ n % 9 = 6) : ¬ IsPerfectPower n := by
  rintro ⟨a, k, hk, rfl⟩
  have h3 : (a ^ k) % 3 = 0 := by omega
  have ha3 : a % 3 = 0 := prime_dvd_of_dvd_pow 3 (Or.inr (Or.inl rfl)) h3
  have h9 : (a ^ k) % 9 = 0 := sq_dvd_pow_of_dvd (p := 3) ha3 hk
  omega

-- ---------------------------------------------------------------------------
-- 5. Main theorems from Ripà (arXiv:2205.10163v4)
-- ---------------------------------------------------------------------------

/-- **Theorem 2.1 (Ripà, arXiv:2205.10163v4)**:
    For any `m` with `m % 9 ∈ {2, 3, 5, 6}` (4/9 of all `m`), no permutation of
    `1, 2, ..., m` concatenated in base 10 is a perfect power `a ^ k` (`2 ≤ k`). -/
theorem ripa_theorem_2_1 {m n : Nat}
    (hm9 : m % 9 = 2 ∨ m % 9 = 3 ∨ m % 9 = 5 ∨ m % 9 = 6)
    (hmem : InA352991From m n) : ¬ IsPerfectPower n := by
  have hn9 : n % 9 = (m * (m + 1) / 2) % 9 := a352991_mod_nine hmem
  have h36 : (m * (m + 1) / 2) % 9 = 3 ∨ (m * (m + 1) / 2) % 9 = 6 :=
    (triangular_mod_nine_excluded_iff m).mpr hm9
  rw [← hn9] at h36
  exact not_perfect_power_of_mod_nine_three_or_six h36

/-- Cyclic specialization of Theorem 2.1 to Kashihara's sequence `A001292` (Corollary 2.1). -/
theorem kashihara_mod_nine_excluded {m n : Nat}
    (hm9 : m % 9 = 2 ∨ m % 9 = 3 ∨ m % 9 = 5 ∨ m % 9 = 6)
    (hmem : InA001292From m n) : ¬ IsPerfectPower n := by
  rcases hmem with ⟨hm, ys, hcyc, hn⟩
  exact ripa_theorem_2_1 hm9 ⟨hm, ys, isCyclicShift_perm hcyc, hn⟩

/-- **Corollary 2.2 (Ripà, arXiv:2205.10163v4)**:
    Every perfect power in `A352991` (and hence in `A353025` and `A001292`)
    is congruent modulo `9` to `0` or `1`. -/
theorem ripa_corollary_2_2 {n : Nat} (hmem : InA352991 n) (hpow : IsPerfectPower n) :
    n % 9 = 0 ∨ n % 9 = 1 := by
  rcases hmem with ⟨m, hm, ys, hperm, hn⟩
  have hnot : ¬ (m % 9 = 2 ∨ m % 9 = 3 ∨ m % 9 = 5 ∨ m % 9 = 6) := by
    intro hbad
    exact ripa_theorem_2_1 hbad ⟨hm, ys, hperm, hn⟩ hpow
  have hmod := a352991_mod_nine ⟨hm, ys, hperm, hn⟩
  rw [hmod]
  exact triangular_mod_nine_allowed m hnot

/-- **Remark 2.1(a)**: Every perfect power divisible by `5` is congruent to `0`, `25`, or `75` mod `100`. -/
theorem perfect_power_div_five_mod_100 {n : Nat}
    (hpow : IsPerfectPower n) (h5 : n % 5 = 0) :
    n % 100 = 0 ∨ n % 100 = 25 ∨ n % 100 = 75 := by
  rcases hpow with ⟨a, k, hk, rfl⟩
  have ha5 : a % 5 = 0 := prime_dvd_of_dvd_pow 5 (Or.inr (Or.inr rfl)) h5
  have h25 : (a ^ k) % 25 = 0 := sq_dvd_pow_of_dvd (p := 5) ha5 hk
  by_cases h50 : (a ^ k) % 100 = 50
  · have h2 : (a ^ k) % 2 = 0 := by omega
    have ha2 : a % 2 = 0 := prime_dvd_of_dvd_pow 2 (Or.inl rfl) h2
    have h4 : (a ^ k) % 4 = 0 := sq_dvd_pow_of_dvd (p := 2) ha2 hk
    omega
  · omega

/-- **Remark 2.1(b)**: Every perfect power congruent to `6` mod `10` has an odd tens digit. -/
theorem perfect_power_mod_ten_six_tens_odd {n : Nat}
    (hpow : IsPerfectPower n) (h6 : n % 10 = 6) :
    (n / 10) % 2 = 1 := by
  rcases hpow with ⟨a, k, hk, rfl⟩
  have h2 : (a ^ k) % 2 = 0 := by omega
  have ha2 : a % 2 = 0 := prime_dvd_of_dvd_pow 2 (Or.inl rfl) h2
  have h4 : (a ^ k) % 4 = 0 := sq_dvd_pow_of_dvd (p := 2) ha2 hk
  omega

-- ---------------------------------------------------------------------------
-- 6. Trivial n = 1 loophole witnesses & verified errata witnesses
-- ---------------------------------------------------------------------------

/-- `1` belongs to `A001292` (and hence `A352991`). -/
theorem trivial_one_in_A001292 : InA001292 1 := by
  refine ⟨1, by decide, [1], ?_, by decide⟩
  exact ⟨[], [1], by decide, by decide⟩

/-- `1` is trivially a `k`-th power for every `k ≥ 2`. -/
theorem trivial_one_is_perfect_power (k : Nat) : 1 ^ k = 1 :=
  Nat.one_pow k

/-- Without the `1 < n` guard, Kashihara's conjecture is trivially false at `n = 1`. -/
theorem kashihara_without_nontrivial_guard_false :
    ¬ (∀ n : Nat, InA001292 n → ¬ IsPerfectPower n) := by
  intro h
  exact h 1 trivial_one_in_A001292 ⟨1, 2, by decide, by decide⟩

/-- Without the `1 < n` guard, Conjecture 3.1 is trivially false at `n = 1`. -/
theorem ripa_conj_without_nontrivial_guard_false :
    ¬ (∀ n : Nat, InA352991 n → ∀ a k : Nat, 3 ≤ k → a ^ k ≠ n) := by
  intro h
  exact h 1 (A001292_subset_A352991 trivial_one_in_A001292) 1 3 (by decide) (by decide)

-- Helper to construct `List.Perm` certificates cleanly in Lean core:
private theorem perm_move_head (x : Nat) (pre suf : List Nat) {rest : List Nat}
    (h : List.Perm (pre ++ suf) rest) :
    List.Perm (pre ++ x :: suf) (x :: rest) :=
  List.Perm.trans (perm_cons_append x pre suf).symm (List.Perm.cons x h)

/-- Witness missing from Ripà's Appendix table (omitted label #31): `26733^2 = 714653289`. -/
theorem missing_appendix_square_witness :
    InA352991From 9 714653289 ∧ 26733 ^ 2 = 714653289 := by
  refine ⟨⟨by decide, [7, 1, 4, 6, 5, 3, 2, 8, 9], ?_, by decide⟩, by decide⟩
  -- Permute [1,2,3,4,5,6,7,8,9] to [7,1,4,6,5,3,2,8,9]
  refine perm_move_head 7 [1, 2, 3, 4, 5, 6] [8, 9] ?_
  refine List.Perm.cons 1 ?_
  refine perm_move_head 4 [2, 3] [5, 6, 8, 9] ?_
  refine perm_move_head 6 [2, 3, 5] [8, 9] ?_
  refine perm_move_head 5 [2, 3] [8, 9] ?_
  refine perm_move_head 3 [2] [8, 9] ?_
  exact List.Perm.refl _

/-- Witness for Ripà's Appendix line 230 (`100676123^2`): belongs to `m = 13`, not `m = 16`. -/
theorem next_square_m13_witness :
    InA352991From 13 10135681742311129 ∧ 100676123 ^ 2 = 10135681742311129 := by
  refine ⟨⟨by decide, [10, 13, 5, 6, 8, 1, 7, 4, 2, 3, 11, 12, 9], ?_, by decide⟩, by decide⟩
  -- Permute [1..13] to [10, 13, 5, 6, 8, 1, 7, 4, 2, 3, 11, 12, 9]
  refine perm_move_head 10 [1, 2, 3, 4, 5, 6, 7, 8, 9] [11, 12, 13] ?_
  refine perm_move_head 13 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12] [] ?_
  refine perm_move_head 5 [1, 2, 3, 4] [6, 7, 8, 9, 11, 12] ?_
  refine perm_move_head 6 [1, 2, 3, 4] [7, 8, 9, 11, 12] ?_
  refine perm_move_head 8 [1, 2, 3, 4, 7] [9, 11, 12] ?_
  refine List.Perm.cons 1 ?_
  refine perm_move_head 7 [2, 3, 4] [9, 11, 12] ?_
  refine perm_move_head 4 [2, 3] [9, 11, 12] ?_
  refine List.Perm.cons 2 ?_
  refine List.Perm.cons 3 ?_
  refine perm_move_head 11 [9] [12] ?_
  refine perm_move_head 12 [9] [] ?_
  exact List.Perm.refl _

end ARXM30079
