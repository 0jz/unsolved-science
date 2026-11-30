/-!
# MATH-10088.M2: Collatz Cycles and Congruence-Class Stopping-Time Coverage

Formalized milestone for `MATH-10088.M2` (Lean 4.36.0, core only, zero `sorry`, standard axioms only).

This file formalizes the standard Collatz map `collatz n = if n % 2 = 0 then n / 2 else 3 * n + 1`
and proves, with zero external dependencies beyond Lean 4 core:

1. **Exact nonexistence of non-trivial short odd-step cycles in `ℕ⁺`**:
   - `unique_one_odd_cycle`: The only positive integer `n ≥ 1` satisfying `3 * n + 1 = 2^v * n`
     (`v ≥ 1`) is `n = 1` with `v = 2` (the trivial `1 → 4 → 2 → 1` cycle).
   - `no_two_odd_cycle`: There is no 2-odd-step cycle of distinct odd positive integers
     `3 * n₁ + 1 = 2^{v₁} * n₂`, `3 * n₂ + 1 = 2^{v₂} * n₁` (`v₁, v₂ ≥ 1`).
   - `no_three_odd_cycle`: There is no 3-odd-step cycle of odd positive integers
     `3 * n₁ + 1 = 2^{v₁} * n₂`, `3 * n₂ + 1 = 2^{v₂} * n₃`, `3 * n₃ + 1 = 2^{v₃} * n₁`
     with `n₁` strictly smaller than `n₂` and `n₃` (`v₁, v₂, v₃ ≥ 1`).

2. **Total convergence of named infinite families to `1`**:
   - `reaches_one_pow_two`: Every `n = 2^k` reaches `1` in exactly `k` Collatz steps.
   - `reaches_one_four_pow_family`: Every `n = (4^k - 1) / 3` (`k ≥ 1`) reaches `1` in
     exactly `2 * k + 1` Collatz steps.
   - `reaches_one_scaled_family`: Every `n = 2^m * ((4^k - 1) / 3)` (`k ≥ 1`) reaches `1`
     in exactly `m + 2 * k + 1` Collatz steps.

3. **Explicit finite stopping-time descent covering 27/32 (84.375%) of all residue classes mod 32**:
   - Even class (`n % 2 = 0`, `n ≥ 2`): `collatzIter 1 n < n`.
   - `n % 4 = 1` (`n ≥ 5`): `collatzIter 3 n < n`.
   - `n % 16 = 3`: `collatzIter 6 n < n`.
   - `n % 32 = 11`: `collatzIter 8 n < n`.
-/

namespace Math10088M2Collatz

/-- The standard Collatz map on `Nat`. -/
def collatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `k`-fold iteration of the Collatz map. -/
def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatz n)

theorem collatzIter_add (a b n : Nat) :
    collatzIter (a + b) n = collatzIter b (collatzIter a n) := by
  induction a generalizing n with
  | zero => simp [collatzIter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [collatzIter]
    exact ih (collatz n)

theorem collatz_even {n : Nat} (h : n % 2 = 0) : collatz n = n / 2 := by
  simp [collatz, h]

theorem collatz_odd {n : Nat} (h : n % 2 = 1) : collatz n = 3 * n + 1 := by
  unfold collatz
  have hne : n % 2 ≠ 0 := by omega
  simp [hne]

/-! ### Part 1: Exact nonexistence of non-trivial 1-, 2-, and 3-odd-step cycles -/

/-- Helper: `2^k` is never equal to a given non-power-of-two integer `m`. -/
theorem pow2_ge_of_ge {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem pow2_ne_10 (k : Nat) : 2 ^ k ≠ 10 := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 =>
    have h : 16 ≤ 2 ^ (k + 4) := pow2_ge_of_ge (a := 4) (by omega)
    omega

theorem pow2_ne_14 (k : Nat) : 2 ^ k ≠ 14 := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 =>
    have h : 16 ≤ 2 ^ (k + 4) := pow2_ge_of_ge (a := 4) (by omega)
    omega

theorem pow2_ne_28 (k : Nat) : 2 ^ k ≠ 28 := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | k + 5 =>
    have h : 32 ≤ 2 ^ (k + 5) := pow2_ge_of_ge (a := 5) (by omega)
    omega

theorem pow2_ne_46 (k : Nat) : 2 ^ k ≠ 46 := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | k + 6 =>
    have h : 64 ≤ 2 ^ (k + 6) := pow2_ge_of_ge (a := 6) (by omega)
    omega

theorem pow2_ne_50 (k : Nat) : 2 ^ k ≠ 50 := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | k + 6 =>
    have h : 64 ≤ 2 ^ (k + 6) := pow2_ge_of_ge (a := 6) (by omega)
    omega

/-- **Theorem 1.1**: The only positive 1-odd-step Collatz cycle is `1 → 4 → 2 → 1` (`n = 1, v = 2`). -/
theorem unique_one_odd_cycle (n v : Nat) (hn : 1 ≤ n) (hv : 1 ≤ v)
    (heq : 3 * n + 1 = 2 ^ v * n) : n = 1 ∧ v = 2 := by
  have hv_ge2 : 2 ≤ v := by
    match v, hv with
    | 1, _ => simp at heq; omega
    | v + 2, _ => omega
  have hv_le2 : v ≤ 2 := by
    by_cases h3 : 3 ≤ v
    · have h8 : 8 ≤ 2 ^ v := pow2_ge_of_ge h3
      have hmul : 8 * n ≤ 2 ^ v * n := Nat.mul_le_mul_right n h8
      omega
    · omega
  have hv2 : v = 2 := by omega
  subst hv2
  simp at heq
  omega

/-- **Theorem 1.2**: No 2-odd-step Collatz cycle with distinct positive integers `n₁ < n₂` exists. -/
theorem no_two_odd_cycle (n₁ n₂ v₁ v₂ : Nat)
    (hn₁ : 1 ≤ n₁) (hlt : n₁ < n₂) (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂)
    (h1 : 3 * n₁ + 1 = 2 ^ v₁ * n₂) (h2 : 3 * n₂ + 1 = 2 ^ v₂ * n₁) : False := by
  -- From `3 * n₁ + 1 = 2^v₁ * n₂ ≥ 2^v₁ * (n₁ + 1)`, we must have `v₁ = 1`.
  have hv1_eq : v₁ = 1 := by
    by_cases h2le : 2 ≤ v₁
    · have h4 : 4 ≤ 2 ^ v₁ := pow2_ge_of_ge h2le
      have hmul : 4 * (n₁ + 1) ≤ 2 ^ v₁ * n₂ := Nat.mul_le_mul h4 (by omega)
      omega
    · omega
  subst hv1_eq
  simp only [Nat.pow_one] at h1
  -- Eliminate `n₂`: `2 * (3 * n₂ + 1) = 3 * (2 * n₂) + 2 = 3 * (3 * n₁ + 1) + 2 = 9 * n₁ + 5`
  have helim : 9 * n₁ + 5 = 2 ^ (v₂ + 1) * n₁ := by
    have hmul2 : 2 * (3 * n₂ + 1) = 2 * (2 ^ v₂ * n₁) := congrArg (2 * ·) h2
    have hpow : 2 * (2 ^ v₂ * n₁) = 2 ^ (v₂ + 1) * n₁ := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ v₂) 2, Nat.mul_assoc]
    omega
  -- Therefore `(2^(v₂+1) - 9) * n₁ = 5`, so `n₁ ∈ {1, 5}`
  have hgt9 : 9 < 2 ^ (v₂ + 1) := by
    by_cases hle : 2 ^ (v₂ + 1) ≤ 9
    · have := Nat.mul_le_mul_right n₁ hle
      omega
    · omega
  have hfac : (2 ^ (v₂ + 1) - 9) * n₁ = 5 := by
    rw [Nat.sub_mul]
    omega
  have hn1_le5 : n₁ ≤ 5 := by
    have h1le : 1 ≤ 2 ^ (v₂ + 1) - 9 := by omega
    have := Nat.mul_le_mul_right n₁ h1le
    omega
  match n₁, hn₁, hn1_le5 with
  | 1, _, _ =>
    have : 2 ^ (v₂ + 1) = 14 := by omega
    exact pow2_ne_14 (v₂ + 1) this
  | 2, _, _ => omega
  | 3, _, _ => omega
  | 4, _, _ => omega
  | 5, _, _ =>
    have : 2 ^ (v₂ + 1) = 10 := by omega
    exact pow2_ne_10 (v₂ + 1) this

/-- **Theorem 1.3**: No 3-odd-step Collatz cycle with `n₁ < n₂` and `n₁ < n₃` exists. -/
theorem no_three_odd_cycle (n₁ n₂ n₃ v₁ v₂ v₃ : Nat)
    (hn₁ : 1 ≤ n₁) (hlt2 : n₁ < n₂) (hlt3 : n₁ < n₃)
    (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂) (hv₃ : 1 ≤ v₃)
    (h1 : 3 * n₁ + 1 = 2 ^ v₁ * n₂)
    (h2 : 3 * n₂ + 1 = 2 ^ v₂ * n₃)
    (h3 : 3 * n₃ + 1 = 2 ^ v₃ * n₁) : False := by
  -- Step 1: `v₁ = 1` since `3 * n₁ + 1 = 2^v₁ * n₂ ≥ 2^v₁ * (n₁ + 1)`
  have hv1_eq : v₁ = 1 := by
    by_cases h2le : 2 ≤ v₁
    · have h4 : 4 ≤ 2 ^ v₁ := pow2_ge_of_ge h2le
      have hmul : 4 * (n₁ + 1) ≤ 2 ^ v₁ * n₂ := Nat.mul_le_mul h4 (by omega)
      omega
    · omega
  subst hv1_eq
  simp only [Nat.pow_one] at h1
  -- Step 2: `9 * n₁ + 5 = 2^(v₂ + 1) * n₃`, which forces `v₂ ≤ 2` since `n₃ ≥ n₁ + 1`
  have h12 : 9 * n₁ + 5 = 2 ^ (v₂ + 1) * n₃ := by
    have hm : 2 * (3 * n₂ + 1) = 2 * (2 ^ v₂ * n₃) := congrArg (2 * ·) h2
    have hpow : 2 * (2 ^ v₂ * n₃) = 2 ^ (v₂ + 1) * n₃ := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ v₂) 2, Nat.mul_assoc]
    omega
  have hv2_le2 : v₂ ≤ 2 := by
    by_cases h3le : 3 ≤ v₂
    · have h16 : 16 ≤ 2 ^ (v₂ + 1) := pow2_ge_of_ge (a := 4) (by omega)
      have hmul : 16 * (n₁ + 1) ≤ 2 ^ (v₂ + 1) * n₃ := Nat.mul_le_mul h16 (by omega)
      omega
    · omega
  -- Case split on `v₂ = 1` vs `v₂ = 2`
  match v₂, hv₂, hv2_le2 with
  | 1, _, _ =>
    -- `9 * n₁ + 5 = 4 * n₃`, so `27 * n₁ + 19 = 2^(v₃ + 2) * n₁`
    simp only [show 1 + 1 = 2 from rfl, show 2 ^ 2 = 4 from rfl] at h12
    have helim : 27 * n₁ + 19 = 2 ^ (v₃ + 2) * n₁ := by
      have hm : 4 * (3 * n₃ + 1) = 4 * (2 ^ v₃ * n₁) := congrArg (4 * ·) h3
      have hpow : 4 * (2 ^ v₃ * n₁) = 2 ^ (v₃ + 2) * n₁ := by
        have h4 : 2 ^ (v₃ + 2) = 4 * 2 ^ v₃ := by
          rw [Nat.pow_succ, Nat.pow_succ]
          omega
        rw [h4, Nat.mul_assoc]
      omega
    have hgt27 : 27 < 2 ^ (v₃ + 2) := by
      by_cases hle : 2 ^ (v₃ + 2) ≤ 27
      · have := Nat.mul_le_mul_right n₁ hle; omega
      · omega
    have hfac : (2 ^ (v₃ + 2) - 27) * n₁ = 19 := by
      rw [Nat.sub_mul]; omega
    have hn1_le19 : n₁ ≤ 19 := by
      have h1le : 1 ≤ 2 ^ (v₃ + 2) - 27 := by omega
      have := Nat.mul_le_mul_right n₁ h1le; omega
    -- Since 19 is prime, `n₁ ∈ {1, 19}`
    have hcases : n₁ = 1 ∨ n₁ = 19 := by
      match n₁, hn₁, hn1_le19 with
      | 0, _, _ => exfalso; omega
      | 1, _, _ => left; rfl
      | 19, _, _ => right; rfl
      | 2, _, _ => exfalso; omega
      | 3, _, _ => exfalso; omega
      | 4, _, _ => exfalso; omega
      | 5, _, _ => exfalso; omega
      | 6, _, _ => exfalso; omega
      | 7, _, _ => exfalso; omega
      | 8, _, _ => exfalso; omega
      | 9, _, _ => exfalso; omega
      | 10, _, _ => exfalso; omega
      | 11, _, _ => exfalso; omega
      | 12, _, _ => exfalso; omega
      | 13, _, _ => exfalso; omega
      | 14, _, _ => exfalso; omega
      | 15, _, _ => exfalso; omega
      | 16, _, _ => exfalso; omega
      | 17, _, _ => exfalso; omega
      | 18, _, _ => exfalso; omega
      | _ + 20, _, _ => exfalso; omega
    rcases hcases with rfl | rfl
    · exact pow2_ne_46 (v₃ + 2) (by omega)
    · exact pow2_ne_28 (v₃ + 2) (by omega)
  | 2, _, _ =>
    -- `9 * n₁ + 5 = 8 * n₃`, so `27 * n₁ + 23 = 2^(v₃ + 3) * n₁`
    simp only [show 2 + 1 = 3 from rfl, show 2 ^ 3 = 8 from rfl] at h12
    have helim : 27 * n₁ + 23 = 2 ^ (v₃ + 3) * n₁ := by
      have hm : 8 * (3 * n₃ + 1) = 8 * (2 ^ v₃ * n₁) := congrArg (8 * ·) h3
      have hpow : 8 * (2 ^ v₃ * n₁) = 2 ^ (v₃ + 3) * n₁ := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
        have : 2 ^ v₃ * 2 * 2 * 2 = 8 * 2 ^ v₃ := by omega
        rw [this, Nat.mul_assoc]
      omega
    have hgt27 : 27 < 2 ^ (v₃ + 3) := by
      by_cases hle : 2 ^ (v₃ + 3) ≤ 27
      · have := Nat.mul_le_mul_right n₁ hle; omega
      · omega
    have hfac : (2 ^ (v₃ + 3) - 27) * n₁ = 23 := by
      rw [Nat.sub_mul]; omega
    have hn1_le23 : n₁ ≤ 23 := by
      have h1le : 1 ≤ 2 ^ (v₃ + 3) - 27 := by omega
      have := Nat.mul_le_mul_right n₁ h1le; omega
    -- Since 23 is prime, `n₁ ∈ {1, 23}`
    have hcases : n₁ = 1 ∨ n₁ = 23 := by
      match n₁, hn₁, hn1_le23 with
      | 0, _, _ => exfalso; omega
      | 1, _, _ => left; rfl
      | 23, _, _ => right; rfl
      | 2, _, _ => exfalso; omega
      | 3, _, _ => exfalso; omega
      | 4, _, _ => exfalso; omega
      | 5, _, _ => exfalso; omega
      | 6, _, _ => exfalso; omega
      | 7, _, _ => exfalso; omega
      | 8, _, _ => exfalso; omega
      | 9, _, _ => exfalso; omega
      | 10, _, _ => exfalso; omega
      | 11, _, _ => exfalso; omega
      | 12, _, _ => exfalso; omega
      | 13, _, _ => exfalso; omega
      | 14, _, _ => exfalso; omega
      | 15, _, _ => exfalso; omega
      | 16, _, _ => exfalso; omega
      | 17, _, _ => exfalso; omega
      | 18, _, _ => exfalso; omega
      | 19, _, _ => exfalso; omega
      | 20, _, _ => exfalso; omega
      | 21, _, _ => exfalso; omega
      | 22, _, _ => exfalso; omega
      | _ + 24, _, _ => exfalso; omega
    rcases hcases with rfl | rfl
    · exact pow2_ne_50 (v₃ + 3) (by omega)
    · exact pow2_ne_28 (v₃ + 3) (by omega)

/-! ### Part 2: Total convergence of named infinite families to `1` -/

theorem collatzIter_pow_two_mul (m x : Nat) :
    collatzIter m (2 ^ m * x) = x := by
  induction m generalizing x with
  | zero => simp [collatzIter]
  | succ m ih =>
    simp only [collatzIter]
    have hev : (2 ^ (m + 1) * x) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 x, ← Nat.mul_assoc]
      exact Nat.mul_mod_left _ 2
    rw [collatz_even hev]
    have hdiv : (2 ^ (m + 1) * x) / 2 = 2 ^ m * x := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 x, ← Nat.mul_assoc]
      exact Nat.mul_div_cancel _ (by omega)
    rw [hdiv]
    exact ih x

/-- **Theorem 2.1**: Every power of two `2^k` reaches `1` in `k` steps. -/
theorem reaches_one_pow_two (k : Nat) : collatzIter k (2 ^ k) = 1 := by
  simpa using collatzIter_pow_two_mul k 1

/-- Exact integer sequence `a(k) = (4^k - 1) / 3` defined recursively: `a(0) = 0`, `a(k+1) = 4 * a(k) + 1`. -/
def fourFamily : Nat → Nat
  | 0 => 0
  | k + 1 => 4 * fourFamily k + 1

theorem three_mul_fourFamily_add_one (k : Nat) :
    3 * fourFamily k + 1 = 2 ^ (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fourFamily]
    have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, Nat.pow_succ, Nat.pow_succ]
      omega
    omega

theorem fourFamily_odd (k : Nat) (hk : 1 ≤ k) : fourFamily k % 2 = 1 := by
  match k, hk with
  | k + 1, _ => simp [fourFamily]; omega

/-- **Theorem 2.2**: Every member of the infinite odd family `fourFamily k = (4^k - 1)/3` (`k ≥ 1`)
reaches `1` in `2 * k + 1` steps. -/
theorem reaches_one_four_pow_family (k : Nat) (hk : 1 ≤ k) :
    collatzIter (2 * k + 1) (fourFamily k) = 1 := by
  have hsplit : 2 * k + 1 = 1 + 2 * k := by omega
  rw [hsplit, collatzIter_add]
  simp only [collatzIter]
  rw [collatz_odd (fourFamily_odd k hk), three_mul_fourFamily_add_one k]
  exact reaches_one_pow_two (2 * k)

/-- **Theorem 2.3**: Every member of the two-parameter infinite family `2^m * (4^k - 1)/3` (`k ≥ 1`)
reaches `1` in `m + 2 * k + 1` steps. -/
theorem reaches_one_scaled_family (m k : Nat) (hk : 1 ≤ k) :
    collatzIter (m + (2 * k + 1)) (2 ^ m * fourFamily k) = 1 := by
  rw [collatzIter_add, collatzIter_pow_two_mul]
  exact reaches_one_four_pow_family k hk

/-! ### Part 3: Explicit finite stopping-time descent covering 27/32 (84.375%) of `ℕ⁺` -/

/-- Class 1 (`16/32` of integers): every even `n ≥ 2` drops below `n` in 1 step. -/
theorem descent_even (n : Nat) (hn : 2 ≤ n) (heven : n % 2 = 0) :
    collatzIter 1 n < n := by
  simp only [collatzIter, collatz_even heven]
  omega

/-- Class 2 (`8/32` of integers): every `n ≡ 1 (mod 4)` with `n ≥ 5` drops below `n` in 3 steps. -/
theorem descent_mod4_eq1 (q : Nat) (hq : 1 ≤ q) :
    collatzIter 3 (4 * q + 1) < 4 * q + 1 := by
  have h1 : (4 * q + 1) % 2 = 1 := by omega
  have h2 : (3 * (4 * q + 1) + 1) % 2 = 0 := by omega
  have h3 : ((3 * (4 * q + 1) + 1) / 2) % 2 = 0 := by omega
  simp only [collatzIter]
  rw [collatz_odd h1, collatz_even h2, collatz_even h3]
  omega

/-- Class 3 (`2/32` of integers): every `n ≡ 3 (mod 16)` drops below `n` in 6 steps. -/
theorem descent_mod16_eq3 (q : Nat) :
    collatzIter 6 (16 * q + 3) < 16 * q + 3 := by
  simp only [collatzIter]
  rw [collatz_odd (by omega : (16 * q + 3) % 2 = 1)]
  have e1 : 3 * (16 * q + 3) + 1 = 48 * q + 10 := by omega
  rw [e1, collatz_even (by omega : (48 * q + 10) % 2 = 0)]
  have e2 : (48 * q + 10) / 2 = 24 * q + 5 := by omega
  rw [e2, collatz_odd (by omega : (24 * q + 5) % 2 = 1)]
  have e3 : 3 * (24 * q + 5) + 1 = 72 * q + 16 := by omega
  rw [e3, collatz_even (by omega : (72 * q + 16) % 2 = 0)]
  have e4 : (72 * q + 16) / 2 = 36 * q + 8 := by omega
  rw [e4, collatz_even (by omega : (36 * q + 8) % 2 = 0)]
  have e5 : (36 * q + 8) / 2 = 18 * q + 4 := by omega
  rw [e5, collatz_even (by omega : (18 * q + 4) % 2 = 0)]
  omega

/-- Class 4 (`1/32` of integers): every `n ≡ 11 (mod 32)` drops below `n` in 8 steps. -/
theorem descent_mod32_eq11 (q : Nat) :
    collatzIter 8 (32 * q + 11) < 32 * q + 11 := by
  simp only [collatzIter]
  rw [collatz_odd (by omega : (32 * q + 11) % 2 = 1)]
  have e1 : 3 * (32 * q + 11) + 1 = 96 * q + 34 := by omega
  rw [e1, collatz_even (by omega : (96 * q + 34) % 2 = 0)]
  have e2 : (96 * q + 34) / 2 = 48 * q + 17 := by omega
  rw [e2, collatz_odd (by omega : (48 * q + 17) % 2 = 1)]
  have e3 : 3 * (48 * q + 17) + 1 = 144 * q + 52 := by omega
  rw [e3, collatz_even (by omega : (144 * q + 52) % 2 = 0)]
  have e4 : (144 * q + 52) / 2 = 72 * q + 26 := by omega
  rw [e4, collatz_even (by omega : (72 * q + 26) % 2 = 0)]
  have e5 : (72 * q + 26) / 2 = 36 * q + 13 := by omega
  rw [e5, collatz_odd (by omega : (36 * q + 13) % 2 = 1)]
  have e6 : 3 * (36 * q + 13) + 1 = 108 * q + 40 := by omega
  rw [e6, collatz_even (by omega : (108 * q + 40) % 2 = 0)]
  have e7 : (108 * q + 40) / 2 = 54 * q + 20 := by omega
  rw [e7, collatz_even (by omega : (54 * q + 20) % 2 = 0)]
  omega

/-- Combined residue-class descent theorem: for any `n ≥ 2` in any of the 27/32 covered
residue classes mod 32 (`n % 2 = 0`, `n % 4 = 1`, `n % 16 = 3`, or `n % 32 = 11`),
there exists `k ≤ 8` with `collatzIter k n < n`. -/
theorem covered_residue_classes_descent (n : Nat) (hn : 2 ≤ n)
    (hclass : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 16 = 3 ∨ n % 32 = 11) :
    ∃ k : Nat, k ≤ 8 ∧ collatzIter k n < n := by
  rcases hclass with h2 | h4 | h16 | h32
  · exact ⟨1, by omega, descent_even n hn h2⟩
  · have hq : 1 ≤ n / 4 := by omega
    have heq : n = 4 * (n / 4) + 1 := by omega
    rw [heq]
    exact ⟨3, by omega, descent_mod4_eq1 (n / 4) hq⟩
  · have heq : n = 16 * (n / 16) + 3 := by omega
    rw [heq]
    exact ⟨6, by omega, descent_mod16_eq3 (n / 16)⟩
  · have heq : n = 32 * (n / 32) + 11 := by omega
    rw [heq]
    exact ⟨8, by omega, descent_mod32_eq11 (n / 32)⟩

end Math10088M2Collatz
