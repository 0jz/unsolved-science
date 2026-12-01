/-
  MATH-10088 ("Collatz conjecture", also known as the 3n + 1 conjecture)
  Honest machine-checked Lean 4 + Mathlib baseline of classical structural facts
  about a minimal Collatz counterexample, Terras's parity-vector bijection,
  exact modular stopping-time sieves, sieve-accelerated finite verification,
  congruence-class sufficiency reductions, and the Terras (1976) / Everett (1977)
  natural density-1 stopping-time theorem.

  NOTE: This file does NOT claim to prove or disprove the Collatz conjecture.
  All theorems proved here are classical structural results in the literature
  (Terras 1976, Everett 1977, Lagarias 1985 / 2010), formalized as a rigorous
  baseline and specification audit artifact for catalog entry MATH-10088.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace CollatzMinimalCounterexample

/-! ## Section 1: Core Definitions -/

/-- The shortcut (Terras) Collatz map: `T(n) = n / 2` for even `n`,
    and `T(n) = (3 * n + 1) / 2` for odd `n`. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The standard (unaccelerated) Collatz map: `C(n) = n / 2` for even `n`,
    and `C(n) = 3 * n + 1` for odd `n`. -/
def C (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `n` reaches `1` under iterated application of `f`. -/
def ReachesOne (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, f^[k] n = 1

/-- `n` has finite ordinary stopping time under `T`: some positive iterate
    drops strictly below `n` (Terras 1976; Lagarias 1985). -/
def HasFiniteStoppingTime (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ T^[k] n < n

/-- The Collatz (3n + 1) conjecture on positive integers, stated via `T`. -/
def CollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ReachesOne T n

/-- `n` is the least positive counterexample to the Collatz conjecture. -/
def IsLeastCounterexample (n : ℕ) : Prop :=
  1 ≤ n ∧ ¬ ReachesOne T n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ReachesOne T m

/-! ## Section 2: Sanity, Consistency of Definitions, and Equivalences -/

theorem T_zero : T 0 = 0 := rfl
theorem T_one : T 1 = 2 := rfl
theorem T_two : T 2 = 1 := rfl
theorem C_zero : C 0 = 0 := rfl
theorem C_one : C 1 = 4 := rfl
theorem C_two : C 2 = 1 := rfl
theorem C_four : C 4 = 2 := rfl

theorem T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  simp [T, h]

theorem T_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  simp [T, h]

theorem T_two_mul (n : ℕ) : T (2 * n) = n := by
  simp [T]

theorem T_two_mul_add_one (n : ℕ) : T (2 * n + 1) = 3 * n + 2 := by
  unfold T
  simp
  omega

theorem T_iter_zero (k : ℕ) : T^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, T_zero]

theorem C_iter_zero (k : ℕ) : C^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, C_zero]

/-- `0` is a fixed point of both `T` and `C`, so it never reaches `1`.
    This witnesses why the domain `n ≥ 1` (rather than `n ∈ ℕ`) must be explicit. -/
theorem not_reachesOne_T_zero : ¬ ReachesOne T 0 := by
  rintro ⟨k, hk⟩
  rw [T_iter_zero] at hk
  exact absurd hk (by decide)

theorem not_reachesOne_C_zero : ¬ ReachesOne C 0 := by
  rintro ⟨k, hk⟩
  rw [C_iter_zero] at hk
  exact absurd hk (by decide)

theorem T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T n := by
  unfold T
  split_ifs <;> omega

theorem T_iter_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

theorem reachesOne_T_one : ReachesOne T 1 := ⟨0, rfl⟩

theorem T_iter_one_even (m : ℕ) : T^[2 * m] 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hstep, Function.iterate_succ_apply', Function.iterate_succ_apply', ih, T_one, T_two]

theorem T_iter_one_odd (m : ℕ) : T^[2 * m + 1] 1 = 2 := by
  rw [Function.iterate_succ_apply', T_iter_one_even, T_one]

theorem T_iter_one_mem_cycle (k : ℕ) : T^[k] 1 = 1 ∨ T^[k] 1 = 2 := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · left; rw [hm, ← two_mul]; exact T_iter_one_even m
  · right; rw [hm]; exact T_iter_one_odd m

/-- `ReachesOne T` is invariant under taking one `T`-step (for all `n : ℕ`). -/
theorem reachesOne_T_iff_step (n : ℕ) : ReachesOne T n ↔ ReachesOne T (T n) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      subst hk
      exact ⟨1, rfl⟩
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- `ReachesOne T` is invariant under taking any number `k` of `T`-steps. -/
theorem reachesOne_T_iff_iter (n k : ℕ) : ReachesOne T n ↔ ReachesOne T (T^[k] n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← reachesOne_T_iff_step]
    exact ih

/-- Sanity check (Part 1): the trajectory of every `n > 1` that reaches `1`
    (a) hits `1` at some strictly positive step `k ≥ 1` (hence also has finite
        ordinary stopping time),
    (b) stays strictly positive at every step,
    (c) remains in the trivial cycle `{1, 2}` for every step `j ≥ k`, and
    (d) satisfies `ReachesOne T` at every iterate along the trajectory. -/
theorem trajectory_reachesOne_consistent {n : ℕ} (hn : 1 < n) (h : ReachesOne T n) :
    (∃ k : ℕ, 1 ≤ k ∧ T^[k] n = 1 ∧ ∀ j : ℕ, k ≤ j → T^[j] n = 1 ∨ T^[j] n = 2) ∧
    HasFiniteStoppingTime n ∧
    (∀ j : ℕ, 1 ≤ T^[j] n) ∧
    (∀ j : ℕ, ReachesOne T (T^[j] n)) := by
  rcases h with ⟨k, hk⟩
  have hkpos : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    subst hk'
    simp only [Function.iterate_zero, id_eq] at hk
    omega
  refine ⟨⟨k, hkpos, hk, ?_⟩, ⟨k, hkpos, by omega⟩, fun j => T_iter_pos (by omega) j,
    fun j => (reachesOne_T_iff_iter n j).mp ⟨k, hk⟩⟩
  intro j hj
  have hsplit : j = (j - k) + k := by omega
  rw [hsplit, Function.iterate_add_apply, hk]
  exact T_iter_one_mem_cycle (j - k)

/-- One `T`-step is either 1 or 2 `C`-steps. -/
lemma T_eq_C_or_C_C (n : ℕ) : T n = C n ∨ T n = C (C n) := by
  by_cases h : n % 2 = 0
  · left; simp [T, C, h]
  · right
    have hodd : n % 2 = 1 := by omega
    have heven : (3 * n + 1) % 2 = 0 := by omega
    simp [T, C, h, heven]

/-- Equivalence of `ReachesOne T n` and `ReachesOne C n` for every `n : ℕ`.
    This confirms that the shortcut map `T` and standard map `C` define the
    exact same Collatz conjecture. -/
theorem reachesOne_T_iff_C (n : ℕ) : ReachesOne T n ↔ ReachesOne C n := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing n with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      exact ⟨0, hk⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      rcases ih (T n) hk with ⟨m, hm⟩
      rcases T_eq_C_or_C_C n with h1 | h2
      · rw [h1] at hm
        exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
      · rw [h2] at hm
        exact ⟨m + 2, by rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact hm⟩
  · rintro ⟨m, hm⟩
    induction m using Nat.strong_induction_on generalizing n with
    | ind m ih =>
      cases m with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at hm
        exact ⟨0, hm⟩
      | succ m =>
        by_cases hev : n % 2 = 0
        · have hTC : T n = C n := by simp [T, C, hev]
          rw [Function.iterate_succ_apply, ← hTC] at hm
          rcases ih m (Nat.lt_succ_self m) (T n) hm with ⟨k, hk⟩
          exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
        · have hodd : n % 2 = 1 := by omega
          cases m with
          | zero =>
            simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, C, hev,
              ↓reduceIte] at hm
            omega
          | succ m =>
            have hTC : T n = C (C n) := by
              have h2 : (3 * n + 1) % 2 = 0 := by omega
              simp [T, C, hev, h2]
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hTC] at hm
            rcases ih m (by omega) (T n) hm with ⟨k, hk⟩
            exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- Classical equivalence: every positive integer reaches `1` iff every `n ≥ 2`
    has finite ordinary stopping time under `T` (Terras 1976; Lagarias 1985 §2). -/
theorem collatzConjecture_iff_all_finiteStoppingTime :
    CollatzConjecture ↔ ∀ n : ℕ, 2 ≤ n → HasFiniteStoppingTime n := by
  constructor
  · intro hcol n hn
    rcases hcol n (by omega) with ⟨k, hk⟩
    have hkpos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Function.iterate_zero, id_eq] at hk
      omega
    exact ⟨k, hkpos, by omega⟩
  · intro hstop n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h1 : n = 1
      · subst h1; exact reachesOne_T_one
      · rcases hstop n (by omega) with ⟨k, _, hlt⟩
        have hpos : 1 ≤ T^[k] n := T_iter_pos hn k
        exact (reachesOne_T_iff_iter n k).mpr (ih (T^[k] n) hlt hpos)

/-- If the Collatz conjecture fails, there exists a least positive counterexample. -/
theorem exists_leastCounterexample_of_not_collatz (h : ¬ CollatzConjecture) :
    ∃ n : ℕ, IsLeastCounterexample n := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧ ¬ ReachesOne T n := by
    unfold CollatzConjecture at h
    push Not at h
    exact h
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro m hm hlt
  by_contra hnr
  exact Nat.find_min hex hlt ⟨hm, hnr⟩

/-- The least counterexample, if it exists, is unique. -/
theorem leastCounterexample_unique {m n : ℕ}
    (hm : IsLeastCounterexample m) (hn : IsLeastCounterexample n) : m = n := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hm.2.1 (hn.2.2 m hm.1 hlt)
  · exact hn.2.1 (hm.2.2 n hn.1 hgt)

theorem leastCounterexample_gt_one {n : ℕ} (hmin : IsLeastCounterexample n) : 1 < n := by
  have h1 : 1 ≤ n := hmin.1
  by_contra hle
  have hn1 : n = 1 := by omega
  subst hn1
  exact hmin.2.1 reachesOne_T_one

/-- A minimal counterexample can never descend strictly below itself at any step `k ≥ 1`. -/
theorem leastCounterexample_no_descent {n : ℕ} (hmin : IsLeastCounterexample n) :
    ¬ HasFiniteStoppingTime n := by
  rintro ⟨k, _, hlt⟩
  have hpos : 1 ≤ T^[k] n := T_iter_pos hmin.1 k
  have hreach : ReachesOne T (T^[k] n) := hmin.2.2 (T^[k] n) hpos hlt
  exact hmin.2.1 ((reachesOne_T_iff_iter n k).mpr hreach)

theorem leastCounterexample_le_iter {n : ℕ} (hmin : IsLeastCounterexample n)
    {k : ℕ} (hk : 1 ≤ k) : n ≤ T^[k] n := by
  by_contra hlt
  exact leastCounterexample_no_descent hmin ⟨k, hk, Nat.lt_of_not_ge hlt⟩

/-- Classic non-trivial sanity witness: `n = 27` reaches `1` in 70 shortcut steps
    (and 111 standard steps), verified in small kernel-reduced chunks. -/
theorem T_iter_70_27 : T^[70] 27 = 1 := by
  have h1 : T^[10] 27 = 182 := by decide
  have h2 : T^[10] 182 = 395 := by decide
  have h3 : T^[10] 395 = 283 := by decide
  have h4 : T^[10] 283 = 1822 := by decide
  have h5 : T^[10] 1822 = 433 := by decide
  have h6 : T^[10] 433 = 35 := by decide
  have h7 : T^[10] 35 = 1 := by decide
  have hsplit : (70 : ℕ) = 10 + (10 + (10 + (10 + (10 + (10 + 10))))) := rfl
  rw [hsplit]
  repeat rw [Function.iterate_add_apply]
  rw [h1, h2, h3, h4, h5, h6, h7]

theorem C_iter_111_27 : C^[111] 27 = 1 := by
  have h1 : C^[15] 27 = 242 := by decide
  have h2 : C^[15] 242 = 350 := by decide
  have h3 : C^[15] 350 = 502 := by decide
  have h4 : C^[15] 502 = 719 := by decide
  have h5 : C^[15] 719 = 6154 := by decide
  have h6 : C^[15] 6154 = 244 := by decide
  have h7 : C^[15] 244 = 10 := by decide
  have h8 : C^[6] 10 = 1 := by decide
  have hsplit : (111 : ℕ) = 6 + (15 + (15 + (15 + (15 + (15 + (15 + 15)))))) := rfl
  rw [hsplit]
  repeat rw [Function.iterate_add_apply]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
theorem reachesOne_T_27 : ReachesOne T 27 := ⟨70, T_iter_70_27⟩
theorem reachesOne_C_27 : ReachesOne C 27 := ⟨111, C_iter_111_27⟩

/-! ## Section 3: Exact Terras Affine Dynamics and Parity-Vector Bijection
    (Terras 1976, Theorem 1.2; Lagarias 1985, Theorem B) -/

/-- Number of odd iterates among `n, T(n), ..., T^[k-1](n)`. -/
def oddSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => oddSteps k n + (T^[k] n) % 2

/-- The length-`k` parity vector of `n` under `T`: `i ↦ (T^[i] n is odd)`. -/
def parityVec (k n : ℕ) : Fin k → Bool :=
  fun i => decide (T^[i.val] n % 2 = 1)

/-- The induced parity-vector map on residue classes modulo `2 ^ k`. -/
def parityVecMod (k : ℕ) : Fin (2 ^ k) → (Fin k → Bool) :=
  fun r => parityVec k r.val

/-- Exact affine iteration formula (Terras 1976, Prop. 1.1):
    `T^[k] (2 ^ k * q + r) = 3 ^ oddSteps k r * q + T^[k] r`. -/
theorem T_iter_affine (k q r : ℕ) :
    T^[k] (2 ^ k * q + r) = 3 ^ oddSteps k r * q + T^[k] r := by
  induction k generalizing q with
  | zero => simp [oddSteps]
  | succ k ih =>
    have harg : 2 ^ (k + 1) * q + r = 2 ^ k * (2 * q) + r := by ring
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', harg, ih (2 * q)]
    have hmul : 3 ^ oddSteps k r * (2 * q) + T^[k] r =
        2 * (3 ^ oddSteps k r * q) + T^[k] r := by ring
    rw [hmul]
    by_cases hb : T^[k] r % 2 = 0
    · have h2 : (2 * (3 ^ oddSteps k r * q) + T^[k] r) % 2 = 0 := by omega
      simp only [oddSteps, hb, add_zero, T, h2, ↓reduceIte]
      omega
    · have hb1 : T^[k] r % 2 = 1 := by omega
      have h2 : (2 * (3 ^ oddSteps k r * q) + T^[k] r) % 2 ≠ 0 := by omega
      simp only [oddSteps, hb1, T, h2, one_ne_zero, ↓reduceIte]
      have hdiv :
          (3 * (2 * (3 ^ oddSteps k r * q) + T^[k] r) + 1) / 2 =
            3 * (3 ^ oddSteps k r * q) + (3 * T^[k] r + 1) / 2 := by omega
      rw [hdiv]
      ring

/-- Lower-bound inequality along any trajectory: `3 ^ oddSteps j n * n ≤ 2 ^ j * T^[j] n`.
    In particular, whenever `2 ^ j ≤ 3 ^ oddSteps j n`, we have `n ≤ T^[j] n`. -/
theorem T_iter_lower_bound (j n : ℕ) :
    3 ^ oddSteps j n * n ≤ 2 ^ j * T^[j] n := by
  induction j with
  | zero => simp [oddSteps]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    by_cases hx : T^[j] n % 2 = 0
    · simp only [oddSteps, hx, add_zero, T, ↓reduceIte]
      have h2x : 2 ^ (j + 1) * (T^[j] n / 2) = 2 ^ j * T^[j] n := by
        rw [pow_succ, mul_assoc]
        congr 1
        omega
      rw [h2x]
      exact ih
    · have hx1 : T^[j] n % 2 = 1 := by omega
      simp only [oddSteps, hx1, T, one_ne_zero, ↓reduceIte]
      have h2x : 2 ^ (j + 1) * ((3 * T^[j] n + 1) / 2) = 2 ^ j * (3 * T^[j] n + 1) := by
        rw [pow_succ, mul_assoc]
        congr 1
        omega
      rw [h2x]
      calc 3 ^ (oddSteps j n + 1) * n
          = 3 * (3 ^ oddSteps j n * n) := by ring
        _ ≤ 3 * (2 ^ j * T^[j] n) := Nat.mul_le_mul_left 3 ih
        _ ≤ 3 * (2 ^ j * T^[j] n) + 2 ^ j := Nat.le_add_right _ _
        _ = 2 ^ j * (3 * T^[j] n + 1) := by ring

/-- Parity-vector periodicity modulo `2 ^ k` (Terras 1976; Lagarias 1985, Theorem B). -/
theorem parityVec_periodic (k q r : ℕ) :
    parityVec k (2 ^ k * q + r) = parityVec k r := by
  funext ⟨i, hi⟩
  simp only [parityVec]
  have hsplit : 2 ^ k * q + r = 2 ^ i * (2 ^ (k - i) * q) + r := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
  rw [hsplit, T_iter_affine]
  have hdvd : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
  rcases hdvd with ⟨t, ht⟩
  have heven : 3 ^ oddSteps i r * (2 ^ (k - i) * q) = 2 * (3 ^ oddSteps i r * t * q) := by
    rw [ht]; ring
  rw [heven]
  have hmod : (2 * (3 ^ oddSteps i r * t * q) + T^[i] r) % 2 = T^[i] r % 2 := by omega
  rw [hmod]

theorem parityVec_mod (k n : ℕ) : parityVec k n = parityVec k (n % 2 ^ k) := by
  conv_lhs => rw [← Nat.div_add_mod n (2 ^ k)]
  exact parityVec_periodic k (n / 2 ^ k) (n % 2 ^ k)

/-- `oddSteps k n` counts the number of `true` entries in `parityVec k n`. -/
theorem oddSteps_eq_card_parityVec (k n : ℕ) :
    oddSteps k n = (Finset.univ.filter (fun i : Fin k => parityVec k n i = true)).card := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih =>
    rw [oddSteps, ih, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    congr 1
    by_cases h : T^[k] n % 2 = 1
    · simp [parityVec, h]
    · have h0 : T^[k] n % 2 = 0 := by omega
      simp [parityVec, h0]

theorem oddSteps_mod {j k n : ℕ} (hjk : j ≤ k) :
    oddSteps j n = oddSteps j (n % 2 ^ k) := by
  rw [oddSteps_eq_card_parityVec, oddSteps_eq_card_parityVec]
  have hpv : parityVec j n = parityVec j (n % 2 ^ k) := by
    funext ⟨i, hi⟩
    have h1 := congrFun (parityVec_mod k n) ⟨i, lt_of_lt_of_le hi hjk⟩
    exact h1
  rw [hpv]

/-- Two integers with the same length-`k` parity vector are congruent modulo `2 ^ k`. -/
theorem parityVec_inj_modEq {k a b : ℕ} (h : parityVec k a = parityVec k b) :
    a ≡ b [MOD 2 ^ k] := by
  induction k generalizing a b with
  | zero => exact Nat.modEq_one
  | succ k ih =>
    have h0 : a % 2 = b % 2 := by
      have hc := congrFun h ⟨0, Nat.succ_pos k⟩
      simp only [parityVec, Function.iterate_zero, id_eq] at hc
      by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp_all
    have hshift : parityVec k (T a) = parityVec k (T b) := by
      funext ⟨i, hi⟩
      have hc := congrFun h ⟨i + 1, Nat.succ_lt_succ hi⟩
      simp only [parityVec, Function.iterate_succ_apply] at hc ⊢
      exact hc
    have hTmod : T a ≡ T b [MOD 2 ^ k] := ih hshift
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · have hb : b % 2 = 0 := by omega
      have ha' : a = 2 * (a / 2) := by omega
      have hb' : b = 2 * (b / 2) := by omega
      rw [T_even ha, T_even hb] at hTmod
      rw [ha', hb', pow_succ']
      exact hTmod.mul_left' 2
    · have hb : b % 2 = 1 := by omega
      have ha' : a = 2 * (a / 2) + 1 := by omega
      have hb' : b = 2 * (b / 2) + 1 := by omega
      have hTa : T a = 3 * (a / 2) + 2 := by
        conv_lhs => rw [ha']
        exact T_two_mul_add_one (a / 2)
      have hTb : T b = 3 * (b / 2) + 2 := by
        conv_lhs => rw [hb']
        exact T_two_mul_add_one (b / 2)
      rw [hTa, hTb] at hTmod
      have h3mod : 3 * (a / 2) ≡ 3 * (b / 2) [MOD 2 ^ k] :=
        Nat.ModEq.add_right_cancel' 2 hTmod
      have hcop : Nat.Coprime (2 ^ k) 3 := (by decide : Nat.Coprime 2 3).pow_left k
      have hdivmod : a / 2 ≡ b / 2 [MOD 2 ^ k] :=
        Nat.ModEq.cancel_left_of_coprime hcop h3mod
      rw [ha', hb', pow_succ']
      exact (hdivmod.mul_left' 2).add_right 1

/-- Terras's Bijection Theorem (Terras 1976, Theorem 1.2; Lagarias 1985, Theorem B):
    the length-`k` parity vector induces a bijection from `Fin (2 ^ k)` to `Fin k → Bool`. -/
theorem parityVecMod_bijective (k : ℕ) : Function.Bijective (parityVecMod k) := by
  have hinj : Function.Injective (parityVecMod k) := by
    intro r₁ r₂ hr
    have hmod : r₁.val ≡ r₂.val [MOD 2 ^ k] := parityVec_inj_modEq hr
    have hval : r₁.val = r₂.val := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] using hmod
    exact Fin.ext hval
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Fin k → Bool) := by
    simp
  exact (Fintype.bijective_iff_injective_and_card (parityVecMod k)).mpr ⟨hinj, hcard⟩

/-! ## Section 4: General Modular Descent Sieve and Exact Minimal-Counterexample Theorems -/

/-- Tail-recursive checker for whether residue `r` is certified to descend below `n`
    within `rem` additional steps for every `n > 1` with `n % 2 ^ k = r`.
    Maintains `x = T^[j] r`, `p3 = 3 ^ oddSteps j r`, `p2 = 2 ^ j`. -/
def descendsWithinAux (r : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | rem + 1, x, p3, p2 =>
    let p3' := if x % 2 = 0 then p3 else 3 * p3
    let x' := T x
    let p2' := 2 * p2
    if p3' < p2' && (if r < 2 then x' ≤ r else x' < r) then
      true
    else
      descendsWithinAux r rem x' p3' p2'

/-- Certified descent check for residue `r` within `k` steps of `T`. -/
def descendsWithin (k r : ℕ) : Bool :=
  descendsWithinAux r k r 1 1

/-- Exact list of residues in `{0, ..., 2 ^ k - 1}` not certified to descend within `k` steps. -/
def survivors (k : ℕ) : List ℕ :=
  (List.range (2 ^ k)).filter (fun r => !descendsWithin k r)

/-- Tail-recursive checker for the complementary condition `∀ 1 ≤ j ≤ k, 2 ^ j ≤ 3 ^ oddSteps j r`. -/
def noCoeffDropWithinAux : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, x, p3, p2 =>
    let p3' := if x % 2 = 0 then p3 else 3 * p3
    let x' := T x
    let p2' := 2 * p2
    if p3' < p2' then
      false
    else
      noCoeffDropWithinAux rem x' p3' p2'

def noCoeffDropWithin (k r : ℕ) : Bool :=
  noCoeffDropWithinAux k r 1 1

lemma pow_three_oddSteps_succ (j r : ℕ) :
    (if T^[j] r % 2 = 0 then 3 ^ oddSteps j r else 3 * 3 ^ oddSteps j r) =
      3 ^ oddSteps (j + 1) r := by
  by_cases h : T^[j] r % 2 = 0
  · simp [oddSteps, h]
  · have h1 : T^[j] r % 2 = 1 := by omega
    simp [oddSteps, h1, pow_succ']

lemma descendsWithinAux_sound (r : ℕ) :
    ∀ (rem j : ℕ),
      descendsWithinAux r rem (T^[j] r) (3 ^ oddSteps j r) (2 ^ j) = true →
      ∃ m, j + 1 ≤ m ∧ m ≤ j + rem ∧
        3 ^ oddSteps m r < 2 ^ m ∧ (if r < 2 then T^[m] r ≤ r else T^[m] r < r) := by
  intro rem
  induction rem with
  | zero =>
    intro j h
    simp [descendsWithinAux] at h
  | succ rem ih =>
    intro j h
    dsimp only [descendsWithinAux] at h
    rw [pow_three_oddSteps_succ, ← Function.iterate_succ_apply' T j r, ← pow_succ'] at h
    by_cases hcond : (decide (3 ^ oddSteps (j + 1) r < 2 ^ (j + 1)) &&
        if r < 2 then decide (T^[j + 1] r ≤ r) else decide (T^[j + 1] r < r)) = true
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine ⟨j + 1, le_rfl, by omega, hcond.1, ?_⟩
      split_ifs with hr2
      · exact of_decide_eq_true (by simpa [hr2] using hcond.2)
      · exact of_decide_eq_true (by simpa [hr2] using hcond.2)
    · simp only [hcond] at h
      rcases ih (j + 1) h with ⟨m, hm1, hm2, hpow, hval⟩
      exact ⟨m, by omega, by omega, hpow, hval⟩

theorem descendsWithin_sound {k r : ℕ} (h : descendsWithin k r = true) :
    ∃ m, 1 ≤ m ∧ m ≤ k ∧
      3 ^ oddSteps m r < 2 ^ m ∧ (if r < 2 then T^[m] r ≤ r else T^[m] r < r) := by
  have h' := descendsWithinAux_sound r k 0 (by simpa [descendsWithin, oddSteps] using h)
  simpa using h'

/-- General descent theorem: for every `k : ℕ` and every `n > 1`, if
    `descendsWithin k (n % 2 ^ k) = true`, then `n` drops strictly below itself
    within `k` iterations of `T`. -/
theorem descends_of_descendsWithin {k n : ℕ} (hn : 1 < n)
    (h : descendsWithin k (n % 2 ^ k) = true) :
    ∃ m, 1 ≤ m ∧ m ≤ k ∧ T^[m] n < n := by
  set r := n % 2 ^ k
  set q := n / 2 ^ k
  rcases descendsWithin_sound h with ⟨m, hm1, hmk, hpow, hval⟩
  have hdiv : 2 ^ k * q + r = n := Nat.div_add_mod n (2 ^ k)
  have hdecomp : n = 2 ^ m * (2 ^ (k - m) * q) + r := by
    have hpowk : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmk]
    calc n = 2 ^ k * q + r := hdiv.symm
      _ = 2 ^ m * (2 ^ (k - m) * q) + r := by rw [hpowk, mul_assoc]
  have hTm : T^[m] n = 3 ^ oddSteps m r * (2 ^ (k - m) * q) + T^[m] r := by
    conv_lhs => rw [hdecomp]
    exact T_iter_affine m (2 ^ (k - m) * q) r
  refine ⟨m, hm1, hmk, ?_⟩
  rw [hTm]
  split_ifs at hval with hr2
  · have hq1 : 0 < q := by
      refine Nat.pos_of_ne_zero fun hq0 => ?_
      rw [hq0, mul_zero, zero_add] at hdiv
      omega
    have hqpos : 0 < 2 ^ (k - m) * q := Nat.mul_pos (by positivity) hq1
    have hstrict : 3 ^ oddSteps m r * (2 ^ (k - m) * q) < 2 ^ m * (2 ^ (k - m) * q) :=
      Nat.mul_lt_mul_of_pos_right hpow hqpos
    omega
  · have hle : 3 ^ oddSteps m r * (2 ^ (k - m) * q) ≤ 2 ^ m * (2 ^ (k - m) * q) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hpow)
    omega

lemma noCoeffDropWithinAux_sound (r : ℕ) :
    ∀ (rem j : ℕ),
      noCoeffDropWithinAux rem (T^[j] r) (3 ^ oddSteps j r) (2 ^ j) = true →
      ∀ m, j + 1 ≤ m → m ≤ j + rem → 2 ^ m ≤ 3 ^ oddSteps m r := by
  intro rem
  induction rem with
  | zero =>
    intro j _ m hm1 hm2
    omega
  | succ rem ih =>
    intro j h m hm1 hm2
    dsimp only [noCoeffDropWithinAux] at h
    rw [pow_three_oddSteps_succ, ← Function.iterate_succ_apply' T j r, ← pow_succ'] at h
    by_cases hlt : 3 ^ oddSteps (j + 1) r < 2 ^ (j + 1)
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h
      by_cases hm : m = j + 1
      · subst hm
        exact Nat.le_of_not_lt hlt
      · exact ih (j + 1) h m (by omega) (by omega)

theorem noCoeffDropWithin_sound {k r : ℕ} (h : noCoeffDropWithin k r = true) :
    ∀ m, 1 ≤ m → m ≤ k → 2 ^ m ≤ 3 ^ oddSteps m r := by
  have h' := noCoeffDropWithinAux_sound r k 0 (by simpa [noCoeffDropWithin, oddSteps] using h)
  simpa using h'

/-- Complementary non-descent theorem: if `noCoeffDropWithin k (n % 2 ^ k) = true`,
    then `n` does NOT drop below `n` in any of its first `k` steps of `T`. -/
theorem no_descent_of_noCoeffDropWithin {k n : ℕ}
    (h : noCoeffDropWithin k (n % 2 ^ k) = true) :
    ∀ m, 1 ≤ m → m ≤ k → n ≤ T^[m] n := by
  intro m hm1 hmk
  have hpow : 2 ^ m ≤ 3 ^ oddSteps m (n % 2 ^ k) := noCoeffDropWithin_sound h m hm1 hmk
  rw [← oddSteps_mod hmk] at hpow
  have hlb := T_iter_lower_bound m n
  have hmul : 2 ^ m * n ≤ 2 ^ m * T^[m] n :=
    le_trans (Nat.mul_le_mul_right n hpow) hlb
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- General Minimal-Counterexample Modular Sieve (for arbitrary `k : ℕ`):
    if `n` is the least counterexample to the Collatz conjecture, then
    `n % 2 ^ k ∈ survivors k`. -/
theorem leastCounterexample_mod_mem_survivors {k n : ℕ}
    (hmin : IsLeastCounterexample n) :
    n % 2 ^ k ∈ survivors k := by
  simp only [survivors, List.mem_filter, List.mem_range, Bool.not_eq_true']
  refine ⟨Nat.mod_lt n (by positivity), ?_⟩
  by_contra hne
  have htrue : descendsWithin k (n % 2 ^ k) = true := by
    cases hd : descendsWithin k (n % 2 ^ k)
    · exact absurd hd hne
    · rfl
  rcases descends_of_descendsWithin (leastCounterexample_gt_one hmin) htrue with ⟨m, hm1, _, hlt⟩
  exact leastCounterexample_no_descent hmin ⟨m, hm1, hlt⟩

/-- General exact-characterization helper: whenever every element of `survivors k`
    satisfies `noCoeffDropWithin k`, `n % 2 ^ k ∈ survivors k` is an EXACT
    if-and-only-if characterization of non-descent during the first `k` steps
    for all `n > 1`. -/
theorem no_descent_within_iff_mem_survivors {k : ℕ}
    (hexact : (survivors k).all (noCoeffDropWithin k) = true) {n : ℕ} (hn : 1 < n) :
    (∀ m, 1 ≤ m → m ≤ k → n ≤ T^[m] n) ↔ n % 2 ^ k ∈ survivors k := by
  constructor
  · intro hnod
    simp only [survivors, List.mem_filter, List.mem_range, Bool.not_eq_true']
    refine ⟨Nat.mod_lt n (by positivity), ?_⟩
    by_contra hne
    have htrue : descendsWithin k (n % 2 ^ k) = true := by
      cases hd : descendsWithin k (n % 2 ^ k)
      · exact absurd hd hne
      · rfl
    rcases descends_of_descendsWithin hn htrue with ⟨m, hm1, hmk, hlt⟩
    exact absurd (hnod m hm1 hmk) (Nat.not_le_of_gt hlt)
  · intro hmem
    have hnc : noCoeffDropWithin k (n % 2 ^ k) = true :=
      (List.all_eq_true.mp hexact) (n % 2 ^ k) hmem
    exact no_descent_of_noCoeffDropWithin hnc

/-! ### Explicit Residue-Class Characterizations for `k = 1, 2, 3, 4, 5, 6, 7, 8` -/

theorem survivors_1 : survivors 1 = [1] := by decide
theorem survivors_2 : survivors 2 = [3] := by decide
theorem survivors_3 : survivors 3 = [3, 7] := by decide
theorem survivors_4 : survivors 4 = [7, 11, 15] := by decide
theorem survivors_5 : survivors 5 = [7, 15, 27, 31] := by decide
theorem survivors_6 : survivors 6 = [7, 15, 27, 31, 39, 47, 59, 63] := by decide
theorem survivors_7 :
    survivors 7 = [27, 31, 39, 47, 63, 71, 79, 91, 95, 103, 111, 123, 127] := by decide
theorem survivors_8 :
    survivors 8 =
      [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] := by
  decide

theorem survivors_exact_2 : (survivors 2).all (noCoeffDropWithin 2) = true := by decide
theorem survivors_exact_4 : (survivors 4).all (noCoeffDropWithin 4) = true := by decide
theorem survivors_exact_5 : (survivors 5).all (noCoeffDropWithin 5) = true := by decide
theorem survivors_exact_7 : (survivors 7).all (noCoeffDropWithin 7) = true := by decide
theorem survivors_exact_8 : (survivors 8).all (noCoeffDropWithin 8) = true := by decide

/-- Any minimal Collatz counterexample is odd (`n ≡ 1 mod 2`). -/
theorem leastCounterexample_mod_2 {n : ℕ} (hmin : IsLeastCounterexample n) :
    n % 2 = 1 := by
  have h := leastCounterexample_mod_mem_survivors (k := 1) hmin
  rw [survivors_1] at h
  simpa using h

/-- Any minimal Collatz counterexample satisfies `n ≡ 3 mod 4` (eliminating 75% of all integers). -/
theorem leastCounterexample_mod_4 {n : ℕ} (hmin : IsLeastCounterexample n) :
    n % 4 = 3 := by
  have h := leastCounterexample_mod_mem_survivors (k := 2) hmin
  rw [survivors_2] at h
  simpa using h

/-- Exact 2-step characterization: for `n > 1`, `n` fails to descend in its first 2 steps
    iff `n ≡ 3 mod 4`. -/
theorem no_descent_2_iff {n : ℕ} (hn : 1 < n) :
    (∀ m, 1 ≤ m → m ≤ 2 → n ≤ T^[m] n) ↔ n % 4 = 3 := by
  have h := no_descent_within_iff_mem_survivors survivors_exact_2 hn
  rw [survivors_2] at h
  simpa using h

/-- Any minimal Collatz counterexample satisfies `n % 16 ∈ {7, 11, 15}` (eliminating 81.25%). -/
theorem leastCounterexample_mod_16 {n : ℕ} (hmin : IsLeastCounterexample n) :
    n % 16 ∈ ([7, 11, 15] : List ℕ) := by
  have h := leastCounterexample_mod_mem_survivors (k := 4) hmin
  rw [survivors_4] at h
  simpa using h

/-- Any minimal Collatz counterexample satisfies `n % 32 ∈ {7, 15, 27, 31}` (eliminating 87.5%). -/
theorem leastCounterexample_mod_32 {n : ℕ} (hmin : IsLeastCounterexample n) :
    n % 32 ∈ ([7, 15, 27, 31] : List ℕ) := by
  have h := leastCounterexample_mod_mem_survivors (k := 5) hmin
  rw [survivors_5] at h
  simpa using h

/-- Exact 5-step characterization: for `n > 1`, `n` fails to descend in its first 5 steps
    iff `n % 32 ∈ {7, 15, 27, 31}`. -/
theorem no_descent_5_iff {n : ℕ} (hn : 1 < n) :
    (∀ m, 1 ≤ m → m ≤ 5 → n ≤ T^[m] n) ↔ n % 32 ∈ ([7, 15, 27, 31] : List ℕ) := by
  have h := no_descent_within_iff_mem_survivors survivors_exact_5 hn
  rw [survivors_5] at h
  simpa using h

/-- Any minimal Collatz counterexample satisfies `n % 128 ∈ survivors 7`
    (13 of 128 residues, eliminating 89.84%). -/
theorem leastCounterexample_mod_128 {n : ℕ} (hmin : IsLeastCounterexample n) :
    n % 128 ∈ ([27, 31, 39, 47, 63, 71, 79, 91, 95, 103, 111, 123, 127] : List ℕ) := by
  have h := leastCounterexample_mod_mem_survivors (k := 7) hmin
  rw [survivors_7] at h
  simpa using h

/-- Any minimal Collatz counterexample lies in 19 of 256 residues modulo 256
    (eliminating 237/256 ≈ 92.58% of all integers). -/
theorem leastCounterexample_mod_256 {n : ℕ} (hmin : IsLeastCounterexample n) :
    n % 256 ∈
      ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] :
        List ℕ) := by
  have h := leastCounterexample_mod_mem_survivors (k := 8) hmin
  rw [survivors_8] at h
  simpa using h

/-- Exact 8-step characterization: for `n > 1`, `n` fails to descend in its first 8 steps
    iff `n % 256` is one of the 19 listed residues. -/
theorem no_descent_8_iff {n : ℕ} (hn : 1 < n) :
    (∀ m, 1 ≤ m → m ≤ 8 → n ≤ T^[m] n) ↔
      n % 256 ∈
        ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] :
          List ℕ) := by
  have h := no_descent_within_iff_mem_survivors survivors_exact_8 hn
  rw [survivors_8] at h
  simpa using h

/-! ## Section 5: Sieve-Accelerated Finite Verification (`1 ≤ n < 256` and `1 ≤ n < 1024`) -/

/-- Bounded-fuel checker certifying that `T^[j] n < n` for some `1 ≤ j ≤ fuel`. -/
def dropsWithinAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    let x' := T x
    if x' < n then true else dropsWithinAux n fuel x'

def dropsWithin (fuel n : ℕ) : Bool :=
  dropsWithinAux n fuel n

lemma dropsWithinAux_sound (n : ℕ) :
    ∀ (fuel j : ℕ), dropsWithinAux n fuel (T^[j] n) = true →
      ∃ m, j + 1 ≤ m ∧ T^[m] n < n := by
  intro fuel
  induction fuel with
  | zero =>
    intro j h
    simp [dropsWithinAux] at h
  | succ fuel ih =>
    intro j h
    simp only [dropsWithinAux, ← Function.iterate_succ_apply'] at h
    split_ifs at h with hlt
    · exact ⟨j + 1, le_rfl, hlt⟩
    · rcases ih (j + 1) h with ⟨m, hm, hmlt⟩
      exact ⟨m, by omega, hmlt⟩

theorem hasFiniteStoppingTime_of_dropsWithin {fuel n : ℕ} (h : dropsWithin fuel n = true) :
    HasFiniteStoppingTime n := by
  rcases dropsWithinAux_sound n fuel 0 (by simpa [dropsWithin] using h) with ⟨m, hm, hlt⟩
  exact ⟨m, hm, hlt⟩

/-- Sieve-accelerated bounded verification: if every surviving residue in
    `{2^k * q + r | q < Q, r ∈ survivors k}` drops within `fuel` steps,
    then EVERY `n` with `1 ≤ n < Q * 2^k` reaches `1`. -/
theorem reachesOne_of_lt_mul_pow {k Q fuel : ℕ}
    (hsurv :
      (List.range Q).all (fun q =>
        (survivors k).all (fun r => dropsWithin fuel (2 ^ k * q + r))) = true) :
    ∀ n : ℕ, 1 ≤ n → n < Q * 2 ^ k → ReachesOne T n := by
  intro n hn hlt
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; exact reachesOne_T_one
    · have hgt : 1 < n := by omega
      cases hd : descendsWithin k (n % 2 ^ k)
      · have hmem : n % 2 ^ k ∈ survivors k := by
          simp only [survivors, List.mem_filter, List.mem_range, hd, Bool.not_false, and_true]
          exact Nat.mod_lt n (by positivity)
        have hqlt : n / 2 ^ k < Q := by
          have hmul : 2 ^ k * (n / 2 ^ k) ≤ n := Nat.mul_div_le n (2 ^ k)
          have hpos : 0 < 2 ^ k := by positivity
          nlinarith
        have hqmem : n / 2 ^ k ∈ List.range Q := List.mem_range.mpr hqlt
        have hdrop : dropsWithin fuel (2 ^ k * (n / 2 ^ k) + n % 2 ^ k) = true := by
          have h1' := (List.all_eq_true.mp hsurv) (n / 2 ^ k) hqmem
          exact (List.all_eq_true.mp h1') (n % 2 ^ k) hmem
        rw [Nat.div_add_mod] at hdrop
        rcases hasFiniteStoppingTime_of_dropsWithin hdrop with ⟨m, _, hmlt⟩
        have hpos : 1 ≤ T^[m] n := T_iter_pos hn m
        exact (reachesOne_T_iff_iter n m).mpr (ih (T^[m] n) hmlt hpos (lt_trans hmlt hlt))
      · rcases descends_of_descendsWithin hgt hd with ⟨m, _, _, hmlt⟩
        have hpos : 1 ≤ T^[m] n := T_iter_pos hn m
        exact (reachesOne_T_iff_iter n m).mpr (ih (T^[m] n) hmlt hpos (lt_trans hmlt hlt))

/-- Every integer `1 ≤ n < 256` reaches `1` under `T` (checked by running `dropsWithin 60`
    on only the 19 surviving residues modulo 256, with zero `native_decide`). -/
theorem reachesOne_lt_256 {n : ℕ} (hn : 1 ≤ n) (hlt : n < 256) : ReachesOne T n := by
  have hcheck :
      (List.range 1).all (fun q =>
        (survivors 8).all (fun r => dropsWithin 60 (2 ^ 8 * q + r))) = true := by
    decide
  exact reachesOne_of_lt_mul_pow hcheck n hn (by simpa using hlt)

/-- Every integer `1 ≤ n < 1024` reaches `1` under `T` (checked by running `dropsWithin 82`
    on only the `4 * 19 = 76` surviving candidates modulo 256 below 1024). -/
theorem reachesOne_lt_1024 {n : ℕ} (hn : 1 ≤ n) (hlt : n < 1024) : ReachesOne T n := by
  have hcheck :
      (List.range 4).all (fun q =>
        (survivors 8).all (fun r => dropsWithin 82 (2 ^ 8 * q + r))) = true := by
    decide
  exact reachesOne_of_lt_mul_pow hcheck n hn (by simpa using hlt)

/-- Lightweight kernel-checked lower bound on any minimal counterexample (`n ≥ 1024`).
    (Published exhaustive verifications reach `2 ^ 71`, Barina 2025; this bound is
    a pure kernel-checked demonstration.) -/
theorem leastCounterexample_ge_1024 {n : ℕ} (hmin : IsLeastCounterexample n) :
    1024 ≤ n := by
  by_contra hlt
  exact hmin.2.1 (reachesOne_lt_1024 hmin.1 (Nat.lt_of_not_ge hlt))

/-! ## Section 6: Congruence-Class Sufficiency Reductions (Supporting `MATH-10088.M2` Audit) -/

theorem T_iter_two_pow_mul (k m : ℕ) : T^[k] (2 ^ k * m) = m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
    rw [Function.iterate_succ_apply, hmul, T_two_mul, ih]

/-- Proving Collatz for the single congruence class `{2 ^ k * m | m ≥ 1}` is logically
    equivalent to the full Collatz conjecture. (Cf. Monks 2006 for arbitrary arithmetic
    progressions.) -/
theorem collatzConjecture_iff_mod_two_pow (k : ℕ) :
    CollatzConjecture ↔ ∀ m : ℕ, 1 ≤ m → ReachesOne T (2 ^ k * m) := by
  constructor
  · intro h m hm
    exact h (2 ^ k * m) (Nat.mul_pos (by positivity) (by omega))
  · intro h m hm
    have hreach := h m hm
    rw [reachesOne_T_iff_iter (2 ^ k * m) k, T_iter_two_pow_mul] at hreach
    exact hreach

/-- Proving Collatz for all `n ≥ 1` whose residue modulo `2 ^ k` lies in `survivors k`
    is logically equivalent to the full Collatz conjecture. -/
theorem collatzConjecture_iff_survivors (k : ℕ) :
    CollatzConjecture ↔ ∀ n : ℕ, 1 ≤ n → n % 2 ^ k ∈ survivors k → ReachesOne T n := by
  constructor
  · intro h n hn _
    exact h n hn
  · intro h n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h1 : n = 1
      · subst h1; exact reachesOne_T_one
      · cases hd : descendsWithin k (n % 2 ^ k)
        · have hmem : n % 2 ^ k ∈ survivors k := by
            simp only [survivors, List.mem_filter, List.mem_range, hd, Bool.not_false, and_true]
            exact Nat.mod_lt n (by positivity)
          exact h n hn hmem
        · rcases descends_of_descendsWithin (by omega) hd with ⟨m, _, _, hmlt⟩
          have hpos : 1 ≤ T^[m] n := T_iter_pos hn m
          exact (reachesOne_T_iff_iter n m).mpr (ih (T^[m] n) hmlt hpos)

/-- In particular, proving Collatz for the single congruence class `n ≡ 3 mod 4`
    is logically equivalent to the full Collatz conjecture. -/
theorem collatzConjecture_iff_mod_four_three :
    CollatzConjecture ↔ ∀ m : ℕ, ReachesOne T (4 * m + 3) := by
  rw [collatzConjecture_iff_survivors 2, survivors_2]
  constructor
  · intro h m
    exact h (4 * m + 3) (by omega) (by simp)
  · intro h n _ hmem
    have hmod : n % 4 = 3 := by simpa using hmem
    have hEq : n = 4 * (n / 4) + 3 := by omega
    rw [hEq]
    exact h (n / 4)

/-! ## Section 7: Terras (1976) / Everett (1977) Natural Density-1 Stopping-Time Theorem -/

/-- Residue classes modulo `2 ^ k` whose length-`k` parity vector has `2 ^ k ≤ 3 ^ oddSteps k r`. -/
def badResidues (k : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter (fun r => 2 ^ k ≤ 3 ^ oddSteps k r.val)

/-- Exact binomial count of `badResidues k` via Terras's bijection theorem. -/
theorem card_badResidues (k : ℕ) :
    (badResidues k).card =
      ∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ^ k ≤ 3 ^ s), k.choose s := by
  let e1 : Fin (2 ^ k) ≃ (Fin k → Bool) := Equiv.ofBijective (parityVecMod k) (parityVecMod_bijective k)
  let e2 : (Fin k → Bool) ≃ Finset (Fin k) :=
    { toFun := fun v => Finset.univ.filter (fun i => v i = true)
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun v => by funext i; simp
      right_inv := fun S => by ext i; simp }
  let e : Fin (2 ^ k) ≃ Finset (Fin k) := e1.trans e2
  have he_card : ∀ r : Fin (2 ^ k), (e r).card = oddSteps k r.val := by
    intro r
    exact (oddSteps_eq_card_parityVec k r.val).symm
  have h1 : (badResidues k).card =
      ((Finset.univ : Finset (Finset (Fin k))).filter (fun S => 2 ^ k ≤ 3 ^ S.card)).card := by
    refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
    · intro r hr
      simp only [badResidues, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rwa [he_card r]
    · intro r₁ _ r₂ _ h
      exact e.injective h
    · intro S hS
      refine ⟨e.symm S, ?_, e.apply_symm_apply S⟩
      simp only [badResidues, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      rw [← he_card (e.symm S), e.apply_symm_apply]
      exact hS
  rw [h1]
  have h2 :
      ((Finset.univ : Finset (Finset (Fin k))).filter (fun S => 2 ^ k ≤ 3 ^ S.card)) =
      ((Finset.range (k + 1)).filter (fun s => 2 ^ k ≤ 3 ^ s)).biUnion
        (fun s => Finset.powersetCard s (Finset.univ : Finset (Fin k))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hS
      refine ⟨S.card, ⟨Nat.lt_succ_of_le ?_, hS⟩, rfl⟩
      simpa using Finset.card_le_univ S
    · rintro ⟨s, ⟨_, hs⟩, hSc⟩
      rwa [hSc]
  rw [h2, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro s _
    simp [Finset.card_powersetCard]
  · intro s₁ _ s₂ _ hne
    change Disjoint (Finset.powersetCard s₁ Finset.univ) (Finset.powersetCard s₂ Finset.univ)
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    simp only [Finset.mem_powersetCard] at hS1 hS2
    exact hne (hS1.2.symm.trans hS2.2)

/-- Elementary integer Chernoff bound: `108 ^ k * |badResidues k| ^ 5 ≤ 3125 ^ k`.
    (Dividing by `108 ^ k * (2 ^ k) ^ 5 = 3456 ^ k` yields exponential decay `(3125 / 3456) ^ k`.) -/
theorem card_badResidues_pow_five_le (k : ℕ) :
    108 ^ k * (badResidues k).card ^ 5 ≤ 3125 ^ k := by
  rw [card_badResidues]
  set S := (Finset.range (k + 1)).filter (fun s => 2 ^ k ≤ 3 ^ s)
  by_cases hne : S.Nonempty
  · set s₀ := S.min' hne
    have hs₀_mem : s₀ ∈ S := Finset.min'_mem S hne
    have hs₀_le_k : s₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs₀_mem).1)
    have hs₀_pow : 2 ^ k ≤ 3 ^ s₀ := (Finset.mem_filter.mp hs₀_mem).2
    have h3k_le_5s₀ : 3 * k ≤ 5 * s₀ := by
      by_contra hlt
      have h5lt : 5 * s₀ < 3 * k := Nat.lt_of_not_ge hlt
      have hkpos : 1 ≤ k := by omega
      have hpow1 : (3 ^ s₀) ^ 5 ≤ 27 ^ k := by
        calc (3 ^ s₀) ^ 5 = 3 ^ (5 * s₀) := by rw [← pow_mul, mul_comm]
          _ ≤ 3 ^ (3 * k) := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt h5lt)
          _ = (3 ^ 3) ^ k := by rw [pow_mul]
          _ = 27 ^ k := by norm_num
      have hpow2 : 27 ^ k < 32 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
      have hpow3 : (2 ^ k) ^ 5 = 32 ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hpow4 : (2 ^ k) ^ 5 ≤ (3 ^ s₀) ^ 5 := Nat.pow_le_pow_left hs₀_pow 5
      omega
    set B := 3 ^ s₀ * 2 ^ (k - s₀)
    have h108_le_B5 : 108 ^ k ≤ B ^ 5 := by
      set d := 5 * s₀ - 3 * k
      have hd1 : 5 * s₀ = 3 * k + d := by omega
      have hd2 : 5 * (k - s₀) + d = 2 * k := by omega
      have h23d : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) d
      calc 108 ^ k = (3 ^ 3 * 2 ^ 2) ^ k := by norm_num
        _ = 3 ^ (3 * k) * 2 ^ (2 * k) := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ = 3 ^ (3 * k) * (2 ^ (5 * (k - s₀)) * 2 ^ d) := by rw [← pow_add, hd2]
        _ = (3 ^ (3 * k) * 2 ^ d) * 2 ^ (5 * (k - s₀)) := by ring
        _ ≤ (3 ^ (3 * k) * 3 ^ d) * 2 ^ (5 * (k - s₀)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h23d)
        _ = 3 ^ (5 * s₀) * 2 ^ (5 * (k - s₀)) := by rw [← pow_add, ← hd1]
        _ = (3 ^ s₀ * 2 ^ (k - s₀)) ^ 5 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s₀ 5, mul_comm (k - s₀) 5]
    have hB_le : ∀ s ∈ S, B ≤ 3 ^ s * 2 ^ (k - s) := by
      intro s hs
      have hs_ge : s₀ ≤ s := Finset.min'_le S s hs
      have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
      set d := s - s₀
      have h1 : s = s₀ + d := by omega
      have h2 : k - s₀ = (k - s) + d := by omega
      have h23d : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) d
      calc B = 3 ^ s₀ * 2 ^ (k - s₀) := rfl
        _ = 3 ^ s₀ * 2 ^ ((k - s) + d) := by rw [h2]
        _ = 3 ^ s₀ * 2 ^ (k - s) * 2 ^ d := by rw [pow_add, mul_assoc]
        _ ≤ 3 ^ s₀ * 2 ^ (k - s) * 3 ^ d := Nat.mul_le_mul_left _ h23d
        _ = (3 ^ s₀ * 3 ^ d) * 2 ^ (k - s) := by ring
        _ = 3 ^ s * 2 ^ (k - s) := by rw [← pow_add, ← h1]
    have hsum_le :
        (∑ s ∈ S, k.choose s) * B ≤ 5 ^ k := by
      calc (∑ s ∈ S, k.choose s) * B
          = ∑ s ∈ S, k.choose s * B := Finset.sum_mul S _ B
        _ ≤ ∑ s ∈ S, k.choose s * (3 ^ s * 2 ^ (k - s)) :=
          Finset.sum_le_sum (fun s hs => Nat.mul_le_mul_left _ (hB_le s hs))
        _ ≤ ∑ s ∈ Finset.range (k + 1), k.choose s * (3 ^ s * 2 ^ (k - s)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ∑ s ∈ Finset.range (k + 1), 3 ^ s * 2 ^ (k - s) * k.choose s := by
          refine Finset.sum_congr rfl (fun s _ => by ring)
        _ = (3 + 2) ^ k := (add_pow 3 2 k).symm
        _ = 5 ^ k := by norm_num
    calc 108 ^ k * (∑ s ∈ S, k.choose s) ^ 5
        ≤ B ^ 5 * (∑ s ∈ S, k.choose s) ^ 5 := Nat.mul_le_mul_right _ h108_le_B5
      _ = ((∑ s ∈ S, k.choose s) * B) ^ 5 := by rw [← mul_pow, mul_comm]
      _ ≤ (5 ^ k) ^ 5 := Nat.pow_le_pow_left hsum_le 5
      _ = 3125 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Real-valued exponential decay of the fraction of bad residues modulo `2 ^ k`. -/
theorem badResidues_ratio_pow_five_le (k : ℕ) :
    (((badResidues k).card : ℝ) / (2 ^ k : ℝ)) ^ 5 ≤ ((3125 : ℝ) / 3456) ^ k := by
  have hnat : (108 ^ k * (badResidues k).card ^ 5 : ℝ) ≤ (3125 ^ k : ℝ) := by
    exact_mod_cast card_badResidues_pow_five_le k
  have hpos : (0 : ℝ) < (3456 : ℝ) ^ k := by positivity
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) hpos]
  have h3456 : (3456 : ℝ) ^ k = (108 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ 5 := by
    rw [← pow_mul, mul_comm k 5, pow_mul, ← mul_pow]
    norm_num
  rw [h3456]
  have h2pos : (0 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 5 := by positivity
  nlinarith

/-- Every sufficiently large `n` outside `badResidues k` drops below `n` in exactly `k` steps. -/
theorem hasFiniteStoppingTime_of_not_bad {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (hbad : (⟨n % 2 ^ k, Nat.mod_lt n (by positivity)⟩ : Fin (2 ^ k)) ∉ badResidues k)
    (hlarge : 2 ^ k * (T^[k] (n % 2 ^ k) + 1) ≤ n) :
    HasFiniteStoppingTime n := by
  set r := n % 2 ^ k
  set q := n / 2 ^ k
  have hdiv : 2 ^ k * q + r = n := Nat.div_add_mod n (2 ^ k)
  have hlt_pow : 3 ^ oddSteps k r < 2 ^ k := by
    simp only [badResidues, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hbad
    exact hbad
  have hq : T^[k] r + 1 ≤ q := by
    have hrm : r < 2 ^ k := Nat.mod_lt n (by positivity)
    have hle : 2 ^ k * (T^[k] r + 1) ≤ 2 ^ k * q + r := by omega
    nlinarith
  have hTm : T^[k] n = 3 ^ oddSteps k r * q + T^[k] r := by
    conv_lhs => rw [← hdiv]
    exact T_iter_affine k q r
  refine ⟨k, hk, ?_⟩
  rw [hTm]
  have h1 : 3 ^ oddSteps k r + 1 ≤ 2 ^ k := hlt_pow
  nlinarith

/-- Count of integers in `{1, ..., X}` without finite stopping time under `T`. -/
noncomputable def infiniteStoppingTimeCount (X : ℕ) : ℕ :=
  letI := Classical.decPred HasFiniteStoppingTime
  ((Finset.Icc 1 X).filter (fun n => ¬ HasFiniteStoppingTime n)).card

/-- Count of integers in `{1, ..., X}` with finite stopping time under `T`. -/
noncomputable def finiteStoppingTimeCount (X : ℕ) : ℕ :=
  letI := Classical.decPred HasFiniteStoppingTime
  ((Finset.Icc 1 X).filter (fun n => HasFiniteStoppingTime n)).card

lemma card_filter_add_card_filter_not_aux {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    by_cases hp : p x <;> simp [hp]
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

lemma infiniteStoppingTimeCount_add_finiteStoppingTimeCount (X : ℕ) :
    infiniteStoppingTimeCount X + finiteStoppingTimeCount X = X := by
  classical
  unfold infiniteStoppingTimeCount finiteStoppingTimeCount
  have h := card_filter_add_card_filter_not_aux (Finset.Icc 1 X) HasFiniteStoppingTime
  rw [Nat.add_comm] at h
  simpa [Nat.card_Icc] using h

/-- Uniform counting bound on `infiniteStoppingTimeCount X` at any modulus `2 ^ k` (`k ≥ 1`). -/
theorem infiniteStoppingTimeCount_le {k : ℕ} (hk : 1 ≤ k) (X : ℕ) :
    infiniteStoppingTimeCount X ≤
      2 ^ k * ((Finset.univ : Finset (Fin (2 ^ k))).sup (fun r => T^[k] r.val) + 1) +
        (X / 2 ^ k + 1) * (badResidues k).card := by
  classical
  set M := (Finset.univ : Finset (Fin (2 ^ k))).sup (fun r => T^[k] r.val)
  set B := 2 ^ k * (M + 1)
  set E := (Finset.Icc 1 X).filter (fun n => ¬ HasFiniteStoppingTime n)
  set E_small := E.filter (fun n => n < B)
  set E_large := E.filter (fun n => ¬ n < B)
  have hsplit : E.card = E_small.card + E_large.card :=
    (card_filter_add_card_filter_not_aux E (fun n => n < B)).symm
  have hsmall : E_small.card ≤ B := by
    have hsub : E_small ⊆ Finset.range B := by
      intro n hn
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    simpa using Finset.card_le_card hsub
  have hlarge : E_large.card ≤ (X / 2 ^ k + 1) * (badResidues k).card := by
    have hcard :
        E_large.card ≤ (Finset.range (X / 2 ^ k + 1) ×ˢ badResidues k).card := by
      refine Finset.card_le_card_of_injOn
        (fun n => (n / 2 ^ k, (⟨n % 2 ^ k, Nat.mod_lt n (by positivity)⟩ : Fin (2 ^ k))))
        ?_ ?_
      · intro n hn
        have hnE := (Finset.mem_filter.mp hn).1
        have hge : B ≤ n := Nat.le_of_not_lt (Finset.mem_filter.mp hn).2
        have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnE).1).2
        have hnostop : ¬ HasFiniteStoppingTime n := (Finset.mem_filter.mp hnE).2
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hnX), ?_⟩
        by_contra hnotbad
        have hleM : T^[k] (n % 2 ^ k) ≤ M :=
          Finset.le_sup (f := fun r : Fin (2 ^ k) => T^[k] r.val)
            (Finset.mem_univ ⟨n % 2 ^ k, Nat.mod_lt n (by positivity)⟩)
        have hBn : 2 ^ k * (T^[k] (n % 2 ^ k) + 1) ≤ n := by
          calc 2 ^ k * (T^[k] (n % 2 ^ k) + 1)
              ≤ 2 ^ k * (M + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ hleM)
            _ ≤ n := hge
        exact hnostop (hasFiniteStoppingTime_of_not_bad hk hnotbad hBn)
      · intro a _ b _ hab
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
        have ha := Nat.div_add_mod a (2 ^ k)
        have hb := Nat.div_add_mod b (2 ^ k)
        rw [← ha, ← hb, hab.1, hab.2]
    simpa [Finset.card_product] using hcard
  change E.card ≤ B + (X / 2 ^ k + 1) * (badResidues k).card
  omega

/-- Terras (1976) / Everett (1977) Density Theorem: the set of positive integers
    with infinite stopping time under `T` has natural density `0`. -/
theorem terras_everett_infiniteStoppingTime_density_zero :
    Filter.Tendsto (fun X : ℕ => (infiniteStoppingTimeCount X : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt1 : (3125 : ℝ) / 3456 < 1 := by norm_num
  have hnonneg : (0 : ℝ) ≤ 3125 / 3456 := by norm_num
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt1
  rw [Metric.tendsto_atTop] at htend
  have hε5 : 0 < (ε / 2) ^ 5 := by positivity
  rcases htend ((ε / 2) ^ 5) hε5 with ⟨K, hK⟩
  set k := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hratio_lt : ((badResidues k).card : ℝ) / (2 ^ k : ℝ) < ε / 2 := by
    have h1 := hK k (le_max_left K 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : (((badResidues k).card : ℝ) / (2 ^ k : ℝ)) ^ 5 < (ε / 2) ^ 5 :=
      lt_of_le_of_lt (badResidues_ratio_pow_five_le k) h1
    have h3 : (0 : ℝ) ≤ ((badResidues k).card : ℝ) / (2 ^ k : ℝ) := by positivity
    exact (pow_lt_pow_iff_left₀ h3 (by positivity) (by decide : 5 ≠ 0)).mp h2
  set M := (Finset.univ : Finset (Fin (2 ^ k))).sup (fun r => T^[k] r.val)
  set Cconst : ℝ := (2 ^ k * (M + 1) + (badResidues k).card : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (Cconst / (ε / 2))
  refine ⟨max N 1, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : 1 ≤ X := le_trans (le_max_right N 1) hX
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
  have hXgt : Cconst / (ε / 2) < (X : ℝ) := by
    have hNX : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hX
    exact lt_of_lt_of_le hN hNX
  have hCdiv : Cconst / (X : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hXpos]
    have h1 : Cconst < (X : ℝ) * (ε / 2) := (div_lt_iff₀ (by positivity)).mp hXgt
    linarith
  have hbound_nat := infiniteStoppingTimeCount_le hk1 X
  have hbound_real :
      (infiniteStoppingTimeCount X : ℝ) ≤
        Cconst + ((X / 2 ^ k : ℕ) : ℝ) * ((badResidues k).card : ℝ) := by
    have h' :
        (infiniteStoppingTimeCount X : ℝ) ≤
          (2 ^ k * (M + 1) + (X / 2 ^ k + 1) * (badResidues k).card : ℕ) := by
      exact_mod_cast hbound_nat
    push_cast at h'
    simp only [Cconst]
    linarith
  have hdiv_le : ((X / 2 ^ k : ℕ) : ℝ) ≤ (X : ℝ) / (2 ^ k : ℝ) := by
    exact_mod_cast Nat.cast_div_le (m := X) (n := 2 ^ k) (α := ℝ)
  have hmain :
      (infiniteStoppingTimeCount X : ℝ) / (X : ℝ) ≤
        Cconst / (X : ℝ) + ((badResidues k).card : ℝ) / (2 ^ k : ℝ) := by
    have hstep1 :
        (infiniteStoppingTimeCount X : ℝ) ≤
          Cconst + ((X : ℝ) / (2 ^ k : ℝ)) * ((badResidues k).card : ℝ) := by
      have hnonneg_card : (0 : ℝ) ≤ ((badResidues k).card : ℝ) := by positivity
      nlinarith
    rw [div_le_iff₀ hXpos]
    have hXne : (X : ℝ) ≠ 0 := ne_of_gt hXpos
    have hrhs :
        (Cconst / (X : ℝ) + ((badResidues k).card : ℝ) / (2 ^ k : ℝ)) * (X : ℝ) =
          Cconst + ((X : ℝ) / (2 ^ k : ℝ)) * ((badResidues k).card : ℝ) := by
      field_simp [hXne]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

/-- Terras (1976) / Everett (1977) Density-1 Theorem: almost all positive integers
    (natural density `1`) have finite ordinary stopping time under `T`. -/
theorem terras_everett_finiteStoppingTime_density_one :
    Filter.Tendsto (fun X : ℕ => (finiteStoppingTimeCount X : ℝ) / (X : ℝ))
      Filter.atTop (nhds 1) := by
  have hsub : Filter.Tendsto (fun X : ℕ => 1 - (infiniteStoppingTimeCount X : ℝ) / (X : ℝ))
      Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub terras_everett_infiniteStoppingTime_density_zero
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with X hX
  have hXpos : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
  have hsum : (infiniteStoppingTimeCount X : ℝ) + (finiteStoppingTimeCount X : ℝ) = (X : ℝ) := by
    exact_mod_cast infiniteStoppingTimeCount_add_finiteStoppingTimeCount X
  field_simp [hXpos]
  linarith

/-! ## Section 8: Structural Constraints on Non-Trivial Periodic Orbits (Small-Period Baseline) -/

/-- For any positive periodic point `T^[p] n = n` with `p ≥ 1`, the Terras coefficient
    ratio strictly contracts: `3 ^ oddSteps p n < 2 ^ p`. -/
theorem oddSteps_pow_lt_of_periodic {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (hcyc : T^[p] n = n) :
    3 ^ oddSteps p n < 2 ^ p := by
  have hlb := T_iter_lower_bound p n
  rw [hcyc] at hlb
  have hle : 3 ^ oddSteps p n ≤ 2 ^ p := Nat.le_of_mul_le_mul_right hlb (by omega)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h2dvd : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
  rw [← heq] at h2dvd
  have h3odd : 3 ^ oddSteps p n % 2 = 1 := by
    induction oddSteps p n with
    | zero => rfl
    | succ k ih => rw [pow_succ]; omega
  omega

/-- Tail-recursive evaluator returning `(T^[p] r, 3 ^ oddSteps p r, 2 ^ p)`. -/
def stepAffineAux : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, x, p3, p2 => (x, p3, p2)
  | rem + 1, x, p3, p2 =>
    stepAffineAux rem (T x) (if x % 2 = 0 then p3 else 3 * p3) (2 * p2)

def stepAffine (p r : ℕ) : ℕ × ℕ × ℕ :=
  stepAffineAux p r 1 1

lemma stepAffineAux_eq (r : ℕ) :
    ∀ (rem j : ℕ),
      stepAffineAux rem (T^[j] r) (3 ^ oddSteps j r) (2 ^ j) =
        (T^[j + rem] r, 3 ^ oddSteps (j + rem) r, 2 ^ (j + rem)) := by
  intro rem
  induction rem with
  | zero => intro j; simp [stepAffineAux]
  | succ rem ih =>
    intro j
    dsimp only [stepAffineAux]
    rw [pow_three_oddSteps_succ, ← Function.iterate_succ_apply' T j r, ← pow_succ']
    have h := ih (j + 1)
    have hadd : j + 1 + rem = j + (rem + 1) := by omega
    rwa [hadd] at h

lemma stepAffine_eq (p r : ℕ) :
    stepAffine p r = (T^[p] r, 3 ^ oddSteps p r, 2 ^ p) := by
  have h := stepAffineAux_eq r p 0
  simpa [stepAffine, oddSteps] using h

/-- Checks that the residue class `r mod 2^p` admits no solution `n > 2` to `T^[p] n = n`. -/
def residueNoNontrivialCycle (p r : ℕ) : Bool :=
  let res := stepAffine p r
  let x := res.1
  let p3 := res.2.1
  let p2 := res.2.2
  if p3 < p2 && r ≤ x && (x - r) % (p2 - p3) == 0 then
    decide (p2 * ((x - r) / (p2 - p3)) + r ≤ 2)
  else
    true

/-- Balanced binary-tree quantifier over `[lo, lo + 2 ^ d)` (recursion depth `d`, avoiding
    linear list-recursion depth in kernel reduction). -/
def allInBlock (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allInBlock f d lo && allInBlock f d (lo + 2 ^ d)

lemma allInBlock_sound (f : ℕ → Bool) :
    ∀ d lo, allInBlock f d lo = true → ∀ r, lo ≤ r → r < lo + 2 ^ d → f r = true := by
  intro d
  induction d with
  | zero =>
    intro lo h r hlo hhi
    have hreq : r = lo := by omega
    subst hreq
    exact h
  | succ d ih =>
    intro lo h r hlo hhi
    simp only [allInBlock, Bool.and_eq_true] at h
    by_cases hmid : r < lo + 2 ^ d
    · exact ih lo h.1 r hlo hmid
    · have hhi' : r < (lo + 2 ^ d) + 2 ^ d := by
        rw [pow_succ'] at hhi
        omega
      exact ih (lo + 2 ^ d) h.2 r (Nat.le_of_not_lt hmid) hhi'

def noNontrivialCycleOfPeriod (p : ℕ) : Bool :=
  allInBlock (residueNoNontrivialCycle p) p 0

/-- Soundness of the finite period-`p` cycle check: if `noNontrivialCycleOfPeriod p = true`
    (`p ≥ 1`), then the only positive solutions to `T^[p] n = n` are `n = 1` and `n = 2`. -/
theorem periodic_eq_one_or_two_of_check {p : ℕ} (hp : 1 ≤ p)
    (hcheck : noNontrivialCycleOfPeriod p = true) {n : ℕ} (hn : 1 ≤ n) (hcyc : T^[p] n = n) :
    n = 1 ∨ n = 2 := by
  set r := n % 2 ^ p
  set q := n / 2 ^ p
  have hdiv : 2 ^ p * q + r = n := Nat.div_add_mod n (2 ^ p)
  have hrlt : r < 2 ^ p := Nat.mod_lt n (by positivity)
  have hpow : 3 ^ oddSteps p r < 2 ^ p := by
    rw [← oddSteps_mod (j := p) (k := p) le_rfl]
    exact oddSteps_pow_lt_of_periodic hp hn hcyc
  have haff : 3 ^ oddSteps p r * q + T^[p] r = 2 ^ p * q + r := by
    have h1 : T^[p] n = 3 ^ oddSteps p r * q + T^[p] r := by
      conv_lhs => rw [← hdiv]
      exact T_iter_affine p q r
    omega
  have hrle : r ≤ T^[p] r := by
    have hmul : 3 ^ oddSteps p r * q ≤ 2 ^ p * q := Nat.mul_le_mul_right q (Nat.le_of_lt hpow)
    omega
  set d := 2 ^ p - 3 ^ oddSteps p r
  have hdpos : 0 < d := by omega
  have hprod : d * q = T^[p] r - r := by
    have h1 : 3 ^ oddSteps p r * q + d * q = 2 ^ p * q := by
      rw [← add_mul, Nat.add_sub_of_le (Nat.le_of_lt hpow)]
    omega
  have hmod0 : (T^[p] r - r) % d = 0 := by
    rw [← hprod, Nat.mul_mod_right]
  have hqeq : (T^[p] r - r) / d = q := by
    rw [← hprod, Nat.mul_div_right q hdpos]
  have hres : residueNoNontrivialCycle p r = true :=
    allInBlock_sound (residueNoNontrivialCycle p) p 0 hcheck r (Nat.zero_le r) (by simpa using hrlt)
  unfold residueNoNontrivialCycle at hres
  rw [stepAffine_eq] at hres
  dsimp only at hres
  have hcond : (decide (3 ^ oddSteps p r < 2 ^ p) && decide (r ≤ T^[p] r) &&
      ((T^[p] r - r) % (2 ^ p - 3 ^ oddSteps p r) == 0)) = true := by
    simp [hpow, hrle, show (T^[p] r - r) % (2 ^ p - 3 ^ oddSteps p r) = 0 from hmod0]
  rw [hcond] at hres
  simp only [↓reduceIte, decide_eq_true_eq] at hres
  have hqeq' : (T^[p] r - r) / (2 ^ p - 3 ^ oddSteps p r) = q := hqeq
  rw [hqeq'] at hres
  omega

/-- Classical small-period baseline: `T` has no non-trivial positive cycles of period `1 ≤ p ≤ 8`
    (the only positive periodic points with period `≤ 8` lie in the trivial 2-cycle `{1, 2}`). -/
theorem no_nontrivial_T_cycles_period_le_8 {p n : ℕ}
    (hp1 : 1 ≤ p) (hp8 : p ≤ 8) (hn : 1 ≤ n) (hcyc : T^[p] n = n) :
    n = 1 ∨ n = 2 := by
  have hcheck : noNontrivialCycleOfPeriod p = true := by
    interval_cases p <;> decide
  exact periodic_eq_one_or_two_of_check hp1 hcheck hn hcyc

/-- In particular, `T` has no positive fixed points (`T n = n ↔ n = 0`). -/
theorem T_fixed_point_iff (n : ℕ) : T n = n ↔ n = 0 := by
  constructor
  · intro h
    unfold T at h
    split_ifs at h <;> omega
  · rintro rfl; rfl

/-- Any minimum element `n > 1` of a hypothetical non-trivial cycle of `T` has infinite
    stopping time, hence satisfies the exact same modular sieve `n % 2 ^ k ∈ survivors k`
    and lower bound `1024 ≤ n`. -/
theorem nontrivial_cycle_min_constraints {n : ℕ} (hn : 1 < n)
    (hmin : ∀ k : ℕ, 1 ≤ k → n ≤ T^[k] n) :
    (∀ k : ℕ, n % 2 ^ k ∈ survivors k) ∧ 1024 ≤ n := by
  have hnostop : ¬ HasFiniteStoppingTime n := by
    rintro ⟨k, hk, hlt⟩
    exact absurd (hmin k hk) (Nat.not_le_of_gt hlt)
  constructor
  · intro k
    simp only [survivors, List.mem_filter, List.mem_range, Bool.not_eq_true']
    refine ⟨Nat.mod_lt n (by positivity), ?_⟩
    by_contra hne
    have htrue : descendsWithin k (n % 2 ^ k) = true := by
      cases hd : descendsWithin k (n % 2 ^ k)
      · exact absurd hd hne
      · rfl
    rcases descends_of_descendsWithin hn htrue with ⟨m, hm1, _, hlt⟩
    exact hnostop ⟨m, hm1, hlt⟩
  · by_contra hlt
    have hreach : ReachesOne T n := reachesOne_lt_1024 (by omega) (Nat.lt_of_not_ge hlt)
    exact hnostop (trajectory_reachesOne_consistent hn hreach).2.1

end CollatzMinimalCounterexample
