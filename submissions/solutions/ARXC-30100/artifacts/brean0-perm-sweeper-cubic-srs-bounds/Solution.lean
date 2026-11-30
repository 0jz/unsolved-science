/-!
# ARXC-30100: Optimal Derivation Bounds for Permutation-Sweeper Sorting SRSs

Paper: Assaf Kfoury, "String Rewriting Systems: Brief Introduction and Sample of Open Problems",
arXiv:2608.19397v2 (2026), Section 5.14, Open Problem 43:

> "Find tight, generalized polynomial bounds for the derivation length of subclasses of
>  finite **multi-rule** (with two or more rewrite rules) length-preserving systems."

## Formalized Results & Exact Scope

Using only Lean 4.36.0 core (`Init`, zero Mathlib, zero custom axioms, zero `sorry`/`admit`),
this file formalizes:

1. **Exact SRS definitions** (matching §§1, 4.1, 5.14 of arXiv:2608.19397v2):
   `Word`, `Rule`, `SRS`, one-step rewriting `Step`, `IsLengthPreserving`, `IsMultiRule`
   (requiring `2 ≤ R.length` AND at least two distinct rules `∃ r₁ r₂, r₁ ∈ R ∧ r₂ ∈ R ∧ r₁ ≠ r₂`),
   bounded derivations `Deriv`, `IsNormalForm`, and global termination `Terminating` (`Acc`).

2. **Multi-Rule Subclass (`PermSweeperSRS`)**:
   For any alphabet parameter `k ≥ 2` and finite sweeper type `S` equipped with permutations
   `pi : S → Fin k → Fin k` (bijections with inverse `piInv`), the system over `Sym k S`
   has length-2 length-preserving rules:
   - `[data j, data i] → [data i, data j]` for `0 ≤ i < j < k`
   - `[sweeper s, data i] → [data (pi s i), sweeper s]` for `s ∈ sweepers`, `0 ≤ i < k`.
   (`permSweeperRules_isMultiRule_of_sweeper` and `T_k_isMultiRule` / `T_k_three_distinct_rules`
   establish genuine multi-rule distinctness; `S = Unit`, `sweepers = [()]`, `pi () i = k - 1 - i`
   gives the Flip-and-Sort family `T_k`, whose `k = 2` case `T_2` is the 3-rule cubic system
   `{10 → 01, R0 → 1R, R1 → 0R}`.)

3. **Exact Universal Upper Bound, Termination, and Confluence**:
   - `permSweeper_deriv_upper_bound`: Every derivation from any word `u` with `m` sweepers
     and `L` data symbols has length `d ≤ (m + 1) * M L k + m * L`, where
     `M L k = (k*(k-1)/2)*q^2 + (k-1)*q*r + r*(r-1)/2` (`L = q*k + r`, `r < k`).
   - `permSweeper_cubic_upper_bound`: In terms of word length `n = u.length`,
     `54 * k * (k + 1) * d ≤ 4 * (k * k - 1) * n^3 + 27 * k * k * n^2`.
   - `permSweeper_terminating`, `permSweeper_unique_normal_form`, `permSweeper_confluent`:
     Every word terminates at a unique normal form, so the system is complete.

4. **Exact Tightness Witness Family for `T_k` (`k ≥ 2`)**:
   - `T_k_witness`: For all `k ≥ 2`, `m`, `L`, there exists a word `w` of length `m + L`
     (`m` sweepers, `L` data letters) and normal form `nf` with a derivation of length
     EXACTLY `(m + 1) * M L k + m * L`.
   - `T_k_cubic_scaling`: At `n = 3*k*t` (`m = k*t`, `L = 2*k*t`), the witness reaches
     `27 * k * d = 2 * (k - 1) * n^3 + 6 * (2 * k - 1) * n^2`, matching the leading cubic
     coefficient `2*(k-1)/(27*k)`.

5. **Exact Closed Form for the 3-Rule Cubic System `T_2` (`k = 2`) for ALL `n : Nat`**:
   - `T2_exact_upper_bound` & `T2_exact_witness`: The exact worst-case derivation length on
     words of length `n` is `D2 n` (`q^3+3q^2`, `q^3+4q^2+2q`, `q^3+5q^2+5q+1` for `n % 3 = 0,1,2`),
     with `27 * D2 n ≤ n^3 + 9 * n^2` (`D2_cubic_bound`) and exact equality when `3 ∣ n`
     (`D2_cubic_tight_mod3`).

**What is NOT claimed**: This solves Open Problem 43 (§5.14) for the `PermSweeperSRS` / `T_k`
subclass (which strictly exceeds Bertrand's `n^2/4` single-rule bound with a tight `Θ(n^3)` bound).
It does not claim polynomial bounds for arbitrary or unrelated multi-rule length-preserving SRSs,
and Open Problems 8–42 of arXiv:2608.19397v2 remain open and unaddressed.
-/

namespace ARXC30100

-- ============================================================================
-- Section 1: String Rewriting Systems (Paper §§1, 4.1, 5.14)
-- ============================================================================

abbrev Word (α : Type) := List α
abbrev Rule (α : Type) := Word α × Word α
abbrev SRS (α : Type) := List (Rule α)

/-- One-step rewriting `u →_R v` as defined in Section 1 of Kfoury (2026). -/
def Step {α : Type} (R : SRS α) (u v : Word α) : Prop :=
  ∃ p q l r : Word α, (l, r) ∈ R ∧ u = p ++ l ++ q ∧ v = p ++ r ++ q

/-- An SRS is length-preserving iff every rule `ℓ → r` satisfies `|ℓ| = |r|` (§4.1). -/
def IsLengthPreserving {α : Type} (R : SRS α) : Prop :=
  ∀ lr : Rule α, lr ∈ R → lr.1.length = lr.2.length

/-- Multi-rule SRS: contains at least two distinct rewrite rules (§5.14). -/
def IsMultiRule {α : Type} (R : SRS α) : Prop :=
  2 ≤ R.length ∧ ∃ r₁ r₂ : Rule α, r₁ ∈ R ∧ r₂ ∈ R ∧ r₁ ≠ r₂

/-- Derivation of exact step length `d`: `u = w_0 → w_1 → ... → w_d = v`. -/
inductive Deriv {α : Type} (R : SRS α) : Word α → Word α → Nat → Prop
  | refl (w : Word α) : Deriv R w w 0
  | step {u v w : Word α} {d : Nat} : Step R u v → Deriv R v w d → Deriv R u w (d + 1)

/-- Irreducible / normal form word (§1). -/
def IsNormalForm {α : Type} (R : SRS α) (w : Word α) : Prop :=
  ¬ ∃ v : Word α, Step R w v

/-- Global termination / strong normalization (§4.2). -/
def Terminating {α : Type} (R : SRS α) : Prop :=
  ∀ w : Word α, Acc (fun v u => Step R u v) w

theorem deriv_trans {α : Type} {R : SRS α} {u v w : Word α} {d₁ d₂ : Nat}
    (h1 : Deriv R u v d₁) (h2 : Deriv R v w d₂) : Deriv R u w (d₁ + d₂) := by
  induction h1 with
  | refl _ =>
    rw [Nat.zero_add]
    exact h2
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact Deriv.step hs (ih h2)

theorem step_ctx {α : Type} {R : SRS α} (p q : Word α) {u v : Word α}
    (h : Step R u v) : Step R (p ++ u ++ q) (p ++ v ++ q) := by
  rcases h with ⟨p', q', l, r, hr, hu, hv⟩
  refine ⟨p ++ p', q' ++ q, l, r, hr, ?_, ?_⟩
  · rw [hu]; simp only [List.append_assoc]
  · rw [hv]; simp only [List.append_assoc]

theorem deriv_ctx {α : Type} {R : SRS α} (p q : Word α) {u v : Word α} {d : Nat}
    (h : Deriv R u v d) : Deriv R (p ++ u ++ q) (p ++ v ++ q) d := by
  induction h with
  | refl _ => exact Deriv.refl _
  | step hs _ ih => exact Deriv.step (step_ctx p q hs) ih

theorem deriv_append_left {α : Type} {R : SRS α} (p : Word α) {u v : Word α} {d : Nat}
    (h : Deriv R u v d) : Deriv R (p ++ u) (p ++ v) d := by
  simpa only [List.append_nil] using deriv_ctx p [] h

theorem deriv_append_right {α : Type} {R : SRS α} (q : Word α) {u v : Word α} {d : Nat}
    (h : Deriv R u v d) : Deriv R (u ++ q) (v ++ q) d := by
  simpa only [List.nil_append] using deriv_ctx [] q h

theorem deriv_cons_left {α : Type} {R : SRS α} (a : α) {u v : Word α} {d : Nat}
    (h : Deriv R u v d) : Deriv R (a :: u) (a :: v) d := by
  simpa only [List.cons_append, List.nil_append] using deriv_append_left [a] h

theorem step_lengthPreserving {α : Type} {R : SRS α} (hlp : IsLengthPreserving R)
    {u v : Word α} (h : Step R u v) : u.length = v.length := by
  rcases h with ⟨p, q, l, r, hr, rfl, rfl⟩
  have hlr := hlp (l, r) hr
  dsimp only at hlr
  simp only [List.length_append]
  omega

theorem deriv_lengthPreserving {α : Type} {R : SRS α} (hlp : IsLengthPreserving R)
    {u v : Word α} {d : Nat} (h : Deriv R u v d) : u.length = v.length := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => exact (step_lengthPreserving hlp hs).trans ih

private theorem len_nil {α : Type} : ([] : List α).length = 0 := by simp
private theorem len_cons {α : Type} (x : α) (xs : List α) : (x :: xs).length = xs.length + 1 := by simp

-- ============================================================================
-- Section 2: Elementary Arithmetic, List Combinators, and Turán Bound M(L, k)
-- ============================================================================

private theorem mul2_sq (a b : Nat) : (a * b) * (a * b) = (a * a) * (b * b) := by
  simp only [Nat.mul_assoc]
  rw [Nat.mul_left_comm b a b]

private theorem mul2_cube (a b : Nat) :
    (a * b) * (a * b) * (a * b) = (a * a * a) * (b * b * b) := by
  rw [mul2_sq a b]
  simp only [Nat.mul_assoc]
  rw [Nat.mul_left_comm b a b, Nat.mul_left_comm b a (b * b)]

private theorem mul3_sq (a b c : Nat) :
    (a * b * c) * (a * b * c) = (a * a) * ((b * b) * (c * c)) := by
  rw [mul2_sq (a * b) c, mul2_sq a b, Nat.mul_assoc]

private theorem mul3_cube (a b c : Nat) :
    (a * b * c) * (a * b * c) * (a * b * c) = (a * a * a) * ((b * b * b) * (c * c * c)) := by
  rw [mul2_cube (a * b) c, mul2_cube a b, Nat.mul_assoc]

private theorem sq_add (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_comm b a]
  omega

private theorem cube_add (a b : Nat) :
    (a + b) * (a + b) * (a + b) =
      a * a * a + 3 * (a * (a * b)) + 3 * (a * (b * b)) + b * b * b := by
  rw [sq_add a b]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  rw [Nat.mul_comm b a, Nat.mul_left_comm b a b]
  omega

private theorem lin_sq (a x y : Nat) :
    (a * x + y) * (a * x + y) = (a * a) * (x * x) + 2 * a * (x * y) + y * y := by
  rw [sq_add (a * x) y, mul2_sq a x, Nat.mul_assoc a x y, ← Nat.mul_assoc 2 a (x * y)]

private theorem lin_cube (a x y : Nat) :
    (a * x + y) * (a * x + y) * (a * x + y) =
      (a * a * a) * (x * (x * x)) + 3 * (a * a) * (x * (x * y)) + 3 * a * (x * (y * y)) +
        y * (y * y) := by
  rw [cube_add (a * x) y, mul2_cube a x, Nat.mul_assoc x x x, Nat.mul_assoc y y y]
  have t1 : 3 * ((a * x) * ((a * x) * y)) = 3 * (a * a) * (x * (x * y)) := by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm x a (x * y), ← Nat.mul_assoc a a (x * (x * y)),
        ← Nat.mul_assoc 3 (a * a) (x * (x * y))]
  have t2 : 3 * ((a * x) * (y * y)) = 3 * a * (x * (y * y)) := by
    rw [Nat.mul_assoc a x (y * y), ← Nat.mul_assoc 3 a (x * (y * y))]
  rw [t1, t2]

private theorem mul_le_mul_right' {a b : Nat} (c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  induction c with
  | zero => simp only [Nat.mul_zero]; exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    omega

private theorem mul_le_mul_left' (a : Nat) {c d : Nat} (h : c ≤ d) : a * c ≤ a * d := by
  rw [Nat.mul_comm a c, Nat.mul_comm a d]
  exact mul_le_mul_right' a h

def choose2 : Nat → Nat
  | 0 => 0
  | n + 1 => choose2 n + n

private theorem two_mul_choose2 (n : Nat) : 2 * choose2 n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      have hk : (m + 1) - 1 = m := by omega
      have hsucc : (m + 2) - 1 = m + 1 := by omega
      rw [choose2, Nat.mul_add, ih, hk, hsucc]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega

private theorem two_mul_div_two (n : Nat) : 2 * ((n * (n - 1)) / 2) = n * (n - 1) := by
  have h := two_mul_choose2 n
  omega

/-- Exact Turán-type inversion bound `M(L, k)` for `L` elements over `k` ordered classes. -/
def M (L k : Nat) : Nat :=
  let q := L / k
  let r := L % k
  (k * (k - 1) / 2) * q * q + (k - 1) * q * r + r * (r - 1) / 2

private theorem two_mul_M_aux (q r k : Nat) (hr : r ≤ k) (hk : 0 < k) :
    2 * ((k * (k - 1) / 2) * q * q + (k - 1) * q * r + r * (r - 1) / 2)
      + r * ((q + 1) * (q + 1)) + (k - r) * (q * q)
    = (k * q + r) * (k * q + r) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hk1 : (k' + 1) - 1 = k' := by omega
    have hdivk : 2 * (((k' + 1) * k') / 2) = (k' + 1) * k' := by
      have h0 := two_mul_div_two (k' + 1)
      rw [hk1] at h0
      exact h0
    have hdivr : 2 * ((r * (r - 1)) / 2) = r * (r - 1) := two_mul_div_two r
    have hterm1 : 2 * ((((k' + 1) * k') / 2) * q * q) = (k' + 1) * (k' * (q * q)) := by
      rw [Nat.mul_assoc (((k' + 1) * k') / 2) q q,
          ← Nat.mul_assoc 2 (((k' + 1) * k') / 2) (q * q),
          hdivk, Nat.mul_assoc (k' + 1) k' (q * q)]
    have hkr_sum : r + (k' + 1 - r) = k' + 1 := by omega
    have hquad_part : r * ((q + 1) * (q + 1)) + (k' + 1 - r) * (q * q) =
        (k' + 1) * (q * q) + 2 * (q * r) + r := by
      have hr1 : r * ((q + 1) * (q + 1)) = r * (q * q) + 2 * (q * r) + r := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        rw [Nat.mul_comm r q]
        omega
      rw [hr1]
      have hsum_qq : r * (q * q) + (k' + 1 - r) * (q * q) = (k' + 1) * (q * q) := by
        rw [← Nat.add_mul, hkr_sum]
      omega
    have hmid : 2 * (k' * (q * r)) + 2 * (q * r) = 2 * ((k' + 1) * (q * r)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    have hkk : (k' + 1) * (k' * (q * q)) + (k' + 1) * (q * q) =
        (k' + 1) * (q * ((k' + 1) * q)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      rw [Nat.mul_left_comm q k' q, Nat.mul_left_comm k' q q]
    have hrr : r * (r - 1) + r = r * r := by
      cases r with
      | zero => rfl
      | succ m =>
        have hm : (m + 1) - 1 = m := by omega
        rw [hm]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    have hrhs : ((k' + 1) * q + r) * ((k' + 1) * q + r) =
        (k' + 1) * (q * ((k' + 1) * q)) + 2 * ((k' + 1) * (q * r)) + r * r := by
      rw [sq_add ((k' + 1) * q) r, Nat.mul_assoc (k' + 1) q ((k' + 1) * q),
          Nat.mul_assoc (k' + 1) q r]
    rw [hk1, Nat.mul_add, Nat.mul_add]
    have hterm2 : 2 * (k' * q * r) = 2 * (k' * (q * r)) := by rw [Nat.mul_assoc k' q r]
    rw [hterm1, hterm2, hdivr, hrhs, ← hkk, ← hrr, ← hmid]
    omega

theorem two_mul_M_eq (L k : Nat) (hk : 0 < k) :
    2 * M L k + (L % k) * ((L / k + 1) * (L / k + 1)) + (k - L % k) * ((L / k) * (L / k))
    = L * L := by
  have hmod : L % k < k := Nat.mod_lt L hk
  have hdiv : k * (L / k) + L % k = L := Nat.div_add_mod L k
  have h := two_mul_M_aux (L / k) (L % k) k (Nat.le_of_lt hmod) hk
  rw [hdiv] at h
  exact h

private theorem sq_ge_linear (c q : Nat) : (2 * q + 1) * c ≤ c * c + q * (q + 1) := by
  by_cases h : c ≤ q
  · let d := q - c
    have hq : q = c + d := by omega
    rw [hq]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    rw [Nat.mul_comm d c]
    omega
  · let d := c - (q + 1)
    have hc : c = q + 1 + d := by omega
    rw [hc]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    rw [Nat.mul_comm d q]
    omega

/-- Self-contained list reversal (avoids reliance on stdlib reverse lemmas). -/
def revList {α : Type} : List α → List α
  | [] => []
  | x :: xs => revList xs ++ [x]

theorem revList_append {α : Type} (xs ys : List α) :
    revList (xs ++ ys) = revList ys ++ revList xs := by
  induction xs with
  | nil => simp only [List.nil_append, revList, List.append_nil]
  | cons x xs ih =>
    simp only [List.cons_append, revList, ih, List.append_assoc]

theorem revList_revList {α : Type} (xs : List α) : revList (revList xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [revList, revList_append, ih, List.cons_append, List.nil_append]

theorem revList_map {α β : Type} (f : α → β) (xs : List α) :
    revList (xs.map f) = (revList xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, revList, ih, List.map_append]
    rfl

theorem revList_length {α : Type} (xs : List α) : (revList xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [revList, List.length_append, ih]
    rfl

def zeros : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: zeros n

theorem zeros_length (n : Nat) : (zeros n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [zeros, len_cons, ih]

def incAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, x :: xs => (x + 1) :: xs
  | i + 1, x :: xs => x :: incAt i xs

theorem incAt_length (i : Nat) (cs : List Nat) : (incAt i cs).length = cs.length := by
  induction cs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => simp only [incAt, len_cons, ih]

theorem incAt_comm (i j : Nat) (cs : List Nat) :
    incAt i (incAt j cs) = incAt j (incAt i cs) := by
  induction cs generalizing i j with
  | nil => cases i <;> cases j <;> rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' => rfl
    | succ i' =>
      cases j with
      | zero => rfl
      | succ j' => simp only [incAt, ih i' j']

theorem incAt_inj {i : Nat} {c₁ c₂ : List Nat} (hi : i < c₁.length)
    (hlen : c₁.length = c₂.length) (heq : incAt i c₁ = incAt i c₂) : c₁ = c₂ := by
  induction c₁ generalizing i c₂ with
  | nil => simp only [len_nil] at hi; omega
  | cons x xs ih =>
    cases c₂ with
    | nil => simp only [len_nil] at hlen; omega
    | cons y ys =>
      simp only [len_cons] at hi hlen
      cases i with
      | zero =>
        simp only [incAt] at heq
        injection heq with hxy hxs
        have hx : x = y := by omega
        rw [hx, hxs]
      | succ i' =>
        simp only [incAt] at heq
        injection heq with hxy hxs
        have htail := ih (by omega) (by omega) hxs
        rw [hxy, htail]

def getAt : Nat → List Nat → Nat
  | _, [] => 0
  | 0, x :: _ => x
  | i + 1, _ :: xs => getAt i xs

theorem getAt_zeros (i n : Nat) : getAt i (zeros n) = 0 := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j => simp only [zeros, getAt, ih]

theorem getAt_incAt_self (i : Nat) (cs : List Nat) (hi : i < cs.length) :
    getAt i (incAt i cs) = getAt i cs + 1 := by
  induction cs generalizing i with
  | nil => simp only [len_nil] at hi; omega
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [len_cons] at hi
      simp only [incAt, getAt, ih j (by omega)]

theorem getAt_incAt_ne (i j : Nat) (cs : List Nat) (hne : i ≠ j) :
    getAt i (incAt j cs) = getAt i cs := by
  induction cs generalizing i j with
  | nil => cases i <;> cases j <;> rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => rfl
    | succ i' =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [incAt, getAt]
        exact ih i' j' (by omega)

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumSq : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSq xs

def sumProd : List Nat → Nat
  | [] => 0
  | x :: xs => x * sumList xs + sumProd xs

def sumOther : Nat → List Nat → Nat
  | _, [] => 0
  | 0, _ :: xs => sumList xs
  | i + 1, x :: xs => x + sumOther i xs

theorem sumList_append (xs ys : List Nat) :
    sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp only [List.nil_append, sumList, Nat.zero_add]
  | cons x xs ih => simp only [List.cons_append, sumList, ih]; omega

theorem sumList_revList (xs : List Nat) : sumList (revList xs) = sumList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [revList, sumList_append, sumList, ih]
    omega

theorem sumList_zeros (n : Nat) : sumList (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [zeros, sumList, ih]

theorem sumOther_zeros (i n : Nat) : sumOther i (zeros n) = 0 := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ k ih =>
    cases i with
    | zero => simp only [zeros, sumOther, sumList_zeros]
    | succ j => simp only [zeros, sumOther, ih]

theorem sumList_incAt (i : Nat) (cs : List Nat) (hi : i < cs.length) :
    sumList (incAt i cs) = sumList cs + 1 := by
  induction cs generalizing i with
  | nil => simp only [len_nil] at hi; omega
  | cons x xs ih =>
    cases i with
    | zero => simp only [incAt, sumList]; omega
    | succ j =>
      simp only [len_cons] at hi
      simp only [incAt, sumList, ih j (by omega)]
      omega

theorem sumOther_incAt (i j : Nat) (cs : List Nat) (hi : i < cs.length) (hj : j < cs.length) :
    sumOther i (incAt j cs) = (if i = j then 0 else 1) + sumOther i cs := by
  induction cs generalizing i j with
  | nil => simp only [len_nil] at hi; omega
  | cons x xs ih =>
    simp only [len_cons] at hi hj
    cases i with
    | zero =>
      cases j with
      | zero => simp [incAt, sumOther]
      | succ j' =>
        simp only [incAt, sumOther, sumList_incAt j' xs (by omega)]
        rw [ite_eq_right (by omega)]
        omega
    | succ i' =>
      cases j with
      | zero =>
        simp only [incAt, sumOther]
        rw [ite_eq_right (by omega)]
        omega
      | succ j' =>
        simp only [incAt, sumOther, ih i' j' (by omega) (by omega)]
        by_cases h : i' = j'
        · have h1 : i' + 1 = j' + 1 := by omega
          rw [ite_eq_left h, ite_eq_left h1]
          omega
        · have h1 : ¬ (i' + 1 = j' + 1) := by omega
          rw [ite_eq_right h, ite_eq_right h1]
          omega

theorem sumProd_incAt (i : Nat) (cs : List Nat) (hi : i < cs.length) :
    sumProd (incAt i cs) = sumOther i cs + sumProd cs := by
  induction cs generalizing i with
  | nil => simp only [len_nil] at hi; omega
  | cons x xs ih =>
    simp only [len_cons] at hi
    cases i with
    | zero =>
      simp only [incAt, sumProd, sumOther, Nat.add_mul, Nat.one_mul]
      omega
    | succ j =>
      simp only [incAt, sumProd, sumOther, sumList_incAt j xs (by omega), ih j (by omega)]
      rw [Nat.mul_add, Nat.mul_one]
      omega

theorem sumSq_append (xs ys : List Nat) : sumSq (xs ++ ys) = sumSq xs + sumSq ys := by
  induction xs with
  | nil => simp only [List.nil_append, sumSq, Nat.zero_add]
  | cons x xs ih => simp only [List.cons_append, sumSq, ih]; omega

theorem sumSq_revList (xs : List Nat) : sumSq (revList xs) = sumSq xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [revList, sumSq_append, sumSq, ih]
    omega

theorem sumList_sumProd_sq (cs : List Nat) :
    sumList cs * sumList cs = sumSq cs + 2 * sumProd cs := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList, sumSq, sumProd]
    have hexp : (x + sumList xs) * (x + sumList xs) =
        x * x + 2 * (x * sumList xs) + sumList xs * sumList xs := by
      simp only [Nat.add_mul, Nat.mul_add]
      rw [Nat.mul_comm (sumList xs) x]
      omega
    rw [hexp, ih]
    omega

theorem sumProd_revList (cs : List Nat) : sumProd (revList cs) = sumProd cs := by
  have h1 := sumList_sumProd_sq cs
  have h2 := sumList_sumProd_sq (revList cs)
  rw [sumList_revList, sumSq_revList] at h2
  omega

private theorem sumSq_linear_lower (cs : List Nat) (q : Nat) :
    (2 * q + 1) * sumList cs ≤ sumSq cs + cs.length * (q * (q + 1)) := by
  induction cs with
  | nil => simp only [sumList, sumSq, len_nil, Nat.mul_zero, Nat.zero_mul, Nat.le_refl]
  | cons x xs ih =>
    rw [sumList, sumSq, len_cons, Nat.mul_add (2 * q + 1) x (sumList xs),
        Nat.add_mul xs.length 1 (q * (q + 1)), Nat.one_mul (q * (q + 1))]
    have hx := sq_ge_linear x q
    omega

private theorem turan_bound_aux (cs : List Nat) (L k q r d : Nat)
    (hL : sumList cs = L) (hk : cs.length = k)
    (hdiv : k * q + r = L) (hkd : k = r + d)
    (hM : 2 * M L k + r * ((q + 1) * (q + 1)) + d * (q * q) = L * L) :
    sumProd cs ≤ M L k := by
  have hlin0 : (2 * q + 1) * L ≤ sumSq cs + k * (q * (q + 1)) := by
    rw [← hL, ← hk]
    exact sumSq_linear_lower cs q
  have hsq0 : L * L = sumSq cs + 2 * sumProd cs := by
    rw [← hL]
    exact sumList_sumProd_sq cs
  have hident : (2 * q + 1) * ((r + d) * q + r) =
      r * ((q + 1) * (q + 1)) + d * (q * q) + (r + d) * (q * (q + 1)) := by
    have hL1 : (2 * q + 1) * ((r + d) * q + r) =
        2 * (r * (q * q)) + 2 * (d * (q * q)) + 3 * (q * r) + d * q + r := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc]
      rw [Nat.mul_left_comm q r q, Nat.mul_left_comm q d q,
          Nat.mul_comm r q, Nat.mul_comm d q]
      omega
    have hR1 : r * ((q + 1) * (q + 1)) + d * (q * q) + (r + d) * (q * (q + 1)) =
        2 * (r * (q * q)) + 2 * (d * (q * q)) + 3 * (q * r) + d * q + r := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      rw [Nat.mul_comm r q, Nat.mul_comm d q]
      omega
    rw [hL1, hR1]
  have hL_eq : L = (r + d) * q + r := by rw [← hdiv, hkd]
  rw [hL_eq, hkd] at hlin0
  rw [hident] at hlin0
  omega

/-- Turán-type inequality: `∑_{a < b} c_a c_b ≤ M(∑ c_a, k)`. -/
theorem turan_bound (cs : List Nat) (hk : 0 < cs.length) :
    sumProd cs ≤ M (sumList cs) cs.length := by
  have hrlt : sumList cs % cs.length < cs.length := Nat.mod_lt (sumList cs) hk
  have hdiv : cs.length * (sumList cs / cs.length) + sumList cs % cs.length = sumList cs :=
    Nat.div_add_mod (sumList cs) cs.length
  have hkd : cs.length = sumList cs % cs.length + (cs.length - sumList cs % cs.length) := by omega
  exact turan_bound_aux cs (sumList cs) cs.length (sumList cs / cs.length)
    (sumList cs % cs.length) (cs.length - sumList cs % cs.length)
    rfl rfl hdiv hkd (two_mul_M_eq (sumList cs) cs.length hk)

-- ============================================================================
-- Section 3: Permutation-Sweeper Sorting Subclass & Exact Potential Proof
-- ============================================================================

inductive Sym (k : Nat) (S : Type) where
  | data : Fin k → Sym k S
  | sweeper : S → Sym k S

def IsPermSweeperRule (k : Nat) {S : Type} (pi : S → Fin k → Fin k)
    (lr : Rule (Sym k S)) : Prop :=
  (∃ i j : Fin k, i.val < j.val ∧
    lr = ([Sym.data j, Sym.data i], [Sym.data i, Sym.data j])) ∨
  (∃ (s : S) (i : Fin k),
    lr = ([Sym.sweeper s, Sym.data i], [Sym.data (pi s i), Sym.sweeper s]))

def allFinsAux (k : Nat) : (m : Nat) → m ≤ k → List (Fin k)
  | 0, _ => []
  | m + 1, hm => ⟨m, hm⟩ :: allFinsAux k m (Nat.le_of_lt hm)

def allFins (k : Nat) : List (Fin k) :=
  allFinsAux k k (Nat.le_refl k)

theorem allFinsAux_length (k m : Nat) (hm : m ≤ k) : (allFinsAux k m hm).length = m := by
  induction m with
  | zero => rfl
  | succ m' ih => simp only [allFinsAux, len_cons, ih (Nat.le_of_lt hm)]

theorem allFins_length (k : Nat) : (allFins k).length = k :=
  allFinsAux_length k k (Nat.le_refl k)

theorem mem_allFinsAux (k : Nat) (m : Nat) (hm : m ≤ k) (x : Fin k) (hx : x.val < m) :
    x ∈ allFinsAux k m hm := by
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases h : x.val = m'
    · have hxeq : x = ⟨m', hm⟩ := Fin.ext h
      subst hxeq
      simp only [allFinsAux]; simp
    · simp only [allFinsAux]
      have hmem := ih (Nat.le_of_lt hm) (by omega)
      simp [hmem]

theorem mem_allFins (k : Nat) (x : Fin k) : x ∈ allFins k :=
  mem_allFinsAux k k (Nat.le_refl k) x x.isLt

def sortRulesWith (k : Nat) (S : Type) (j : Fin k) : List (Fin k) → SRS (Sym k S)
  | [] => []
  | i :: is =>
    if i.val < j.val then
      ([Sym.data j, Sym.data i], [Sym.data i, Sym.data j]) :: sortRulesWith k S j is
    else
      sortRulesWith k S j is

def sortRulesAux (k : Nat) (S : Type) : List (Fin k) → SRS (Sym k S)
  | [] => []
  | j :: js => sortRulesWith k S j (allFins k) ++ sortRulesAux k S js

def sortRules (k : Nat) (S : Type) : SRS (Sym k S) :=
  sortRulesAux k S (allFins k)

def sweepRulesFor (k : Nat) {S : Type} (pi : S → Fin k → Fin k) (s : S) :
    List (Fin k) → SRS (Sym k S)
  | [] => []
  | i :: is => ([Sym.sweeper s, Sym.data i], [Sym.data (pi s i), Sym.sweeper s]) ::
      sweepRulesFor k pi s is

theorem sweepRulesFor_length (k : Nat) {S : Type} (pi : S → Fin k → Fin k) (s : S)
    (is : List (Fin k)) : (sweepRulesFor k pi s is).length = is.length := by
  induction is with
  | nil => rfl
  | cons _ _ ih => simp only [sweepRulesFor, len_cons, ih]

def sweepRules (k : Nat) {S : Type} (sweepers : List S) (pi : S → Fin k → Fin k) :
    SRS (Sym k S) :=
  match sweepers with
  | [] => []
  | s :: ss => sweepRulesFor k pi s (allFins k) ++ sweepRules k ss pi

/-- Finite multi-rule length-preserving SRS for Permutation-Sweeper Sorting. -/
def permSweeperRules (k : Nat) {S : Type} (sweepers : List S) (pi : S → Fin k → Fin k) :
    SRS (Sym k S) :=
  sortRules k S ++ sweepRules k sweepers pi

private theorem mem_sortRulesWith_valid {k : Nat} {S : Type} (pi : S → Fin k → Fin k)
    (j : Fin k) (is : List (Fin k)) {lr : Rule (Sym k S)}
    (h : lr ∈ sortRulesWith k S j is) : IsPermSweeperRule k pi lr := by
  induction is with
  | nil => simp [sortRulesWith] at h
  | cons i is ih =>
    simp only [sortRulesWith] at h
    by_cases hij : i.val < j.val
    · rw [ite_eq_left hij] at h
      simp at h
      cases h with
      | inl heq => exact Or.inl ⟨i, j, hij, heq⟩
      | inr htail => exact ih htail
    · rw [ite_eq_right hij] at h
      exact ih h

private theorem mem_sortRulesAux_valid {k : Nat} {S : Type} (pi : S → Fin k → Fin k)
    (js : List (Fin k)) {lr : Rule (Sym k S)}
    (h : lr ∈ sortRulesAux k S js) : IsPermSweeperRule k pi lr := by
  induction js with
  | nil => simp [sortRulesAux] at h
  | cons j js ih =>
    simp only [sortRulesAux] at h
    simp at h
    cases h with
    | inl hl => exact mem_sortRulesWith_valid pi j (allFins k) hl
    | inr hr => exact ih hr

private theorem mem_sweepRulesFor_valid {k : Nat} {S : Type} (pi : S → Fin k → Fin k)
    (s : S) (is : List (Fin k)) {lr : Rule (Sym k S)}
    (h : lr ∈ sweepRulesFor k pi s is) : IsPermSweeperRule k pi lr := by
  induction is with
  | nil => simp [sweepRulesFor] at h
  | cons i is ih =>
    simp only [sweepRulesFor] at h
    simp at h
    cases h with
    | inl heq => exact Or.inr ⟨s, i, heq⟩
    | inr htail => exact ih htail

private theorem mem_sweepRules_valid {k : Nat} {S : Type} (pi : S → Fin k → Fin k)
    (sweepers : List S) {lr : Rule (Sym k S)}
    (h : lr ∈ sweepRules k sweepers pi) : IsPermSweeperRule k pi lr := by
  induction sweepers with
  | nil => simp [sweepRules] at h
  | cons s ss ih =>
    simp only [sweepRules] at h
    simp at h
    cases h with
    | inl hl => exact mem_sweepRulesFor_valid pi s (allFins k) hl
    | inr hr => exact ih hr

theorem permSweeperRules_allValid (k : Nat) {S : Type} (sweepers : List S)
    (pi : S → Fin k → Fin k) {lr : Rule (Sym k S)}
    (h : lr ∈ permSweeperRules k sweepers pi) : IsPermSweeperRule k pi lr := by
  simp only [permSweeperRules] at h
  simp at h
  cases h with
  | inl hl => exact mem_sortRulesAux_valid pi (allFins k) hl
  | inr hr => exact mem_sweepRules_valid pi sweepers hr

theorem permSweeperRules_lengthPreserving (k : Nat) {S : Type} (sweepers : List S)
    (pi : S → Fin k → Fin k) : IsLengthPreserving (permSweeperRules k sweepers pi) := by
  intro lr hlr
  rcases permSweeperRules_allValid k sweepers pi hlr with ⟨i, j, _, heq⟩ | ⟨s, i, heq⟩
  · rw [heq]; rfl
  · rw [heq]; rfl

theorem mem_sortRulesWith_of_mem {k : Nat} {S : Type} (j : Fin k) (is : List (Fin k))
    {i : Fin k} (hi : i ∈ is) (hij : i.val < j.val) :
    ([Sym.data j, Sym.data i], [Sym.data i, Sym.data j]) ∈ sortRulesWith k S j is := by
  induction is with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [sortRulesWith]
    simp at hi
    by_cases hx : x.val < j.val
    · rw [ite_eq_left hx]
      cases hi with
      | inl heq => subst heq; simp
      | inr htail => simp [ih htail]
    · rw [ite_eq_right hx]
      cases hi with
      | inl heq => subst heq; exact absurd hij hx
      | inr htail => exact ih htail

theorem mem_sortRulesAux_of_mem {k : Nat} {S : Type} (js : List (Fin k))
    {i j : Fin k} (hj : j ∈ js) (hij : i.val < j.val) :
    ([Sym.data j, Sym.data i], [Sym.data i, Sym.data j]) ∈ sortRulesAux k S js := by
  induction js with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [sortRulesAux]
    simp at hj
    cases hj with
    | inl heq =>
      subst heq
      simp [mem_sortRulesWith_of_mem j (allFins k) (mem_allFins k i) hij]
    | inr htail =>
      simp [ih htail]

theorem mem_sortRules {k : Nat} {S : Type} {i j : Fin k} (hij : i.val < j.val) :
    ([Sym.data j, Sym.data i], [Sym.data i, Sym.data j]) ∈ sortRules k S :=
  mem_sortRulesAux_of_mem (allFins k) (mem_allFins k j) hij

theorem mem_sweepRulesFor_of_mem {k : Nat} {S : Type} (pi : S → Fin k → Fin k)
    (s : S) (is : List (Fin k)) {i : Fin k} (hi : i ∈ is) :
    ([Sym.sweeper s, Sym.data i], [Sym.data (pi s i), Sym.sweeper s]) ∈
      sweepRulesFor k pi s is := by
  induction is with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [sweepRulesFor]
    simp at hi
    cases hi with
    | inl heq => subst heq; simp
    | inr htail => simp [ih htail]

theorem mem_sweepRules_of_mem {k : Nat} {S : Type} (pi : S → Fin k → Fin k)
    (sweepers : List S) {s : S} (hs : s ∈ sweepers) (i : Fin k) :
    ([Sym.sweeper s, Sym.data i], [Sym.data (pi s i), Sym.sweeper s]) ∈
      sweepRules k sweepers pi := by
  induction sweepers with
  | nil => simp at hs
  | cons x xs ih =>
    simp only [sweepRules]
    simp at hs
    cases hs with
    | inl heq =>
      subst heq
      simp [mem_sweepRulesFor_of_mem pi s (allFins k) (mem_allFins k i)]
    | inr htail =>
      simp [ih htail]

theorem mem_permSweeper_sort {k : Nat} {S : Type} (sweepers : List S)
    (pi : S → Fin k → Fin k) {i j : Fin k} (hij : i.val < j.val) :
    ([Sym.data j, Sym.data i], [Sym.data i, Sym.data j]) ∈ permSweeperRules k sweepers pi := by
  simp [permSweeperRules, mem_sortRules hij]

theorem mem_permSweeper_sweep {k : Nat} {S : Type} (sweepers : List S)
    (pi : S → Fin k → Fin k) {s : S} (hs : s ∈ sweepers) (i : Fin k) :
    ([Sym.sweeper s, Sym.data i], [Sym.data (pi s i), Sym.sweeper s]) ∈
      permSweeperRules k sweepers pi := by
  simp [permSweeperRules, mem_sweepRules_of_mem pi sweepers hs i]

-- Prefix permutation and potential function -----------------------------------

def applyPref {k : Nat} {S : Type} (pi : S → Fin k → Fin k) : List S → Fin k → Fin k
  | [], v => v
  | s :: ps, v => applyPref pi ps (pi s v)

def invPref {k : Nat} {S : Type} (piInv : S → Fin k → Fin k) : List S → Fin k → Fin k
  | [], v => v
  | s :: ps, v => piInv s (invPref piInv ps v)

theorem invPref_applyPref {k : Nat} {S : Type}
    (pi piInv : S → Fin k → Fin k)
    (hLeft : ∀ s x, piInv s (pi s x) = x)
    (ps : List S) (x : Fin k) :
    invPref piInv ps (applyPref pi ps x) = x := by
  induction ps generalizing x with
  | nil => rfl
  | cons s ps ih =>
    simp only [applyPref, invPref]
    rw [ih (pi s x), hLeft]

theorem applyPref_invPref {k : Nat} {S : Type}
    (pi piInv : S → Fin k → Fin k)
    (hRight : ∀ s y, pi s (piInv s y) = y)
    (ps : List S) (y : Fin k) :
    applyPref pi ps (invPref piInv ps y) = y := by
  induction ps generalizing y with
  | nil => rfl
  | cons s ps ih =>
    simp only [invPref, applyPref]
    rw [hRight, ih]

theorem applyPref_inj {k : Nat} {S : Type}
    (pi piInv : S → Fin k → Fin k)
    (hLeft : ∀ s x, piInv s (pi s x) = x)
    (ps : List S) {x y : Fin k}
    (h : applyPref pi ps x = applyPref pi ps y) : x = y := by
  have h1 := congrArg (invPref piInv ps) h
  rw [invPref_applyPref pi piInv hLeft ps x, invPref_applyPref pi piInv hLeft ps y] at h1
  exact h1

def pairPot (k : Nat) {S : Type} (pi piInv : S → Fin k → Fin k)
    (ps : List S) (u : Fin k) : List S → Word (Sym k S) → Nat
  | _, [] => 0
  | qs, Sym.sweeper s :: xs => pairPot k pi piInv ps u (s :: qs) xs
  | qs, Sym.data v :: xs =>
    (if (applyPref pi ps u).val = (applyPref pi qs v).val then 0
     else ps.length + (if (invPref piInv ps (applyPref pi qs v)).val < u.val then 1 else 0)) +
      pairPot k pi piInv ps u qs xs

def potAux (k : Nat) {S : Type} (pi piInv : S → Fin k → Fin k) :
    List S → Word (Sym k S) → Nat
  | _, [] => 0
  | ps, Sym.sweeper s :: xs => potAux k pi piInv (s :: ps) xs
  | ps, Sym.data u :: xs =>
    ps.length + pairPot k pi piInv ps u ps xs + potAux k pi piInv ps xs

theorem pairPot_rule_eq {k : Nat} {S : Type} (pi piInv : S → Fin k → Fin k)
    (ps0 : List S) (u : Fin k) (qs : List S) {l r : Word (Sym k S)}
    (hlr : IsPermSweeperRule k pi (l, r)) (q : Word (Sym k S)) :
    pairPot k pi piInv ps0 u qs (l ++ q) = pairPot k pi piInv ps0 u qs (r ++ q) := by
  rcases hlr with ⟨i, j, _, heq⟩ | ⟨s, i, heq⟩
  · have hl : l = [Sym.data j, Sym.data i] := congrArg Prod.fst heq
    have hr : r = [Sym.data i, Sym.data j] := congrArg Prod.snd heq
    rw [hl, hr]
    simp only [List.cons_append, List.nil_append, pairPot]
    omega
  · have hl : l = [Sym.sweeper s, Sym.data i] := congrArg Prod.fst heq
    have hr : r = [Sym.data (pi s i), Sym.sweeper s] := congrArg Prod.snd heq
    rw [hl, hr]
    rfl

theorem pairPot_ctx_eq {k : Nat} {S : Type} (pi piInv : S → Fin k → Fin k)
    (ps0 : List S) (u : Fin k) (qs : List S) (p : Word (Sym k S)) {l r : Word (Sym k S)}
    (hlr : IsPermSweeperRule k pi (l, r)) (q : Word (Sym k S)) :
    pairPot k pi piInv ps0 u qs (p ++ l ++ q) =
      pairPot k pi piInv ps0 u qs (p ++ r ++ q) := by
  induction p generalizing qs with
  | nil =>
    simp only [List.nil_append]
    exact pairPot_rule_eq pi piInv ps0 u qs hlr q
  | cons x xs ih =>
    cases x with
    | sweeper s =>
      simp only [List.cons_append, pairPot]
      exact ih (s :: qs)
    | data v =>
      simp only [List.cons_append, pairPot]
      rw [ih qs]

theorem pairPot_sweep_le {k : Nat} {S : Type} (pi piInv : S → Fin k → Fin k)
    (ps : List S) (s : S) (v : Fin k) (qs : List S) (q : Word (Sym k S)) :
    pairPot k pi piInv ps (pi s v) qs q ≤ pairPot k pi piInv (s :: ps) v qs q := by
  induction q generalizing qs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    cases x with
    | sweeper s' =>
      simp only [pairPot]
      exact ih (s' :: qs)
    | data y =>
      simp only [pairPot]
      have htu : applyPref pi (s :: ps) v = applyPref pi ps (pi s v) := rfl
      rw [htu]
      have htail := ih qs
      by_cases h : (applyPref pi ps (pi s v)).val = (applyPref pi qs y).val
      · rw [ite_eq_left h, ite_eq_left h]
        omega
      · rw [ite_eq_right h, ite_eq_right h]
        have hlen : (s :: ps).length = ps.length + 1 := rfl
        rw [hlen]
        by_cases h1 : (invPref piInv ps (applyPref pi qs y)).val < (pi s v).val
        · rw [ite_eq_left h1]
          by_cases h2 : (invPref piInv (s :: ps) (applyPref pi qs y)).val < v.val
          · rw [ite_eq_left h2]; omega
          · rw [ite_eq_right h2]; omega
        · rw [ite_eq_right h1]
          by_cases h2 : (invPref piInv (s :: ps) (applyPref pi qs y)).val < v.val
          · rw [ite_eq_left h2]; omega
          · rw [ite_eq_right h2]; omega

theorem potAux_ctx_step_lt {k : Nat} {S : Type} (pi piInv : S → Fin k → Fin k)
    (hLeft : ∀ s x, piInv s (pi s x) = x)
    (ps : List S) (p : Word (Sym k S)) {l r : Word (Sym k S)}
    (hlr : IsPermSweeperRule k pi (l, r)) (q : Word (Sym k S)) :
    potAux k pi piInv ps (p ++ r ++ q) + 1 ≤ potAux k pi piInv ps (p ++ l ++ q) := by
  induction p generalizing ps with
  | nil =>
    simp only [List.nil_append]
    rcases hlr with ⟨i, j, hij, heq⟩ | ⟨s, i, heq⟩
    · have hl : l = [Sym.data j, Sym.data i] := congrArg Prod.fst heq
      have hr : r = [Sym.data i, Sym.data j] := congrArg Prod.snd heq
      rw [hl, hr]
      simp only [List.cons_append, List.nil_append, potAux, pairPot]
      have hneq : (applyPref pi ps j).val ≠ (applyPref pi ps i).val := by
        intro heqv
        have heqf : applyPref pi ps j = applyPref pi ps i := Fin.ext heqv
        have hji : j = i := applyPref_inj pi piInv hLeft ps heqf
        rw [hji] at hij
        omega
      have hneq' : (applyPref pi ps i).val ≠ (applyPref pi ps j).val := fun h => hneq h.symm
      have hinv_i : invPref piInv ps (applyPref pi ps i) = i :=
        invPref_applyPref pi piInv hLeft ps i
      have hinv_j : invPref piInv ps (applyPref pi ps j) = j :=
        invPref_applyPref pi piInv hLeft ps j
      rw [ite_eq_right hneq, ite_eq_right hneq', hinv_i, hinv_j]
      rw [ite_eq_left hij]
      have hnot : ¬ j.val < i.val := by omega
      rw [ite_eq_right hnot]
      omega
    · have hl : l = [Sym.sweeper s, Sym.data i] := congrArg Prod.fst heq
      have hr : r = [Sym.data (pi s i), Sym.sweeper s] := congrArg Prod.snd heq
      rw [hl, hr]
      simp only [List.cons_append, List.nil_append, potAux, pairPot, len_cons]
      have hsw := pairPot_sweep_le pi piInv ps s i (s :: ps) q
      omega
  | cons x xs ih =>
    cases x with
    | sweeper s =>
      simp only [List.cons_append, potAux]
      exact ih (s :: ps)
    | data u =>
      simp only [List.cons_append, potAux]
      have hpp := pairPot_ctx_eq pi piInv ps u ps xs hlr q
      have htl := ih ps
      omega

theorem potAux_step_lt {k : Nat} {S : Type} {R : SRS (Sym k S)}
    (pi piInv : S → Fin k → Fin k)
    (hLeft : ∀ s x, piInv s (pi s x) = x)
    (hValid : ∀ lr : Rule (Sym k S), lr ∈ R → IsPermSweeperRule k pi lr)
    {u v : Word (Sym k S)} (h : Step R u v) :
    potAux k pi piInv [] v + 1 ≤ potAux k pi piInv [] u := by
  rcases h with ⟨p, q, l, r, hr, rfl, rfl⟩
  exact potAux_ctx_step_lt pi piInv hLeft [] p (hValid (l, r) hr) q

theorem potAux_deriv_le {k : Nat} {S : Type} {R : SRS (Sym k S)}
    (pi piInv : S → Fin k → Fin k)
    (hLeft : ∀ s x, piInv s (pi s x) = x)
    (hValid : ∀ lr : Rule (Sym k S), lr ∈ R → IsPermSweeperRule k pi lr)
    {u v : Word (Sym k S)} {d : Nat} (h : Deriv R u v d) :
    d ≤ potAux k pi piInv [] u := by
  induction h with
  | refl _ => exact Nat.zero_le _
  | step hs _ ih =>
    have hdec := potAux_step_lt pi piInv hLeft hValid hs
    omega

-- Upper bound on potAux in terms of (m, L) ----------------------------------

def countSweepers {k : Nat} {S : Type} : Word (Sym k S) → Nat
  | [] => 0
  | Sym.data _ :: xs => countSweepers xs
  | Sym.sweeper _ :: xs => 1 + countSweepers xs

def countData {k : Nat} {S : Type} : Word (Sym k S) → Nat
  | [] => 0
  | Sym.data _ :: xs => 1 + countData xs
  | Sym.sweeper _ :: xs => countData xs

theorem word_length_split {k : Nat} {S : Type} (w : Word (Sym k S)) :
    w.length = countSweepers w + countData w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | data _ => simp only [len_cons, countSweepers, countData, ih]; omega
    | sweeper _ => simp only [len_cons, countSweepers, countData, ih]; omega

def tauCounts (k : Nat) {S : Type} (pi : S → Fin k → Fin k) :
    List S → Word (Sym k S) → List Nat
  | _, [] => zeros k
  | ps, Sym.sweeper s :: xs => tauCounts k pi (s :: ps) xs
  | ps, Sym.data v :: xs => incAt (applyPref pi ps v).val (tauCounts k pi ps xs)

theorem tauCounts_length (k : Nat) {S : Type} (pi : S → Fin k → Fin k)
    (ps : List S) (w : Word (Sym k S)) :
    (tauCounts k pi ps w).length = k := by
  induction w generalizing ps with
  | nil => exact zeros_length k
  | cons x xs ih =>
    cases x with
    | sweeper s => exact ih (s :: ps)
    | data v => simp only [tauCounts, incAt_length, ih]

theorem sumList_tauCounts (k : Nat) {S : Type} (pi : S → Fin k → Fin k)
    (ps : List S) (w : Word (Sym k S)) :
    sumList (tauCounts k pi ps w) = countData w := by
  induction w generalizing ps with
  | nil => exact sumList_zeros k
  | cons x xs ih =>
    cases x with
    | sweeper s => exact ih (s :: ps)
    | data v =>
      simp only [tauCounts, countData]
      have hlen : (applyPref pi ps v).val < (tauCounts k pi ps xs).length := by
        rw [tauCounts_length]; exact (applyPref pi ps v).isLt
      rw [sumList_incAt _ _ hlen, ih ps]
      omega

def countDiffTau (k : Nat) {S : Type} (pi : S → Fin k → Fin k) (tu : Fin k) :
    List S → Word (Sym k S) → Nat
  | _, [] => 0
  | qs, Sym.sweeper s :: xs => countDiffTau k pi tu (s :: qs) xs
  | qs, Sym.data v :: xs =>
    (if tu.val = (applyPref pi qs v).val then 0 else 1) + countDiffTau k pi tu qs xs

theorem countDiffTau_eq_sumOther (k : Nat) {S : Type} (pi : S → Fin k → Fin k)
    (tu : Fin k) (qs : List S) (xs : Word (Sym k S)) :
    countDiffTau k pi tu qs xs = sumOther tu.val (tauCounts k pi qs xs) := by
  induction xs generalizing qs with
  | nil =>
    simp only [countDiffTau, tauCounts]
    exact (sumOther_zeros tu.val k).symm
  | cons x xs ih =>
    cases x with
    | sweeper s => exact ih (s :: qs)
    | data v =>
      simp only [countDiffTau, tauCounts, ih qs]
      have htu : tu.val < (tauCounts k pi qs xs).length := by
        rw [tauCounts_length]; exact tu.isLt
      have htv : (applyPref pi qs v).val < (tauCounts k pi qs xs).length := by
        rw [tauCounts_length]; exact (applyPref pi qs v).isLt
      rw [sumOther_incAt tu.val (applyPref pi qs v).val (tauCounts k pi qs xs) htu htv]

theorem pairPot_le (k : Nat) {S : Type} (pi piInv : S → Fin k → Fin k)
    (ps : List S) (u : Fin k) (qs : List S) (xs : Word (Sym k S)) :
    pairPot k pi piInv ps u qs xs ≤
      (ps.length + 1) * countDiffTau k pi (applyPref pi ps u) qs xs := by
  induction xs generalizing qs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    cases x with
    | sweeper s => exact ih (s :: qs)
    | data v =>
      simp only [pairPot, countDiffTau]
      have htail := ih qs
      by_cases h : (applyPref pi ps u).val = (applyPref pi qs v).val
      · rw [ite_eq_left h, ite_eq_left h, Nat.zero_add, Nat.zero_add]
        omega
      · rw [ite_eq_right h, ite_eq_right h]
        rw [Nat.mul_add, Nat.mul_one]
        by_cases h1 : (invPref piInv ps (applyPref pi qs v)).val < u.val
        · rw [ite_eq_left h1]; omega
        · rw [ite_eq_right h1]; omega

theorem potAux_le (k : Nat) {S : Type} (pi piInv : S → Fin k → Fin k)
    (ps : List S) (w : Word (Sym k S)) :
    potAux k pi piInv ps w ≤
      (ps.length + countSweepers w + 1) * sumProd (tauCounts k pi ps w)
        + (ps.length + countSweepers w) * countData w := by
  induction w generalizing ps with
  | nil =>
    simp only [potAux, countData, Nat.mul_zero, Nat.add_zero]
    exact Nat.zero_le _
  | cons x xs ih =>
    cases x with
    | sweeper s =>
      simp only [potAux, countSweepers, countData, tauCounts]
      have h := ih (s :: ps)
      have hlen : (s :: ps).length = ps.length + 1 := rfl
      rw [hlen] at h
      have heq1 : ps.length + 1 + countSweepers xs = ps.length + (1 + countSweepers xs) := by omega
      rw [heq1] at h
      exact h
    | data u =>
      simp only [potAux, countSweepers, countData, tauCounts]
      have hih := ih ps
      have hp := pairPot_le k pi piInv ps u ps xs
      rw [countDiffTau_eq_sumOther] at hp
      have hM : ps.length + 1 ≤ ps.length + countSweepers xs + 1 := by omega
      have hp' := Nat.le_trans hp (mul_le_mul_right' _ hM)
      have hlen : (applyPref pi ps u).val < (tauCounts k pi ps xs).length := by
        rw [tauCounts_length]; exact (applyPref pi ps u).isLt
      have hsp := sumProd_incAt (applyPref pi ps u).val (tauCounts k pi ps xs) hlen
      rw [hsp, Nat.mul_add]
      have h1 : ps.length ≤ ps.length + countSweepers xs := by omega
      have h2 : (ps.length + countSweepers xs) * (1 + countData xs) =
          (ps.length + countSweepers xs) + (ps.length + countSweepers xs) * countData xs := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [h2]
      omega

theorem permSweeper_deriv_upper_bound {k : Nat} {S : Type} {R : SRS (Sym k S)}
    (pi piInv : S → Fin k → Fin k)
    (hLeft : ∀ s x, piInv s (pi s x) = x)
    (hValid : ∀ lr : Rule (Sym k S), lr ∈ R → IsPermSweeperRule k pi lr)
    {u v : Word (Sym k S)} {d : Nat} (h : Deriv R u v d) :
    d ≤ (countSweepers u + 1) * M (countData u) k + countSweepers u * countData u := by
  have hd := potAux_deriv_le pi piInv hLeft hValid h
  have hp := potAux_le k pi piInv [] u
  simp only [len_nil, Nat.zero_add] at hp
  by_cases hL : countData u = 0
  · have hzero : sumList (tauCounts k pi [] u) = 0 := by
      rw [sumList_tauCounts, hL]
    have hsp0 : sumProd (tauCounts k pi [] u) = 0 := by
      have hsq := sumList_sumProd_sq (tauCounts k pi [] u)
      rw [hzero] at hsq
      omega
    rw [hsp0, hL] at hp
    omega
  · have hk : 0 < k := by
      cases k with
      | zero =>
        exfalso
        have hlen0 : (tauCounts 0 pi [] u).length = 0 := tauCounts_length 0 pi [] u
        have hsum0 : sumList (tauCounts 0 pi [] u) = 0 := by
          cases htc : tauCounts 0 pi [] u with
          | nil => rfl
          | cons _ _ => rw [htc] at hlen0; simp only [len_cons] at hlen0; omega
        rw [sumList_tauCounts] at hsum0
        exact hL hsum0
      | succ k' => exact Nat.zero_lt_succ k'
    have hlen : 0 < (tauCounts k pi [] u).length := by rw [tauCounts_length]; exact hk
    have htur := turan_bound (tauCounts k pi [] u) hlen
    rw [sumList_tauCounts, tauCounts_length] at htur
    have hmul := mul_le_mul_left' (countSweepers u + 1) htur
    omega

theorem permSweeper_terminating {k : Nat} {S : Type} {R : SRS (Sym k S)}
    (pi piInv : S → Fin k → Fin k)
    (hLeft : ∀ s x, piInv s (pi s x) = x)
    (hValid : ∀ lr : Rule (Sym k S), lr ∈ R → IsPermSweeperRule k pi lr) :
    Terminating R := by
  have hbound : ∀ (n : Nat) (w : Word (Sym k S)),
      potAux k pi piInv [] w ≤ n → Acc (fun v u => Step R u v) w := by
    intro n
    induction n with
    | zero =>
      intro w hw
      exact Acc.intro w fun y hy => by
        have hdec := potAux_step_lt pi piInv hLeft hValid hy
        omega
    | succ n ih =>
      intro w hw
      exact Acc.intro w fun y hy =>
        ih y (by have hdec := potAux_step_lt pi piInv hLeft hValid hy; omega)
  intro w
  exact hbound (potAux k pi piInv [] w) w (Nat.le_refl _)

-- General cubic upper bound ---------------------------------------------------

private theorem four_cube_ge_27 (m L : Nat) :
    27 * (m * (L * L)) ≤ 4 * ((m + L) * (m + L) * (m + L)) := by
  by_cases h : L ≤ 2 * m
  · let d := 2 * m - L
    have hm : 2 * m = L + d := by omega
    have h2ml : 2 * (m + L) = 3 * L + d := by omega
    have h8_rhs : 8 * (4 * ((m + L) * (m + L) * (m + L))) =
        4 * ((3 * L + d) * (3 * L + d) * (3 * L + d)) := by
      have h222 : 8 * ((m + L) * ((m + L) * (m + L))) =
          2 * (m + L) * (2 * (m + L) * (2 * (m + L))) := by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm (m + L) 2 _, Nat.mul_left_comm (m + L) 2 _,
            Nat.mul_left_comm (m + L) 2 _]
        omega
      calc 8 * (4 * ((m + L) * (m + L) * (m + L)))
          = 4 * (8 * ((m + L) * ((m + L) * (m + L)))) := by
              rw [Nat.mul_left_comm 8 4 _, Nat.mul_assoc (m + L) (m + L) (m + L)]
        _ = 4 * (2 * (m + L) * (2 * (m + L) * (2 * (m + L)))) := by rw [h222]
        _ = 4 * ((3 * L + d) * (3 * L + d) * (3 * L + d)) := by
              rw [h2ml, Nat.mul_assoc]
    have h8_lhs : 8 * (27 * (m * (L * L))) = 108 * ((L + d) * (L * L)) := by
      have h8m : 8 * (m * (L * L)) = 4 * ((L + d) * (L * L)) := by
        calc 8 * (m * (L * L))
            = 4 * (2 * (m * (L * L))) := by
                have h42 : 8 = 4 * 2 := rfl
                rw [h42, Nat.mul_assoc]
          _ = 4 * ((2 * m) * (L * L)) := by rw [Nat.mul_assoc 2 m (L * L)]
          _ = 4 * ((L + d) * (L * L)) := by rw [hm]
      calc 8 * (27 * (m * (L * L)))
          = 27 * (8 * (m * (L * L))) := Nat.mul_left_comm 8 27 _
        _ = 27 * (4 * ((L + d) * (L * L))) := by rw [h8m]
        _ = 108 * ((L + d) * (L * L)) := by rw [← Nat.mul_assoc 27 4 _]
    have hexp : 4 * ((3 * L + d) * (3 * L + d) * (3 * L + d)) =
        108 * ((L + d) * (L * L)) + 36 * (L * (d * d)) + 4 * (d * (d * d)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      have a1 : L * (3 * (L * (3 * L))) = 9 * (L * (L * L)) := by
        rw [Nat.mul_left_comm L 3 _, Nat.mul_left_comm L 3 L, Nat.mul_left_comm L 3 (L * L)]
        omega
      have a2 : L * (3 * (L * d)) = 3 * (d * (L * L)) := by
        rw [Nat.mul_left_comm L 3 _, ← Nat.mul_assoc L L d, Nat.mul_comm (L * L) d]
      have a3 : L * (d * (3 * L)) = 3 * (d * (L * L)) := by
        rw [Nat.mul_left_comm d 3 L, Nat.mul_left_comm L 3 (d * L), Nat.mul_comm d L,
            ← Nat.mul_assoc L L d, Nat.mul_comm (L * L) d]
      have a5 : d * (3 * (L * (3 * L))) = 9 * (d * (L * L)) := by
        rw [Nat.mul_left_comm L 3 L]
        have h33 : 3 * (3 * (L * L)) = 9 * (L * L) := by omega
        rw [h33, Nat.mul_left_comm d 9 (L * L)]
      have a6 : d * (3 * (L * d)) = 3 * (L * (d * d)) := by
        rw [Nat.mul_left_comm d 3 _, Nat.mul_left_comm d L d]
      have a7 : d * (d * (3 * L)) = 3 * (L * (d * d)) := by
        rw [Nat.mul_left_comm d 3 L, Nat.mul_left_comm d 3 _, Nat.mul_comm d L,
            Nat.mul_left_comm d L d]
      rw [a1, a2, a3, a5, a6, a7]
      omega
    omega
  · let d := L - 2 * m
    have hL : L = 2 * m + d := by omega
    have hml : m + L = 3 * m + d := by omega
    rw [hml, hL]
    have hlhs : 27 * (m * ((2 * m + d) * (2 * m + d))) =
        108 * (m * (m * m)) + 108 * (d * (m * m)) + 27 * (m * (d * d)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      have b1 : m * (2 * (m * (2 * m))) = 4 * (m * (m * m)) := by
        rw [Nat.mul_left_comm m 2 _, Nat.mul_left_comm m 2 m, Nat.mul_left_comm m 2 (m * m)]
        omega
      have b2 : m * (2 * (m * d)) = 2 * (d * (m * m)) := by
        rw [Nat.mul_left_comm m 2 _, ← Nat.mul_assoc m m d, Nat.mul_comm (m * m) d]
      have b3 : m * (d * (2 * m)) = 2 * (d * (m * m)) := by
        rw [Nat.mul_left_comm d 2 m, Nat.mul_left_comm m 2 _, Nat.mul_comm d m,
            ← Nat.mul_assoc m m d, Nat.mul_comm (m * m) d]
      rw [b1, b2, b3]
      omega
    have hrhs : 4 * ((3 * m + d) * (3 * m + d) * (3 * m + d)) =
        108 * (m * (m * m)) + 108 * (d * (m * m)) + 36 * (m * (d * d)) + 4 * (d * (d * d)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      have c1 : m * (3 * (m * (3 * m))) = 9 * (m * (m * m)) := by
        rw [Nat.mul_left_comm m 3 _, Nat.mul_left_comm m 3 m, Nat.mul_left_comm m 3 (m * m)]
        omega
      have c2 : m * (3 * (m * d)) = 3 * (d * (m * m)) := by
        rw [Nat.mul_left_comm m 3 _, ← Nat.mul_assoc m m d, Nat.mul_comm (m * m) d]
      have c3 : m * (d * (3 * m)) = 3 * (d * (m * m)) := by
        rw [Nat.mul_left_comm d 3 m, Nat.mul_left_comm m 3 _, Nat.mul_comm d m,
            ← Nat.mul_assoc m m d, Nat.mul_comm (m * m) d]
      have c4 : d * (3 * (m * (3 * m))) = 9 * (d * (m * m)) := by
        rw [Nat.mul_left_comm m 3 m, Nat.mul_left_comm d 3 _, Nat.mul_left_comm d 3 _]
        omega
      have c5 : d * (3 * (m * d)) = 3 * (m * (d * d)) := by
        rw [Nat.mul_left_comm d 3 _, Nat.mul_left_comm d m d]
      have c6 : d * (d * (3 * m)) = 3 * (m * (d * d)) := by
        rw [Nat.mul_left_comm d 3 m, Nat.mul_left_comm d 3 (d * m), Nat.mul_comm d m,
            Nat.mul_left_comm d m d]
      rw [c1, c2, c3, c4, c5, c6]
      omega
    omega

private theorem quad_k_bound (k m L : Nat) (hk : 1 ≤ k) :
    (k + 1) * ((k - 1) * (L * L) + 2 * k * (m * L)) ≤ (k * k) * ((m + L) * (m + L)) := by
  have hk1 : (k + 1) * (k - 1) + 1 = k * k := by
    cases k with
    | zero => omega
    | succ k' =>
      have hk' : (k' + 1) - 1 = k' := by omega
      rw [hk']
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
  have hsq : (k * k) * ((m + L) * (m + L)) =
      (k * k) * (m * m) + 2 * (k * (k * (m * L))) + (k * k) * (L * L) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    rw [Nat.mul_comm L m]
    omega
  have hlhs : (k + 1) * ((k - 1) * (L * L) + 2 * k * (m * L)) =
      ((k + 1) * (k - 1)) * (L * L) + 2 * (k * (k * (m * L))) + 2 * (k * (m * L)) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc]
    have ht1 : k * (2 * (k * (m * L))) = 2 * (k * (k * (m * L))) :=
      Nat.mul_left_comm k 2 (k * (m * L))
    rw [ht1]
    omega
  rw [hlhs, hsq]
  have hkm : (k * k) * (m * m) = (k * m) * (k * m) := by
    rw [Nat.mul_assoc k k (m * m), Nat.mul_left_comm k m m, ← Nat.mul_assoc k m (k * m)]
  have hkl : (k * k) * (L * L) = ((k + 1) * (k - 1)) * (L * L) + L * L := by
    rw [← hk1, Nat.add_mul, Nat.one_mul]
  have hsq2 : 2 * (k * (m * L)) ≤ (k * m) * (k * m) + L * L := by
    rw [← Nat.mul_assoc k m L]
    by_cases h : L ≤ k * m
    · let d := k * m - L
      have hkm' : k * m = L + d := by omega
      rw [hkm']
      simp only [Nat.add_mul, Nat.mul_add]
      rw [Nat.mul_comm d L]
      omega
    · let d := L - k * m
      have hL' : L = k * m + d := by omega
      rw [hL']
      simp only [Nat.add_mul, Nat.mul_add]
      rw [Nat.mul_comm d (k * m)]
      omega
  omega

theorem permSweeper_cubic_upper_bound {k : Nat} {S : Type} {R : SRS (Sym k S)}
    (hk : 2 ≤ k)
    (pi piInv : S → Fin k → Fin k)
    (hLeft : ∀ s x, piInv s (pi s x) = x)
    (hValid : ∀ lr : Rule (Sym k S), lr ∈ R → IsPermSweeperRule k pi lr)
    {u v : Word (Sym k S)} {d : Nat} (h : Deriv R u v d) :
    54 * k * (k + 1) * d ≤
      4 * (k * k - 1) * (u.length * u.length * u.length) +
      27 * (k * k) * (u.length * u.length) := by
  have hd := permSweeper_deriv_upper_bound pi piInv hLeft hValid h
  let m := countSweepers u
  let L := countData u
  have hd' : d ≤ (m + 1) * M L k + m * L := hd
  have hn : u.length = m + L := word_length_split u
  have h2kM : 2 * k * M L k ≤ (k - 1) * (L * L) := by
    have hr := Nat.mod_lt L (by omega : 0 < k)
    have hdiv : k * (L / k) + L % k = L := Nat.div_add_mod L k
    let q := L / k
    let r := L % k
    have hdiv' : k * q + r = L := hdiv
    have hMdef : 2 * k * M L k =
        k * (k * (k - 1) * (q * q)) + 2 * k * ((k - 1) * q * r) + k * (r * (r - 1)) := by
      simp only [M]
      have hdivk : 2 * ((k * (k - 1)) / 2) = k * (k - 1) := two_mul_div_two k
      have hdivr : 2 * ((r * (r - 1)) / 2) = r * (r - 1) := two_mul_div_two r
      have t1 : 2 * k * (((k * (k - 1)) / 2) * q * q) = k * (k * (k - 1) * (q * q)) := by
        calc 2 * k * (((k * (k - 1)) / 2) * q * q)
            = k * (2 * (((k * (k - 1)) / 2) * (q * q))) := by
                simp only [Nat.mul_assoc]; exact Nat.mul_left_comm 2 k _
          _ = k * ((2 * ((k * (k - 1)) / 2)) * (q * q)) := by rw [← Nat.mul_assoc 2]
          _ = k * (k * (k - 1) * (q * q)) := by rw [hdivk]
      have t2 : 2 * k * (r * (r - 1) / 2) = k * (r * (r - 1)) := by
        rw [Nat.mul_comm 2 k, Nat.mul_assoc, hdivr]
      rw [Nat.mul_add, Nat.mul_add]
      dsimp only [q, r] at t1 t2
      rw [t1, t2]
    have hrk : r ≤ k := Nat.le_of_lt hr
    have hk_sub : (k - 1) + 1 = k := by omega
    have hrr : r * (r - 1) + r = r * r := by
      cases r with
      | zero => rfl
      | succ m' =>
        have hm' : (m' + 1) - 1 = m' := by omega
        rw [hm']; simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    have h_exact : 2 * k * M L k + r * (k - r) = (k - 1) * (L * L) := by
      rw [hMdef, ← hdiv']
      have hLsq : (k * q + r) * (k * q + r) = k * (k * (q * q)) + 2 * (k * (q * r)) + r * r := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
        rw [Nat.mul_left_comm q k q, Nat.mul_comm r (k * q), Nat.mul_assoc k q r]
        omega
      rw [hLsq, Nat.mul_add, Nat.mul_add]
      have s1 : k * (k * (k - 1) * (q * q)) = (k - 1) * (k * (k * (q * q))) := by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm k (k - 1) (q * q), Nat.mul_left_comm k (k - 1) (k * (q * q))]
      have s2 : 2 * k * ((k - 1) * q * r) = (k - 1) * (2 * (k * (q * r))) := by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm k (k - 1) (q * r), Nat.mul_left_comm 2 (k - 1) (k * (q * r))]
      have s3 : k * (r * (r - 1)) + r * (k - r) = (k - 1) * (r * r) := by
        have hsub : (k - r) + r = k := by omega
        have hkr1 : r * (k - r) + r * r = k * r := by
          rw [← Nat.mul_add, hsub, Nat.mul_comm]
        have hkr2 : k * (r * (r - 1)) + k * r = k * (r * r) := by
          rw [← Nat.mul_add, hrr]
        have hkr3 : (k - 1) * (r * r) + r * r = k * (r * r) := by
          have h1 := Nat.add_mul (k - 1) 1 (r * r)
          rw [hk_sub, Nat.one_mul] at h1
          exact h1.symm
        omega
      rw [s1, s2]
      omega
    omega
  have h2k_bound : 2 * k * d ≤ (k - 1) * (m * (L * L)) + ((k - 1) * (L * L) + 2 * k * (m * L)) := by
    have hmul := mul_le_mul_left' (2 * k) hd'
    have hexp : 2 * k * ((m + 1) * M L k + m * L) =
        (m + 1) * (2 * k * M L k) + 2 * k * (m * L) := by
      rw [Nat.mul_add, Nat.mul_left_comm (2 * k) (m + 1) (M L k)]
    have hmul2 := mul_le_mul_left' (m + 1) h2kM
    have hmul2' : (m + 1) * (2 * k * M L k) + 2 * k * (m * L) ≤
        (m + 1) * ((k - 1) * (L * L)) + 2 * k * (m * L) := by omega
    have h3 : (m + 1) * ((k - 1) * (L * L)) = (k - 1) * (m * (L * L)) + (k - 1) * (L * L) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm m (k - 1) (L * L)]
    rw [hexp] at hmul
    rw [h3] at hmul2'
    have hcomb := Nat.le_trans hmul hmul2'
    omega
  have h54 : 54 * k * (k + 1) * d = 27 * (k + 1) * (2 * k * d) := by
    have h27 : 27 * (2 * k) = 54 * k := by omega
    calc 54 * k * (k + 1) * d
        = (27 * (2 * k)) * (k + 1) * d := by rw [h27]
      _ = 27 * ((2 * k) * (k + 1) * d) := by simp only [Nat.mul_assoc]
      _ = 27 * ((k + 1) * ((2 * k) * d)) := by
            rw [Nat.mul_assoc (2 * k) (k + 1) d, Nat.mul_left_comm (2 * k) (k + 1) d]
      _ = 27 * (k + 1) * (2 * k * d) := by rw [← Nat.mul_assoc 27 (k + 1)]
  have hcub := mul_le_mul_left' ((k + 1) * (k - 1)) (four_cube_ge_27 m L)
  have hkk1 : (k + 1) * (k - 1) = k * k - 1 := by
    cases k with
    | zero => omega
    | succ k' =>
      have hk' : (k' + 1) - 1 = k' := by omega
      rw [hk']
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
  have hcub' : 27 * (k + 1) * ((k - 1) * (m * (L * L))) ≤
      4 * (k * k - 1) * ((m + L) * (m + L) * (m + L)) := by
    rw [← hkk1]
    have lhs_eq : 27 * (k + 1) * ((k - 1) * (m * (L * L))) =
        (k + 1) * (k - 1) * (27 * (m * (L * L))) := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm 27 (k + 1) _, Nat.mul_left_comm 27 (k - 1) _]
    have rhs_eq : 4 * ((k + 1) * (k - 1)) * ((m + L) * (m + L) * (m + L)) =
        (k + 1) * (k - 1) * (4 * ((m + L) * (m + L) * (m + L))) := by
      rw [Nat.mul_comm 4 ((k + 1) * (k - 1)), Nat.mul_assoc]
    rw [lhs_eq, rhs_eq]
    exact hcub
  have hquad := mul_le_mul_left' 27 (quad_k_bound k m L (by omega))
  have h27mul := mul_le_mul_left' (27 * (k + 1)) h2k_bound
  rw [Nat.mul_add (27 * (k + 1))] at h27mul
  rw [← h54] at h27mul
  have h27q : 27 * (k + 1) * ((k - 1) * (L * L) + 2 * k * (m * L)) =
      27 * ((k + 1) * ((k - 1) * (L * L) + 2 * k * (m * L))) := Nat.mul_assoc _ _ _
  rw [h27q] at h27mul
  have hfin : 54 * k * (k + 1) * d ≤
      4 * (k * k - 1) * ((m + L) * (m + L) * (m + L)) + 27 * (k * k) * ((m + L) * (m + L)) := by
    have hq_exp : 27 * ((k * k) * ((m + L) * (m + L))) =
        27 * (k * k) * ((m + L) * (m + L)) := by
      rw [← Nat.mul_assoc 27 (k * k)]
    omega
  rw [hn]
  exact hfin

-- ============================================================================
-- Section 4: Normal Form Characterization, Unique Normal Form, and Confluence
-- ============================================================================

def extractSweepers {k : Nat} {S : Type} : Word (Sym k S) → List S
  | [] => []
  | Sym.data _ :: xs => extractSweepers xs
  | Sym.sweeper s :: xs => s :: extractSweepers xs

theorem extractSweepers_append {k : Nat} {S : Type} (xs ys : Word (Sym k S)) :
    extractSweepers (xs ++ ys) = extractSweepers xs ++ extractSweepers ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | data _ => simp only [List.cons_append, extractSweepers, ih]
    | sweeper s => simp only [List.cons_append, extractSweepers, ih]

theorem extractSweepers_step {k : Nat} {S : Type} {R : SRS (Sym k S)}
    (pi : S → Fin k → Fin k)
    (hValid : ∀ lr : Rule (Sym k S), lr ∈ R → IsPermSweeperRule k pi lr)
    {u v : Word (Sym k S)} (h : Step R u v) :
    extractSweepers u = extractSweepers v := by
  rcases h with ⟨p, q, l, r, hr, rfl, rfl⟩
  simp only [extractSweepers_append]
  rcases hValid (l, r) hr with ⟨i, j, _, heq⟩ | ⟨s, i, heq⟩
  · have hl : l = [Sym.data j, Sym.data i] := congrArg Prod.fst heq
    have hr' : r = [Sym.data i, Sym.data j] := congrArg Prod.snd heq
    rw [hl, hr']; rfl
  · have hl : l = [Sym.sweeper s, Sym.data i] := congrArg Prod.fst heq
    have hr' : r = [Sym.data (pi s i), Sym.sweeper s] := congrArg Prod.snd heq
    rw [hl, hr']; rfl

theorem extractSweepers_deriv {k : Nat} {S : Type} {R : SRS (Sym k S)}
    (pi : S → Fin k → Fin k)
    (hValid : ∀ lr : Rule (Sym k S), lr ∈ R → IsPermSweeperRule k pi lr)
    {u v : Word (Sym k S)} {d : Nat} (h : Deriv R u v d) :
    extractSweepers u = extractSweepers v := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => exact (extractSweepers_step pi hValid hs).trans ih

theorem tauCounts_ctx_eq (k : Nat) {S : Type} (pi : S → Fin k → Fin k)
    (ps : List S) (p : Word (Sym k S)) {l r : Word (Sym k S)}
    (hlr : IsPermSweeperRule k pi (l, r)) (q : Word (Sym k S)) :
    tauCounts k pi ps (p ++ l ++ q) = tauCounts k pi ps (p ++ r ++ q) := by
  induction p generalizing ps with
  | nil =>
    simp only [List.nil_append]
    rcases hlr with ⟨i, j, _, heq⟩ | ⟨s, i, heq⟩
    · have hl : l = [Sym.data j, Sym.data i] := congrArg Prod.fst heq
      have hr : r = [Sym.data i, Sym.data j] := congrArg Prod.snd heq
      rw [hl, hr]
      simp only [List.cons_append, List.nil_append, tauCounts]
      exact incAt_comm _ _ _
    · have hl : l = [Sym.sweeper s, Sym.data i] := congrArg Prod.fst heq
      have hr : r = [Sym.data (pi s i), Sym.sweeper s] := congrArg Prod.snd heq
      rw [hl, hr]
      rfl
  | cons x xs ih =>
    cases x with
    | sweeper s => simp only [List.cons_append, tauCounts]; exact ih (s :: ps)
    | data u => simp only [List.cons_append, tauCounts, ih ps]

theorem tauCounts_step (k : Nat) {S : Type} {R : SRS (Sym k S)}
    (pi : S → Fin k → Fin k)
    (hValid : ∀ lr : Rule (Sym k S), lr ∈ R → IsPermSweeperRule k pi lr)
    {u v : Word (Sym k S)} (h : Step R u v) :
    tauCounts k pi [] u = tauCounts k pi [] v := by
  rcases h with ⟨p, q, l, r, hr, rfl, rfl⟩
  exact tauCounts_ctx_eq k pi [] p (hValid (l, r) hr) q

theorem tauCounts_deriv (k : Nat) {S : Type} {R : SRS (Sym k S)}
    (pi : S → Fin k → Fin k)
    (hValid : ∀ lr : Rule (Sym k S), lr ∈ R → IsPermSweeperRule k pi lr)
    {u v : Word (Sym k S)} {d : Nat} (h : Deriv R u v d) :
    tauCounts k pi [] u = tauCounts k pi [] v := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => exact (tauCounts_step k pi hValid hs).trans ih

def AllSweepersIn {k : Nat} {S : Type} (sweepers : List S) : Word (Sym k S) → Prop
  | [] => True
  | Sym.data _ :: xs => AllSweepersIn sweepers xs
  | Sym.sweeper s :: xs => s ∈ sweepers ∧ AllSweepersIn sweepers xs

theorem allSweepersIn_iff_extract {k : Nat} {S : Type} (sweepers : List S) (w : Word (Sym k S)) :
    AllSweepersIn sweepers w ↔ ∀ s, s ∈ extractSweepers w → s ∈ sweepers := by
  induction w with
  | nil => simp [AllSweepersIn, extractSweepers]
  | cons x xs ih =>
    cases x with
    | data _ => simp only [AllSweepersIn, extractSweepers, ih]
    | sweeper s =>
      simp only [AllSweepersIn, extractSweepers, ih]
      constructor
      · intro ⟨hs, hxs⟩ t ht
        simp at ht
        cases ht with
        | inl heq => subst heq; exact hs
        | inr htail => exact hxs t htail
      · intro h
        exact ⟨h s (by simp), fun t ht => h t (by simp [ht])⟩

theorem allSweepersIn_deriv {k : Nat} {S : Type} {R : SRS (Sym k S)}
    (sweepers : List S) (pi : S → Fin k → Fin k)
    (hValid : ∀ lr : Rule (Sym k S), lr ∈ R → IsPermSweeperRule k pi lr)
    {u v : Word (Sym k S)} {d : Nat} (h : Deriv R u v d)
    (hu : AllSweepersIn sweepers u) : AllSweepersIn sweepers v := by
  rw [allSweepersIn_iff_extract] at hu ⊢
  rw [← extractSweepers_deriv pi hValid h]
  exact hu

def AllSweepers {k : Nat} {S : Type} : Word (Sym k S) → Prop
  | [] => True
  | Sym.data _ :: _ => False
  | Sym.sweeper _ :: xs => AllSweepers xs

def NFShape {k : Nat} {S : Type} : Word (Sym k S) → Prop
  | [] => True
  | Sym.sweeper _ :: xs => AllSweepers xs
  | Sym.data u :: xs =>
    NFShape xs ∧
    (match xs with
     | Sym.data v :: _ => u.val ≤ v.val
     | _ => True)

theorem countData_eq_zero_of_allSweepers {k : Nat} {S : Type} {w : Word (Sym k S)}
    (h : AllSweepers w) : countData w = 0 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | data _ => contradiction
    | sweeper _ => simp only [countData]; exact ih h

theorem eq_map_extractSweepers_of_countData_zero {k : Nat} {S : Type} {w : Word (Sym k S)}
    (h : countData w = 0) : w = (extractSweepers w).map Sym.sweeper := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | data _ => simp only [countData] at h; omega
    | sweeper s =>
      simp only [countData] at h
      simp only [extractSweepers, List.map_cons]
      exact congrArg (Sym.sweeper s :: ·) (ih h)

theorem tauCounts_zeros_of_allSweepers (k : Nat) {S : Type} (pi : S → Fin k → Fin k)
    (ps : List S) {w : Word (Sym k S)} (h : AllSweepers w) :
    tauCounts k pi ps w = zeros k := by
  induction w generalizing ps with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | data _ => contradiction
    | sweeper s => exact ih (s :: ps) h

theorem nfShape_data_zero_below (k : Nat) {S : Type} (pi : S → Fin k → Fin k)
    (u : Fin k) (xs : Word (Sym k S)) (h : NFShape (Sym.data u :: xs))
    (j : Nat) (hj : j < u.val) :
    getAt j (tauCounts k pi [] xs) = 0 := by
  induction xs generalizing u with
  | nil => exact getAt_zeros j k
  | cons x ys ih =>
    cases x with
    | sweeper s =>
      simp only [NFShape] at h
      have hz : tauCounts k pi [] (Sym.sweeper s :: ys) = zeros k :=
        tauCounts_zeros_of_allSweepers k pi [] h.1
      rw [hz]
      exact getAt_zeros j k
    | data v =>
      simp only [NFShape] at h
      have hne : j ≠ (applyPref pi [] v).val := by
        simp only [applyPref]
        omega
      simp only [tauCounts]
      rw [getAt_incAt_ne j (applyPref pi [] v).val (tauCounts k pi [] ys) hne]
      exact ih v h.1 (by omega)

private theorem allSweepers_of_nf_sweeper {k : Nat} {S : Type}
    (sweepers : List S) (pi : S → Fin k → Fin k) (s : S) (xs : Word (Sym k S))
    (hnf : IsNormalForm (permSweeperRules k sweepers pi) (Sym.sweeper s :: xs))
    (hall : AllSweepersIn sweepers (Sym.sweeper s :: xs)) :
    AllSweepers xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons x ys ih =>
    cases x with
    | data v =>
      exfalso
      apply hnf
      refine ⟨Sym.data (pi s v) :: Sym.sweeper s :: ys, ?_⟩
      refine ⟨[], ys, [Sym.sweeper s, Sym.data v], [Sym.data (pi s v), Sym.sweeper s],
        mem_permSweeper_sweep sweepers pi hall.1 v, rfl, rfl⟩
    | sweeper s' =>
      apply ih s'
      · intro ⟨v, hv⟩
        apply hnf
        exact ⟨Sym.sweeper s :: v, by
          simpa only [List.cons_append, List.nil_append, List.append_nil] using
            step_ctx [Sym.sweeper s] [] hv⟩
      · exact hall.2

theorem nfShape_of_isNormalForm {k : Nat} {S : Type}
    (sweepers : List S) (pi : S → Fin k → Fin k) (w : Word (Sym k S))
    (hnf : IsNormalForm (permSweeperRules k sweepers pi) w)
    (hall : AllSweepersIn sweepers w) : NFShape w := by
  induction w with
  | nil => trivial
  | cons x xs ih =>
    cases x with
    | sweeper s =>
      simp only [NFShape]
      exact allSweepers_of_nf_sweeper sweepers pi s xs hnf hall
    | data u =>
      have hnf_xs : IsNormalForm (permSweeperRules k sweepers pi) xs := by
        intro ⟨v, hv⟩
        apply hnf
        exact ⟨Sym.data u :: v, by
          simpa only [List.cons_append, List.nil_append, List.append_nil] using
            step_ctx [Sym.data u] [] hv⟩
      have hxs := ih hnf_xs hall
      simp only [NFShape]
      refine ⟨hxs, ?_⟩
      cases xs with
      | nil => trivial
      | cons y ys =>
        cases y with
        | sweeper _ => trivial
        | data v =>
          by_cases hvu : v.val < u.val
          · exfalso
            apply hnf
            exact ⟨Sym.data v :: Sym.data u :: ys, [], ys,
              [Sym.data u, Sym.data v], [Sym.data v, Sym.data u],
              mem_permSweeper_sort sweepers pi hvu, rfl, rfl⟩
          · omega

theorem nfShape_eq_of_inv_eq {k : Nat} {S : Type} (pi : S → Fin k → Fin k)
    {w₁ w₂ : Word (Sym k S)}
    (h1 : NFShape w₁) (h2 : NFShape w₂)
    (htau : tauCounts k pi [] w₁ = tauCounts k pi [] w₂)
    (hsw : extractSweepers w₁ = extractSweepers w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    have hcd : countData w₂ = 0 := by
      rw [← sumList_tauCounts k pi [] w₂, ← htau, sumList_tauCounts]
      rfl
    have hsw2 : extractSweepers w₂ = [] := hsw.symm
    rw [eq_map_extractSweepers_of_countData_zero hcd, hsw2]
    rfl
  | cons x₁ xs₁ ih =>
    cases x₁ with
    | sweeper s₁ =>
      simp only [NFShape] at h1
      have hcd1 : countData (Sym.sweeper s₁ :: xs₁) = 0 := by
        simp only [countData]; exact countData_eq_zero_of_allSweepers h1
      have hcd2 : countData w₂ = 0 := by
        rw [← sumList_tauCounts k pi [] w₂, ← htau, sumList_tauCounts]
        exact hcd1
      have hw1 := eq_map_extractSweepers_of_countData_zero hcd1
      have hw2 := eq_map_extractSweepers_of_countData_zero hcd2
      rw [hw1, hw2, hsw]
    | data u₁ =>
      have hcd1 : 1 ≤ countData (Sym.data u₁ :: xs₁) := by
        simp only [countData]; omega
      have hcd2 : 1 ≤ countData w₂ := by
        rw [← sumList_tauCounts k pi [] w₂, ← htau, sumList_tauCounts]
        exact hcd1
      cases w₂ with
      | nil => simp only [countData] at hcd2; omega
      | cons x₂ xs₂ =>
        cases x₂ with
        | sweeper s₂ =>
          simp only [NFShape] at h2
          have h0 : countData (Sym.sweeper s₂ :: xs₂) = 0 := by
            simp only [countData]; exact countData_eq_zero_of_allSweepers h2
          omega
        | data u₂ =>
          have hge1 : 1 ≤ getAt u₁.val (tauCounts k pi [] (Sym.data u₁ :: xs₁)) := by
            simp only [tauCounts, applyPref]
            have hlen : u₁.val < (tauCounts k pi [] xs₁).length := by
              rw [tauCounts_length]; exact u₁.isLt
            rw [getAt_incAt_self u₁.val (tauCounts k pi [] xs₁) hlen]
            omega
          have hge2 : 1 ≤ getAt u₂.val (tauCounts k pi [] (Sym.data u₂ :: xs₂)) := by
            simp only [tauCounts, applyPref]
            have hlen : u₂.val < (tauCounts k pi [] xs₂).length := by
              rw [tauCounts_length]; exact u₂.isLt
            rw [getAt_incAt_self u₂.val (tauCounts k pi [] xs₂) hlen]
            omega
          have hnot1 : ¬ u₂.val < u₁.val := by
            intro hlt
            have hz : getAt u₂.val (tauCounts k pi [] (Sym.data u₁ :: xs₁)) = 0 := by
              simp only [tauCounts, applyPref]
              rw [getAt_incAt_ne u₂.val u₁.val (tauCounts k pi [] xs₁) (by omega)]
              exact nfShape_data_zero_below k pi u₁ xs₁ h1 u₂.val hlt
            rw [htau] at hz
            omega
          have hnot2 : ¬ u₁.val < u₂.val := by
            intro hlt
            have hz : getAt u₁.val (tauCounts k pi [] (Sym.data u₂ :: xs₂)) = 0 := by
              simp only [tauCounts, applyPref]
              rw [getAt_incAt_ne u₁.val u₂.val (tauCounts k pi [] xs₂) (by omega)]
              exact nfShape_data_zero_below k pi u₂ xs₂ h2 u₁.val hlt
            rw [← htau] at hz
            omega
          have hu_eq : u₁ = u₂ := Fin.ext (by omega)
          subst hu_eq
          simp only [tauCounts, applyPref] at htau
          have hlen1 : u₁.val < (tauCounts k pi [] xs₁).length := by
            rw [tauCounts_length]; exact u₁.isLt
          have hlen12 : (tauCounts k pi [] xs₁).length = (tauCounts k pi [] xs₂).length := by
            rw [tauCounts_length, tauCounts_length]
          have htau_xs := incAt_inj hlen1 hlen12 htau
          simp only [extractSweepers] at hsw
          have hxs := ih h1.1 h2.1 htau_xs hsw
          rw [hxs]

theorem permSweeper_unique_normal_form {k : Nat} {S : Type} (sweepers : List S)
    (pi : S → Fin k → Fin k)
    {u nf₁ nf₂ : Word (Sym k S)} {d₁ d₂ : Nat}
    (hall : AllSweepersIn sweepers u)
    (hd₁ : Deriv (permSweeperRules k sweepers pi) u nf₁ d₁)
    (hd₂ : Deriv (permSweeperRules k sweepers pi) u nf₂ d₂)
    (hnf₁ : IsNormalForm (permSweeperRules k sweepers pi) nf₁)
    (hnf₂ : IsNormalForm (permSweeperRules k sweepers pi) nf₂) :
    nf₁ = nf₂ := by
  have hvalid : ∀ lr : Rule (Sym k S),
      lr ∈ permSweeperRules k sweepers pi → IsPermSweeperRule k pi lr :=
    fun _ h => permSweeperRules_allValid k sweepers pi h
  have h1 := nfShape_of_isNormalForm sweepers pi nf₁ hnf₁
    (allSweepersIn_deriv sweepers pi hvalid hd₁ hall)
  have h2 := nfShape_of_isNormalForm sweepers pi nf₂ hnf₂
    (allSweepersIn_deriv sweepers pi hvalid hd₂ hall)
  have htau : tauCounts k pi [] nf₁ = tauCounts k pi [] nf₂ :=
    (tauCounts_deriv k pi hvalid hd₁).symm.trans (tauCounts_deriv k pi hvalid hd₂)
  have hsw : extractSweepers nf₁ = extractSweepers nf₂ :=
    (extractSweepers_deriv pi hvalid hd₁).symm.trans (extractSweepers_deriv pi hvalid hd₂)
  exact nfShape_eq_of_inv_eq pi h1 h2 htau hsw

theorem permSweeper_exists_nf {k : Nat} {S : Type} {R : SRS (Sym k S)}
    (pi piInv : S → Fin k → Fin k)
    (hLeft : ∀ s x, piInv s (pi s x) = x)
    (hValid : ∀ lr : Rule (Sym k S), lr ∈ R → IsPermSweeperRule k pi lr)
    (w : Word (Sym k S)) :
    ∃ nf : Word (Sym k S), ∃ d : Nat, Deriv R w nf d ∧ IsNormalForm R nf := by
  have haux : ∀ (n : Nat) (w : Word (Sym k S)), potAux k pi piInv [] w ≤ n →
      ∃ nf : Word (Sym k S), ∃ d : Nat, Deriv R w nf d ∧ IsNormalForm R nf := by
    intro n
    induction n with
    | zero =>
      intro w hw
      by_cases h : ∃ y, Step R w y
      · rcases h with ⟨y, hy⟩
        exfalso
        have hdec := potAux_step_lt pi piInv hLeft hValid hy
        omega
      · exact ⟨w, 0, Deriv.refl w, h⟩
    | succ n ih =>
      intro w hw
      by_cases h : ∃ y, Step R w y
      · rcases h with ⟨y, hy⟩
        have hdec := potAux_step_lt pi piInv hLeft hValid hy
        rcases ih y (by omega) with ⟨nf, d, hd, hnf⟩
        exact ⟨nf, d + 1, Deriv.step hy hd, hnf⟩
      · exact ⟨w, 0, Deriv.refl w, h⟩
  exact haux (potAux k pi piInv [] w) w (Nat.le_refl _)

theorem permSweeper_confluent {k : Nat} {S : Type} (sweepers : List S)
    (pi piInv : S → Fin k → Fin k)
    (hLeft : ∀ s x, piInv s (pi s x) = x)
    {u v₁ v₂ : Word (Sym k S)} {d₁ d₂ : Nat}
    (hall : AllSweepersIn sweepers u)
    (h1 : Deriv (permSweeperRules k sweepers pi) u v₁ d₁)
    (h2 : Deriv (permSweeperRules k sweepers pi) u v₂ d₂) :
    ∃ w : Word (Sym k S), ∃ e₁ e₂ : Nat,
      Deriv (permSweeperRules k sweepers pi) v₁ w e₁ ∧
      Deriv (permSweeperRules k sweepers pi) v₂ w e₂ := by
  have hvalid : ∀ lr : Rule (Sym k S),
      lr ∈ permSweeperRules k sweepers pi → IsPermSweeperRule k pi lr :=
    fun _ h => permSweeperRules_allValid k sweepers pi h
  rcases permSweeper_exists_nf pi piInv hLeft hvalid v₁ with ⟨nf₁, e₁, he₁, hnf₁⟩
  rcases permSweeper_exists_nf pi piInv hLeft hvalid v₂ with ⟨nf₂, e₂, he₂, hnf₂⟩
  have hnf_eq := permSweeper_unique_normal_form sweepers pi hall
    (deriv_trans h1 he₁) (deriv_trans h2 he₂) hnf₁ hnf₂
  rw [← hnf_eq] at he₂
  exact ⟨nf₁, e₁, e₂, he₁, he₂⟩

-- ============================================================================
-- Section 5: The Flip-and-Sort Family T_k (k ≥ 2) & Exact Tightness Witnesses
-- ============================================================================

def revFin (k : Nat) (i : Fin k) : Fin k :=
  ⟨k - 1 - i.val, by omega⟩

def revPi (k : Nat) (_ : Unit) (i : Fin k) : Fin k :=
  revFin k i

theorem revPi_inv (k : Nat) (s : Unit) (i : Fin k) :
    revPi k s (revPi k s i) = i := by
  apply Fin.ext
  simp only [revPi, revFin]
  omega

/-- The `k`-letter Flip-and-Sort SRS `T_k`:
    sorting rules `j i → i j` (`0 ≤ i < j < k`) and order-reversing sweep `R i → (k-1-i) R`. -/
def T_k (k : Nat) : SRS (Sym k Unit) :=
  permSweeperRules k [()] (revPi k)

theorem T_k_lengthPreserving (k : Nat) : IsLengthPreserving (T_k k) :=
  permSweeperRules_lengthPreserving k [()] (revPi k)

theorem T_k_multiRule (k : Nat) (hk : 2 ≤ k) : 3 ≤ (T_k k).length := by
  simp only [T_k, permSweeperRules, List.length_append, sweepRules, List.append_nil,
    sweepRulesFor_length, allFins_length]
  have hmem : ([Sym.data ⟨1, by omega⟩, Sym.data ⟨0, by omega⟩],
      [Sym.data ⟨0, by omega⟩, Sym.data ⟨1, by omega⟩]) ∈ sortRules k Unit :=
    mem_sortRules (by dsimp; omega)
  have hpos : 1 ≤ (sortRules k Unit).length := by
    cases hs : sortRules k Unit with
    | nil => rw [hs] at hmem; simp at hmem
    | cons _ _ => simp only [len_cons]; omega
  omega

theorem T_k_three_distinct_rules (k : Nat) (hk : 2 ≤ k) :
    ∃ r₁ r₂ r₃ : Rule (Sym k Unit),
      r₁ ∈ T_k k ∧ r₂ ∈ T_k k ∧ r₃ ∈ T_k k ∧
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ := by
  let d0 : Fin k := ⟨0, by omega⟩
  let d1 : Fin k := ⟨1, by omega⟩
  let r₁ : Rule (Sym k Unit) := ([Sym.data d1, Sym.data d0], [Sym.data d0, Sym.data d1])
  let r₂ : Rule (Sym k Unit) := ([Sym.sweeper (), Sym.data d0], [Sym.data (revPi k () d0), Sym.sweeper ()])
  let r₃ : Rule (Sym k Unit) := ([Sym.sweeper (), Sym.data d1], [Sym.data (revPi k () d1), Sym.sweeper ()])
  refine ⟨r₁, r₂, r₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_permSweeper_sort [()] (revPi k) (by dsimp [d0, d1]; omega)
  · exact mem_permSweeper_sweep [()] (revPi k) (by simp) d0
  · exact mem_permSweeper_sweep [()] (revPi k) (by simp) d1
  · intro h
    injection h with hl _
    injection hl with hhd _
    cases hhd
  · intro h
    injection h with hl _
    injection hl with hhd _
    cases hhd
  · intro h
    injection h with hl _
    injection hl with _ htl
    injection htl with hd _
    injection hd with hf
    have hv := congrArg Fin.val hf
    dsimp [d0, d1] at hv
    omega

theorem T_k_isMultiRule (k : Nat) (hk : 2 ≤ k) : IsMultiRule (T_k k) := by
  refine ⟨by have h3 := T_k_multiRule k hk; omega, ?_⟩
  rcases T_k_three_distinct_rules k hk with ⟨r₁, r₂, _, hr₁, hr₂, _, h12, _, _⟩
  exact ⟨r₁, r₂, hr₁, hr₂, h12⟩

theorem permSweeperRules_isMultiRule_of_sweeper (k : Nat) {S : Type} (hk : 2 ≤ k)
    (sweepers : List S) (pi : S → Fin k → Fin k) {s : S} (hs : s ∈ sweepers) :
    IsMultiRule (permSweeperRules k sweepers pi) := by
  let d0 : Fin k := ⟨0, by omega⟩
  let d1 : Fin k := ⟨1, by omega⟩
  let r₁ : Rule (Sym k S) := ([Sym.data d1, Sym.data d0], [Sym.data d0, Sym.data d1])
  let r₂ : Rule (Sym k S) := ([Sym.sweeper s, Sym.data d0], [Sym.data (pi s d0), Sym.sweeper s])
  have hr₁ : r₁ ∈ permSweeperRules k sweepers pi :=
    mem_permSweeper_sort sweepers pi (by dsimp [d0, d1]; omega)
  have hr₂ : r₂ ∈ permSweeperRules k sweepers pi :=
    mem_permSweeper_sweep sweepers pi hs d0
  have h12 : r₁ ≠ r₂ := by
    intro h
    injection h with hl _
    injection hl with hhd _
    cases hhd
  have hlen : 2 ≤ (permSweeperRules k sweepers pi).length := by
    cases hp : permSweeperRules k sweepers pi with
    | nil => rw [hp] at hr₁; simp at hr₁
    | cons a as =>
      cases as with
      | nil =>
        rw [hp] at hr₁ hr₂
        simp at hr₁ hr₂
        exact absurd (hr₁.trans hr₂.symm) h12
      | cons b bs => simp only [len_cons]; omega
  exact ⟨hlen, r₁, r₂, hr₁, hr₂, h12⟩

def repSweeper (k : Nat) : Nat → Word (Sym k Unit)
  | 0 => []
  | m + 1 => Sym.sweeper () :: repSweeper k m

theorem repSweeper_length (k m : Nat) : (repSweeper k m).length = m := by
  induction m with
  | zero => rfl
  | succ m' ih => simp only [repSweeper, len_cons, ih]

theorem countSweepers_repSweeper (k m : Nat) : countSweepers (repSweeper k m) = m := by
  induction m with
  | zero => rfl
  | succ m' ih => simp only [repSweeper, countSweepers, ih]; omega

theorem countData_repSweeper (k m : Nat) : countData (repSweeper k m) = 0 := by
  induction m with
  | zero => rfl
  | succ m' ih => simp only [repSweeper, countData, ih]

theorem repSweeper_cons_eq_append (k m : Nat) :
    [Sym.sweeper ()] ++ repSweeper k m = repSweeper k m ++ [Sym.sweeper ()] := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    simp only [repSweeper, List.cons_append, List.nil_append] at ih ⊢
    rw [ih]

def repData (k : Nat) (v : Fin k) : Nat → Word (Sym k Unit)
  | 0 => []
  | c + 1 => Sym.data v :: repData k v c

def expandBlocks (k : Nat) : List (Fin k × Nat) → Word (Sym k Unit)
  | [] => []
  | (v, c) :: bs => repData k v c ++ expandBlocks k bs

theorem expandBlocks_append (k : Nat) (bs₁ bs₂ : List (Fin k × Nat)) :
    expandBlocks k (bs₁ ++ bs₂) = expandBlocks k bs₁ ++ expandBlocks k bs₂ := by
  induction bs₁ with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨v, c⟩
    simp only [List.cons_append, expandBlocks, ih, List.append_assoc]

def countsOf {k : Nat} : List (Fin k × Nat) → List Nat
  | [] => []
  | (_, c) :: bs => c :: countsOf bs

theorem countsOf_append {k : Nat} (bs₁ bs₂ : List (Fin k × Nat)) :
    countsOf (bs₁ ++ bs₂) = countsOf bs₁ ++ countsOf bs₂ := by
  induction bs₁ with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨v, c⟩
    simp only [List.cons_append, countsOf, ih]

theorem countsOf_revList {k : Nat} (bs : List (Fin k × Nat)) :
    countsOf (revList bs) = revList (countsOf bs) := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨v, c⟩
    simp only [revList, countsOf_append, countsOf, ih]

theorem countsOf_map_snd {k : Nat} (f : Fin k → Fin k) (bs : List (Fin k × Nat)) :
    countsOf (bs.map (fun p => (f p.1, p.2))) = countsOf bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨v, c⟩
    simp only [List.map_cons, countsOf, ih]

theorem expandBlocks_length (k : Nat) (bs : List (Fin k × Nat)) :
    (expandBlocks k bs).length = sumList (countsOf bs) := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨v, c⟩
    have hrep : (repData k v c : Word (Sym k Unit)).length = c := by
      induction c with
      | zero => rfl
      | succ c' ihc => simp only [repData, len_cons, ihc]
    simp only [expandBlocks, countsOf, sumList, List.length_append, hrep, ih]

theorem countSweepers_append {k : Nat} {S : Type} (xs ys : Word (Sym k S)) :
    countSweepers (xs ++ ys) = countSweepers xs + countSweepers ys := by
  induction xs with
  | nil => simp only [List.nil_append, countSweepers, Nat.zero_add]
  | cons x xs ih =>
    cases x with
    | data _ => simp only [List.cons_append, countSweepers, ih]
    | sweeper _ => simp only [List.cons_append, countSweepers, ih]; omega

theorem countData_append {k : Nat} {S : Type} (xs ys : Word (Sym k S)) :
    countData (xs ++ ys) = countData xs + countData ys := by
  induction xs with
  | nil => simp only [List.nil_append, countData, Nat.zero_add]
  | cons x xs ih =>
    cases x with
    | data _ => simp only [List.cons_append, countData, ih]; omega
    | sweeper _ => simp only [List.cons_append, countData, ih]

theorem countSweepers_expandBlocks (k : Nat) (bs : List (Fin k × Nat)) :
    countSweepers (expandBlocks k bs) = 0 := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨v, c⟩
    have hc : countSweepers (repData k v c : Word (Sym k Unit)) = 0 := by
      induction c with
      | zero => rfl
      | succ c' ihc => simp only [repData, countSweepers, ihc]
    simp only [expandBlocks, countSweepers_append, hc, ih]

theorem countData_expandBlocks (k : Nat) (bs : List (Fin k × Nat)) :
    countData (expandBlocks k bs) = sumList (countsOf bs) := by
  have h1 := word_length_split (expandBlocks k bs)
  rw [expandBlocks_length, countSweepers_expandBlocks] at h1
  omega

def AllLt {k : Nat} (v : Nat) : List (Fin k × Nat) → Prop
  | [] => True
  | (w, _) :: rest => w.val < v ∧ AllLt v rest

def AllGt {k : Nat} (v : Nat) : List (Fin k × Nat) → Prop
  | [] => True
  | (w, _) :: rest => v < w.val ∧ AllGt v rest

def StrictDec {k : Nat} : List (Fin k × Nat) → Prop
  | [] => True
  | (v, _) :: rest => AllLt v.val rest ∧ StrictDec rest

def StrictInc {k : Nat} : List (Fin k × Nat) → Prop
  | [] => True
  | (v, _) :: rest => AllGt v.val rest ∧ StrictInc rest

theorem allLt_append {k : Nat} (v : Nat) (xs ys : List (Fin k × Nat)) :
    AllLt v (xs ++ ys) ↔ AllLt v xs ∧ AllLt v ys := by
  induction xs with
  | nil => simp [AllLt]
  | cons x xs ih =>
    rcases x with ⟨w, _⟩
    simp only [List.cons_append, AllLt, ih]
    constructor
    · intro h; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    · intro h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem allGt_append {k : Nat} (v : Nat) (xs ys : List (Fin k × Nat)) :
    AllGt v (xs ++ ys) ↔ AllGt v xs ∧ AllGt v ys := by
  induction xs with
  | nil => simp [AllGt]
  | cons x xs ih =>
    rcases x with ⟨w, _⟩
    simp only [List.cons_append, AllGt, ih]
    constructor
    · intro h; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    · intro h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem strictDec_append_last {k : Nat} (xs : List (Fin k × Nat)) (v : Fin k) (c : Nat)
    (hxs : StrictDec xs) (hgt : AllGt v.val xs) :
    StrictDec (xs ++ [(v, c)]) := by
  induction xs with
  | nil => simp only [List.nil_append, StrictDec, AllLt]; trivial
  | cons x rest ih =>
    rcases x with ⟨w, wc⟩
    simp only [List.cons_append, StrictDec]
    refine ⟨?_, ih hxs.2 hgt.2⟩
    rw [allLt_append]
    exact ⟨hxs.1, hgt.1, trivial⟩

theorem strictInc_append_last {k : Nat} (xs : List (Fin k × Nat)) (v : Fin k) (c : Nat)
    (hxs : StrictInc xs) (hlt : AllLt v.val xs) :
    StrictInc (xs ++ [(v, c)]) := by
  induction xs with
  | nil => simp only [List.nil_append, StrictInc, AllGt]; trivial
  | cons x rest ih =>
    rcases x with ⟨w, wc⟩
    simp only [List.cons_append, StrictInc]
    refine ⟨?_, ih hxs.2 hlt.2⟩
    rw [allGt_append]
    exact ⟨hxs.1, hlt.1, trivial⟩

theorem strictDec_revList {k : Nat} (bs : List (Fin k × Nat)) (h : StrictInc bs) :
    StrictDec (revList bs) := by
  induction bs with
  | nil => trivial
  | cons x rest ih =>
    rcases x with ⟨v, c⟩
    simp only [revList]
    exact strictDec_append_last (revList rest) v c (ih h.2) (by
      have hgt := h.1
      clear ih h
      induction rest with
      | nil => trivial
      | cons y ys ihy =>
        rcases y with ⟨yv, yc⟩
        simp only [revList]
        rw [allGt_append]
        exact ⟨ihy hgt.2, hgt.1, trivial⟩)

theorem strictInc_revList {k : Nat} (bs : List (Fin k × Nat)) (h : StrictDec bs) :
    StrictInc (revList bs) := by
  induction bs with
  | nil => trivial
  | cons x rest ih =>
    rcases x with ⟨v, c⟩
    simp only [revList]
    exact strictInc_append_last (revList rest) v c (ih h.2) (by
      have hlt := h.1
      clear ih h
      induction rest with
      | nil => trivial
      | cons y ys ihy =>
        rcases y with ⟨yv, yc⟩
        simp only [revList]
        rw [allLt_append]
        exact ⟨ihy hlt.2, hlt.1, trivial⟩)

def revPair {k : Nat} (p : Fin k × Nat) : Fin k × Nat :=
  (revFin k p.1, p.2)

theorem strictDec_map_revPair {k : Nat} (bs : List (Fin k × Nat)) (h : StrictInc bs) :
    StrictDec (bs.map revPair) := by
  induction bs with
  | nil => trivial
  | cons x rest ih =>
    rcases x with ⟨v, c⟩
    simp only [List.map_cons, StrictDec]
    refine ⟨?_, ih h.2⟩
    have hgt := h.1
    clear ih h
    induction rest with
    | nil => trivial
    | cons y ys ihy =>
      rcases y with ⟨yv, yc⟩
      simp only [List.map_cons, AllLt, revPair, revFin]
      have h1 : v.val < yv.val := hgt.1
      have hy : yv.val < k := yv.isLt
      have hx : v.val < k := v.isLt
      exact ⟨by omega, ihy hgt.2⟩

def AllDataLt (k : Nat) (v : Nat) : Word (Sym k Unit) → Prop
  | [] => True
  | Sym.data w :: xs => w.val < v ∧ AllDataLt k v xs
  | Sym.sweeper _ :: _ => False

theorem allDataLt_append (k : Nat) (v : Nat) (xs ys : Word (Sym k Unit)) :
    AllDataLt k v (xs ++ ys) ↔ AllDataLt k v xs ∧ AllDataLt k v ys := by
  induction xs with
  | nil => simp [AllDataLt]
  | cons x xs ih =>
    cases x with
    | data w =>
      simp only [List.cons_append, AllDataLt, ih]
      constructor
      · intro h; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
      · intro h; exact ⟨h.1.1, h.1.2, h.2⟩
    | sweeper _ => simp [AllDataLt]

theorem allDataLt_expandBlocks (k : Nat) (v : Nat) (bs : List (Fin k × Nat))
    (h : AllLt v bs) : AllDataLt k v (expandBlocks k bs) := by
  induction bs with
  | nil => trivial
  | cons x rest ih =>
    rcases x with ⟨w, c⟩
    simp only [expandBlocks]
    rw [allDataLt_append]
    have hxv : w.val < v := h.1
    have hrest := ih h.2
    clear h ih
    refine ⟨?_, hrest⟩
    induction c with
    | zero => trivial
    | succ c' ihc => simp only [repData, AllDataLt]; exact ⟨hxv, ihc⟩

theorem deriv_swap_data_word (k : Nat) (j : Fin k) (ws : Word (Sym k Unit))
    (hws : AllDataLt k j.val ws) :
    Deriv (T_k k) (Sym.data j :: ws) (ws ++ [Sym.data j]) ws.length := by
  induction ws with
  | nil => exact Deriv.refl _
  | cons x xs ih =>
    cases x with
    | sweeper _ => contradiction
    | data i =>
      simp only [AllDataLt] at hws
      have hstep : Step (T_k k) (Sym.data j :: Sym.data i :: xs)
          (Sym.data i :: Sym.data j :: xs) :=
        ⟨[], xs, [Sym.data j, Sym.data i], [Sym.data i, Sym.data j],
          mem_permSweeper_sort [()] (revPi k) hws.1, rfl, rfl⟩
      have hrest := deriv_cons_left (Sym.data i) (ih hws.2)
      simp only [len_cons, List.cons_append]
      exact Deriv.step hstep hrest

theorem deriv_swap_repData_word (k : Nat) (j : Fin k) (c : Nat) (ws : Word (Sym k Unit))
    (hws : AllDataLt k j.val ws) :
    Deriv (T_k k) (repData k j c ++ ws) (ws ++ repData k j c) (c * ws.length) := by
  induction c with
  | zero => simp only [repData, List.nil_append, List.append_nil, Nat.zero_mul]; exact Deriv.refl _
  | succ c' ih =>
    simp only [repData, List.cons_append]
    have h1 := deriv_cons_left (Sym.data j) ih
    have h2 := deriv_append_right (repData k j c' : Word (Sym k Unit))
      (deriv_swap_data_word k j ws hws)
    rw [Nat.add_mul, Nat.one_mul]
    have ht := deriv_trans h1 h2
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using ht

theorem deriv_sort_desc (k : Nat) (bs : List (Fin k × Nat)) (hbs : StrictDec bs) :
    Deriv (T_k k) (expandBlocks k bs) (expandBlocks k (revList bs)) (sumProd (countsOf bs)) := by
  induction bs with
  | nil => exact Deriv.refl _
  | cons x rest ih =>
    rcases x with ⟨v, c⟩
    simp only [expandBlocks, revList, expandBlocks_append, countsOf, sumProd, List.append_nil]
    have hlt : AllDataLt k v.val (expandBlocks k rest) :=
      allDataLt_expandBlocks k v.val rest hbs.1
    have h1 := deriv_swap_repData_word k v c (expandBlocks k rest) hlt
    rw [expandBlocks_length] at h1
    have h2 := deriv_append_right (repData k v c : Word (Sym k Unit)) (ih hbs.2)
    exact deriv_trans h1 h2

def flipData (k : Nat) : Word (Sym k Unit) → Word (Sym k Unit)
  | [] => []
  | Sym.data v :: xs => Sym.data (revFin k v) :: flipData k xs
  | Sym.sweeper s :: xs => Sym.sweeper s :: flipData k xs

theorem flipData_append (k : Nat) (xs ys : Word (Sym k Unit)) :
    flipData k (xs ++ ys) = flipData k xs ++ flipData k ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | data v => simp only [List.cons_append, flipData, ih]
    | sweeper s => simp only [List.cons_append, flipData, ih]

theorem flipData_repData (k : Nat) (v : Fin k) (c : Nat) :
    flipData k (repData k v c) = repData k (revFin k v) c := by
  induction c with
  | zero => rfl
  | succ c' ih => simp only [repData, flipData, ih]

theorem flipData_expandBlocks (k : Nat) (bs : List (Fin k × Nat)) :
    flipData k (expandBlocks k bs) = expandBlocks k (bs.map revPair) := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨v, c⟩
    simp only [expandBlocks, List.map_cons, revPair, flipData_append, flipData_repData, ih]

def OnlyData (k : Nat) : Word (Sym k Unit) → Prop
  | [] => True
  | Sym.data _ :: xs => OnlyData k xs
  | Sym.sweeper _ :: _ => False

theorem onlyData_append (k : Nat) (xs ys : Word (Sym k Unit)) :
    OnlyData k (xs ++ ys) ↔ OnlyData k xs ∧ OnlyData k ys := by
  induction xs with
  | nil => simp [OnlyData]
  | cons x xs ih =>
    cases x with
    | data _ => simp only [List.cons_append, OnlyData, ih]
    | sweeper _ => simp [OnlyData]

theorem onlyData_expandBlocks (k : Nat) (bs : List (Fin k × Nat)) :
    OnlyData k (expandBlocks k bs) := by
  induction bs with
  | nil => trivial
  | cons x xs ih =>
    rcases x with ⟨v, c⟩
    simp only [expandBlocks]
    rw [onlyData_append]
    refine ⟨?_, ih⟩
    induction c with
    | zero => trivial
    | succ c' ihc => simp only [repData, OnlyData, ihc]

theorem deriv_sweep_R (k : Nat) (ws : Word (Sym k Unit)) (hws : OnlyData k ws) :
    Deriv (T_k k) (Sym.sweeper () :: ws) (flipData k ws ++ [Sym.sweeper ()]) ws.length := by
  induction ws with
  | nil => exact Deriv.refl _
  | cons x xs ih =>
    cases x with
    | sweeper _ => contradiction
    | data v =>
      simp only [OnlyData] at hws
      have hstep : Step (T_k k) (Sym.sweeper () :: Sym.data v :: xs)
          (Sym.data (revFin k v) :: Sym.sweeper () :: xs) :=
        ⟨[], xs, [Sym.sweeper (), Sym.data v], [Sym.data (revPi k () v), Sym.sweeper ()],
          mem_permSweeper_sweep [()] (revPi k) (by simp) v, rfl, rfl⟩
      have hrest := deriv_cons_left (Sym.data (revFin k v)) (ih hws)
      simp only [flipData, List.cons_append, len_cons]
      exact Deriv.step hstep hrest

theorem countsOf_map_revPair (k : Nat) (bs : List (Fin k × Nat)) :
    countsOf (bs.map revPair) = countsOf bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨v, c⟩
    simp only [List.map_cons, revPair, countsOf, ih]

def iterFlipRev (k : Nat) : Nat → List (Fin k × Nat) → List (Fin k × Nat)
  | 0, bs => bs
  | m + 1, bs => revList ((iterFlipRev k m bs).map revPair)

theorem strictInc_iterFlipRev (k m : Nat) (bs : List (Fin k × Nat)) (hbs : StrictInc bs) :
    StrictInc (iterFlipRev k m bs) := by
  induction m with
  | zero => exact hbs
  | succ m' ih =>
    simp only [iterFlipRev]
    exact strictInc_revList _ (strictDec_map_revPair _ ih)

theorem sumList_iterFlipRev (k m : Nat) (bs : List (Fin k × Nat)) :
    sumList (countsOf (iterFlipRev k m bs)) = sumList (countsOf bs) := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    simp only [iterFlipRev, countsOf_revList, countsOf_map_revPair, sumList_revList, ih]

theorem sumProd_iterFlipRev (k m : Nat) (bs : List (Fin k × Nat)) :
    sumProd (countsOf (iterFlipRev k m bs)) = sumProd (countsOf bs) := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    simp only [iterFlipRev, countsOf_revList, countsOf_map_revPair, sumProd_revList, ih]

theorem deriv_T_k_witness_blocks (k m : Nat) (bs : List (Fin k × Nat)) (hbs : StrictInc bs) :
    Deriv (T_k k)
      (repSweeper k m ++ expandBlocks k (revList bs))
      (expandBlocks k (iterFlipRev k m bs) ++ repSweeper k m)
      ((m + 1) * sumProd (countsOf bs) + m * sumList (countsOf bs)) := by
  induction m with
  | zero =>
    simp only [repSweeper, List.nil_append, List.append_nil, iterFlipRev,
      Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    have hsort := deriv_sort_desc k (revList bs) (strictDec_revList bs hbs)
    rw [revList_revList, countsOf_revList, sumProd_revList] at hsort
    exact hsort
  | succ m' ih =>
    let bs' := iterFlipRev k m' bs
    have hbs' : StrictInc bs' := strictInc_iterFlipRev k m' bs hbs
    have h1 := deriv_cons_left (Sym.sweeper ()) ih
    have hsweep := deriv_sweep_R k (expandBlocks k bs') (onlyData_expandBlocks k bs')
    rw [flipData_expandBlocks, expandBlocks_length, sumList_iterFlipRev] at hsweep
    have h2 := deriv_append_right (repSweeper k m') hsweep
    have hsort := deriv_sort_desc k (bs'.map revPair) (strictDec_map_revPair bs' hbs')
    rw [countsOf_map_revPair, sumProd_iterFlipRev] at hsort
    have h3 := deriv_append_right (repSweeper k (m' + 1)) hsort
    have heq_mid :
        (expandBlocks k (bs'.map revPair) ++ [Sym.sweeper ()]) ++ repSweeper k m' =
          expandBlocks k (bs'.map revPair) ++ repSweeper k (m' + 1) := by
      rw [List.append_assoc]
      rfl
    have heq_start :
        Sym.sweeper () :: (repSweeper k m' ++ expandBlocks k (revList bs)) =
          repSweeper k (m' + 1) ++ expandBlocks k (revList bs) := rfl
    have h2' : Deriv (T_k k)
        (Sym.sweeper () :: (expandBlocks k (iterFlipRev k m' bs) ++ repSweeper k m'))
        (expandBlocks k (bs'.map revPair) ++ [Sym.sweeper ()] ++ repSweeper k m')
        (sumList (countsOf bs)) := h2
    have h12 := deriv_trans h1 h2'
    rw [heq_mid] at h12
    have h123 := deriv_trans h12 h3
    have hfin_eq :
        ((m' + 1) * sumProd (countsOf bs) + m' * sumList (countsOf bs)) +
          sumList (countsOf bs) + sumProd (countsOf bs) =
        (m' + 1 + 1) * sumProd (countsOf bs) + (m' + 1) * sumList (countsOf bs) := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    rw [heq_start, hfin_eq] at h123
    exact h123

-- Normal form check on witness output -----------------------------------------

def hasRedex (k : Nat) : Word (Sym k Unit) → Bool
  | [] => false
  | [_] => false
  | Sym.data j :: Sym.data i :: xs =>
    if i.val < j.val then true else hasRedex k (Sym.data i :: xs)
  | Sym.sweeper () :: Sym.data _ :: _ => true
  | _ :: y :: xs => hasRedex k (y :: xs)

theorem hasRedex_cons_true (k : Nat) (x : Sym k Unit) {xs : Word (Sym k Unit)}
    (h : hasRedex k xs = true) : hasRedex k (x :: xs) = true := by
  cases xs with
  | nil => simp [hasRedex] at h
  | cons y ys =>
    cases x with
    | data a =>
      cases y with
      | data b =>
        simp only [hasRedex]
        by_cases hab : b.val < a.val
        · rw [ite_eq_left hab]
        · rw [ite_eq_right hab]; exact h
      | sweeper u => cases u; simp only [hasRedex]; exact h
    | sweeper u =>
      cases u
      cases y with
      | data b => simp only [hasRedex]
      | sweeper v => cases v; simp only [hasRedex]; exact h

theorem hasRedex_eq_true_of_step (k : Nat) {u v : Word (Sym k Unit)}
    (h : Step (T_k k) u v) : hasRedex k u = true := by
  rcases h with ⟨p, q, l, r, hr, rfl, rfl⟩
  have hbase : hasRedex k (l ++ q) = true := by
    rcases permSweeperRules_allValid k [()] (revPi k) hr with ⟨i, j, hij, heq⟩ | ⟨s, i, heq⟩
    · have hl : l = [Sym.data j, Sym.data i] := congrArg Prod.fst heq
      rw [hl]
      simp only [List.cons_append, List.nil_append, hasRedex]
      rw [ite_eq_left hij]
    · have hl : l = [Sym.sweeper s, Sym.data i] := congrArg Prod.fst heq
      cases s
      rw [hl]
      simp only [List.cons_append, List.nil_append, hasRedex]
  induction p with
  | nil => exact hbase
  | cons x xs ih =>
    simp only [List.cons_append]
    exact hasRedex_cons_true k x ih

def HeadGe {k : Nat} (v : Nat) : Word (Sym k Unit) → Prop
  | [] => True
  | Sym.sweeper _ :: _ => True
  | Sym.data w :: _ => v ≤ w.val

theorem hasRedex_repSweeper (k m : Nat) : hasRedex k (repSweeper k m) = false := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    cases m' with
    | zero => rfl
    | succ m'' => simp only [repSweeper, hasRedex]; exact ih

theorem hasRedex_repData_append (k : Nat) (v : Fin k) (c : Nat) (tail : Word (Sym k Unit))
    (htail : hasRedex k tail = false) (hge : HeadGe v.val tail) :
    hasRedex k (repData k v c ++ tail) = false := by
  induction c with
  | zero => exact htail
  | succ c' ih =>
    cases c' with
    | zero =>
      simp only [repData, List.cons_append, List.nil_append]
      cases tail with
      | nil => rfl
      | cons y ys =>
        cases y with
        | sweeper s => cases s; simp only [hasRedex]; exact htail
        | data w =>
          simp only [HeadGe] at hge
          simp only [hasRedex]
          rw [ite_eq_right (by omega)]
          exact htail
    | succ c'' =>
      simp only [repData, List.cons_append] at ih ⊢
      simp only [hasRedex]
      rw [ite_eq_right (by omega)]
      exact ih

theorem headGe_expandBlocks_append (k : Nat) (v : Nat) (bs : List (Fin k × Nat))
    (tail : Word (Sym k Unit)) (hgt : AllGt v bs) (htail : HeadGe v tail) :
    HeadGe v (expandBlocks k bs ++ tail) := by
  induction bs with
  | nil => exact htail
  | cons x rest ih =>
    rcases x with ⟨w, c⟩
    simp only [expandBlocks, List.append_assoc]
    have hlt : v < w.val := hgt.1
    cases c with
    | zero => simp only [repData, List.nil_append]; exact ih hgt.2
    | succ c' =>
      simp only [repData, List.cons_append, HeadGe]
      exact Nat.le_of_lt hlt

theorem hasRedex_strictInc_expandBlocks (k : Nat) (bs : List (Fin k × Nat)) (m : Nat)
    (hbs : StrictInc bs) :
    hasRedex k (expandBlocks k bs ++ repSweeper k m) = false := by
  induction bs with
  | nil => exact hasRedex_repSweeper k m
  | cons x rest ih =>
    rcases x with ⟨v, c⟩
    simp only [expandBlocks, List.append_assoc]
    apply hasRedex_repData_append k v c _ (ih hbs.2)
    apply headGe_expandBlocks_append k v.val rest (repSweeper k m) hbs.1
    cases m with
    | zero => trivial
    | succ _ => simp only [repSweeper, HeadGe]

theorem isNormalForm_strictInc (k : Nat) (bs : List (Fin k × Nat)) (m : Nat)
    (hbs : StrictInc bs) :
    IsNormalForm (T_k k) (expandBlocks k bs ++ repSweeper k m) := by
  intro ⟨v, hv⟩
  have h1 := hasRedex_eq_true_of_step k hv
  have h2 := hasRedex_strictInc_expandBlocks k bs m hbs
  rw [h1] at h2
  contradiction

-- Balanced counts and mkIncBlocks ----------------------------------------------

def mkBalanced : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, q, 0 => q :: mkBalanced k q 0
  | k + 1, q, r + 1 => (q + 1) :: mkBalanced k q r

theorem mkBalanced_length (k q r : Nat) : (mkBalanced k q r).length = k := by
  induction k generalizing r with
  | zero => rfl
  | succ k' ih =>
    cases r with
    | zero => simp only [mkBalanced, len_cons, ih]
    | succ r' => simp only [mkBalanced, len_cons, ih]

theorem sumList_mkBalanced (k q r : Nat) (hr : r ≤ k) :
    sumList (mkBalanced k q r) = k * q + r := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; simp [mkBalanced, sumList]
  | succ k' ih =>
    cases r with
    | zero =>
      simp only [mkBalanced, sumList, ih 0 (by omega), Nat.add_zero]
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    | succ r' =>
      simp only [mkBalanced, sumList, ih r' (by omega)]
      simp only [Nat.add_mul, Nat.one_mul]
      omega

theorem sumSq_mkBalanced (k q r : Nat) (hr : r ≤ k) :
    sumSq (mkBalanced k q r) = r * ((q + 1) * (q + 1)) + (k - r) * (q * q) := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; simp [mkBalanced, sumSq]
  | succ k' ih =>
    cases r with
    | zero =>
      simp only [mkBalanced, sumSq, ih 0 (by omega), Nat.zero_mul, Nat.zero_add]
      have h1 : (k' + 1) - 0 = k' + 1 := by omega
      have h2 : k' - 0 = k' := by omega
      rw [h1, h2, Nat.add_mul, Nat.one_mul]
      omega
    | succ r' =>
      simp only [mkBalanced, sumSq, ih r' (by omega)]
      have hsub : (k' + 1) - (r' + 1) = k' - r' := by omega
      rw [hsub, Nat.add_mul r' 1 ((q + 1) * (q + 1)), Nat.one_mul]
      omega

theorem sumProd_mkBalanced_eq_M (L k : Nat) (hk : 0 < k) :
    sumProd (mkBalanced k (L / k) (L % k)) = M L k := by
  have hr : L % k < k := Nat.mod_lt L hk
  have hdiv : k * (L / k) + L % k = L := Nat.div_add_mod L k
  have hsum : sumList (mkBalanced k (L / k) (L % k)) = L := by
    rw [sumList_mkBalanced k (L / k) (L % k) (Nat.le_of_lt hr), hdiv]
  have hsq : sumSq (mkBalanced k (L / k) (L % k)) =
      (L % k) * ((L / k + 1) * (L / k + 1)) + (k - L % k) * ((L / k) * (L / k)) :=
    sumSq_mkBalanced k (L / k) (L % k) (Nat.le_of_lt hr)
  have hsp := sumList_sumProd_sq (mkBalanced k (L / k) (L % k))
  rw [hsum, hsq] at hsp
  have hM := two_mul_M_eq L k hk
  omega

def mkIncBlocksAux (k : Nat) : (i : Nat) → List Nat → List (Fin k × Nat)
  | _, [] => []
  | i, c :: cs =>
    if h : i < k then (⟨i, h⟩, c) :: mkIncBlocksAux k (i + 1) cs
    else []

theorem countsOf_mkIncBlocksAux (k i : Nat) (cs : List Nat) (hle : i + cs.length ≤ k) :
    countsOf (mkIncBlocksAux k i cs) = cs := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [len_cons] at hle
    have hi : i < k := by omega
    simp only [mkIncBlocksAux, dite_eq_left hi, countsOf]
    exact congrArg (c :: ·) (ih (i + 1) (by omega))

theorem allGt_mkIncBlocksAux (k i b : Nat) (cs : List Nat) (hbi : b < i) :
    AllGt b (mkIncBlocksAux k i cs) := by
  induction cs generalizing i with
  | nil => trivial
  | cons c cs ih =>
    simp only [mkIncBlocksAux]
    by_cases hi : i < k
    · rw [dite_eq_left hi]; exact ⟨hbi, ih (i + 1) (by omega)⟩
    · rw [dite_eq_right hi]; trivial

theorem strictInc_mkIncBlocksAux (k i : Nat) (cs : List Nat) :
    StrictInc (mkIncBlocksAux k i cs) := by
  induction cs generalizing i with
  | nil => trivial
  | cons c cs ih =>
    simp only [mkIncBlocksAux]
    by_cases hi : i < k
    · rw [dite_eq_left hi]; exact ⟨allGt_mkIncBlocksAux k (i + 1) i cs (by omega), ih (i + 1)⟩
    · rw [dite_eq_right hi]; trivial

/-- Exact Tightness Witness Family for `T_k`: for ALL `k ≥ 2`, `m`, `L`, there exists
    a word `w` with `m` sweepers and `L` data symbols (length `m + L`) and normal form `nf`
    with a concrete derivation of length EXACTLY `(m + 1) * M L k + m * L`. -/
theorem T_k_witness (k : Nat) (hk : 2 ≤ k) (m L : Nat) :
    ∃ w nf : Word (Sym k Unit),
      w.length = m + L ∧
      countSweepers w = m ∧
      countData w = L ∧
      Deriv (T_k k) w nf ((m + 1) * M L k + m * L) ∧
      IsNormalForm (T_k k) nf := by
  have hk_pos : 0 < k := by omega
  let cs := mkBalanced k (L / k) (L % k)
  let bs := mkIncBlocksAux k 0 cs
  have hcs_len : cs.length = k := mkBalanced_length k (L / k) (L % k)
  have hcounts : countsOf bs = cs := countsOf_mkIncBlocksAux k 0 cs (by omega)
  have hsum : sumList (countsOf bs) = L := by
    rw [hcounts]
    have hr := Nat.mod_lt L hk_pos
    rw [sumList_mkBalanced k (L / k) (L % k) (Nat.le_of_lt hr), Nat.div_add_mod]
  have hprod : sumProd (countsOf bs) = M L k := by
    rw [hcounts]
    exact sumProd_mkBalanced_eq_M L k hk_pos
  have hbs : StrictInc bs := strictInc_mkIncBlocksAux k 0 cs
  let w := repSweeper k m ++ expandBlocks k (revList bs)
  let nf := expandBlocks k (iterFlipRev k m bs) ++ repSweeper k m
  refine ⟨w, nf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [word_length_split w]
    have hsw : countSweepers w = m := by
      simp only [w, countSweepers_append, countSweepers_repSweeper, countSweepers_expandBlocks]
      omega
    have hda : countData w = L := by
      simp only [w, countData_append, countData_repSweeper, countData_expandBlocks,
        countsOf_revList, sumList_revList, hsum, Nat.zero_add]
    rw [hsw, hda]
  · simp only [w, countSweepers_append, countSweepers_repSweeper, countSweepers_expandBlocks]
    omega
  · simp only [w, countData_append, countData_repSweeper, countData_expandBlocks,
      countsOf_revList, sumList_revList, hsum, Nat.zero_add]
  · have hd := deriv_T_k_witness_blocks k m bs hbs
    rw [hprod, hsum] at hd
    exact hd
  · exact isNormalForm_strictInc k (iterFlipRev k m bs) m (strictInc_iterFlipRev k m bs hbs)

private theorem div_mul_cancel_self' (k a : Nat) (hk : 0 < k) : (k * a) / k = a := by
  have hdiv : k * ((k * a) / k) + (k * a) % k = k * a := Nat.div_add_mod (k * a) k
  have hmod : (k * a) % k < k := Nat.mod_lt (k * a) hk
  by_cases hlt : (k * a) / k < a
  · have h1 : k * ((k * a) / k + 1) ≤ k * a := mul_le_mul_left' k hlt
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  · by_cases hgt : a < (k * a) / k
    · have h1 : k * (a + 1) ≤ k * ((k * a) / k) := mul_le_mul_left' k hgt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · omega

private theorem mod_mul_self' (k a : Nat) (hk : 0 < k) : (k * a) % k = 0 := by
  have hdiv : k * ((k * a) / k) + (k * a) % k = k * a := Nat.div_add_mod (k * a) k
  rw [div_mul_cancel_self' k a hk] at hdiv
  omega

/-- Cubic scaling witness for `T_k`: at `n = 3*k*t` (`m = k*t`, `L = 2*k*t`),
    derivation length satisfies `27 * k * d = 2*(k-1)*n^3 + 6*(2k-1)*n^2`, matching
    the leading cubic coefficient `2*(k-1)/(27*k)`. -/
theorem T_k_cubic_scaling (k : Nat) (hk : 2 ≤ k) (t : Nat) :
    ∃ w nf : Word (Sym k Unit),
      w.length = 3 * k * t ∧
      ∃ d : Nat,
        Deriv (T_k k) w nf d ∧
        IsNormalForm (T_k k) nf ∧
        27 * k * d =
          2 * (k - 1) * ((3 * k * t) * (3 * k * t) * (3 * k * t)) +
          6 * (2 * k - 1) * ((3 * k * t) * (3 * k * t)) := by
  let m := k * t
  let L := 2 * k * t
  rcases T_k_witness k hk m L with ⟨w, nf, hlen, _, _, hd, hnf⟩
  have hml : m + L = 3 * k * t := by
    dsimp only [m, L]
    rw [← Nat.add_mul, show k + 2 * k = 3 * k by omega]
  rw [hml] at hlen
  refine ⟨w, nf, hlen, (m + 1) * M L k + m * L, hd, hnf, ?_⟩
  have hLk : L = k * (2 * t) := by
    dsimp only [L]
    rw [Nat.mul_assoc 2 k t, Nat.mul_left_comm 2 k t]
  have hdiv : L / k = 2 * t := by rw [hLk]; exact div_mul_cancel_self' k (2 * t) (by omega)
  have hmod : L % k = 0 := by rw [hLk]; exact mod_mul_self' k (2 * t) (by omega)
  have hL2 : L * L = 4 * ((k * k) * (t * t)) := by
    dsimp only [L]; rw [mul3_sq 2 k t]
  have hM : 2 * k * M L k = (k - 1) * (L * L) := by
    have hM0 : M L k = (k * (k - 1) / 2) * (2 * t) * (2 * t) := by
      simp only [M, hdiv, hmod, Nat.mul_zero, Nat.zero_mul]
      have hz : 0 / 2 = 0 := rfl
      rw [hz, Nat.add_zero]
    have h2div : 2 * (k * (k - 1) / 2) = k * (k - 1) := two_mul_div_two k
    have hMval : M L k = 2 * (k * (k - 1) * (t * t)) := by
      rw [hM0, Nat.mul_assoc (k * (k - 1) / 2) (2 * t) (2 * t), mul2_sq 2 t]
      have h4 : 2 * 2 = 4 := rfl
      rw [h4, Nat.mul_left_comm (k * (k - 1) / 2) 4 (t * t)]
      have h42 : 4 = 2 * 2 := rfl
      rw [h42, Nat.mul_assoc 2 2 _, ← Nat.mul_assoc 2 (k * (k - 1) / 2) (t * t), h2div]
    rw [hMval, hL2]
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm k 2 _, Nat.mul_left_comm k (k - 1) _,
        Nat.mul_left_comm k (k - 1) _, Nat.mul_left_comm 2 (k - 1) _,
        Nat.mul_left_comm 2 (k - 1) _, ← Nat.mul_assoc 2 2 _]
  have h2k_d : 2 * k * ((m + 1) * M L k + m * L) =
      (k - 1) * (m * (L * L)) + (k - 1) * (L * L) + 2 * k * (m * L) := by
    rw [Nat.mul_add, Nat.mul_left_comm (2 * k) (m + 1) (M L k), hM,
        Nat.add_mul, Nat.one_mul, Nat.mul_left_comm m (k - 1) (L * L)]
  have h2_lhs : 2 * (27 * k * ((m + 1) * M L k + m * L)) =
      27 * ((k - 1) * (m * (L * L)) + (k - 1) * (L * L) + 2 * k * (m * L)) := by
    rw [← h2k_d]
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm 2 27 _, Nat.mul_left_comm 2 k _]
  have hn3 : (3 * k * t) * (3 * k * t) * (3 * k * t) =
      27 * ((k * k * k) * (t * t * t)) := by
    rw [mul3_cube 3 k t]
  have hn2 : (3 * k * t) * (3 * k * t) = 9 * ((k * k) * (t * t)) := by
    rw [mul3_sq 3 k t]
  have hmL2 : m * (L * L) = 4 * ((k * k * k) * (t * t * t)) := by
    rw [hL2]
    simp only [m, Nat.mul_assoc]
    rw [Nat.mul_left_comm t 4 _, Nat.mul_left_comm k 4 _,
        Nat.mul_left_comm t k _, Nat.mul_left_comm t k _]
  have hmL : 2 * k * (m * L) = 4 * (k * ((k * k) * (t * t))) := by
    simp only [m, L, Nat.mul_assoc]
    rw [Nat.mul_left_comm t 2 _, Nat.mul_left_comm k 2 _,
        Nat.mul_left_comm k 2 _, Nat.mul_left_comm t k t,
        ← Nat.mul_assoc 2 2 _]
  have hk_sub2 : 2 * k - 1 = (k - 1) + k := by omega
  have h2_rhs : 2 * (2 * (k - 1) * ((3 * k * t) * (3 * k * t) * (3 * k * t)) +
      6 * (2 * k - 1) * ((3 * k * t) * (3 * k * t))) =
      27 * ((k - 1) * (m * (L * L)) + (k - 1) * (L * L) + 2 * k * (m * L)) := by
    rw [hn3, hn2, hmL2, hL2, hmL, hk_sub2]
    have hquad_id : (k - 1) * (4 * ((k * k) * (t * t))) + 4 * (k * ((k * k) * (t * t))) =
        ((k - 1) + k) * (4 * ((k * k) * (t * t))) := by
      rw [Nat.add_mul]
      have hk1 : k * (4 * ((k * k) * (t * t))) = 4 * (k * ((k * k) * (t * t))) :=
        Nat.mul_left_comm k 4 _
      rw [hk1]
    have h11 : 2 * (2 * (k - 1) * (27 * ((k * k * k) * (t * t * t)))) =
        27 * ((k - 1) * (4 * ((k * k * k) * (t * t * t)))) := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (k - 1) 27 _, Nat.mul_left_comm 2 27 _, Nat.mul_left_comm 2 27 _,
          Nat.mul_left_comm 2 (k - 1) _, Nat.mul_left_comm 2 (k - 1) _, ← Nat.mul_assoc 2 2 _]
    have h22 : 2 * (6 * ((k - 1) + k) * (9 * ((k * k) * (t * t)))) =
        27 * (((k - 1) + k) * (4 * ((k * k) * (t * t)))) := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm ((k - 1) + k) 9 _, Nat.mul_left_comm ((k - 1) + k) 4 _,
          ← Nat.mul_assoc 6 9 _, ← Nat.mul_assoc 2 (6 * 9) _, ← Nat.mul_assoc 27 4 _]
    rw [Nat.mul_add, Nat.add_assoc, hquad_id, h11, h22, ← Nat.mul_add]
  omega

-- ============================================================================
-- Section 6: Exact Closed-Form Theorem for the 3-Rule Cubic System T_2
-- ============================================================================

/-- The canonical 3-rule cubic system `T_2 = ({0, 1, R}, {10 → 01, R0 → 1R, R1 → 0R})`. -/
def T2 : SRS (Sym 2 Unit) := T_k 2

theorem T2_num_rules : T2.length = 3 := rfl

theorem T2_isMultiRule : IsMultiRule T2 := T_k_isMultiRule 2 (by omega)

theorem T2_lengthPreserving : IsLengthPreserving T2 := T_k_lengthPreserving 2

/-- Exact worst-case derivation length `D2(n)` for `T_2` on words of length `n`. -/
def D2 (n : Nat) : Nat :=
  let q := n / 3
  if n % 3 = 0 then q * q * q + 3 * q * q
  else if n % 3 = 1 then q * q * q + 4 * q * q + 2 * q
  else q * q * q + 5 * q * q + 5 * q + 1

private theorem four_mul_M2_aux (L q r : Nat) (hdiv : 2 * q + r = L) (hr : r < 2)
    (hM : 2 * M L 2 + r * ((q + 1) * (q + 1)) + (2 - r) * (q * q) = L * L) :
    4 * M L 2 + r = L * L := by
  have hr01 : r = 0 ∨ r = 1 := by omega
  cases hr01 with
  | inl hr0 =>
    have hL : L = 2 * q := by omega
    have hL2 : L * L = 4 * (q * q) := by rw [hL, mul2_sq 2 q]
    rw [hr0] at hM ⊢
    have h20 : 2 - 0 = 2 := rfl
    rw [h20] at hM
    simp only [Nat.zero_mul, Nat.add_zero] at hM ⊢
    rw [hL2] at hM ⊢
    omega
  | inr hr1 =>
    have hL : L = 2 * q + 1 := by omega
    have hL2 : L * L = 4 * (q * q) + 4 * q + 1 := by
      rw [hL, sq_add (2 * q) 1, mul2_sq 2 q]
      have h4 : 2 * 2 = 4 := rfl; rw [h4]; omega
    have hq1 : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
      rw [sq_add q 1]; omega
    rw [hr1] at hM ⊢
    simp only [Nat.one_mul] at hM
    have h21 : 2 - 1 = 1 := rfl
    rw [h21, Nat.one_mul, hq1, hL2] at hM
    rw [hL2]
    omega

private theorem four_mul_M2 (L : Nat) : 4 * M L 2 + L % 2 = L * L :=
  four_mul_M2_aux L (L / 2) (L % 2) (Nat.div_add_mod L 2) (Nat.mod_lt L (by omega))
    (two_mul_M_eq L 2 (by omega))

theorem M2_even (q : Nat) : M (2 * q) 2 = q * q := by
  have h := four_mul_M2 (2 * q)
  have hm : (2 * q) % 2 = 0 := by omega
  have hsq : (2 * q) * (2 * q) = 4 * (q * q) := by rw [mul2_sq 2 q]
  rw [hm, hsq] at h
  omega

theorem M2_odd (q : Nat) : M (2 * q + 1) 2 = q * (q + 1) := by
  have h := four_mul_M2 (2 * q + 1)
  have hm : (2 * q + 1) % 2 = 1 := by omega
  have hsq : (2 * q + 1) * (2 * q + 1) = 4 * (q * (q + 1)) + 1 := by
    rw [sq_add (2 * q) 1, mul2_sq 2 q]
    have h4 : 2 * 2 = 4 := rfl; rw [h4, Nat.mul_add, Nat.mul_one]; omega
  rw [hm, hsq] at h
  omega

private theorem poly_2m_ge_L (L d : Nat) :
    27 * (4 * (L + d + 2) * (L * L) + 16 * (L + d) * L) + 4 * (d * d) * (9 * L + d + 18) =
      4 * ((3 * L + d) * (3 * L + d) * (3 * L + d)) + 72 * ((3 * L + d) * (3 * L + d)) := by
  have hl1 : 4 * (L + d + 2) * (L * L) = 4 * (L * (L * L)) + 4 * (d * (L * L)) + 8 * (L * L) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have h42 : 4 * (2 * (L * L)) = 8 * (L * L) := by omega
    rw [h42]
  have hl2 : 16 * (L + d) * L = 16 * (L * L) + 16 * (L * d) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    rw [Nat.mul_comm d L]
  have hl3 : 4 * (d * d) * (9 * L + d + 18) =
      36 * (L * (d * d)) + 4 * (d * (d * d)) + 72 * (d * d) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc 4 (d * d) (9 * L),
        Nat.mul_comm (d * d) (9 * L), Nat.mul_assoc 9 L (d * d),
        ← Nat.mul_assoc 4 9 (L * (d * d)),
        Nat.mul_assoc 4 (d * d) d, Nat.mul_assoc d d d,
        Nat.mul_assoc 4 (d * d) 18, Nat.mul_comm (d * d) 18,
        ← Nat.mul_assoc 4 18 (d * d)]
  have hr1 : 4 * ((3 * L + d) * (3 * L + d) * (3 * L + d)) =
      108 * (L * (L * L)) + 108 * (d * (L * L)) + 36 * (L * (d * d)) + 4 * (d * (d * d)) := by
    rw [lin_cube 3 L d]
    have c1 : 3 * 3 * 3 = 27 := rfl
    have c3 : 3 * 3 = 9 := rfl
    rw [c1, c3]
    have tLLd : L * (L * d) = d * (L * L) := by
      rw [← Nat.mul_assoc L L d, Nat.mul_comm (L * L) d]
    rw [tLLd]
    simp only [Nat.mul_add]
    omega
  have hr2 : 72 * ((3 * L + d) * (3 * L + d)) =
      648 * (L * L) + 432 * (L * d) + 72 * (d * d) := by
    rw [lin_sq 3 L d]
    have c3 : 3 * 3 = 9 := rfl
    have c4 : 2 * 3 = 6 := rfl
    rw [c3, c4]
    simp only [Nat.mul_add]
    omega
  rw [hl1, hl2, hl3, hr1, hr2]
  simp only [Nat.mul_add]
  omega

private theorem poly_L_ge_2m (m d : Nat) :
    27 * ((m + 1) * ((2 * m + d) * (2 * m + d)) + 4 * m * (2 * m + d)) +
      (d * d) * (9 * m + 4 * d + 9) =
      4 * ((3 * m + d) * (3 * m + d) * (3 * m + d)) + 36 * ((3 * m + d) * (3 * m + d)) := by
  have hl1 : (m + 1) * ((2 * m + d) * (2 * m + d)) =
      4 * (m * (m * m)) + 4 * (m * (m * d)) + m * (d * d) + 4 * (m * m) + 4 * (m * d) + d * d := by
    rw [lin_sq 2 m d]
    have h4a : 2 * 2 = 4 := rfl
    rw [h4a, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add,
        Nat.mul_left_comm m 4 (m * m), Nat.mul_left_comm m 4 (m * d)]
    omega
  have hl2 : 4 * m * (2 * m + d) = 8 * (m * m) + 4 * (m * d) := by
    rw [Nat.mul_add, Nat.mul_assoc 4 m (2 * m), Nat.mul_left_comm m 2 m,
        ← Nat.mul_assoc 4 2 (m * m), Nat.mul_assoc 4 m d]
  have hl3 : (d * d) * (9 * m + 4 * d + 9) =
      9 * (m * (d * d)) + 4 * (d * (d * d)) + 9 * (d * d) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (d * d) (9 * m), Nat.mul_assoc 9 m (d * d),
        Nat.mul_comm (d * d) (4 * d), Nat.mul_assoc 4 d (d * d), Nat.mul_comm (d * d) 9]
  have hr1 : 4 * ((3 * m + d) * (3 * m + d) * (3 * m + d)) =
      108 * (m * (m * m)) + 108 * (m * (m * d)) + 36 * (m * (d * d)) + 4 * (d * (d * d)) := by
    rw [lin_cube 3 m d]
    have c1 : 3 * 3 * 3 = 27 := rfl
    have c3 : 3 * 3 = 9 := rfl
    rw [c1, c3]
    simp only [Nat.mul_add]
    omega
  have hr2 : 36 * ((3 * m + d) * (3 * m + d)) =
      324 * (m * m) + 216 * (m * d) + 36 * (d * d) := by
    rw [lin_sq 3 m d]
    have c3 : 3 * 3 = 9 := rfl
    have c4 : 2 * 3 = 6 := rfl
    rw [c3, c4]
    simp only [Nat.mul_add]
    omega
  rw [hl1, hl2, hl3, hr1, hr2]
  simp only [Nat.mul_add]
  omega

private theorem mod3_cubic_0 (q : Nat) :
    4 * ((3 * q) * (3 * q) * (3 * q) + 9 * ((3 * q) * (3 * q))) =
      108 * (q * q * q + 3 * q * q) := by
  rw [mul2_cube 3 q, mul2_sq 3 q]
  have h27 : 3 * 3 * 3 = 27 := rfl
  have h9 : 3 * 3 = 9 := rfl
  rw [h27, h9]
  simp only [Nat.mul_add, Nat.mul_assoc]
  omega

private theorem mod3_cubic_1 (q : Nat) :
    4 * ((3 * q + 1) * (3 * q + 1) * (3 * q + 1) + 9 * ((3 * q + 1) * (3 * q + 1))) =
      108 * (q * q * q + 4 * q * q + 2 * q) + (36 * q + 40) := by
  rw [lin_cube 3 q 1, lin_sq 3 q 1]
  have c1 : 3 * 3 * 3 = 27 := rfl
  have c3 : 3 * 3 = 9 := rfl
  have c4 : 2 * 3 = 6 := rfl
  have c6 : 1 * 1 = 1 := rfl
  rw [c1, c3, c4, c6]
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  omega

private theorem mod3_cubic_2 (q : Nat) :
    4 * ((3 * q + 2) * (3 * q + 2) * (3 * q + 2) + 9 * ((3 * q + 2) * (3 * q + 2))) =
      108 * (q * q * q + 5 * q * q + 5 * q + 1) + (36 * q + 68) := by
  rw [lin_cube 3 q 2, lin_sq 3 q 2]
  have c1 : 3 * 3 * 3 = 27 := rfl
  have c3 : 3 * 3 = 9 := rfl
  have c4 : 2 * 3 = 6 := rfl
  have c5 : 2 * (2 * 2) = 8 := rfl
  have c6 : 2 * 2 = 4 := rfl
  rw [c1, c3, c4, c5, c6]
  have t1 : q * (q * 2) = 2 * (q * q) := by
    rw [← Nat.mul_assoc q q 2, Nat.mul_comm (q * q) 2]
  have t2 : q * 4 = 4 * q := Nat.mul_comm q 4
  have t3 : q * 2 = 2 * q := Nat.mul_comm q 2
  rw [t1, t2, t3]
  simp only [Nat.mul_add, Nat.mul_assoc]
  omega

private theorem D2_mod0 (q : Nat) : D2 (3 * q) = q * q * q + 3 * q * q := by
  have hm : (3 * q) % 3 = 0 := by omega
  have hd : (3 * q) / 3 = q := by omega
  dsimp only [D2]
  rw [ite_eq_left hm, hd]

private theorem D2_mod1 (q : Nat) : D2 (3 * q + 1) = q * q * q + 4 * q * q + 2 * q := by
  have hm0 : (3 * q + 1) % 3 ≠ 0 := by omega
  have hm1 : (3 * q + 1) % 3 = 1 := by omega
  have hd : (3 * q + 1) / 3 = q := by omega
  dsimp only [D2]
  rw [ite_eq_right hm0, ite_eq_left hm1, hd]

private theorem D2_mod2 (q : Nat) : D2 (3 * q + 2) = q * q * q + 5 * q * q + 5 * q + 1 := by
  have hm0 : (3 * q + 2) % 3 ≠ 0 := by omega
  have hm1 : (3 * q + 2) % 3 ≠ 1 := by omega
  have hd : (3 * q + 2) / 3 = q := by omega
  dsimp only [D2]
  rw [ite_eq_right hm0, ite_eq_right hm1, hd]

private theorem D2_formula_aux (q r : Nat) (hr : r < 3) :
    (q + 1) * M (3 * q + r - q) 2 + q * (3 * q + r - q) = D2 (3 * q + r) := by
  have h012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h012 with rfl | rfl | rfl
  · have hrem : 3 * q + 0 - q = 2 * q := by omega
    rw [hrem]
    change (q + 1) * M (2 * q) 2 + q * (2 * q) = D2 (3 * q)
    rw [D2_mod0, M2_even]
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    rw [Nat.mul_left_comm q 2 q]
    omega
  · have hrem : 3 * q + 1 - q = 2 * q + 1 := by omega
    rw [D2_mod1, hrem, M2_odd]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    rw [Nat.mul_left_comm q 2 q]
    omega
  · have hrem : 3 * q + 2 - q = 2 * (q + 1) := by omega
    rw [D2_mod2, hrem, M2_even]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
    rw [Nat.mul_left_comm q 2 q, Nat.mul_comm q 2]
    omega

theorem D2_formula_eq (n : Nat) :
    (n / 3 + 1) * M (n - n / 3) 2 + (n / 3) * (n - n / 3) = D2 n := by
  have h := D2_formula_aux (n / 3) (n % 3) (Nat.mod_lt n (by omega))
  rw [Nat.div_add_mod n 3] at h
  exact h

private theorem core_2m_ge_L (m L : Nat) (h : L ≤ 2 * m) :
    864 * ((m + 1) * M L 2 + m * L) +
      4 * ((2 * m - L) * (2 * m - L)) * (9 * L + (2 * m - L) + 18) ≤
    8 * (4 * ((m + L) * (m + L) * (m + L) + 9 * ((m + L) * (m + L)))) := by
  let d := 2 * m - L
  have hm : 2 * m = L + d := by omega
  have h2n : 2 * (m + L) = 3 * L + d := by omega
  have h4M : 4 * M L 2 ≤ L * L := by have hf := four_mul_M2 L; omega
  have h864 : 864 * ((m + 1) * M L 2 + m * L) ≤
      27 * (4 * (L + d + 2) * (L * L) + 16 * (L + d) * L) := by
    have hmul := mul_le_mul_left' (216 * (m + 1)) h4M
    have hL1 : 216 * (m + 1) * (4 * M L 2) = 864 * ((m + 1) * M L 2) := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (m + 1) 4 _, Nat.mul_left_comm 216 4 _, ← Nat.mul_assoc 4 216 _]
    have hm1 : 2 * (m + 1) = L + d + 2 := by omega
    have hR1 : 216 * (m + 1) * (L * L) = 27 * (4 * (L + d + 2) * (L * L)) := by
      calc 216 * (m + 1) * (L * L)
          = 27 * (4 * (2 * (m + 1)) * (L * L)) := by
              simp only [Nat.mul_assoc]
              rw [← Nat.mul_assoc 4 2 _, ← Nat.mul_assoc 27 (4 * 2) _]
        _ = 27 * (4 * (L + d + 2) * (L * L)) := by rw [hm1]
    have h864m : 864 * (m * L) = 27 * (16 * (L + d) * L) := by
      calc 864 * (m * L)
          = 27 * (16 * (2 * m) * L) := by
              simp only [Nat.mul_assoc]
              rw [← Nat.mul_assoc 16 2 _, ← Nat.mul_assoc 27 (16 * 2) _]
        _ = 27 * (16 * (L + d) * L) := by rw [hm]
    rw [hL1, hR1] at hmul
    rw [Nat.mul_add, Nat.mul_add, h864m]
    omega
  have hp := poly_2m_ge_L L d
  have h8_rhs : 8 * (4 * ((m + L) * (m + L) * (m + L) + 9 * ((m + L) * (m + L)))) =
      4 * ((3 * L + d) * (3 * L + d) * (3 * L + d)) + 72 * ((3 * L + d) * (3 * L + d)) := by
    have h222 : 8 * ((m + L) * ((m + L) * (m + L))) =
        (2 * (m + L)) * (2 * (m + L)) * (2 * (m + L)) := by
      rw [mul2_cube 2 (m + L), Nat.mul_assoc (m + L) (m + L) (m + L)]
    have h22 : 4 * ((m + L) * (m + L)) = (2 * (m + L)) * (2 * (m + L)) := by
      rw [mul2_sq 2 (m + L)]
    rw [Nat.mul_add, Nat.mul_add]
    have hc : 8 * (4 * ((m + L) * (m + L) * (m + L))) =
        4 * ((3 * L + d) * (3 * L + d) * (3 * L + d)) := by
      rw [Nat.mul_left_comm 8 4 _, Nat.mul_assoc (m + L) (m + L) (m + L), h222, h2n]
    have hq : 8 * (4 * (9 * ((m + L) * (m + L)))) = 72 * ((3 * L + d) * (3 * L + d)) := by
      rw [Nat.mul_left_comm 4 9 _, ← Nat.mul_assoc 8 9 _, h22, h2n]
    rw [hc, hq]
  rw [h8_rhs]
  change 864 * ((m + 1) * M L 2 + m * L) + 4 * (d * d) * (9 * L + d + 18) ≤ _
  omega

private theorem core_L_gt_2m (m L : Nat) (h : 2 * m < L) :
    108 * ((m + 1) * M L 2 + m * L) +
      ((L - 2 * m) * (L - 2 * m)) * (9 * m + 4 * (L - 2 * m) + 9) ≤
    4 * ((m + L) * (m + L) * (m + L) + 9 * ((m + L) * (m + L))) := by
  let d := L - 2 * m
  have hL : L = 2 * m + d := by omega
  have hn : m + L = 3 * m + d := by omega
  have h4M : 4 * M L 2 ≤ L * L := by have hf := four_mul_M2 L; omega
  have h108 : 108 * ((m + 1) * M L 2 + m * L) ≤
      27 * ((m + 1) * ((2 * m + d) * (2 * m + d)) + 4 * m * (2 * m + d)) := by
    have hm := mul_le_mul_left' (27 * (m + 1)) h4M
    have hL1 : 27 * (m + 1) * (4 * M L 2) = 108 * ((m + 1) * M L 2) := by
      simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm (m + 1) 4 _, ← Nat.mul_assoc 27 4 _]
    have hR1 : 27 * (m + 1) * (L * L) = 27 * ((m + 1) * ((2 * m + d) * (2 * m + d))) := by
      rw [Nat.mul_assoc 27 (m + 1) (L * L), hL]
    rw [hL1, hR1] at hm
    rw [Nat.mul_add, Nat.mul_add]
    have h108m : 108 * (m * L) = 27 * (4 * m * (2 * m + d)) := by
      rw [← hL, Nat.mul_assoc 4 m L, ← Nat.mul_assoc 27 4 (m * L)]
    omega
  have hp := poly_L_ge_2m m d
  have hrhs : 4 * ((3 * m + d) * (3 * m + d) * (3 * m + d)) + 36 * ((3 * m + d) * (3 * m + d)) =
      4 * ((m + L) * (m + L) * (m + L) + 9 * ((m + L) * (m + L))) := by
    rw [← hn, Nat.mul_add 4, ← Nat.mul_assoc 4 9 _]
  rw [← hrhs]
  change 108 * ((m + 1) * M L 2 + m * L) + (d * d) * (9 * m + 4 * d + 9) ≤ _
  omega

/-- Cubic upper bound `27 * ((m + 1) * M L 2 + m * L) ≤ n^3 + 9 * n^2`. -/
private theorem D2_core_ineq (m L : Nat) :
    27 * ((m + 1) * M L 2 + m * L) ≤
      (m + L) * (m + L) * (m + L) + 9 * ((m + L) * (m + L)) := by
  by_cases h : L ≤ 2 * m
  · have hc := core_2m_ge_L m L h
    omega
  · have hc := core_L_gt_2m m L (by omega)
    omega

private theorem D2_upper_bound_aux (m L q r : Nat) (hr : r < 3) (hdiv : m + L = 3 * q + r) :
    (m + 1) * M L 2 + m * L ≤ D2 (3 * q + r) := by
  have h012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h012 with rfl | rfl | rfl
  · change (m + 1) * M L 2 + m * L ≤ D2 (3 * q)
    rw [D2_mod0]
    have hcore := D2_core_ineq m L
    have hn3 : m + L = 3 * q := by omega
    rw [hn3] at hcore
    have h4 := mul_le_mul_left' 4 hcore
    rw [mod3_cubic_0 q] at h4
    omega
  · rw [D2_mod1]
    have hn1 : m + L = 3 * q + 1 := hdiv
    by_cases hmq : m = q
    · have hL : L = 2 * q + 1 := by omega
      rw [hmq, hL, M2_odd]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
      rw [Nat.mul_left_comm q 2 q]
      omega
    · by_cases hmq1 : m = q + 1
      · have hL : L = 2 * q := by omega
        rw [hmq1, hL, M2_even]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc]
        rw [Nat.mul_left_comm q 2 q]
        omega
      · by_cases hmlt : m < q
        · have h2mL : 2 * m < L := by omega
          have hc := core_L_gt_2m m L h2mL
          rw [hn1, mod3_cubic_1 q] at hc
          have hd4 : 4 ≤ L - 2 * m := by omega
          have hd16 : 16 ≤ (L - 2 * m) * (L - 2 * m) :=
            Nat.le_trans (by decide : 16 ≤ 4 * 4)
              (Nat.le_trans (mul_le_mul_right' 4 hd4) (mul_le_mul_left' (L - 2 * m) hd4))
          have h9m : 3 * q + 4 ≤ 9 * m + 4 * (L - 2 * m) + 9 := by omega
          have h16 := mul_le_mul_left' 16 h9m
          have hdef : 36 * q + 40 ≤
              ((L - 2 * m) * (L - 2 * m)) * (9 * m + 4 * (L - 2 * m) + 9) := by
            have h1 : 16 * (9 * m + 4 * (L - 2 * m) + 9) ≤
                ((L - 2 * m) * (L - 2 * m)) * (9 * m + 4 * (L - 2 * m) + 9) :=
              mul_le_mul_right' _ hd16
            omega
          omega
        · have hL2m : L ≤ 2 * m := by omega
          have hc := core_2m_ge_L m L hL2m
          rw [hn1, mod3_cubic_1 q] at hc
          have hd5 : 5 ≤ 2 * m - L := by omega
          have hd25 : 25 ≤ (2 * m - L) * (2 * m - L) :=
            Nat.le_trans (by decide : 25 ≤ 5 * 5)
              (Nat.le_trans (mul_le_mul_right' 5 hd5) (mul_le_mul_left' (2 * m - L) hd5))
          have h9L : 6 * q + 20 ≤ 9 * L + (2 * m - L) + 18 := by omega
          have hdef : 8 * (36 * q + 40) ≤
              4 * ((2 * m - L) * (2 * m - L)) * (9 * L + (2 * m - L) + 18) := by
            have h1 : 4 * 25 * (6 * q + 20) ≤
                4 * ((2 * m - L) * (2 * m - L)) * (9 * L + (2 * m - L) + 18) :=
              Nat.le_trans
                (mul_le_mul_right' (6 * q + 20) (mul_le_mul_left' 4 hd25))
                (mul_le_mul_left' (4 * ((2 * m - L) * (2 * m - L))) h9L)
            omega
          omega
  · rw [D2_mod2]
    have hn2 : m + L = 3 * q + 2 := hdiv
    by_cases hmq : m = q
    · have hL : L = 2 * (q + 1) := by omega
      rw [hmq, hL, M2_even]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
      rw [Nat.mul_left_comm q 2 q, Nat.mul_comm q 2]
      omega
    · by_cases hmq1 : m = q + 1
      · have hL : L = 2 * q + 1 := by omega
        rw [hmq1, hL, M2_odd]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
        rw [Nat.mul_left_comm q 2 q]
        omega
      · by_cases hmlt : m < q
        · have h2mL : 2 * m < L := by omega
          have hc := core_L_gt_2m m L h2mL
          rw [hn2, mod3_cubic_2 q] at hc
          have hd5 : 5 ≤ L - 2 * m := by omega
          have hd25 : 25 ≤ (L - 2 * m) * (L - 2 * m) :=
            Nat.le_trans (by decide : 25 ≤ 5 * 5)
              (Nat.le_trans (mul_le_mul_right' 5 hd5) (mul_le_mul_left' (L - 2 * m) hd5))
          have h9m : 3 * q + 5 ≤ 9 * m + 4 * (L - 2 * m) + 9 := by omega
          have h25 := mul_le_mul_left' 25 h9m
          have hdef : 36 * q + 68 ≤
              ((L - 2 * m) * (L - 2 * m)) * (9 * m + 4 * (L - 2 * m) + 9) := by
            have h1 : 25 * (9 * m + 4 * (L - 2 * m) + 9) ≤
                ((L - 2 * m) * (L - 2 * m)) * (9 * m + 4 * (L - 2 * m) + 9) :=
              mul_le_mul_right' _ hd25
            omega
          omega
        · have hL2m : L ≤ 2 * m := by omega
          have hc := core_2m_ge_L m L hL2m
          rw [hn2, mod3_cubic_2 q] at hc
          have hd4 : 4 ≤ 2 * m - L := by omega
          have hd16 : 16 ≤ (2 * m - L) * (2 * m - L) :=
            Nat.le_trans (by decide : 16 ≤ 4 * 4)
              (Nat.le_trans (mul_le_mul_right' 4 hd4) (mul_le_mul_left' (2 * m - L) hd4))
          have h9L : 6 * q + 22 ≤ 9 * L + (2 * m - L) + 18 := by omega
          have hdef : 8 * (36 * q + 68) ≤
              4 * ((2 * m - L) * (2 * m - L)) * (9 * L + (2 * m - L) + 18) := by
            have h1 : 4 * 16 * (6 * q + 22) ≤
                4 * ((2 * m - L) * (2 * m - L)) * (9 * L + (2 * m - L) + 18) :=
              Nat.le_trans
                (mul_le_mul_right' (6 * q + 22) (mul_le_mul_left' 4 hd16))
                (mul_le_mul_left' (4 * ((2 * m - L) * (2 * m - L))) h9L)
            omega
          omega

/-- Exact tight upper bound over all `(m, L)` for `T_2`:
    `(m + 1) * M L 2 + m * L ≤ D2 (m + L)`. -/
theorem D2_upper_bound_mL (m L : Nat) : (m + 1) * M L 2 + m * L ≤ D2 (m + L) := by
  have h := D2_upper_bound_aux m L ((m + L) / 3) ((m + L) % 3)
    (Nat.mod_lt _ (by omega)) (Nat.div_add_mod (m + L) 3).symm
  rw [Nat.div_add_mod (m + L) 3] at h
  exact h

/-- Exact upper bound for the 3-rule cubic system `T_2`:
    EVERY derivation from ANY word `u` of length `n` has length at most `D2 n`. -/
theorem T2_exact_upper_bound {u v : Word (Sym 2 Unit)} {d : Nat}
    (h : Deriv T2 u v d) : d ≤ D2 u.length := by
  have hd := permSweeper_deriv_upper_bound (revPi 2) (revPi 2) (revPi_inv 2)
    (fun _ hl => permSweeperRules_allValid 2 [()] (revPi 2) hl) h
  have hlen : u.length = countSweepers u + countData u := word_length_split u
  rw [hlen]
  exact Nat.le_trans hd (D2_upper_bound_mL (countSweepers u) (countData u))

/-- Exact tightness witness for `T_2`: for EVERY `n : Nat`, there exists a word `w`
    of length `n` and normal form `nf` with a derivation of length EXACTLY `D2 n`. -/
theorem T2_exact_witness (n : Nat) :
    ∃ w nf : Word (Sym 2 Unit),
      w.length = n ∧
      Deriv T2 w nf (D2 n) ∧
      IsNormalForm T2 nf := by
  let m := n / 3
  let L := n - n / 3
  have hmL : m + L = n := by omega
  rcases T_k_witness 2 (by omega) m L with ⟨w, nf, hlen, _, _, hd, hnf⟩
  dsimp only [m, L] at hd
  rw [hmL] at hlen
  rw [D2_formula_eq n] at hd
  exact ⟨w, nf, hlen, hd, hnf⟩

/-- Clean cubic polynomial bound for `T_2`: `27 * D2 n ≤ n^3 + 9 * n^2` for all `n`. -/
theorem D2_cubic_bound (n : Nat) : 27 * D2 n ≤ n * n * n + 9 * (n * n) := by
  rw [← D2_formula_eq n]
  have h := D2_core_ineq (n / 3) (n - n / 3)
  have hmL : n / 3 + (n - n / 3) = n := by omega
  rw [hmL] at h
  exact h

/-- Exact equality `27 * D2 (3 * q) = (3 * q)^3 + 9 * (3 * q)^2` when `3 ∣ n`. -/
theorem D2_cubic_tight_mod3 (q : Nat) :
    27 * D2 (3 * q) = (3 * q) * (3 * q) * (3 * q) + 9 * ((3 * q) * (3 * q)) := by
  rw [D2_mod0 q]
  have h := mod3_cubic_0 q
  omega

end ARXC30100


