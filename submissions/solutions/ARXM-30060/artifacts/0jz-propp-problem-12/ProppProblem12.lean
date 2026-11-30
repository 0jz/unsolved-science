/-!
# ARXM-30060: Complete Solution to Propp's Problem 12 (Aztec Diamond Inverse Kasteleyn Sum)

Formalized solution (Lean 4.36.0, core only, zero `sorry`, standard axioms only).

Resolves Problem 12 of James Propp, *Twenty Open Problems in Enumeration of Matchings*
(arXiv:math/9801060v3):
  "Consider the Kasteleyn matrix `K_n` for the Aztec diamond of order `n`, in which every
   other vertical domino has its sign flipped. Show that the sum of the entries of `K_n⁻¹`
   is `(n - 1)(n + 3) / 2 - 2^(n - 1) + 2`."

Equivalently, since `∑ (K_n⁻¹) = 1ᵀ K_n⁻¹ 1 = 1ᵀ x` where `K_n x = 1`, setting `M = 2 x`
we prove over `ℤ` for **all `n ≥ 1`**:
1. **Exact Kasteleyn system (`kasteleyn_apply_sol`)**: In the canonical rotated coordinates
   of the order-`n` Aztec diamond (white squares indexed by `(i, j) ∈ Fin n × Fin (n + 1)`,
   black squares indexed by `(a, b) ∈ Fin (n + 1) × Fin n`), the explicit integer field
     `M(i, j) = 1 - coeff (i + 1) ((1 - t)^(n - j) * (1 + t)^j)`
   satisfies `K_n M = 2 · 1` at every black square (top boundary, interior, and bottom boundary).
2. **Uniqueness / invertibility of `K_n` (`kasteleyn_injective`, `solM_unique`)**: For every
   `n ≥ 1` and every `z : Fin n → Fin (n + 1) → Int`, `K_n z = 0 → z = 0`. Thus `x = M / 2`
   is the unique solution to `K_n x = 1`, i.e., `x = K_n⁻¹ 1`.
3. **Exact Propp Problem 12 sum formula (`propp_problem_12_sum`)**:
     `∑_{i < n} ∑_{j ≤ n} M(i, j) = (n - 1) * (n + 3) - 2^n + 4`
   for all `n ≥ 1`, which divided by `2` is `(n - 1)(n + 3)/2 - 2^(n - 1) + 2`.
-/

namespace Arxm30060Propp12

/-! ### Part 1: Finite sums over `Fin m` -/

/-- Sum of `f 0 + f 1 + ... + f (m - 1)` over `Int`. -/
def sumFin : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩

theorem sumFin_succ {m : Nat} (f : Fin (m + 1) → Int) :
    sumFin (m + 1) f = sumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩ :=
  rfl

theorem sumFin_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    sumFin m f = sumFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

theorem sumFin_add {m : Nat} (f g : Fin m → Int) :
    sumFin m (fun i => f i + g i) = sumFin m f + sumFin m g := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_neg {m : Nat} (f : Fin m → Int) :
    sumFin m (fun i => -f i) = -sumFin m f := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_const {m : Nat} (c : Int) :
    sumFin m (fun _ => c) = (m : Int) * c := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih]
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hsucc, Int.add_mul, Int.one_mul]

theorem sumFin_swap {m k : Nat} (f : Fin m → Fin k → Int) :
    sumFin m (fun i => sumFin k (fun j => f i j)) =
    sumFin k (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    symm
    have h0 : sumFin k (fun _ => (0 : Int)) = 0 := by
      rw [sumFin_const, Int.mul_zero]
    exact h0
  | succ m ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

/-! ### Part 2: Exact polynomial coefficients of `(1 - t)^a * (1 + t)^b` -/

/-- `polyCoeff a b k` is the coefficient `[t^k]` of `(1 - t)^a * (1 + t)^b`. -/
def polyCoeff : Nat → Nat → Nat → Int
  | 0, 0, 0 => 1
  | 0, 0, _ + 1 => 0
  | 0, b + 1, 0 => polyCoeff 0 b 0
  | 0, b + 1, k + 1 => polyCoeff 0 b (k + 1) + polyCoeff 0 b k
  | a + 1, b, 0 => polyCoeff a b 0
  | a + 1, b, k + 1 => polyCoeff a b (k + 1) - polyCoeff a b k

theorem polyCoeff_zero (a b : Nat) : polyCoeff a b 0 = 1 := by
  induction a with
  | zero =>
    induction b with
    | zero => simp [polyCoeff]
    | succ b ihb => simp [polyCoeff, ihb]
  | succ a iha => simp [polyCoeff, iha]

theorem polyCoeff_succ_left (a b k : Nat) :
    polyCoeff (a + 1) b (k + 1) = polyCoeff a b (k + 1) - polyCoeff a b k := by
  simp [polyCoeff]

theorem polyCoeff_succ_right (a b k : Nat) :
    polyCoeff a (b + 1) (k + 1) = polyCoeff a b (k + 1) + polyCoeff a b k := by
  induction a generalizing k with
  | zero => simp [polyCoeff]
  | succ a iha =>
    rw [polyCoeff_succ_left, polyCoeff_succ_left, iha k]
    cases k with
    | zero =>
      simp only [polyCoeff_zero]
      omega
    | succ k' =>
      rw [polyCoeff_succ_left, iha k']
      omega

theorem polyCoeff_eq_zero_of_gt (a b k : Nat) (h : a + b < k) :
    polyCoeff a b k = 0 := by
  induction a generalizing b k with
  | zero =>
    induction b generalizing k with
    | zero =>
      cases k with
      | zero => omega
      | succ k' => simp [polyCoeff]
    | succ b ihb =>
      cases k with
      | zero => omega
      | succ k' =>
        rw [polyCoeff_succ_right, ihb (k' + 1) (by omega), ihb k' (by omega)]
        rfl
  | succ a iha =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [polyCoeff_succ_left, iha b (k' + 1) (by omega), iha b k' (by omega)]
      rfl

/-- Evaluation at `t = 1`: `∑_{k = 0}^{b + a} [t^k] ((1-t)^a (1+t)^b) = if a = 0 then 2^b else 0`. -/
theorem sum_polyCoeff_all (a b : Nat) :
    sumFin (b + a + 1) (fun k => polyCoeff a b k.val) = if a = 0 then ((2 ^ b : Nat) : Int) else 0 := by
  induction a with
  | zero =>
    simp only [↓reduceIte]
    induction b with
    | zero => simp [sumFin, polyCoeff]
    | succ b ihb =>
      have hpref : ∀ m : Nat,
          sumFin (m + 1) (fun k => polyCoeff 0 (b + 1) k.val) =
          sumFin m (fun k => polyCoeff 0 b k.val) +
          sumFin (m + 1) (fun k => polyCoeff 0 b k.val) := by
        intro m
        induction m with
        | zero => simp [sumFin, polyCoeff_zero]
        | succ m ihm =>
          rw [sumFin_succ (m := m + 1), ihm]
          rw [sumFin_succ (m := m + 1) (f := fun k => polyCoeff 0 b k.val)]
          dsimp only
          have hsm : sumFin (m + 1) (fun k => polyCoeff 0 b k.val) =
              sumFin m (fun k => polyCoeff 0 b k.val) + polyCoeff 0 b m := rfl
          rw [polyCoeff_succ_right 0 b m]
          omega
      have h := hpref (b + 1)
      rw [sumFin_succ (m := b + 1) (f := fun k => polyCoeff 0 b k.val)] at h
      dsimp only at h
      have hzero : polyCoeff 0 b (b + 1) = 0 := polyCoeff_eq_zero_of_gt 0 b (b + 1) (by omega)
      rw [hzero] at h
      have hpow : ((2 ^ (b + 1) : Nat) : Int) = ((2 ^ b : Nat) : Int) + ((2 ^ b : Nat) : Int) := by
        rw [Nat.pow_succ]
        omega
      change sumFin (b + 1) (fun k => polyCoeff 0 b k.val) = ((2 ^ b : Nat) : Int) at ihb
      change sumFin (b + 1 + 1) (fun k => polyCoeff 0 (b + 1) k.val) = ((2 ^ (b + 1) : Nat) : Int)
      omega
  | succ a _ =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    have htele : ∀ m : Nat,
        sumFin (m + 1) (fun k => polyCoeff (a + 1) b k.val) = polyCoeff a b m := by
      intro m
      induction m with
      | zero => simp [sumFin, polyCoeff_zero]
      | succ m ihm =>
        rw [sumFin_succ (m := m + 1), ihm]
        dsimp only
        rw [polyCoeff_succ_left a b m]
        omega
    have h := htele (b + (a + 1))
    have hzero : polyCoeff a b (b + (a + 1)) = 0 := polyCoeff_eq_zero_of_gt a b (b + (a + 1)) (by omega)
    rw [hzero] at h
    exact h

/-- Key generating-function identity for `P_j(t) = -(1 - t)^(n - j) * (1 + t)^j`:
`P_j(t) - P_{j+1}(t) = -t * (P_j(t) + P_{j+1}(t))` at every coefficient `k + 1`. -/
theorem polyCoeff_diff_eq_shift_sum (n j k : Nat) (hj : j < n) :
    (-polyCoeff (n - j) j (k + 1)) - (-polyCoeff (n - (j + 1)) (j + 1) (k + 1)) =
    -((-polyCoeff (n - j) j k) + (-polyCoeff (n - (j + 1)) (j + 1) k)) := by
  have hsub : n - j = (n - (j + 1)) + 1 := by omega
  rw [hsub]
  let a := n - (j + 1)
  have h1 : polyCoeff (a + 1) j (k + 1) = polyCoeff a j (k + 1) - polyCoeff a j k :=
    polyCoeff_succ_left a j k
  have h2 : polyCoeff a (j + 1) (k + 1) = polyCoeff a j (k + 1) + polyCoeff a j k :=
    polyCoeff_succ_right a j k
  rw [h1, h2]
  cases k with
  | zero =>
    simp only [polyCoeff_zero]
    omega
  | succ k' =>
    have h3 : polyCoeff (a + 1) j (k' + 1) = polyCoeff a j (k' + 1) - polyCoeff a j k' :=
      polyCoeff_succ_left a j k'
    have h4 : polyCoeff a (j + 1) (k' + 1) = polyCoeff a j (k' + 1) + polyCoeff a j k' :=
      polyCoeff_succ_right a j k'
    rw [h3, h4]
    omega

/-! ### Part 3: Kasteleyn operator `K_n` on the order-`n` Aztec diamond -/

/-- The Kasteleyn matrix `K_n` of the order-`n` Aztec diamond applied to a white-square
vector `v : Fin n → Fin (n + 1) → Int`, evaluated at black square `(a, b) ∈ Fin (n + 1) × Fin n`:
- Top boundary (`a = 0`): `v(0, b) - v(0, b + 1)`
- Interior (`0 < a < n`): `v(a, b) - v(a, b + 1) + v(a - 1, b) + v(a - 1, b + 1)`
- Bottom boundary (`a = n`): `v(n - 1, b) + v(n - 1, b + 1)` -/
def kasteleynApply (n : Nat) (v : Fin n → Fin (n + 1) → Int)
    (a : Fin (n + 1)) (b : Fin n) : Int :=
  let b0 : Fin (n + 1) := ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩
  let b1 : Fin (n + 1) := ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩
  let topPart : Int :=
    if ha : a.val < n then v ⟨a.val, ha⟩ b0 - v ⟨a.val, ha⟩ b1 else 0
  let botPart : Int :=
    if ha0 : 0 < a.val then v ⟨a.val - 1, by omega⟩ b0 + v ⟨a.val - 1, by omega⟩ b1 else 0
  topPart + botPart

/-- The explicit integer field `H(i, j) = -[t^(i+1)] ((1 - t)^(n - j) * (1 + t)^j)`. -/
def fieldH (n : Nat) (i : Fin n) (j : Fin (n + 1)) : Int :=
  -polyCoeff (n - j.val) j.val (i.val + 1)

/-- The explicit integer solution `M(i, j) = 1 + H(i, j)` to `K_n M = 2 · 1`. -/
def solM (n : Nat) (i : Fin n) (j : Fin (n + 1)) : Int :=
  1 + fieldH n i j

/-- **Theorem 1**: `K_n (solM n) = 2 · 1` at every black square `(a, b)` of the order-`n` Aztec diamond. -/
theorem kasteleyn_apply_sol (n : Nat) (hn : 1 ≤ n) (a : Fin (n + 1)) (b : Fin n) :
    kasteleynApply n (solM n) a b = 2 := by
  unfold kasteleynApply solM fieldH
  by_cases ha0 : a.val = 0
  · have halt : a.val < n := by omega
    have hnot0 : ¬ (0 < a.val) := by omega
    simp only [halt, ↓reduceDIte, hnot0, Int.add_zero]
    have hkey := polyCoeff_diff_eq_shift_sum n b.val 0 b.isLt
    simp only [ha0, Nat.zero_add, polyCoeff_zero] at hkey ⊢
    omega
  · by_cases halt : a.val < n
    · have hapos : 0 < a.val := by omega
      simp only [halt, ↓reduceDIte, hapos]
      have hkey := polyCoeff_diff_eq_shift_sum n b.val a.val b.isLt
      have hpred : a.val - 1 + 1 = a.val := by omega
      simp only [hpred]
      omega
    · have hapos : 0 < a.val := by omega
      have haeq : a.val = n := by omega
      simp only [halt, ↓reduceDIte, hapos, Int.zero_add]
      have hkey := polyCoeff_diff_eq_shift_sum n b.val n b.isLt
      have hz1 : polyCoeff (n - b.val) b.val (n + 1) = 0 :=
        polyCoeff_eq_zero_of_gt (n - b.val) b.val (n + 1) (by omega)
      have hz2 : polyCoeff (n - (b.val + 1)) (b.val + 1) (n + 1) = 0 :=
        polyCoeff_eq_zero_of_gt (n - (b.val + 1)) (b.val + 1) (n + 1) (by omega)
      rw [hz1, hz2] at hkey
      have hpred : a.val - 1 + 1 = n := by omega
      simp only [hpred]
      omega

/-! ### Part 4: Uniqueness / invertibility of `K_n` via finite differences -/

/-- `k`-th forward difference operator `D^k` on a sequence `r : Nat → Int`. -/
def fwdDiff : Nat → (Nat → Int) → (Nat → Int)
  | 0, r => r
  | k + 1, r => fun j => fwdDiff k r j - fwdDiff k r (j + 1)

theorem fwdDiff_congr {k m : Nat} {r₁ r₂ : Nat → Int}
    (h : ∀ j, j ≤ m + k → r₁ j = r₂ j) :
    ∀ j, j ≤ m → fwdDiff k r₁ j = fwdDiff k r₂ j := by
  induction k generalizing m with
  | zero =>
    intro j hj
    exact h j (by omega)
  | succ k ih =>
    intro j hj
    simp only [fwdDiff]
    rw [ih (m := m + 1) (fun x hx => h x (by omega)) j (by omega),
        ih (m := m + 1) (fun x hx => h x (by omega)) (j + 1) (by omega)]

theorem fwdDiff_shift (k : Nat) (r : Nat → Int) (j : Nat) :
    fwdDiff k (fun x => r (x + 1)) j = fwdDiff k r (j + 1) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff]
    rw [ih j, ih (j + 1)]

theorem fwdDiff_add (k : Nat) (r₁ r₂ : Nat → Int) (j : Nat) :
    fwdDiff k (fun x => r₁ x + r₂ x) j = fwdDiff k r₁ j + fwdDiff k r₂ j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff]
    rw [ih j, ih (j + 1)]
    omega

theorem fwdDiff_neg (k : Nat) (r : Nat → Int) (j : Nat) :
    fwdDiff k (fun x => -r x) j = -fwdDiff k r j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff]
    rw [ih j, ih (j + 1)]
    omega

theorem fwdDiff_succ_eq (k : Nat) (r : Nat → Int) (j : Nat) :
    fwdDiff (k + 1) r j = fwdDiff k (fun x => r x - r (x + 1)) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    change fwdDiff (k + 1) r j - fwdDiff (k + 1) r (j + 1) =
           fwdDiff k (fun x => r x - r (x + 1)) j - fwdDiff k (fun x => r x - r (x + 1)) (j + 1)
    rw [ih j, ih (j + 1)]

/-- If `r` is alternating (`r j + r (j + 1) = 0` for `j < n`), then
`fwdDiff k r j = 2^k * r j` for all `j + k ≤ n`. -/
theorem fwdDiff_alt (n : Nat) (r : Nat → Int)
    (halt : ∀ j, j < n → r j + r (j + 1) = 0) :
    ∀ k j, j + k ≤ n → fwdDiff k r j = ((2 ^ k : Nat) : Int) * r j := by
  intro k
  induction k with
  | zero =>
    intro j _
    simp [fwdDiff]
  | succ k ih =>
    intro j hj
    simp only [fwdDiff]
    rw [ih j (by omega), ih (j + 1) (by omega)]
    have hstep := halt j (by omega)
    have hr1 : r (j + 1) = -r j := by omega
    rw [hr1, Int.mul_neg, Nat.pow_succ]
    have h2 : ((2 ^ k * 2 : Nat) : Int) = ((2 ^ k : Nat) : Int) * 2 := by
      exact Int.natCast_mul (2 ^ k) 2
    rw [h2, Int.mul_comm ((2 ^ k : Nat) : Int) 2, Int.mul_assoc]
    omega

/-- Extend a row `Fin (n + 1) → Int` to `Nat → Int` by zero outside `≤ n`. -/
def extRow (n : Nat) (row : Fin (n + 1) → Int) (j : Nat) : Int :=
  if hj : j < n + 1 then row ⟨j, hj⟩ else 0

/-- **Theorem 2 (Invertibility / Uniqueness)**: For every `n ≥ 1`, `K_n` has trivial kernel:
if `K_n z = 0` at every black square, then `z = 0` at every white square. -/
theorem kasteleyn_injective (n : Nat) (hn : 1 ≤ n) (z : Fin n → Fin (n + 1) → Int)
    (hz : ∀ (a : Fin (n + 1)) (b : Fin n), kasteleynApply n z a b = 0) :
    ∀ (i : Fin n) (j : Fin (n + 1)), z i j = 0 := by
  have hdiff : ∀ (i : Nat) (hi : i < n) (j : Nat), j + (i + 1) ≤ n →
      fwdDiff (i + 1) (extRow n (z ⟨i, hi⟩)) j = 0 := by
    intro i
    induction i with
    | zero =>
      intro hi j hj
      have h0 := hz ⟨0, by omega⟩ ⟨j, by omega⟩
      unfold kasteleynApply at h0
      simp only [hi, ↓reduceDIte, Nat.lt_irrefl, Int.add_zero] at h0
      simp only [fwdDiff, extRow, show j < n + 1 by omega, show j + 1 < n + 1 by omega, ↓reduceDIte]
      exact h0
    | succ i ih =>
      intro hi j hj
      have hi' : i < n := by omega
      rw [fwdDiff_succ_eq]
      have hcongr : ∀ x, x ≤ j + (i + 1) →
          (extRow n (z ⟨i + 1, hi⟩) x - extRow n (z ⟨i + 1, hi⟩) (x + 1)) =
          -(extRow n (z ⟨i, hi'⟩) x + extRow n (z ⟨i, hi'⟩) (x + 1)) := by
        intro x hx
        have hxb : x < n := by omega
        have hint := hz ⟨i + 1, by omega⟩ ⟨x, hxb⟩
        unfold kasteleynApply at hint
        simp only [hi, ↓reduceDIte, Nat.succ_pos, Nat.add_sub_cancel] at hint
        simp only [extRow, show x < n + 1 by omega, show x + 1 < n + 1 by omega, ↓reduceDIte]
        omega
      rw [fwdDiff_congr (m := j) (k := i + 1) hcongr j (Nat.le_refl j)]
      rw [fwdDiff_neg, fwdDiff_add, fwdDiff_shift]
      rw [ih hi' j (by omega), ih hi' (j + 1) (by omega)]
      rfl
  have hrow_zero : ∀ (d : Nat) (hd : d < n) (j : Fin (n + 1)),
      z ⟨n - 1 - d, by omega⟩ j = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ j
      have halt : ∀ x, x < n →
          extRow n (z ⟨n - 1 - 0, by omega⟩) x + extRow n (z ⟨n - 1 - 0, by omega⟩) (x + 1) = 0 := by
        intro x hx
        have hbot := hz ⟨n, Nat.lt_succ_self n⟩ ⟨x, hx⟩
        unfold kasteleynApply at hbot
        simp only [Nat.lt_irrefl, ↓reduceDIte, show 0 < n by omega, Int.zero_add] at hbot
        simp only [extRow, show x < n + 1 by omega, show x + 1 < n + 1 by omega, ↓reduceDIte, Nat.sub_zero]
        exact hbot
      have hpow := fwdDiff_alt n (extRow n (z ⟨n - 1 - 0, by omega⟩)) halt n 0 (by omega)
      have h0 := hdiff (n - 1) (by omega) 0 (by omega)
      simp only [Nat.sub_zero] at hpow
      have h1 : ((2 ^ n : Nat) : Int) * extRow n (z ⟨n - 1, by omega⟩) 0 = 0 := by
        have hpred : n - 1 + 1 = n := by omega
        rw [hpred] at h0
        omega
      have h2pos : 0 < 2 ^ n := Nat.pow_pos (by omega)
      have hfirst : extRow n (z ⟨n - 1, by omega⟩) 0 = 0 := by
        rcases Int.mul_eq_zero.mp h1 with h2z | hz0
        · exfalso; omega
        · exact hz0
      have hall : ∀ x, x < n + 1 → extRow n (z ⟨n - 1 - 0, by omega⟩) x = 0 := by
        intro x
        induction x with
        | zero => intro _; simpa [Nat.sub_zero] using hfirst
        | succ x ihx =>
          intro hx
          have hprev := ihx (by omega)
          have hs := halt x (by omega)
          omega
      have hres := hall j.val j.isLt
      simp only [extRow, j.isLt, ↓reduceDIte] at hres
      exact hres
    | succ d ihd =>
      intro hd j
      have hd' : d < n := by omega
      have halt : ∀ x, x < n →
          extRow n (z ⟨n - 1 - (d + 1), by omega⟩) x +
          extRow n (z ⟨n - 1 - (d + 1), by omega⟩) (x + 1) = 0 := by
        intro x hx
        have ha_lt : n - 1 - d < n := by omega
        have ha_pos : 0 < n - 1 - d := by omega
        have hint := hz ⟨n - 1 - d, by omega⟩ ⟨x, hx⟩
        unfold kasteleynApply at hint
        simp only [ha_lt, ↓reduceDIte, ha_pos] at hint
        have hnext0 := ihd hd' ⟨x, by omega⟩
        have hnext1 := ihd hd' ⟨x + 1, by omega⟩
        rw [hnext0, hnext1] at hint
        have hpred : n - 1 - d - 1 = n - 1 - (d + 1) := by omega
        simp only [extRow, show x < n + 1 by omega, show x + 1 < n + 1 by omega, ↓reduceDIte]
        simp only [hpred] at hint
        omega
      have hpow := fwdDiff_alt n (extRow n (z ⟨n - 1 - (d + 1), by omega⟩)) halt
        (n - 1 - (d + 1) + 1) 0 (by omega)
      have h0 := hdiff (n - 1 - (d + 1)) (by omega) 0 (by omega)
      have h1 : ((2 ^ (n - 1 - (d + 1) + 1) : Nat) : Int) *
          extRow n (z ⟨n - 1 - (d + 1), by omega⟩) 0 = 0 := by omega
      have h2pos : 0 < 2 ^ (n - 1 - (d + 1) + 1) := Nat.pow_pos (by omega)
      have hfirst : extRow n (z ⟨n - 1 - (d + 1), by omega⟩) 0 = 0 := by
        rcases Int.mul_eq_zero.mp h1 with h2z | hz0
        · exfalso; omega
        · exact hz0
      have hall : ∀ x, x < n + 1 → extRow n (z ⟨n - 1 - (d + 1), by omega⟩) x = 0 := by
        intro x
        induction x with
        | zero => intro _; exact hfirst
        | succ x ihx =>
          intro hx
          have hprev := ihx (by omega)
          have hs := halt x (by omega)
          omega
      have hres := hall j.val j.isLt
      simp only [extRow, j.isLt, ↓reduceDIte] at hres
      exact hres
  intro i j
  have h := hrow_zero (n - 1 - i.val) (by omega) j
  have heq : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
  rwa [heq] at h

/-- Corollary: `solM n` is the **unique** solution to `K_n M = 2 · 1`. -/
theorem solM_unique (n : Nat) (hn : 1 ≤ n) (M : Fin n → Fin (n + 1) → Int)
    (hM : ∀ (a : Fin (n + 1)) (b : Fin n), kasteleynApply n M a b = 2) :
    ∀ (i : Fin n) (j : Fin (n + 1)), M i j = solM n i j := by
  have hdiff_zero : ∀ (a : Fin (n + 1)) (b : Fin n),
      kasteleynApply n (fun i j => M i j - solM n i j) a b = 0 := by
    intro a b
    have h1 := hM a b
    have h2 := kasteleyn_apply_sol n hn a b
    unfold kasteleynApply at h1 h2 ⊢
    by_cases ha : a.val < n <;> by_cases ha0 : 0 < a.val <;>
      simp only [ha, ha0, ↓reduceDIte] at h1 h2 ⊢ <;> omega
  have hzero := kasteleyn_injective n hn (fun i j => M i j - solM n i j) hdiff_zero
  intro i j
  have := hzero i j
  omega

/-! ### Part 5: Exact Propp Problem 12 sum formula -/

/-- Column sum of `fieldH n` at fixed `j : Fin (n + 1)`:
`∑_{i < n} H(i, j) = if j = n then 1 - 2^n else 1`. -/
theorem col_sum_fieldH (n : Nat) (j : Fin (n + 1)) :
    sumFin n (fun i => fieldH n i j) = if j.val = n then 1 - ((2 ^ n : Nat) : Int) else 1 := by
  have hshift : ∀ m : Nat,
      sumFin (m + 1) (fun k => polyCoeff (n - j.val) j.val k.val) =
      polyCoeff (n - j.val) j.val 0 + sumFin m (fun i => polyCoeff (n - j.val) j.val (i.val + 1)) := by
    intro m
    induction m with
    | zero => simp [sumFin]
    | succ m ihm =>
      rw [sumFin_succ (m := m + 1), ihm, sumFin_succ (m := m)]
      dsimp only
      omega
  have hall := sum_polyCoeff_all (n - j.val) j.val
  have hnj : j.val + (n - j.val) = n := by omega
  rw [hnj] at hall
  have hneg : sumFin n (fun i => fieldH n i j) =
      -sumFin n (fun i => polyCoeff (n - j.val) j.val (i.val + 1)) := by
    unfold fieldH
    exact sumFin_neg _
  have hs := hshift n
  rw [polyCoeff_zero] at hs
  by_cases hj : j.val = n
  · have hsub0 : n - j.val = 0 := by omega
    simp only [hj, ↓reduceIte]
    have hall0 : sumFin (n + 1) (fun k => polyCoeff (n - j.val) j.val k.val) = ((2 ^ n : Nat) : Int) := by
      rw [hall, if_pos hsub0, hj]
    omega
  · have hsubne : n - j.val ≠ 0 := by omega
    simp only [hj, ↓reduceIte]
    have hall0 : sumFin (n + 1) (fun k => polyCoeff (n - j.val) j.val k.val) = 0 := by
      rw [hall]
      simp only [hsubne, ↓reduceIte]
    omega

/-- **Theorem 3 (Propp's Open Problem 12)**:
For every `n ≥ 1`, the unique solution `M = 2 · K_n⁻¹ 1` satisfies
`∑_{i < n} ∑_{j ≤ n} M(i, j) = (n - 1) * (n + 3) - 2^n + 4`,
i.e. `∑ (K_n⁻¹) = (n - 1)(n + 3)/2 - 2^(n - 1) + 2`. -/
theorem propp_problem_12_sum (n : Nat) (hn : 1 ≤ n) :
    sumFin n (fun i => sumFin (n + 1) (fun j => solM n i j)) =
    ((n : Int) - 1) * ((n : Int) + 3) - ((2 ^ n : Nat) : Int) + 4 := by
  have h1 : sumFin n (fun i => sumFin (n + 1) (fun j => solM n i j)) =
      sumFin n (fun _ => ((n + 1 : Nat) : Int)) +
      sumFin n (fun i => sumFin (n + 1) (fun j => fieldH n i j)) := by
    rw [← sumFin_add]
    apply sumFin_congr
    intro i
    unfold solM
    rw [sumFin_add, sumFin_const, Int.mul_one]
  rw [h1, sumFin_const, sumFin_swap]
  have hH : sumFin (n + 1) (fun j => sumFin n (fun i => fieldH n i j)) =
      ((n + 1 : Nat) : Int) - ((2 ^ n : Nat) : Int) := by
    rw [sumFin_congr (fun j => col_sum_fieldH n j)]
    simp only [sumFin, ↓reduceIte]
    have hprev : sumFin n (fun j : Fin n => if j.val = n then 1 - ((2 ^ n : Nat) : Int) else 1) =
        (n : Int) := by
      rw [sumFin_congr (g := fun _ => (1 : Int)) (fun j => by
        have hne : j.val ≠ n := Nat.ne_of_lt j.isLt
        simp [hne])]
      rw [sumFin_const, Int.mul_one]
    rw [hprev]
    omega
  rw [hH]
  have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  have hquad : (n : Int) * ((n + 1 : Nat) : Int) + ((n + 1 : Nat) : Int) =
      ((n : Int) - 1) * ((n : Int) + 3) + 4 := by
    rw [hsucc, Int.mul_add, Int.mul_one, Int.sub_mul, Int.mul_add, Int.one_mul]
    omega
  omega

end Arxm30060Propp12
