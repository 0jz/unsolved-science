/-!
# MATH-10024: Ryser's Conjecture on Circulant Hadamard Matrices

Formalized milestone (Lean 4.36.0, core only, zero `sorry`, standard axioms only).

A circulant Hadamard matrix of order `n` is uniquely determined by its first row
`a : Fin n → Int` with `a i ∈ {-1, 1}` whose non-trivial cyclic autocorrelations vanish:
  `∀ k, 0 < k → k < n → ∑_{i < n} a i * a ((i + k) % n) = 0`.

Ryser's conjecture (1963) asserts that no circulant Hadamard matrix of order `n > 4` exists.

This file proves, with zero external dependencies beyond Lean 4 core:
1. `row_sum_sq`: For every `n`, any circulant Hadamard first row `a` satisfies
   `(∑_{i < n} a i)^2 = n`.
2. `alt_sum_sq`: For every even `n`, the alternating sum satisfies
   `(∑_{i < n} (-1)^i * a i)^2 = n`.
3. `order_eq_four_mul_sq`: Every circulant Hadamard matrix of order `n > 1` has
   order `n = 4 * k^2` for some positive integer `k ≥ 1`.
4. `exists_order_four`: Explicit witness `(-1, 1, 1, 1)` proving a circulant
   Hadamard matrix of order `n = 4` (`k = 1`) exists.
5. `no_order_sixteen`: Complete nonexistence proof for `n = 16` (`k = 2`), the
   smallest order `> 4` permitted by `n = 4 * k^2`, via the exact half-period
   negacyclic folding `v_i = (a_i - a_{i+8}) / 2 ∈ {-1, 0, 1}` for `i < 8`.
-/

namespace Math10024Ryser

/-- Sum of `f 0 + f 1 + ... + f (m - 1)` over `Int`. -/
def sumFin : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩

/-- Cyclic autocorrelation of `a : Fin n → Int` at shift `k : Nat`. -/
def autoCorr (n : Nat) (a : Fin n → Int) (k : Nat) : Int :=
  if h : n = 0 then 0
  else
    have hpos : 0 < n := Nat.pos_of_ne_zero h
    sumFin n (fun i => a i * a ⟨(i.val + k) % n, Nat.mod_lt _ hpos⟩)

/-- A vector `a : Fin n → Int` is the first row of a circulant Hadamard matrix of order `n`. -/
structure CirculantHadamard (n : Nat) (a : Fin n → Int) : Prop where
  pm_one : ∀ i : Fin n, a i = 1 ∨ a i = -1
  ortho : ∀ k : Nat, 0 < k → k < n → autoCorr n a k = 0

/-- Row sum `∑_{i < n} a i`. -/
def rowSum (n : Nat) (a : Fin n → Int) : Int :=
  sumFin n a

/-- Alternating sum `∑_{i < n} (-1)^i * a i`. -/
def altSum (n : Nat) (a : Fin n → Int) : Int :=
  sumFin n (fun i => if i.val % 2 = 0 then a i else -a i)

/-! ### Basic lemmas for `sumFin` -/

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

theorem sumFin_const_mul {m : Nat} (c : Int) (f : Fin m → Int) :
    sumFin m (fun i => c * f i) = c * sumFin m f := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih, Int.mul_add]

theorem sumFin_mul_const {m : Nat} (f : Fin m → Int) (c : Int) :
    sumFin m (fun i => f i * c) = sumFin m f * c := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih, Int.add_mul]

theorem sumFin_zero {m : Nat} : sumFin m (fun _ => (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumFin, ih]

theorem sumFin_one {m : Nat} : sumFin m (fun _ => (1 : Int)) = (m : Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_swap {m k : Nat} (f : Fin m → Fin k → Int) :
    sumFin m (fun i => sumFin k (fun j => f i j)) =
    sumFin k (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero
  | succ m ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

/-- Prefix sum `∑_{i < k} f i` for `k ≤ n` via explicit recursion. -/
def sumUpTo (n : Nat) (f : Fin n → Int) : (k : Nat) → k ≤ n → Int
  | 0, _ => 0
  | k + 1, hk => sumUpTo n f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

theorem sumUpTo_eq_sumFin {n : Nat} (f : Fin n → Int) :
    ∀ (k : Nat) (hk : k ≤ n),
      sumUpTo n f k hk = sumFin k (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo, sumFin]
    rw [ih (Nat.le_of_succ_le hk)]

theorem sumFin_eq_sumUpTo {n : Nat} (f : Fin n → Int) :
    sumFin n f = sumUpTo n f n (Nat.le_refl n) := by
  rw [sumUpTo_eq_sumFin]

theorem sumUpTo_split {n : Nat} (f : Fin n → Int) (r : Nat) (hr : r ≤ n) :
    ∀ (k : Nat) (hk : r + k ≤ n),
      sumUpTo n f (r + k) hk =
      sumUpTo n f r hr + sumFin k (fun j => f ⟨r + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt r) hk⟩) := by
  intro k hk
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    have hk' : r + k ≤ n := Nat.le_of_succ_le hk
    change sumUpTo n f (r + k + 1) hk = _
    simp only [sumUpTo, sumFin]
    rw [ih hk', Int.add_assoc]

/-- Cyclic shift invariance of `sumFin`: `∑_{j < n} f ((r + j) % n) = ∑_{j < n} f j`. -/
theorem sumFin_shift {n : Nat} (hpos : 0 < n) (r : Nat) (hr : r < n) (f : Fin n → Int) :
    sumFin n (fun j => f ⟨(r + j.val) % n, Nat.mod_lt _ hpos⟩) = sumFin n f := by
  have hle : n - r ≤ n := Nat.sub_le n r
  have lhs_eq :
      sumFin n (fun j => f ⟨(r + j.val) % n, Nat.mod_lt _ hpos⟩) =
      sumUpTo n (fun j => f ⟨(r + j.val) % n, Nat.mod_lt _ hpos⟩) ((n - r) + r) (by omega) := by
    rw [sumFin_eq_sumUpTo]
    congr 1
    omega
  rw [lhs_eq, sumUpTo_split _ (n - r) hle r (by omega)]
  have part1 :
      sumUpTo n (fun j => f ⟨(r + j.val) % n, Nat.mod_lt _ hpos⟩) (n - r) hle =
      sumFin (n - r) (fun j => f ⟨r + j.val, by omega⟩) := by
    rw [sumUpTo_eq_sumFin]
    apply sumFin_congr
    intro j
    have hlt : r + j.val < n := by omega
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt hlt)
  have part2 :
      sumFin r (fun j => f ⟨(r + ((n - r) + j.val)) % n, Nat.mod_lt _ hpos⟩) =
      sumUpTo n f r (Nat.le_of_lt hr) := by
    rw [sumUpTo_eq_sumFin]
    apply sumFin_congr
    intro j
    have heq : r + (n - r + j.val) = n + j.val := by omega
    have hmod : (n + j.val) % n = j.val := by
      rw [Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (Nat.lt_trans j.isLt hr)
    congr 1
    apply Fin.ext
    dsimp only
    rw [heq, hmod]
  rw [part1, part2]
  have rhs_eq : sumFin n f = sumUpTo n f (r + (n - r)) (by omega) := by
    rw [sumFin_eq_sumUpTo]
    congr 1
    omega
  rw [rhs_eq, sumUpTo_split f r (Nat.le_of_lt hr) (n - r) (by omega)]
  omega

/-! ### Theorem 1: Row-sum square identity -/

theorem autoCorr_zero {n : Nat} (a : Fin n → Int) (h : CirculantHadamard n a) :
    autoCorr n a 0 = (n : Int) := by
  by_cases hn : n = 0
  · subst hn; simp [autoCorr]
  · simp only [autoCorr, hn, ↓reduceDIte]
    have hsq : ∀ i : Fin n, a i * a ⟨(i.val + 0) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ = 1 := by
      intro i
      have hidx : (⟨(i.val + 0) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ : Fin n) = i := by
        apply Fin.ext
        simp [Nat.mod_eq_of_lt i.isLt]
      rw [hidx]
      rcases h.pm_one i with h1 | h1 <;> rw [h1] <;> decide
    rw [sumFin_congr hsq, sumFin_one]

/-- **Theorem 1**: For any circulant Hadamard matrix of order `n`, `(∑_i a_i)^2 = n`. -/
theorem row_sum_sq {n : Nat} (a : Fin n → Int) (h : CirculantHadamard n a) :
    rowSum n a * rowSum n a = (n : Int) := by
  by_cases hn : n = 0
  · subst hn; simp [rowSum, sumFin]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hexp : rowSum n a * rowSum n a =
        sumFin n (fun i => sumFin n (fun j => a i * a j)) := by
      unfold rowSum
      rw [← sumFin_mul_const]
      apply sumFin_congr
      intro i
      rw [← sumFin_const_mul]
    have hshift :
        sumFin n (fun i => sumFin n (fun j => a i * a j)) =
        sumFin n (fun i => sumFin n (fun k => a i * a ⟨(i.val + k.val) % n, Nat.mod_lt _ hpos⟩)) := by
      apply sumFin_congr
      intro i
      symm
      exact sumFin_shift hpos i.val i.isLt (fun j => a i * a j)
    rw [hexp, hshift, sumFin_swap]
    have hterm :
        sumFin n (fun k => sumFin n (fun i => a i * a ⟨(i.val + k.val) % n, Nat.mod_lt _ hpos⟩)) =
        sumFin n (fun k => if k.val = 0 then (n : Int) else 0) := by
      apply sumFin_congr
      intro k
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceIte]
        have h0 := autoCorr_zero a h
        simp only [autoCorr, hn, ↓reduceDIte] at h0
        simpa [hk] using h0
      · simp only [hk, ↓reduceIte]
        have hok := h.ortho k.val (Nat.pos_of_ne_zero hk) k.isLt
        simp only [autoCorr, hn, ↓reduceDIte] at hok
        exact hok
    rw [hterm, sumFin_eq_sumUpTo]
    have h1 : 1 ≤ n := hpos
    have hup : sumUpTo n (fun k => if k.val = 0 then (n : Int) else 0) n (Nat.le_refl n) =
        sumUpTo n (fun k => if k.val = 0 then (n : Int) else 0) (1 + (n - 1)) (by omega) := by
      congr 1; omega
    rw [hup, sumUpTo_split _ 1 h1 (n - 1) (by omega)]
    have hz : sumFin (n - 1) (fun j => if 1 + j.val = 0 then (n : Int) else 0) = 0 := by
      rw [sumFin_congr (g := fun _ => (0 : Int)) (fun j => by simp)]
      exact sumFin_zero
    rw [hz]
    simp [sumUpTo]

/-! ### Theorem 2: Alternating-sum square identity for even orders -/

/-- Sign helper `(-1)^m`. -/
def sgn (m : Nat) : Int := if m % 2 = 0 then 1 else -1

theorem sgn_mul_add_mod {n : Nat} (heven : n % 2 = 0) (i k : Nat) :
    sgn i * sgn ((i + k) % n) = sgn k := by
  have hmod : ((i + k) % n) % 2 = (i + k) % 2 := by
    have h2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
    exact Nat.mod_mod_of_dvd (i + k) h2
  unfold sgn
  rw [hmod]
  have hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hi with hi | hi <;> rcases hk with hk | hk <;> simp [hi, hk, Nat.add_mod]

/-- **Theorem 2**: For any even-order circulant Hadamard matrix, `(∑_i (-1)^i a_i)^2 = n`. -/
theorem alt_sum_sq {n : Nat} (heven : n % 2 = 0) (a : Fin n → Int) (h : CirculantHadamard n a) :
    altSum n a * altSum n a = (n : Int) := by
  by_cases hn : n = 0
  · subst hn; simp [altSum, sumFin]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have halt : altSum n a = sumFin n (fun i => sgn i.val * a i) := by
      unfold altSum sgn
      apply sumFin_congr
      intro i
      by_cases hi : i.val % 2 = 0 <;> simp [hi]
    rw [halt]
    have hexp :
        sumFin n (fun i => sgn i.val * a i) * sumFin n (fun i => sgn i.val * a i) =
        sumFin n (fun i => sumFin n (fun j => (sgn i.val * a i) * (sgn j.val * a j))) := by
      rw [← sumFin_mul_const]
      apply sumFin_congr
      intro i
      rw [← sumFin_const_mul]
    rw [hexp]
    have hshift :
        sumFin n (fun i => sumFin n (fun j => (sgn i.val * a i) * (sgn j.val * a j))) =
        sumFin n (fun i => sumFin n (fun k =>
          (sgn i.val * a i) * (sgn ((i.val + k.val) % n) * a ⟨(i.val + k.val) % n, Nat.mod_lt _ hpos⟩))) := by
      apply sumFin_congr
      intro i
      symm
      exact sumFin_shift hpos i.val i.isLt (fun j => (sgn i.val * a i) * (sgn j.val * a j))
    rw [hshift, sumFin_swap]
    have hterm :
        sumFin n (fun k => sumFin n (fun i =>
          (sgn i.val * a i) * (sgn ((i.val + k.val) % n) * a ⟨(i.val + k.val) % n, Nat.mod_lt _ hpos⟩))) =
        sumFin n (fun k => if k.val = 0 then (n : Int) else 0) := by
      apply sumFin_congr
      intro k
      have hrearr :
          sumFin n (fun i =>
            (sgn i.val * a i) * (sgn ((i.val + k.val) % n) * a ⟨(i.val + k.val) % n, Nat.mod_lt _ hpos⟩)) =
          sgn k.val * sumFin n (fun i => a i * a ⟨(i.val + k.val) % n, Nat.mod_lt _ hpos⟩) := by
        rw [← sumFin_const_mul]
        apply sumFin_congr
        intro i
        have hs := sgn_mul_add_mod heven i.val k.val
        rw [← hs]
        rw [Int.mul_assoc, ← Int.mul_assoc (a i), Int.mul_comm (a i) (sgn _), Int.mul_assoc, ← Int.mul_assoc]
      rw [hrearr]
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceIte, sgn, Nat.zero_mod, Int.one_mul]
        have h0 := autoCorr_zero a h
        simp only [autoCorr, hn, ↓reduceDIte] at h0
        simpa [hk] using h0
      · simp only [hk, ↓reduceIte]
        have hok := h.ortho k.val (Nat.pos_of_ne_zero hk) k.isLt
        simp only [autoCorr, hn, ↓reduceDIte] at hok
        rw [hok, Int.mul_zero]
    rw [hterm, sumFin_eq_sumUpTo]
    have h1 : 1 ≤ n := hpos
    have hup : sumUpTo n (fun k => if k.val = 0 then (n : Int) else 0) n (Nat.le_refl n) =
        sumUpTo n (fun k => if k.val = 0 then (n : Int) else 0) (1 + (n - 1)) (by omega) := by
      congr 1; omega
    rw [hup, sumUpTo_split _ 1 h1 (n - 1) (by omega)]
    have hz : sumFin (n - 1) (fun j => if 1 + j.val = 0 then (n : Int) else 0) = 0 := by
      rw [sumFin_congr (g := fun _ => (0 : Int)) (fun j => by simp)]
      exact sumFin_zero
    rw [hz]
    simp [sumUpTo]

/-! ### Theorem 3: Order reduction `n = 4 * k^2` for all `n > 1` -/

theorem sumFin_odd_mod2 {m : Nat} (f : Fin m → Int) (hodd : ∀ i, f i = 1 ∨ f i = -1) :
    sumFin m f % 2 = (m : Int) % 2 := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have ih' := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hodd ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rcases hodd ⟨m, Nat.lt_succ_self m⟩ with h1 | h1 <;> rw [h1] <;> omega

/-- **Theorem 3**: Every circulant Hadamard matrix of order `n > 1` has `n = 4 * k^2` for some `k ≥ 1`. -/
theorem order_eq_four_mul_sq {n : Nat} (hn : 1 < n) (a : Fin n → Int) (h : CirculantHadamard n a) :
    ∃ k : Nat, 0 < k ∧ n = 4 * k * k := by
  have hne : n ≠ 0 := by omega
  have hpos : 0 < n := by omega
  have h1 : autoCorr n a 1 = 0 := h.ortho 1 (by omega) hn
  simp only [autoCorr, hne, ↓reduceDIte] at h1
  have hodd : ∀ i : Fin n, a i * a ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩ = 1 ∨
      a i * a ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩ = -1 := by
    intro i
    rcases h.pm_one i with ha | ha <;> rcases h.pm_one ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩ with hb | hb <;>
      rw [ha, hb] <;> decide
  have hmod2 := sumFin_odd_mod2 _ hodd
  rw [h1] at hmod2
  have heven : n % 2 = 0 := by omega
  have hsq := row_sum_sq a h
  let s : Nat := (rowSum n a).natAbs
  have hs_sq : s * s = n := by
    have h1' : ((s : Int) * (s : Int)) = rowSum n a * rowSum n a := by
      simp only [s]
      exact Int.natAbs_mul_self
    rw [hsq] at h1'
    exact Int.ofNat.inj h1'
  have hs_even : s % 2 = 0 := by
    have hpar : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases hpar with h0 | hodd_s
    · exact h0
    · have hsq_odd : (s * s) % 2 = 1 := by
        rw [Nat.mul_mod, hodd_s]
      omega
  have hs_pos : 0 < s := by
    cases hs : s with
    | zero => rw [hs] at hs_sq; simp at hs_sq; omega
    | succ m => exact Nat.succ_pos m
  refine ⟨s / 2, by omega, ?_⟩
  have hs2 : s = 2 * (s / 2) := by omega
  have hmul : (2 * (s / 2)) * (2 * (s / 2)) = 4 * (s / 2) * (s / 2) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc (s / 2) 2 (s / 2), Nat.mul_comm (s / 2) 2,
        ← Nat.mul_assoc, ← Nat.mul_assoc]
  calc n = s * s := hs_sq.symm
    _ = (2 * (s / 2)) * (2 * (s / 2)) := by rw [← hs2]
    _ = 4 * (s / 2) * (s / 2) := hmul

/-! ### Theorem 4: Explicit circulant Hadamard matrix of order 4 -/

def witness4 : Fin 4 → Int
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

/-- **Theorem 4**: A circulant Hadamard matrix of order 4 exists (`(-1, 1, 1, 1)`). -/
theorem exists_order_four : ∃ a : Fin 4 → Int, CirculantHadamard 4 a := by
  refine ⟨witness4, ?_, ?_⟩
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ => right; rfl
    | 1, _ => left; rfl
    | 2, _ => left; rfl
    | 3, _ => left; rfl
  · intro k hk1 hk4
    match k, hk1, hk4 with
    | 1, _, _ => decide
    | 2, _, _ => decide
    | 3, _, _ => decide

/-! ### Theorem 5: Nonexistence of circulant Hadamard matrices of order 16 (`k = 2`) -/

/-- Negacyclic sign: `+1` if `i + k < 8`, else `-1`. -/
def negaSign (i k : Nat) : Int := if i + k < 8 then 1 else -1

/-- Length-8 negacyclic autocorrelation of `v : Fin 8 → Int` at shift `k`. -/
def negaCorr8 (v : Fin 8 → Int) (k : Nat) : Int :=
  sumFin 8 (fun i => negaSign i.val k * v i * v ⟨(i.val + k) % 8, Nat.mod_lt _ (by omega)⟩)

/-- Helper to extract the folded vector `v_i = (a_i - a_{i+8}) / 2` for `i < 8`. -/
def foldV (a : Fin 16 → Int) (i : Fin 8) : Int :=
  (a ⟨i.val, by omega⟩ - a ⟨i.val + 8, by omega⟩) / 2

theorem foldV_vals (a : Fin 16 → Int) (hpm : ∀ j : Fin 16, a j = 1 ∨ a j = -1) (i : Fin 8) :
    foldV a i = -1 ∨ foldV a i = 0 ∨ foldV a i = 1 := by
  unfold foldV
  rcases hpm ⟨i.val, by omega⟩ with h1 | h1 <;>
    rcases hpm ⟨i.val + 8, by omega⟩ with h2 | h2 <;>
    rw [h1, h2] <;> decide

theorem foldV_two_mul (a : Fin 16 → Int) (hpm : ∀ j : Fin 16, a j = 1 ∨ a j = -1) (i : Fin 8) :
    2 * foldV a i = a ⟨i.val, by omega⟩ - a ⟨i.val + 8, by omega⟩ := by
  unfold foldV
  rcases hpm ⟨i.val, by omega⟩ with h1 | h1 <;>
    rcases hpm ⟨i.val + 8, by omega⟩ with h2 | h2 <;>
    rw [h1, h2] <;> decide

theorem foldV_sq (a : Fin 16 → Int) (hpm : ∀ j : Fin 16, a j = 1 ∨ a j = -1) (i : Fin 8) :
    2 * (foldV a i * foldV a i) = 1 - a ⟨i.val, by omega⟩ * a ⟨i.val + 8, by omega⟩ := by
  unfold foldV
  rcases hpm ⟨i.val, by omega⟩ with h1 | h1 <;>
    rcases hpm ⟨i.val + 8, by omega⟩ with h2 | h2 <;>
    rw [h1, h2] <;> decide

/-- Explicit sum expansion for `sumFin 8`. -/
theorem sumFin8_eq (f : Fin 8 → Int) :
    sumFin 8 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
                 f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ := by
  simp [sumFin]

/-- Explicit sum expansion for `sumFin 16`. -/
theorem sumFin16_eq (f : Fin 16 → Int) :
    sumFin 16 f =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
      f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ +
      f ⟨8, by omega⟩ + f ⟨9, by omega⟩ + f ⟨10, by omega⟩ + f ⟨11, by omega⟩ +
      f ⟨12, by omega⟩ + f ⟨13, by omega⟩ + f ⟨14, by omega⟩ + f ⟨15, by omega⟩ := by
  simp [sumFin]

/-- The folded vector `v` of a `CirculantHadamard 16` has weight `∑ v_i^2 = 4`. -/
theorem foldV_weight (a : Fin 16 → Int) (h : CirculantHadamard 16 a) :
    sumFin 8 (fun i => foldV a i * foldV a i) = 4 := by
  have h8 := h.ortho 8 (by omega) (by omega)
  simp only [autoCorr, show (16 : Nat) ≠ 0 by omega, ↓reduceDIte] at h8
  have hhalf : 2 * sumFin 8 (fun i => a ⟨i.val, by omega⟩ * a ⟨i.val + 8, by omega⟩) =
      sumFin 16 (fun i => a i * a ⟨(i.val + 8) % 16, Nat.mod_lt _ (by omega)⟩) := by
    rw [sumFin8_eq, sumFin16_eq]
    simp only [Nat.reduceAdd, Nat.reduceMod]
    have hc0 : a ⟨8, by omega⟩ * a ⟨0, by omega⟩ = a ⟨0, by omega⟩ * a ⟨8, by omega⟩ := Int.mul_comm _ _
    have hc1 : a ⟨9, by omega⟩ * a ⟨1, by omega⟩ = a ⟨1, by omega⟩ * a ⟨9, by omega⟩ := Int.mul_comm _ _
    have hc2 : a ⟨10, by omega⟩ * a ⟨2, by omega⟩ = a ⟨2, by omega⟩ * a ⟨10, by omega⟩ := Int.mul_comm _ _
    have hc3 : a ⟨11, by omega⟩ * a ⟨3, by omega⟩ = a ⟨3, by omega⟩ * a ⟨11, by omega⟩ := Int.mul_comm _ _
    have hc4 : a ⟨12, by omega⟩ * a ⟨4, by omega⟩ = a ⟨4, by omega⟩ * a ⟨12, by omega⟩ := Int.mul_comm _ _
    have hc5 : a ⟨13, by omega⟩ * a ⟨5, by omega⟩ = a ⟨5, by omega⟩ * a ⟨13, by omega⟩ := Int.mul_comm _ _
    have hc6 : a ⟨14, by omega⟩ * a ⟨6, by omega⟩ = a ⟨6, by omega⟩ * a ⟨14, by omega⟩ := Int.mul_comm _ _
    have hc7 : a ⟨15, by omega⟩ * a ⟨7, by omega⟩ = a ⟨7, by omega⟩ * a ⟨15, by omega⟩ := Int.mul_comm _ _
    omega
  have hsum : 2 * sumFin 8 (fun i => foldV a i * foldV a i) +
      sumFin 8 (fun i => a ⟨i.val, by omega⟩ * a ⟨i.val + 8, by omega⟩) = 8 := by
    rw [← sumFin_const_mul, ← sumFin_add]
    have h1 : ∀ i : Fin 8, 2 * (foldV a i * foldV a i) + a ⟨i.val, by omega⟩ * a ⟨i.val + 8, by omega⟩ = 1 := by
      intro i
      have := foldV_sq a h.pm_one i
      omega
    rw [sumFin_congr h1, sumFin_one]
    rfl
  omega

theorem int_four_mul_triple (s x y : Int) :
    4 * (s * x * y) = s * ((2 * x) * (2 * y)) := by
  have h1 : (2 * x) * (2 * y) = 4 * (x * y) := by
    rw [Int.mul_assoc, Int.mul_comm x (2 * y), ← Int.mul_assoc, ← Int.mul_assoc]
    have : (2 : Int) * 2 = 4 := rfl
    rw [this, Int.mul_assoc, Int.mul_comm y x]
  rw [h1, Int.mul_assoc, Int.mul_comm s, ← Int.mul_assoc]
  exact Int.mul_comm _ _

theorem int_pos_sub_mul (x y z w : Int) :
    (x - y) * (z - w) = (x * z + y * w) - (x * w + y * z) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

theorem int_neg_sub_mul (x y z w : Int) :
    -1 * ((x - y) * (z - w)) = (x * w + y * z) - (x * z + y * w) := by
  rw [int_pos_sub_mul, Int.neg_one_mul]
  omega

/-- Identity relating `4 * negaCorr8 (foldV a) k` to `autoCorr 16 a k - autoCorr 16 a (k + 8)`. -/
theorem four_mul_negaCorr8 (a : Fin 16 → Int) (h : CirculantHadamard 16 a)
    (k : Nat) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    negaCorr8 (foldV a) k = 0 := by
  have hk_eq := h.ortho k (by omega) (by omega)
  have hk8_eq := h.ortho (k + 8) (by omega) (by omega)
  simp only [autoCorr, show (16 : Nat) ≠ 0 by omega, ↓reduceDIte] at hk_eq hk8_eq
  have h4 : 4 * negaCorr8 (foldV a) k =
      sumFin 8 (fun i =>
        (a ⟨i.val, by omega⟩ * a ⟨(i.val + k) % 16, Nat.mod_lt _ (by omega)⟩ +
         a ⟨i.val + 8, by omega⟩ * a ⟨(i.val + 8 + k) % 16, Nat.mod_lt _ (by omega)⟩) -
        (a ⟨i.val, by omega⟩ * a ⟨(i.val + (k + 8)) % 16, Nat.mod_lt _ (by omega)⟩ +
         a ⟨i.val + 8, by omega⟩ * a ⟨(i.val + 8 + (k + 8)) % 16, Nat.mod_lt _ (by omega)⟩)) := by
    unfold negaCorr8
    rw [← sumFin_const_mul]
    apply sumFin_congr
    intro i
    rw [int_four_mul_triple, foldV_two_mul a h.pm_one i,
        foldV_two_mul a h.pm_one ⟨(i.val + k) % 8, Nat.mod_lt _ (by omega)⟩]
    unfold negaSign
    by_cases hlt : i.val + k < 8
    · simp only [hlt, ↓reduceIte, Int.one_mul]
      have hm1 : (i.val + k) % 8 = i.val + k := Nat.mod_eq_of_lt hlt
      have hm2 : (i.val + k) % 16 = i.val + k := Nat.mod_eq_of_lt (by omega)
      have hm3 : (i.val + 8 + k) % 16 = i.val + k + 8 := by
        have : i.val + 8 + k = i.val + k + 8 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hm4 : (i.val + (k + 8)) % 16 = i.val + k + 8 := by
        have : i.val + (k + 8) = i.val + k + 8 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hm5 : (i.val + 8 + (k + 8)) % 16 = i.val + k := by
        have : i.val + 8 + (k + 8) = 16 + (i.val + k) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp only [hm1, hm2, hm3, hm4, hm5]
      exact int_pos_sub_mul _ _ _ _
    · simp only [hlt, ↓reduceIte]
      have hm1 : (i.val + k) % 8 = i.val + k - 8 := by omega
      have hm2 : (i.val + k) % 16 = i.val + k - 8 + 8 := by omega
      have hm3 : (i.val + 8 + k) % 16 = i.val + k - 8 := by omega
      have hm4 : (i.val + (k + 8)) % 16 = i.val + k - 8 := by omega
      have hm5 : (i.val + 8 + (k + 8)) % 16 = i.val + k - 8 + 8 := by omega
      simp only [hm1, hm2, hm3, hm4, hm5]
      exact int_neg_sub_mul _ _ _ _
  have hsplit16 : ∀ f : Fin 16 → Int,
      sumFin 16 f = sumFin 8 (fun i => f ⟨i.val, by omega⟩ + f ⟨i.val + 8, by omega⟩) := by
    intro f
    rw [sumFin16_eq, sumFin8_eq]
    simp only [Nat.reduceAdd]
    omega
  have hsub : ∀ f g : Fin 8 → Int,
      sumFin 8 (fun i => f i - g i) = sumFin 8 f - sumFin 8 g := by
    intro f g
    rw [sumFin8_eq, sumFin8_eq, sumFin8_eq]
    omega
  rw [hsub] at h4
  rw [← hsplit16 (fun i => a i * a ⟨(i.val + k) % 16, Nat.mod_lt _ (by omega)⟩),
      ← hsplit16 (fun i => a i * a ⟨(i.val + (k + 8)) % 16, Nat.mod_lt _ (by omega)⟩)] at h4
  omega

/-- Fast kernel-decidable exhaustive check over the split `E = (v0, v2, v4, v6)` and `O = (v1, v3, v5, v7)`
proving no `v ∈ {-1, 0, 1}^8` has weight 4 and `N_1 = N_2 = N_3 = 0`. -/
def vals3 : List Int := [-1, 0, 1]

def quads : List (Int × Int × Int × Int) :=
  vals3.flatMap fun a =>
  vals3.flatMap fun b =>
  vals3.flatMap fun c =>
  vals3.map fun d => (a, b, c, d)

def checkEvenOdd (e o : Int × Int × Int × Int) : Bool :=
  let (v0, v2, v4, v6) := e
  let (v1, v3, v5, v7) := o
  let we := v0*v0 + v2*v2 + v4*v4 + v6*v6
  let wo := v1*v1 + v3*v3 + v5*v5 + v7*v7
  if we + wo != 4 then true
  else
    let n2e := v0*v2 + v2*v4 + v4*v6 - v6*v0
    let n2o := v1*v3 + v3*v5 + v5*v7 - v7*v1
    if n2e + n2o != 0 then true
    else
      let n1 := v0*v1 + v1*v2 + v2*v3 + v3*v4 + v4*v5 + v5*v6 + v6*v7 - v7*v0
      let n3 := v0*v3 + v1*v4 + v2*v5 + v3*v6 + v4*v7 - v5*v0 - v6*v1 - v7*v2
      !(n1 == 0 && n3 == 0)

theorem no_nega8_bool :
    quads.all (fun e => quads.all (fun o => checkEvenOdd e o)) = true := by
  decide

theorem mem_vals3 {x : Int} (hx : x = -1 ∨ x = 0 ∨ x = 1) : x ∈ vals3 := by
  rcases hx with rfl | rfl | rfl <;> simp [vals3]

theorem mem_quads {a b c d : Int}
    (ha : a ∈ vals3) (hb : b ∈ vals3) (hc : c ∈ vals3) (hd : d ∈ vals3) :
    (a, b, c, d) ∈ quads := by
  unfold quads
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩

theorem no_nega8_solution (v : Fin 8 → Int)
    (hvals : ∀ i : Fin 8, v i = -1 ∨ v i = 0 ∨ v i = 1)
    (hw : sumFin 8 (fun i => v i * v i) = 4)
    (hn1 : negaCorr8 v 1 = 0)
    (hn2 : negaCorr8 v 2 = 0)
    (hn3 : negaCorr8 v 3 = 0) : False := by
  let v0 := v ⟨0, by omega⟩
  let v1 := v ⟨1, by omega⟩
  let v2 := v ⟨2, by omega⟩
  let v3 := v ⟨3, by omega⟩
  let v4 := v ⟨4, by omega⟩
  let v5 := v ⟨5, by omega⟩
  let v6 := v ⟨6, by omega⟩
  let v7 := v ⟨7, by omega⟩
  have he : (v0, v2, v4, v6) ∈ quads :=
    mem_quads (mem_vals3 (hvals ⟨0, by omega⟩)) (mem_vals3 (hvals ⟨2, by omega⟩))
              (mem_vals3 (hvals ⟨4, by omega⟩)) (mem_vals3 (hvals ⟨6, by omega⟩))
  have ho : (v1, v3, v5, v7) ∈ quads :=
    mem_quads (mem_vals3 (hvals ⟨1, by omega⟩)) (mem_vals3 (hvals ⟨3, by omega⟩))
              (mem_vals3 (hvals ⟨5, by omega⟩)) (mem_vals3 (hvals ⟨7, by omega⟩))
  have hchk : checkEvenOdd (v0, v2, v4, v6) (v1, v3, v5, v7) = true := by
    have h1 := List.all_eq_true.mp no_nega8_bool (v0, v2, v4, v6) he
    exact List.all_eq_true.mp h1 (v1, v3, v5, v7) ho
  rw [sumFin8_eq] at hw
  unfold negaCorr8 at hn1 hn2 hn3
  rw [sumFin8_eq] at hn1 hn2 hn3
  dsimp only at hn1 hn2 hn3
  simp only [negaSign, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, ↓reduceIte,
    Int.one_mul, Int.neg_one_mul, Int.neg_mul] at hn1 hn2 hn3
  have hw' : (v0*v0 + v2*v2 + v4*v4 + v6*v6) + (v1*v1 + v3*v3 + v5*v5 + v7*v7) = 4 := by
    change (v ⟨0, _⟩ * v ⟨0, _⟩ + v ⟨2, _⟩ * v ⟨2, _⟩ + v ⟨4, _⟩ * v ⟨4, _⟩ + v ⟨6, _⟩ * v ⟨6, _⟩) +
           (v ⟨1, _⟩ * v ⟨1, _⟩ + v ⟨3, _⟩ * v ⟨3, _⟩ + v ⟨5, _⟩ * v ⟨5, _⟩ + v ⟨7, _⟩ * v ⟨7, _⟩) = 4
    omega
  have hn1' : v0*v1 + v1*v2 + v2*v3 + v3*v4 + v4*v5 + v5*v6 + v6*v7 - v7*v0 = 0 := by
    change v ⟨0, _⟩ * v ⟨1, _⟩ + v ⟨1, _⟩ * v ⟨2, _⟩ + v ⟨2, _⟩ * v ⟨3, _⟩ + v ⟨3, _⟩ * v ⟨4, _⟩ +
           v ⟨4, _⟩ * v ⟨5, _⟩ + v ⟨5, _⟩ * v ⟨6, _⟩ + v ⟨6, _⟩ * v ⟨7, _⟩ - v ⟨7, _⟩ * v ⟨0, _⟩ = 0
    omega
  have hn2' : (v0*v2 + v2*v4 + v4*v6 - v6*v0) + (v1*v3 + v3*v5 + v5*v7 - v7*v1) = 0 := by
    change (v ⟨0, _⟩ * v ⟨2, _⟩ + v ⟨2, _⟩ * v ⟨4, _⟩ + v ⟨4, _⟩ * v ⟨6, _⟩ - v ⟨6, _⟩ * v ⟨0, _⟩) +
           (v ⟨1, _⟩ * v ⟨3, _⟩ + v ⟨3, _⟩ * v ⟨5, _⟩ + v ⟨5, _⟩ * v ⟨7, _⟩ - v ⟨7, _⟩ * v ⟨1, _⟩) = 0
    omega
  have hn3' : v0*v3 + v1*v4 + v2*v5 + v3*v6 + v4*v7 - v5*v0 - v6*v1 - v7*v2 = 0 := by
    change v ⟨0, _⟩ * v ⟨3, _⟩ + v ⟨1, _⟩ * v ⟨4, _⟩ + v ⟨2, _⟩ * v ⟨5, _⟩ + v ⟨3, _⟩ * v ⟨6, _⟩ +
           v ⟨4, _⟩ * v ⟨7, _⟩ - v ⟨5, _⟩ * v ⟨0, _⟩ - v ⟨6, _⟩ * v ⟨1, _⟩ - v ⟨7, _⟩ * v ⟨2, _⟩ = 0
    omega
  unfold checkEvenOdd at hchk
  simp only [hw', hn1', hn2', hn3', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, Bool.and_self, Bool.not_true] at hchk

/-- **Theorem 5**: No circulant Hadamard matrix of order 16 exists (`k = 2` case of Ryser's conjecture). -/
theorem no_order_sixteen : ¬ ∃ a : Fin 16 → Int, CirculantHadamard 16 a := by
  rintro ⟨a, ha⟩
  exact no_nega8_solution (foldV a)
    (foldV_vals a ha.pm_one)
    (foldV_weight a ha)
    (four_mul_negaCorr8 a ha 1 (by omega) (by omega))
    (four_mul_negaCorr8 a ha 2 (by omega) (by omega))
    (four_mul_negaCorr8 a ha 3 (by omega) (by omega))

end Math10024Ryser
