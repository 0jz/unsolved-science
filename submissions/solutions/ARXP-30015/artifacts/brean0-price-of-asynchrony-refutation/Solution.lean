/-!
# ARXP-30015 · Open Problem 6.1 ("Price of Asynchrony") Refutation

Paper:
  Seven open problems in applied combinatorics (arXiv:2303.11464v1),
  Section 6: Price of Asynchrony (`Sections/ratfish.tex`, lines 46-78),
  Open Problem 6.1 (lines 75-77).

Verbatim Problem Statement (`Sections/ratfish.tex`, line 76):
  "Let M be a n x n real matrix with p(M) = lambda < 1 partitioned into an
   l x l array of blocks. Is it the case that for all elements delta of
   [k]^{l x l} with zero diagonals, rho(M^{(delta)}) <= lambda^{1/(k+1)}?
   If not, is there some function f : (0,1) x N -> (0,1) such that
   rho(M^{(delta)}) <= f(lambda, k)?"

Exact Definitions Checked in `Sections/ratfish.tex`:
  1. `p(M)` in Open Problem 6.1 is a typographical slip for the spectral radius
     `rho(M)` (lines 34, 48, 52, 67, 142, 148).
  2. For a delay matrix `delta` with zero diagonal (`delta_{ii} = 0`) and any
     `kappa >= max_{i,j} delta_{ij}`, `M^{(delta, kappa)}` (line 49) is the linear
     operator on `R^{(kappa+1)n}` mapping `(x^{(kappa)}, ..., x^{(0)})` to
     `(x^{(kappa+1)}, ..., x^{(1)})`, where
       `x_i^{(kappa+1)} = sum_j M_{ij} x_j^{(kappa - delta_{ji})}`.
     By Lemma 6.1 (line 52), `rho(M^{(delta, kappa)})` does not depend on
     `kappa >= max delta` and is denoted `rho(M^{(delta)})`.

Summary of Formalized Results (Refuting BOTH Parts of Open Problem 6.1):
  1. Pure Lean 4 core (`Init` only, no Mathlib) algebraic hierarchy (`Ring`,
     `IntegralDomain`, `OrderedField`, `RingHom`) and constructive Archimedean
     `OrderedField` instance `RatQ` embedding into every `OrderedField F`.
  2. Parametric 2x2 counterexample family `pMat lam k m` with symmetric positive
     off-diagonal delay `pDelta k = [[0, k], [k, 0]]` over any `OrderedField F`,
     valid whenever `0 < lam < 1`, `1 <= k`, `3 <= m`, and
     `1 < lam * (2 * m - lam)`:
       - Exact Cayley-Hamilton identity `(M - lam*I)(M - nu*I) = 0` with
         `0 < nu < lam < 1` and explicit eigenvector `(1, m)` for `lam`. Over
         any integral domain `K` extending `F` (e.g. `R` or `C`), every
         eigenvalue of `M` belongs to `{lam, nu}` and `lam` is achieved, so
         `rho(M) = lam < 1`.
       - For every `kappa >= k`, `asyncOp M (pDelta k)` has an explicit nonzero
         eigenvector `pHistVec` with eigenvalue `m >= 3 > 1` (and iterates grow
         as `m^t`), so `rho(M^{(delta, kappa)}) >= m`.
  3. Concrete specialization `lam = 1/5`, `k = 1`, `m = 3` (`nu = 7/41`,
     `M0 = [[-14/5, 1], [-1827/205, 130/41]]`, `delta0 = [[0, 1], [1, 0]]`),
     refuting Part 1 both unconditionally over `RatQ` (`concrete_refutation_part1_ratQ`,
     showing `lam1_5 < 1 < 3^2` and `r^2 <= lam1_5 -> r < 3` with no square-root
     existence assumption) and over any extension with `r^2 = 1/5`
     (`concrete_refutation_part1`: `r < 1 < 3 <= rho(M0^{(delta0)})`).
  4. Auxiliary involution witness `MA = (1/5)[[13, 14], [-12, -13]]` satisfying
     `MA^2 = (1/25) I_2` (`rho(MA) = 1/5`), with `deltaA = [[0, 1], [0, 0]]`
     having explicit nonzero eigenvector `(-3, 6, 1, -2)` for eigenvalue `-3`.
  5. Complete refutation of Part 2:
       - No function `f : (0, 1) x N -> (0, 1)` can satisfy the bound in any
         `OrderedField F`.
       - More strongly, in any Archimedean `OrderedField F` (such as `Q` or `R`),
         for EVERY `lam` in `(0, 1)` and EVERY `k >= 1`, `rho(M^{(delta)})` is
         unbounded above, ruling out ANY bounding function `f : (0, 1) x N -> F`.

Explicit Scope:
  ONLY Open Problem 6.1 (Section 6, `Sections/ratfish.tex`) of arXiv:2303.11464v1
  is formalized and refuted. Sections 1-5 and Section 7 are NOT addressed.
-/

namespace ARXP30015

-- ============================================================================
-- 1. Pure-Core Algebraic Hierarchy (`Ring`, `IntegralDomain`, `OrderedField`)
-- ============================================================================

class Ring (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  neg_add : ∀ a : R, add (neg a) a = zero
  sub_eq_add_neg : ∀ a b : R, sub a b = add a (neg b)
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  mul_add : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

instance {R : Type} [Ring R] : Add R := ⟨Ring.add⟩
instance {R : Type} [Ring R] : Neg R := ⟨Ring.neg⟩
instance {R : Type} [Ring R] : Sub R := ⟨Ring.sub⟩
instance {R : Type} [Ring R] : Mul R := ⟨Ring.mul⟩
instance {R : Type} [Ring R] : OfNat R 0 := ⟨Ring.zero⟩
instance {R : Type} [Ring R] : OfNat R 1 := ⟨Ring.one⟩

class IntegralDomain (K : Type) extends Ring K where
  one_ne_zero : (1 : K) ≠ 0
  mul_eq_zero : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0

class OrderedField (F : Type) extends IntegralDomain F, LT F, LE F where
  inv : F → F
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * inv a = 1
  le_iff_lt_or_eq : ∀ a b : F, a ≤ b ↔ a < b ∨ a = b
  lt_irrefl : ∀ a : F, ¬ (a < a)
  lt_trans : ∀ a b c : F, a < b → b < c → a < c
  lt_total : ∀ a b : F, a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ a b c : F, a < b → c + a < c + b
  mul_pos : ∀ a b : F, 0 < a → 0 < b → 0 < a * b

namespace Alg

theorem add_assoc {R : Type} [Ring R] (a b c : R) : (a + b) + c = a + (b + c) :=
  Ring.add_assoc a b c

theorem add_comm {R : Type} [Ring R] (a b : R) : a + b = b + a :=
  Ring.add_comm a b

theorem zero_add {R : Type} [Ring R] (a : R) : (0 : R) + a = a :=
  Ring.zero_add a

theorem neg_add {R : Type} [Ring R] (a : R) : -a + a = 0 :=
  Ring.neg_add a

theorem sub_eq_add_neg {R : Type} [Ring R] (a b : R) : a - b = a + -b :=
  Ring.sub_eq_add_neg a b

theorem mul_assoc {R : Type} [Ring R] (a b c : R) : (a * b) * c = a * (b * c) :=
  Ring.mul_assoc a b c

theorem mul_comm {R : Type} [Ring R] (a b : R) : a * b = b * a :=
  Ring.mul_comm a b

theorem one_mul {R : Type} [Ring R] (a : R) : (1 : R) * a = a :=
  Ring.one_mul a

theorem mul_add {R : Type} [Ring R] (a b c : R) : a * (b + c) = a * b + a * c :=
  Ring.mul_add a b c

theorem add_zero {R : Type} [Ring R] (a : R) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg {R : Type} [Ring R] (a : R) : a + -a = 0 := by
  rw [add_comm, neg_add]

theorem mul_one {R : Type} [Ring R] (a : R) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem add_mul {R : Type} [Ring R] (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_left_comm {R : Type} [Ring R] (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem mul_right_comm {R : Type} [Ring R] (a b c : R) : (a * b) * c = (a * c) * b := by
  rw [mul_assoc, mul_comm b c, ← mul_assoc]

theorem add_left_comm {R : Type} [Ring R] (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem add_right_comm {R : Type} [Ring R] (a b c : R) : (a + b) + c = (a + c) + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem add_left_cancel {R : Type} [Ring R] {a b c : R} (h : c + a = c + b) : a = b := by
  have h1 := congrArg (fun x => -c + x) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {R : Type} [Ring R] {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem zero_mul {R : Type} [Ring R] (a : R) : (0 : R) * a = 0 := by
  have h : (0 : R) * a + 0 * a = 0 * a + 0 := by
    calc
      (0 : R) * a + 0 * a = (0 + 0) * a := (add_mul 0 0 a).symm
      _ = 0 * a := by rw [zero_add]
      _ = 0 * a + 0 := (add_zero _).symm
  exact add_left_cancel h

theorem mul_zero {R : Type} [Ring R] (a : R) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem eq_neg_of_add_eq_zero {R : Type} [Ring R] {a b : R} (h : a + b = 0) : a = -b := by
  have h1 : a + b = -b + b := by rw [h, neg_add]
  exact add_right_cancel h1

theorem neg_mul {R : Type} [Ring R] (a b : R) : (-a) * b = -(a * b) := by
  apply eq_neg_of_add_eq_zero
  rw [← add_mul, neg_add, zero_mul]

theorem mul_neg {R : Type} [Ring R] (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg {R : Type} [Ring R] (a : R) : -(-a) = a :=
  (eq_neg_of_add_eq_zero (add_neg a)).symm

theorem neg_zero {R : Type} [Ring R] : -(0 : R) = 0 :=
  (eq_neg_of_add_eq_zero (add_zero (0 : R))).symm

theorem neg_add_distrib {R : Type} [Ring R] (a b : R) : -(a + b) = -a + -b := by
  apply Eq.symm
  apply eq_neg_of_add_eq_zero
  calc
    (-a + -b) + (a + b) = (-a + a) + (-b + b) := by
      rw [add_assoc, add_left_comm (-b) a b, ← add_assoc (-a) a (-b + b)]
    _ = 0 + 0 := by rw [neg_add, neg_add]
    _ = 0 := add_zero 0

theorem sub_self {R : Type} [Ring R] (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg]

theorem sub_zero {R : Type} [Ring R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub {R : Type} [Ring R] (a : R) : (0 : R) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem mul_sub {R : Type} [Ring R] (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul {R : Type} [Ring R] (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem sub_eq_zero_iff {R : Type} [Ring R] (a b : R) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    rw [sub_eq_add_neg] at h
    have h1 := eq_neg_of_add_eq_zero h
    rw [neg_neg] at h1
    exact h1
  · intro h
    rw [h, sub_self]

theorem neg_sub {R : Type} [Ring R] (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add_distrib, neg_neg, add_comm, ← sub_eq_add_neg]

theorem sum4_cancel {R : Type} [Ring R] (x y z w : R) :
    ((x + -y) + (-z + w)) + ((z + y + -x) + -w) = 0 := by
  rw [← add_assoc (x + -y) (-z) w]
  rw [add_assoc ((x + -y) + -z) w ((z + y + -x) + -w)]
  rw [add_left_comm w (z + y + -x) (-w)]
  rw [add_neg, add_zero]
  rw [add_assoc z y (-x)]
  rw [add_assoc (x + -y) (-z) (z + (y + -x))]
  rw [← add_assoc (-z) z (y + -x), neg_add, zero_add]
  rw [add_assoc x (-y) (y + -x), ← add_assoc (-y) y (-x), neg_add, zero_add, add_neg]

def ofNat {R : Type} [Ring R] : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 2 => ofNat (n + 1) + 1

theorem ofNat_zero {R : Type} [Ring R] : (ofNat 0 : R) = 0 := rfl
theorem ofNat_one {R : Type} [Ring R] : (ofNat 1 : R) = 1 := rfl

theorem ofNat_succ {R : Type} [Ring R] (n : Nat) : (ofNat (n + 1) : R) = ofNat n + 1 := by
  cases n with
  | zero => simp only [ofNat, zero_add]
  | succ k => rfl

theorem ofNat_add {R : Type} [Ring R] (a b : Nat) :
    (ofNat (a + b) : R) = ofNat a + ofNat b := by
  induction b with
  | zero => simp only [Nat.add_zero, ofNat_zero, add_zero]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := rfl
    rw [h1, ofNat_succ, ih, ofNat_succ, add_assoc]

theorem ofNat_mul {R : Type} [Ring R] (a b : Nat) :
    (ofNat (a * b) : R) = ofNat a * ofNat b := by
  induction b with
  | zero => simp only [Nat.mul_zero, ofNat_zero, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih, ofNat_succ, mul_add, mul_one]

def rpow {R : Type} [Ring R] (x : R) : Nat → R
  | 0 => 1
  | n + 1 => rpow x n * x

theorem rpow_zero {R : Type} [Ring R] (x : R) : rpow x 0 = 1 := rfl
theorem rpow_succ {R : Type} [Ring R] (x : R) (n : Nat) : rpow x (n + 1) = rpow x n * x := rfl

theorem rpow_one {R : Type} [Ring R] (x : R) : rpow x 1 = x := by
  rw [rpow_succ, rpow_zero, one_mul]

theorem rpow_add {R : Type} [Ring R] (x : R) (a b : Nat) :
    rpow x (a + b) = rpow x a * rpow x b := by
  induction b with
  | zero => simp only [Nat.add_zero, rpow_zero, mul_one]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := rfl
    rw [h1, rpow_succ, ih, rpow_succ, mul_assoc]

theorem lt_irrefl {F : Type} [OrderedField F] (a : F) : ¬ (a < a) :=
  OrderedField.lt_irrefl a

theorem lt_trans {F : Type} [OrderedField F] {a b c : F} (h1 : a < b) (h2 : b < c) : a < c :=
  OrderedField.lt_trans a b c h1 h2

theorem lt_total {F : Type} [OrderedField F] (a b : F) : a < b ∨ a = b ∨ b < a :=
  OrderedField.lt_total a b

theorem le_iff_lt_or_eq {F : Type} [OrderedField F] (a b : F) : a ≤ b ↔ a < b ∨ a = b :=
  OrderedField.le_iff_lt_or_eq a b

theorem add_lt_add_left {F : Type} [OrderedField F] {a b : F} (h : a < b) (c : F) :
    c + a < c + b :=
  OrderedField.add_lt_add_left a b c h

theorem mul_pos {F : Type} [OrderedField F] {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  OrderedField.mul_pos a b ha hb

theorem mul_inv_cancel {F : Type} [OrderedField F] {a : F} (ha : a ≠ 0) :
    a * OrderedField.inv a = 1 :=
  OrderedField.mul_inv_cancel a ha

theorem lt_asymm {F : Type} [OrderedField F] {a b : F} (h : a < b) : ¬ (b < a) :=
  fun hba => lt_irrefl a (lt_trans h hba)

theorem ne_of_lt {F : Type} [OrderedField F] {a b : F} (h : a < b) : a ≠ b := by
  intro hab
  rw [hab] at h
  exact lt_irrefl b h

theorem ne_of_gt {F : Type} [OrderedField F] {a b : F} (h : b < a) : a ≠ b :=
  fun hab => ne_of_lt h hab.symm

theorem le_refl {F : Type} [OrderedField F] (a : F) : a ≤ a :=
  (le_iff_lt_or_eq a a).mpr (Or.inr rfl)

theorem le_of_lt {F : Type} [OrderedField F] {a b : F} (h : a < b) : a ≤ b :=
  (le_iff_lt_or_eq a b).mpr (Or.inl h)

theorem le_trans {F : Type} [OrderedField F] {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (le_iff_lt_or_eq a b).mp h1 with hlt1 | rfl
  · rcases (le_iff_lt_or_eq b c).mp h2 with hlt2 | rfl
    · exact le_of_lt (lt_trans hlt1 hlt2)
    · exact le_of_lt hlt1
  · exact h2

theorem lt_of_le_of_lt {F : Type} [OrderedField F] {a b c : F} (h1 : a ≤ b) (h2 : b < c) :
    a < c := by
  rcases (le_iff_lt_or_eq a b).mp h1 with hlt | rfl
  · exact lt_trans hlt h2
  · exact h2

theorem lt_of_lt_of_le {F : Type} [OrderedField F] {a b c : F} (h1 : a < b) (h2 : b ≤ c) :
    a < c := by
  rcases (le_iff_lt_or_eq b c).mp h2 with hlt | rfl
  · exact lt_trans h1 hlt
  · exact h1

theorem not_lt_of_le {F : Type} [OrderedField F] {a b : F} (h : a ≤ b) : ¬ (b < a) :=
  fun hba => lt_irrefl a (lt_of_le_of_lt h hba)

theorem not_le_of_lt {F : Type} [OrderedField F] {a b : F} (h : a < b) : ¬ (b ≤ a) :=
  fun hba => not_lt_of_le hba h

theorem add_lt_add_right {F : Type} [OrderedField F] {a b : F} (h : a < b) (c : F) :
    a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add {F : Type} [OrderedField F] {a b c d : F} (h1 : a < b) (h2 : c < d) :
    a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_le_add_left {F : Type} [OrderedField F] {a b : F} (h : a ≤ b) (c : F) :
    c + a ≤ c + b := by
  rcases (le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt (add_lt_add_left hlt c)
  · exact le_refl _

theorem add_le_add_right {F : Type} [OrderedField F] {a b : F} (h : a ≤ b) (c : F) :
    a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {F : Type} [OrderedField F] {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem lt_of_add_lt_add_left {F : Type} [OrderedField F] {a b c : F} (h : c + a < c + b) :
    a < b := by
  have h1 := add_lt_add_left h (-c)
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem sub_pos_iff {F : Type} [OrderedField F] (a b : F) : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := add_lt_add_right h a
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-a)
    rw [add_neg, ← sub_eq_add_neg] at h1
    exact h1

theorem neg_pos_of_neg {F : Type} [OrderedField F] {a : F} (h : a < 0) : 0 < -a := by
  have h1 := add_lt_add_right h (-a)
  rw [zero_add, add_neg] at h1
  exact h1

theorem neg_lt_zero_of_pos {F : Type} [OrderedField F] {a : F} (h : 0 < a) : -a < 0 := by
  have h1 := add_lt_add_right h (-a)
  rw [zero_add, add_neg] at h1
  exact h1

theorem zero_lt_one {F : Type} [OrderedField F] : (0 : F) < 1 := by
  rcases lt_total (0 : F) 1 with h | h | h
  · exact h
  · exact absurd h.symm IntegralDomain.one_ne_zero
  · have hneg : (0 : F) < -1 := neg_pos_of_neg h
    have hmul : (0 : F) < (-1 : F) * (-1) := mul_pos hneg hneg
    rw [neg_mul, mul_neg, neg_neg, one_mul] at hmul
    exact absurd (lt_trans hmul h) (lt_irrefl 0)

theorem mul_lt_mul_of_pos_left {F : Type} [OrderedField F] {a b c : F}
    (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply (sub_pos_iff (c * a) (c * b)).mp
  rw [← mul_sub]
  exact mul_pos hc ((sub_pos_iff a b).mpr h)

theorem mul_lt_mul_of_pos_right {F : Type} [OrderedField F] {a b c : F}
    (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {F : Type} [OrderedField F] {a b c : F}
    (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rcases (le_iff_lt_or_eq 0 c).mp hc with hcp | hcz
  · rcases (le_iff_lt_or_eq a b).mp h with hlt | rfl
    · exact le_of_lt (mul_lt_mul_of_pos_left hlt hcp)
    · exact le_refl _
  · rw [← hcz, zero_mul, zero_mul]
    exact le_refl 0

theorem mul_le_mul_of_nonneg_right {F : Type} [OrderedField F] {a b c : F}
    (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem lt_of_mul_lt_mul_pos_right {F : Type} [OrderedField F] {a b c : F}
    (h : a * c < b * c) (hc : 0 < c) : a < b := by
  rcases lt_total a b with hab | rfl | hba
  · exact hab
  · exact absurd h (lt_irrefl _)
  · exact absurd (lt_trans h (mul_lt_mul_of_pos_right hba hc)) (lt_irrefl _)

theorem inv_pos {F : Type} [OrderedField F] {a : F} (ha : 0 < a) : 0 < OrderedField.inv a := by
  rcases lt_total (0 : F) (OrderedField.inv a) with hi | hi | hi
  · exact hi
  · have hmul := mul_inv_cancel (ne_of_gt ha)
    rw [← hi, mul_zero] at hmul
    exact absurd hmul.symm IntegralDomain.one_ne_zero
  · have hneg : (0 : F) < -OrderedField.inv a := neg_pos_of_neg hi
    have hprod : (0 : F) < a * (-OrderedField.inv a) := mul_pos ha hneg
    rw [mul_neg, mul_inv_cancel (ne_of_gt ha)] at hprod
    have hneg1 : (-1 : F) < 0 := neg_lt_zero_of_pos zero_lt_one
    exact absurd (lt_trans hprod hneg1) (lt_irrefl 0)

theorem inv_unique {F : Type} [OrderedField F] {x y : F} (hx : x ≠ 0) (h : x * y = 1) :
    y = OrderedField.inv x := by
  calc
    y = 1 * y := (one_mul y).symm
    _ = (x * OrderedField.inv x) * y := by rw [mul_inv_cancel hx]
    _ = OrderedField.inv x * (x * y) := by rw [mul_comm x (OrderedField.inv x), mul_assoc]
    _ = OrderedField.inv x * 1 := by rw [h]
    _ = OrderedField.inv x := mul_one _

theorem inv_mul {F : Type} [OrderedField F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    OrderedField.inv (a * b) = OrderedField.inv a * OrderedField.inv b := by
  have hab : a * b ≠ 0 := by
    intro h0
    rcases IntegralDomain.mul_eq_zero a b h0 with ha0 | hb0
    · exact ha ha0
    · exact hb hb0
  apply Eq.symm
  apply inv_unique hab
  calc
    (a * b) * (OrderedField.inv a * OrderedField.inv b)
        = (a * OrderedField.inv a) * (b * OrderedField.inv b) := by
          rw [mul_assoc, mul_left_comm b (OrderedField.inv a) (OrderedField.inv b), ← mul_assoc]
    _ = 1 * 1 := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
    _ = 1 := one_mul 1

theorem ofNat_nonneg {F : Type} [OrderedField F] (n : Nat) : (0 : F) ≤ ofNat n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [ofNat_succ]
    have h0 := add_le_add ih (le_of_lt (zero_lt_one (F := F)))
    rw [add_zero] at h0
    exact h0

theorem ofNat_pos {F : Type} [OrderedField F] {n : Nat} (hn : 0 < n) : (0 : F) < ofNat n := by
  cases n with
  | zero => exfalso; omega
  | succ k =>
    rw [ofNat_succ]
    have h1 := add_le_add_right (ofNat_nonneg (F := F) k) (1 : F)
    rw [zero_add] at h1
    exact lt_of_lt_of_le zero_lt_one h1

theorem ofNat_lt_ofNat {F : Type} [OrderedField F] {a b : Nat} (h : a < b) :
    (ofNat a : F) < ofNat b := by
  have hd : b = a + (b - a) := by omega
  have hpos : 0 < b - a := by omega
  rw [hd, ofNat_add]
  have hlt := add_lt_add_left (ofNat_pos (F := F) hpos) (ofNat a)
  rw [add_zero] at hlt
  exact hlt

theorem ofNat_le_ofNat {F : Type} [OrderedField F] {a b : Nat} (h : a ≤ b) :
    (ofNat a : F) ≤ ofNat b := by
  by_cases heq : a = b
  · rw [heq]; exact le_refl _
  · exact le_of_lt (ofNat_lt_ofNat (by omega))

theorem one_le_rpow {F : Type} [OrderedField F] {x : F} (hx : 1 ≤ x) (n : Nat) :
    (1 : F) ≤ rpow x n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    rw [rpow_succ]
    have h0x : (0 : F) ≤ x := le_trans (le_of_lt zero_lt_one) hx
    have h1 := mul_le_mul_of_nonneg_right ih h0x
    rw [one_mul] at h1
    exact le_trans hx h1

theorem le_rpow_of_pos {F : Type} [OrderedField F] {x : F} (hx : 1 ≤ x) {n : Nat} (hn : 1 ≤ n) :
    x ≤ rpow x n := by
  cases n with
  | zero => exfalso; omega
  | succ k =>
    rw [rpow_succ]
    have h1 : 1 ≤ rpow x k := one_le_rpow hx k
    have h0x : (0 : F) ≤ x := le_trans (le_of_lt zero_lt_one) hx
    have h2 := mul_le_mul_of_nonneg_right h1 h0x
    rw [one_mul] at h2
    exact h2

theorem lt_one_of_rpow_lt_one {F : Type} [OrderedField F] {r : F}
    (k : Nat) (hpow : rpow r (k + 1) < 1) : r < 1 := by
  rcases lt_total r 1 with hlt | heq | hgt
  · exact hlt
  · have h1 : (1 : F) ≤ r := by rw [heq]; exact le_refl 1
    exact absurd (one_le_rpow h1 (k + 1)) (not_le_of_lt hpow)
  · exact absurd (one_le_rpow (le_of_lt hgt) (k + 1)) (not_le_of_lt hpow)

theorem one_lt_mul_of_one_lt {F : Type} [OrderedField F] {a b : F}
    (ha : 1 < a) (hb : 1 < b) : 1 < a * b := by
  have ha0 : (0 : F) < a := lt_trans zero_lt_one ha
  have h1 : a < a * b := by
    have := mul_lt_mul_of_pos_left hb ha0
    rw [mul_one] at this
    exact this
  exact lt_trans ha h1

end Alg

structure RingHom (A B : Type) [Ring A] [Ring B] where
  toFun : A → B
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b : A, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b : A, toFun (a * b) = toFun a * toFun b

namespace RingHom

def id (R : Type) [Ring R] : RingHom R R where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

theorem map_neg {A B : Type} [Ring A] [Ring B] (f : RingHom A B) (a : A) :
    f.toFun (-a) = -(f.toFun a) := by
  apply Alg.eq_neg_of_add_eq_zero
  rw [← f.map_add, Alg.neg_add, f.map_zero]

theorem map_sub {A B : Type} [Ring A] [Ring B] (f : RingHom A B) (a b : A) :
    f.toFun (a - b) = f.toFun a - f.toFun b := by
  rw [Alg.sub_eq_add_neg, f.map_add, f.map_neg, ← Alg.sub_eq_add_neg]

theorem map_ofNat {A B : Type} [Ring A] [Ring B] (f : RingHom A B) (n : Nat) :
    f.toFun (Alg.ofNat n) = Alg.ofNat n := by
  induction n with
  | zero => exact f.map_zero
  | succ k ih => rw [Alg.ofNat_succ, f.map_add, ih, f.map_one, Alg.ofNat_succ]

theorem map_rpow {A B : Type} [Ring A] [Ring B] (f : RingHom A B) (x : A) (n : Nat) :
    f.toFun (Alg.rpow x n) = Alg.rpow (f.toFun x) n := by
  induction n with
  | zero => exact f.map_one
  | succ k ih => rw [Alg.rpow_succ, f.map_mul, ih, Alg.rpow_succ]

end RingHom

-- ============================================================================
-- 2. Constructive Archimedean Ordered Field `RatQ`
-- ============================================================================

private theorem int_add_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [Int.mul_comm, Int.mul_add, Int.mul_comm c a, Int.mul_comm c b]

private theorem int_mul_one (a : Int) : a * 1 = a := by
  rw [Int.mul_comm, Int.one_mul]

private theorem int_zero_mul (a : Int) : 0 * a = 0 := by
  rw [Int.mul_comm, Int.mul_zero]

private theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem int_mul_right_comm (a b c : Int) : (a * b) * c = (a * c) * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

private theorem int_neg_mul (a b : Int) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← int_add_mul]
    have h0 : a + -a = 0 := by omega
    rw [h0, int_zero_mul]
  omega

private theorem int_mul_neg (a b : Int) : a * (-b) = -(a * b) := by
  rw [Int.mul_comm, int_neg_mul, Int.mul_comm]

private theorem int_ofNat_mul (m n : Nat) :
    Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := by
  change (m : Int) * (n : Int) = ((m * n : Nat) : Int)
  induction m with
  | zero =>
    have h0 : ((0 : Nat) : Int) = 0 := by omega
    rw [h0, Nat.zero_mul, h0, int_zero_mul]
  | succ k ih =>
    have hs : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have hm : (k + 1) * n = k * n + n := Nat.succ_mul k n
    have ha : ((k * n + n : Nat) : Int) = ((k * n : Nat) : Int) + (n : Int) := by omega
    rw [hs, int_add_mul, ih, Int.one_mul, hm, ha]

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change 0 < (m : Int) at ha
      change 0 < (n : Int) at hb
      have hm : 0 < m := by omega
      have hn : 0 < n := by omega
      have hmn : 0 < m * n := Nat.mul_pos hm hn
      rw [int_ofNat_mul]
      change 0 < ((m * n : Nat) : Int)
      omega
    | negSucc _ => exfalso; omega
  | negSucc _ => exfalso; omega

private theorem int_mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · by_cases hb : b = 0
    · exact Or.inr hb
    · exfalso
      by_cases hap : 0 < a
      · by_cases hbp : 0 < b
        · have := int_mul_pos hap hbp; omega
        · have hbn : 0 < -b := by omega
          have hp := int_mul_pos hap hbn
          rw [int_mul_neg] at hp
          omega
      · have han : 0 < -a := by omega
        by_cases hbp : 0 < b
        · have hp := int_mul_pos han hbp
          rw [int_neg_mul] at hp
          omega
        · have hbn : 0 < -b := by omega
          have hp := int_mul_pos han hbn
          rw [int_neg_mul, int_mul_neg] at hp
          omega

private theorem int_mul_cancel_pos {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have h0 : (a - b) * c = 0 := by
    have hs : a - b = a + -b := by omega
    rw [hs, int_add_mul, int_neg_mul]
    omega
  rcases int_mul_eq_zero h0 with hab | hc0
  · omega
  · exfalso; omega

private theorem int_lt_of_mul_lt_pos {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    by_cases heq : a = b
    · rw [heq] at h; omega
    · have hpos : 0 < a - b := by omega
      have hp := int_mul_pos hpos hc
      have hs : a - b = a + -b := by omega
      rw [hs, int_add_mul, int_neg_mul] at hp
      omega

private theorem int_mul_lt_mul_pos {a b c : Int} (hc : 0 < c) (h : a < b) : a * c < b * c := by
  have hpos : 0 < b - a := by omega
  have hp := int_mul_pos hpos hc
  have hs : b - a = b + -a := by omega
  rw [hs, int_add_mul, int_neg_mul] at hp
  omega

structure QRaw where
  num : Int
  denPred : Nat

def QRaw.den (a : QRaw) : Int := (a.denPred : Int) + 1

private theorem qraw_den_pos (a : QRaw) : 0 < a.den := by
  unfold QRaw.den
  omega

def QRel (a b : QRaw) : Prop := a.num * b.den = b.num * a.den

private theorem qrel_refl (a : QRaw) : QRel a a := rfl

private theorem qrel_symm {a b : QRaw} (h : QRel a b) : QRel b a := h.symm

private theorem qrel_trans {a b c : QRaw} (hab : QRel a b) (hbc : QRel b c) : QRel a c := by
  unfold QRel at *
  apply int_mul_cancel_pos (qraw_den_pos b)
  calc
    (a.num * c.den) * b.den = (a.num * b.den) * c.den := int_mul_right_comm _ _ _
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := int_mul_right_comm _ _ _
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = (c.num * a.den) * b.den := int_mul_right_comm _ _ _

abbrev RatQ : Type := Quot QRel

private theorem q_rep (x : RatQ) : ∃ a : QRaw, Quot.mk QRel a = x :=
  @Quot.ind QRaw QRel (fun q => ∃ a : QRaw, Quot.mk QRel a = q) (fun a => ⟨a, rfl⟩) x

private def liftQ2 {β : Sort u} (f : QRaw → QRaw → β)
    (h1 : ∀ a₁ a₂ b, QRel a₁ a₂ → f a₁ b = f a₂ b)
    (h2 : ∀ a b₁ b₂, QRel b₁ b₂ → f a b₁ = f a b₂) : RatQ → RatQ → β :=
  Quot.lift (fun a => Quot.lift (f a) (fun b₁ b₂ hb => h2 a b₁ b₂ hb))
    (fun a₁ a₂ ha => funext (fun q =>
      @Quot.ind QRaw QRel
        (fun q => Quot.lift (f a₁) (fun b₁ b₂ hb => h2 a₁ b₁ b₂ hb) q =
                  Quot.lift (f a₂) (fun b₁ b₂ hb => h2 a₂ b₁ b₂ hb) q)
        (fun b => h1 a₁ a₂ b ha) q))

private def qZeroRaw : QRaw := ⟨0, 0⟩
private def qOneRaw : QRaw := ⟨1, 0⟩

private def qAddRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.denPred * b.denPred + a.denPred + b.denPred⟩

private def qNegRaw (a : QRaw) : QRaw := ⟨-a.num, a.denPred⟩
private def qSubRaw (a b : QRaw) : QRaw := qAddRaw a (qNegRaw b)

private def qMulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.denPred * b.denPred + a.denPred + b.denPred⟩

private def qInvRaw (a : QRaw) : QRaw :=
  match a.num with
  | Int.ofNat 0 => ⟨0, 0⟩
  | Int.ofNat (k + 1) => ⟨a.den, k⟩
  | Int.negSucc k => ⟨-a.den, k⟩

private theorem qAddRaw_den (a b : QRaw) : (qAddRaw a b).den = a.den * b.den := by
  unfold qAddRaw QRaw.den
  have h1 : ((a.denPred * b.denPred + a.denPred + b.denPred : Nat) : Int) + 1 =
      ((a.denPred * b.denPred : Nat) : Int) + (a.denPred : Int) + (b.denPred : Int) + 1 := by
    omega
  have h2 : ((a.denPred * b.denPred : Nat) : Int) = (a.denPred : Int) * (b.denPred : Int) :=
    (int_ofNat_mul a.denPred b.denPred).symm
  rw [h1, h2, Int.mul_add, int_add_mul, int_add_mul, Int.one_mul, int_mul_one]
  omega

private theorem qMulRaw_den (a b : QRaw) : (qMulRaw a b).den = a.den * b.den := by
  have h := qAddRaw_den a b
  unfold qAddRaw QRaw.den at h
  exact h

private theorem qNegRaw_den (a : QRaw) : (qNegRaw a).den = a.den := rfl

private theorem qAddRaw_wd1 (a₁ a₂ b : QRaw) (h : QRel a₁ a₂) :
    QRel (qAddRaw a₁ b) (qAddRaw a₂ b) := by
  unfold QRel at *
  rw [qAddRaw_den, qAddRaw_den]
  unfold qAddRaw
  dsimp only
  have t1 : (a₁.num * b.den) * (a₂.den * b.den) = (a₁.num * a₂.den) * (b.den * b.den) := by
    rw [Int.mul_assoc, int_mul_left_comm b.den a₂.den b.den, ← Int.mul_assoc]
  have t2 : (b.num * a₁.den) * (a₂.den * b.den) = (b.num * (a₁.den * a₂.den)) * b.den := by
    rw [Int.mul_assoc b.num a₁.den (a₂.den * b.den), ← Int.mul_assoc a₁.den a₂.den b.den,
        ← Int.mul_assoc b.num (a₁.den * a₂.den) b.den]
  have s1 : (a₂.num * b.den) * (a₁.den * b.den) = (a₂.num * a₁.den) * (b.den * b.den) := by
    rw [Int.mul_assoc, int_mul_left_comm b.den a₁.den b.den, ← Int.mul_assoc]
  have s2 : (b.num * a₂.den) * (a₁.den * b.den) = (b.num * (a₁.den * a₂.den)) * b.den := by
    rw [Int.mul_assoc b.num a₂.den (a₁.den * b.den), ← Int.mul_assoc a₂.den a₁.den b.den,
        Int.mul_comm a₂.den a₁.den, ← Int.mul_assoc b.num (a₁.den * a₂.den) b.den]
  rw [int_add_mul, t1, t2, h, int_add_mul, s1, s2]

private theorem qAddRaw_comm_rel (a b : QRaw) : QRel (qAddRaw a b) (qAddRaw b a) := by
  unfold QRel
  rw [qAddRaw_den, qAddRaw_den, Int.mul_comm b.den a.den]
  unfold qAddRaw
  dsimp only
  rw [Int.add_comm]

private theorem qAddRaw_wd2 (a b₁ b₂ : QRaw) (h : QRel b₁ b₂) :
    QRel (qAddRaw a b₁) (qAddRaw a b₂) :=
  qrel_trans (qAddRaw_comm_rel a b₁) (qrel_trans (qAddRaw_wd1 b₁ b₂ a h) (qAddRaw_comm_rel b₂ a))

private theorem qNegRaw_wd (a b : QRaw) (h : QRel a b) : QRel (qNegRaw a) (qNegRaw b) := by
  unfold QRel at *
  rw [qNegRaw_den, qNegRaw_den]
  change (-a.num) * b.den = (-b.num) * a.den
  rw [int_neg_mul, int_neg_mul, h]

private theorem qMulRaw_wd1 (a₁ a₂ b : QRaw) (h : QRel a₁ a₂) :
    QRel (qMulRaw a₁ b) (qMulRaw a₂ b) := by
  unfold QRel at *
  rw [qMulRaw_den, qMulRaw_den]
  unfold qMulRaw
  dsimp only
  have s1 : (a₁.num * b.num) * (a₂.den * b.den) = (a₁.num * a₂.den) * (b.num * b.den) := by
    rw [Int.mul_assoc, int_mul_left_comm b.num a₂.den b.den, ← Int.mul_assoc]
  have s2 : (a₂.num * b.num) * (a₁.den * b.den) = (a₂.num * a₁.den) * (b.num * b.den) := by
    rw [Int.mul_assoc, int_mul_left_comm b.num a₁.den b.den, ← Int.mul_assoc]
  rw [s1, h, s2]

private theorem qMulRaw_comm_rel (a b : QRaw) : QRel (qMulRaw a b) (qMulRaw b a) := by
  unfold QRel
  rw [qMulRaw_den, qMulRaw_den, Int.mul_comm b.den a.den]
  unfold qMulRaw
  dsimp only
  rw [Int.mul_comm a.num b.num]

private theorem qMulRaw_wd2 (a b₁ b₂ : QRaw) (h : QRel b₁ b₂) :
    QRel (qMulRaw a b₁) (qMulRaw a b₂) :=
  qrel_trans (qMulRaw_comm_rel a b₁) (qrel_trans (qMulRaw_wd1 b₁ b₂ a h) (qMulRaw_comm_rel b₂ a))

private theorem qAddRaw_assoc_rel (a b c : QRaw) :
    QRel (qAddRaw (qAddRaw a b) c) (qAddRaw a (qAddRaw b c)) := by
  unfold QRel
  rw [qAddRaw_den, qAddRaw_den, qAddRaw_den, qAddRaw_den]
  have hden : (a.den * b.den) * c.den = a.den * (b.den * c.den) := Int.mul_assoc _ _ _
  have hnum : (qAddRaw (qAddRaw a b) c).num = (qAddRaw a (qAddRaw b c)).num := by
    change (a.num * b.den + b.num * a.den) * c.den + c.num * (qAddRaw a b).den =
      a.num * (qAddRaw b c).den + (b.num * c.den + c.num * b.den) * a.den
    rw [qAddRaw_den, qAddRaw_den]
    rw [int_add_mul, Int.mul_assoc a.num b.den c.den, int_mul_right_comm b.num a.den c.den]
    rw [int_add_mul, Int.mul_assoc b.num c.den a.den, Int.mul_assoc c.num b.den a.den]
    rw [Int.mul_comm b.den a.den, Int.add_assoc]
  rw [hden, hnum]

private theorem qZeroRaw_add_rel (a : QRaw) : QRel (qAddRaw qZeroRaw a) a := by
  unfold QRel
  rw [qAddRaw_den]
  change (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
  rw [int_zero_mul, int_mul_one, Int.one_mul]
  have hz : (0 : Int) + a.num = a.num := by omega
  rw [hz]

private theorem qNegRaw_add_rel (a : QRaw) : QRel (qAddRaw (qNegRaw a) a) qZeroRaw := by
  unfold QRel
  rw [qAddRaw_den, qNegRaw_den]
  change (-a.num * a.den + a.num * a.den) * 1 = 0 * (a.den * a.den)
  rw [int_neg_mul, int_mul_one, int_zero_mul]
  omega

private theorem qMulRaw_assoc_rel (a b c : QRaw) :
    QRel (qMulRaw (qMulRaw a b) c) (qMulRaw a (qMulRaw b c)) := by
  unfold QRel
  rw [qMulRaw_den, qMulRaw_den, qMulRaw_den, qMulRaw_den]
  unfold qMulRaw
  dsimp only
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]

private theorem qOneRaw_mul_rel (a : QRaw) : QRel (qMulRaw qOneRaw a) a := by
  unfold QRel
  rw [qMulRaw_den]
  unfold qMulRaw qOneRaw
  dsimp only
  have h1 : QRaw.den ⟨1, 0⟩ = 1 := rfl
  rw [h1, Int.one_mul, Int.one_mul]

private theorem qMulRaw_addRaw_rel (a b c : QRaw) :
    QRel (qMulRaw a (qAddRaw b c)) (qAddRaw (qMulRaw a b) (qMulRaw a c)) := by
  unfold QRel
  rw [qMulRaw_den, qAddRaw_den, qAddRaw_den, qMulRaw_den, qMulRaw_den]
  change (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
    ((a.num * b.num) * (qMulRaw a c).den + (a.num * c.num) * (qMulRaw a b).den) *
      (a.den * (b.den * c.den))
  rw [qMulRaw_den, qMulRaw_den]
  have hr_num : (a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den) =
      a.den * (a.num * (b.num * c.den + c.num * b.den)) := by
    have t1 : (a.num * b.num) * (a.den * c.den) = a.den * (a.num * (b.num * c.den)) := by
      rw [Int.mul_assoc, int_mul_left_comm b.num a.den c.den, int_mul_left_comm a.num a.den _]
    have t2 : (a.num * c.num) * (a.den * b.den) = a.den * (a.num * (c.num * b.den)) := by
      rw [Int.mul_assoc, int_mul_left_comm c.num a.den b.den, int_mul_left_comm a.num a.den _]
    rw [t1, t2, ← Int.mul_add, ← Int.mul_add]
  have hr_den : (a.den * b.den) * (a.den * c.den) = a.den * (a.den * (b.den * c.den)) := by
    rw [Int.mul_assoc, int_mul_left_comm b.den a.den c.den]
  rw [hr_num, hr_den, int_mul_left_comm _ a.den _, Int.mul_assoc a.den]

private theorem qMulRaw_qInvRaw_rel (a : QRaw) (ha : a.num ≠ 0) :
    QRel (qMulRaw a (qInvRaw a)) qOneRaw := by
  unfold QRel
  rw [qMulRaw_den]
  have h1 : QRaw.den qOneRaw = 1 := rfl
  rw [h1]
  unfold qMulRaw
  dsimp only
  have h1n : qOneRaw.num = 1 := rfl
  rw [h1n, int_mul_one, Int.one_mul]
  cases hnum : a.num with
  | ofNat m =>
    cases m with
    | zero => exfalso; exact ha hnum
    | succ k =>
      have hinv : qInvRaw a = ⟨a.den, k⟩ := by unfold qInvRaw; rw [hnum]
      rw [hinv]
      dsimp only
      have hd : QRaw.den ⟨a.den, k⟩ = (k : Int) + 1 := rfl
      have hcoe : Int.ofNat (k + 1) = (k : Int) + 1 := by
        change ((k + 1 : Nat) : Int) = (k : Int) + 1
        omega
      rw [hd, ← hcoe, Int.mul_comm]
  | negSucc k =>
    have hinv : qInvRaw a = ⟨-a.den, k⟩ := by unfold qInvRaw; rw [hnum]
    rw [hinv]
    dsimp only
    have hd : QRaw.den ⟨-a.den, k⟩ = (k : Int) + 1 := rfl
    have hns : Int.negSucc k = -((k : Int) + 1) := by omega
    rw [hd, hns, int_neg_mul, int_mul_neg, Int.mul_comm ((k : Int) + 1) a.den]
    omega

private theorem qInvRaw_wd (a b : QRaw) (hab : QRel a b) : QRel (qInvRaw a) (qInvRaw b) := by
  by_cases ha : a.num = 0
  · have hb : b.num = 0 := by
      unfold QRel at hab
      rw [ha, int_zero_mul] at hab
      rcases int_mul_eq_zero hab.symm with hbn | had
      · exact hbn
      · exfalso; have := qraw_den_pos a; omega
    have hia : qInvRaw a = ⟨0, 0⟩ := by unfold qInvRaw; rw [ha]
    have hib : qInvRaw b = ⟨0, 0⟩ := by unfold qInvRaw; rw [hb]
    rw [hia, hib]
    exact qrel_refl _
  · have hb : b.num ≠ 0 := by
      intro hbn
      unfold QRel at hab
      rw [hbn, int_zero_mul] at hab
      rcases int_mul_eq_zero hab with han | hbd
      · exact ha han
      · exfalso; have := qraw_den_pos b; omega
    have s1 : QRel (qInvRaw a) (qMulRaw qOneRaw (qInvRaw a)) :=
      qrel_symm (qOneRaw_mul_rel _)
    have s2 : QRel (qMulRaw qOneRaw (qInvRaw a))
        (qMulRaw (qMulRaw (qInvRaw b) b) (qInvRaw a)) := by
      apply qMulRaw_wd1
      exact qrel_trans (qrel_symm (qMulRaw_qInvRaw_rel b hb)) (qMulRaw_comm_rel b (qInvRaw b))
    have s3 : QRel (qMulRaw (qMulRaw (qInvRaw b) b) (qInvRaw a))
        (qMulRaw (qInvRaw b) (qMulRaw b (qInvRaw a))) :=
      qMulRaw_assoc_rel _ _ _
    have s4 : QRel (qMulRaw (qInvRaw b) (qMulRaw b (qInvRaw a)))
        (qMulRaw (qInvRaw b) (qMulRaw a (qInvRaw a))) := by
      apply qMulRaw_wd2
      apply qMulRaw_wd1
      exact qrel_symm hab
    have s5 : QRel (qMulRaw (qInvRaw b) (qMulRaw a (qInvRaw a)))
        (qMulRaw (qInvRaw b) qOneRaw) :=
      qMulRaw_wd2 (qInvRaw b) (qMulRaw a (qInvRaw a)) qOneRaw (qMulRaw_qInvRaw_rel a ha)
    have s6 : QRel (qMulRaw (qInvRaw b) qOneRaw) (qInvRaw b) :=
      qrel_trans (qMulRaw_comm_rel _ _) (qOneRaw_mul_rel _)
    exact qrel_trans s1 (qrel_trans s2 (qrel_trans s3 (qrel_trans s4 (qrel_trans s5 s6))))

private def qLtRaw (a b : QRaw) : Prop := a.num * b.den < b.num * a.den
private def qLeRaw (a b : QRaw) : Prop := a.num * b.den ≤ b.num * a.den

private theorem qLtRaw_wd1 (a₁ a₂ b : QRaw) (h : QRel a₁ a₂) :
    qLtRaw a₁ b = qLtRaw a₂ b := by
  apply propext
  unfold qLtRaw QRel at *
  constructor
  · intro hlt
    apply int_lt_of_mul_lt_pos (qraw_den_pos a₁)
    have hmul := int_mul_lt_mul_pos (qraw_den_pos a₂) hlt
    rw [int_mul_right_comm a₁.num b.den a₂.den, h,
        int_mul_right_comm a₂.num a₁.den b.den,
        int_mul_right_comm b.num a₁.den a₂.den] at hmul
    exact hmul
  · intro hlt
    apply int_lt_of_mul_lt_pos (qraw_den_pos a₂)
    have hmul := int_mul_lt_mul_pos (qraw_den_pos a₁) hlt
    rw [int_mul_right_comm a₂.num b.den a₁.den, ← h,
        int_mul_right_comm a₁.num a₂.den b.den,
        int_mul_right_comm b.num a₂.den a₁.den] at hmul
    exact hmul

private theorem qLtRaw_wd2 (a b₁ b₂ : QRaw) (h : QRel b₁ b₂) :
    qLtRaw a b₁ = qLtRaw a b₂ := by
  apply propext
  unfold qLtRaw QRel at *
  constructor
  · intro hlt
    apply int_lt_of_mul_lt_pos (qraw_den_pos b₁)
    have hmul := int_mul_lt_mul_pos (qraw_den_pos b₂) hlt
    rw [int_mul_right_comm a.num b₁.den b₂.den,
        int_mul_right_comm b₁.num a.den b₂.den, h,
        int_mul_right_comm b₂.num b₁.den a.den] at hmul
    exact hmul
  · intro hlt
    apply int_lt_of_mul_lt_pos (qraw_den_pos b₂)
    have hmul := int_mul_lt_mul_pos (qraw_den_pos b₁) hlt
    rw [int_mul_right_comm a.num b₂.den b₁.den,
        int_mul_right_comm b₂.num a.den b₁.den, ← h,
        int_mul_right_comm b₁.num b₂.den a.den] at hmul
    exact hmul

private theorem qLeRaw_wd1 (a₁ a₂ b : QRaw) (h : QRel a₁ a₂) :
    qLeRaw a₁ b = qLeRaw a₂ b := by
  apply propext
  have hlt := qLtRaw_wd1 a₁ a₂ b h
  have hrel : (QRel a₁ b) = (QRel a₂ b) := propext
    ⟨fun hb => qrel_trans (qrel_symm h) hb, fun hb => qrel_trans h hb⟩
  unfold qLeRaw
  have e1 : a₁.num * b.den ≤ b.num * a₁.den ↔ qLtRaw a₁ b ∨ QRel a₁ b := by
    unfold qLtRaw QRel; omega
  have e2 : a₂.num * b.den ≤ b.num * a₂.den ↔ qLtRaw a₂ b ∨ QRel a₂ b := by
    unfold qLtRaw QRel; omega
  rw [e1, e2, hlt, hrel]

private theorem qLeRaw_wd2 (a b₁ b₂ : QRaw) (h : QRel b₁ b₂) :
    qLeRaw a b₁ = qLeRaw a b₂ := by
  apply propext
  have hlt := qLtRaw_wd2 a b₁ b₂ h
  have hrel : (QRel a b₁) = (QRel a b₂) := propext
    ⟨fun hb => qrel_trans hb h, fun hb => qrel_trans hb (qrel_symm h)⟩
  unfold qLeRaw
  have e1 : a.num * b₁.den ≤ b₁.num * a.den ↔ qLtRaw a b₁ ∨ QRel a b₁ := by
    unfold qLtRaw QRel; omega
  have e2 : a.num * b₂.den ≤ b₂.num * a.den ↔ qLtRaw a b₂ ∨ QRel a b₂ := by
    unfold qLtRaw QRel; omega
  rw [e1, e2, hlt, hrel]

private def qZero : RatQ := Quot.mk QRel qZeroRaw
private def qOne : RatQ := Quot.mk QRel qOneRaw

private def qAdd : RatQ → RatQ → RatQ :=
  liftQ2 (fun a b => Quot.mk QRel (qAddRaw a b))
    (fun _ _ _ h => Quot.sound (qAddRaw_wd1 _ _ _ h))
    (fun _ _ _ h => Quot.sound (qAddRaw_wd2 _ _ _ h))

private def qNeg : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk QRel (qNegRaw a))
    (fun _ _ h => Quot.sound (qNegRaw_wd _ _ h))

private def qSub (x y : RatQ) : RatQ := qAdd x (qNeg y)

private def qMul : RatQ → RatQ → RatQ :=
  liftQ2 (fun a b => Quot.mk QRel (qMulRaw a b))
    (fun _ _ _ h => Quot.sound (qMulRaw_wd1 _ _ _ h))
    (fun _ _ _ h => Quot.sound (qMulRaw_wd2 _ _ _ h))

private def qInv : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk QRel (qInvRaw a))
    (fun _ _ h => Quot.sound (qInvRaw_wd _ _ h))

private def qLt : RatQ → RatQ → Prop :=
  liftQ2 qLtRaw qLtRaw_wd1 qLtRaw_wd2

private def qLe : RatQ → RatQ → Prop :=
  liftQ2 qLeRaw qLeRaw_wd1 qLeRaw_wd2

instance : OrderedField RatQ where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  sub := qSub
  mul := qMul
  inv := qInv
  lt := qLt
  le := qLe
  add_assoc := fun x y z => by
    obtain ⟨a, rfl⟩ := q_rep x
    obtain ⟨b, rfl⟩ := q_rep y
    obtain ⟨c, rfl⟩ := q_rep z
    exact Quot.sound (qAddRaw_assoc_rel a b c)
  add_comm := fun x y => by
    obtain ⟨a, rfl⟩ := q_rep x
    obtain ⟨b, rfl⟩ := q_rep y
    exact Quot.sound (qAddRaw_comm_rel a b)
  zero_add := fun x => by
    obtain ⟨a, rfl⟩ := q_rep x
    exact Quot.sound (qZeroRaw_add_rel a)
  neg_add := fun x => by
    obtain ⟨a, rfl⟩ := q_rep x
    exact Quot.sound (qNegRaw_add_rel a)
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := fun x y z => by
    obtain ⟨a, rfl⟩ := q_rep x
    obtain ⟨b, rfl⟩ := q_rep y
    obtain ⟨c, rfl⟩ := q_rep z
    exact Quot.sound (qMulRaw_assoc_rel a b c)
  mul_comm := fun x y => by
    obtain ⟨a, rfl⟩ := q_rep x
    obtain ⟨b, rfl⟩ := q_rep y
    exact Quot.sound (qMulRaw_comm_rel a b)
  one_mul := fun x => by
    obtain ⟨a, rfl⟩ := q_rep x
    exact Quot.sound (qOneRaw_mul_rel a)
  mul_add := fun x y z => by
    obtain ⟨a, rfl⟩ := q_rep x
    obtain ⟨b, rfl⟩ := q_rep y
    obtain ⟨c, rfl⟩ := q_rep z
    exact Quot.sound (qMulRaw_addRaw_rel a b c)
  one_ne_zero := by
    intro h
    have hlt : qLt qZero qOne := by
      change qLtRaw qZeroRaw qOneRaw
      unfold qLtRaw qZeroRaw qOneRaw QRaw.den
      dsimp only
      omega
    have h0 : qLt qZero qZero := by
      have h0' : qOne = qZero := h
      rw [h0'] at hlt
      exact hlt
    change qLtRaw qZeroRaw qZeroRaw at h0
    unfold qLtRaw at h0
    omega
  mul_eq_zero := fun x y h => by
    obtain ⟨a, rfl⟩ := q_rep x
    obtain ⟨b, rfl⟩ := q_rep y
    let hsub : RatQ → Prop := Quot.lift (fun r => r.num = 0)
      (fun r₁ r₂ hr => propext (by
        unfold QRel at hr
        constructor
        · intro h1; rw [h1, int_zero_mul] at hr
          rcases int_mul_eq_zero hr.symm with h2 | hd
          · exact h2
          · exfalso; have := qraw_den_pos r₁; omega
        · intro h2; rw [h2, int_zero_mul] at hr
          rcases int_mul_eq_zero hr with h1 | hd
          · exact h1
          · exfalso; have := qraw_den_pos r₂; omega))
    have hz := congrArg hsub h
    change ((qMulRaw a b).num = 0) = ((0 : Int) = 0) at hz
    have hab0 : (qMulRaw a b).num = 0 := by rw [hz]
    unfold qMulRaw at hab0
    dsimp only at hab0
    rcases int_mul_eq_zero hab0 with ha0 | hb0
    · left; exact Quot.sound (by unfold QRel qZeroRaw; rw [ha0, int_zero_mul, int_zero_mul])
    · right; exact Quot.sound (by unfold QRel qZeroRaw; rw [hb0, int_zero_mul, int_zero_mul])
  mul_inv_cancel := fun x hx => by
    obtain ⟨a, rfl⟩ := q_rep x
    have hne : a.num ≠ 0 := by
      intro han
      apply hx
      exact Quot.sound (by unfold QRel qZeroRaw; rw [han, int_zero_mul, int_zero_mul])
    exact Quot.sound (qMulRaw_qInvRaw_rel a hne)
  le_iff_lt_or_eq := fun x y => by
    obtain ⟨a, rfl⟩ := q_rep x
    obtain ⟨b, rfl⟩ := q_rep y
    constructor
    · intro hle
      change qLeRaw a b at hle
      unfold qLeRaw at hle
      by_cases hlt : a.num * b.den < b.num * a.den
      · exact Or.inl hlt
      · right
        exact Quot.sound (by unfold QRel; omega)
    · intro h
      rcases h with hlt | heq
      · change qLtRaw a b at hlt
        change qLeRaw a b
        unfold qLtRaw at hlt
        unfold qLeRaw
        omega
      · rw [heq]
        change qLeRaw b b
        unfold qLeRaw
        omega
  lt_irrefl := fun x h => by
    obtain ⟨a, rfl⟩ := q_rep x
    change qLtRaw a a at h
    unfold qLtRaw at h
    omega
  lt_trans := fun x y z h1 h2 => by
    obtain ⟨a, rfl⟩ := q_rep x
    obtain ⟨b, rfl⟩ := q_rep y
    obtain ⟨c, rfl⟩ := q_rep z
    change qLtRaw a b at h1
    change qLtRaw b c at h2
    change qLtRaw a c
    unfold qLtRaw at *
    apply int_lt_of_mul_lt_pos (qraw_den_pos b)
    have m1 := int_mul_lt_mul_pos (qraw_den_pos c) h1
    have m2 := int_mul_lt_mul_pos (qraw_den_pos a) h2
    rw [int_mul_right_comm a.num b.den c.den] at m1
    rw [int_mul_right_comm b.num c.den a.den, int_mul_right_comm c.num b.den a.den] at m2
    omega
  lt_total := fun x y => by
    obtain ⟨a, rfl⟩ := q_rep x
    obtain ⟨b, rfl⟩ := q_rep y
    change qLtRaw a b ∨ Quot.mk QRel a = Quot.mk QRel b ∨ qLtRaw b a
    unfold qLtRaw
    by_cases h1 : a.num * b.den < b.num * a.den
    · exact Or.inl h1
    · by_cases h2 : b.num * a.den < a.num * b.den
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (Quot.sound (by unfold QRel; omega)))
  add_lt_add_left := fun x y z h => by
    obtain ⟨a, rfl⟩ := q_rep x
    obtain ⟨b, rfl⟩ := q_rep y
    obtain ⟨c, rfl⟩ := q_rep z
    change qLtRaw a b at h
    change qLtRaw (qAddRaw c a) (qAddRaw c b)
    unfold qLtRaw at *
    rw [qAddRaw_den, qAddRaw_den]
    unfold qAddRaw
    dsimp only
    have d1 : (c.num * a.den + a.num * c.den) * (c.den * b.den) =
        c.num * (a.den * b.den) * c.den + (a.num * b.den) * (c.den * c.den) := by
      rw [int_add_mul]
      have t1 : (c.num * a.den) * (c.den * b.den) = c.num * (a.den * b.den) * c.den := by
        rw [Int.mul_assoc, int_mul_left_comm a.den c.den b.den]
        rw [Int.mul_assoc, Int.mul_comm c.den (a.den * b.den), ← Int.mul_assoc]
      have t2 : (a.num * c.den) * (c.den * b.den) = (a.num * b.den) * (c.den * c.den) := by
        rw [Int.mul_assoc a.num c.den (c.den * b.den),
            ← Int.mul_assoc c.den c.den b.den,
            Int.mul_comm (c.den * c.den) b.den,
            ← Int.mul_assoc a.num b.den (c.den * c.den)]
      rw [t1, t2]
    have d2 : (c.num * b.den + b.num * c.den) * (c.den * a.den) =
        c.num * (a.den * b.den) * c.den + (b.num * a.den) * (c.den * c.den) := by
      rw [int_add_mul]
      have t1 : (c.num * b.den) * (c.den * a.den) = c.num * (a.den * b.den) * c.den := by
        rw [Int.mul_assoc, int_mul_left_comm b.den c.den a.den, Int.mul_comm b.den a.den]
        rw [Int.mul_assoc, Int.mul_comm c.den (a.den * b.den), ← Int.mul_assoc]
      have t2 : (b.num * c.den) * (c.den * a.den) = (b.num * a.den) * (c.den * c.den) := by
        rw [Int.mul_assoc b.num c.den (c.den * a.den),
            ← Int.mul_assoc c.den c.den a.den,
            Int.mul_comm (c.den * c.den) a.den,
            ← Int.mul_assoc b.num a.den (c.den * c.den)]
      rw [t1, t2]
    rw [d1, d2]
    have hc2 := int_mul_pos (qraw_den_pos c) (qraw_den_pos c)
    have hmul := int_mul_lt_mul_pos hc2 h
    omega
  mul_pos := fun x y ha hb => by
    obtain ⟨a, rfl⟩ := q_rep x
    obtain ⟨b, rfl⟩ := q_rep y
    change qLtRaw qZeroRaw a at ha
    change qLtRaw qZeroRaw b at hb
    change qLtRaw qZeroRaw (qMulRaw a b)
    unfold qLtRaw
    rw [qMulRaw_den]
    change (0 : Int) * a.den < a.num * 1 at ha
    change (0 : Int) * b.den < b.num * 1 at hb
    change (0 : Int) * (a.den * b.den) < (a.num * b.num) * 1
    rw [int_zero_mul, int_mul_one] at ha
    rw [int_zero_mul, int_mul_one] at hb
    rw [int_zero_mul, int_mul_one]
    exact int_mul_pos ha hb

def qFrac (num : Int) (den : Nat) (_h : 0 < den) : RatQ :=
  Quot.mk QRel ⟨num, den - 1⟩

private theorem qFrac_den (num : Int) (den : Nat) (h : 0 < den) :
    (⟨num, den - 1⟩ : QRaw).den = (den : Int) := by
  dsimp only [QRaw.den]
  omega

private theorem ratQ_zero_mk : (0 : RatQ) = Quot.mk QRel qZeroRaw := rfl
private theorem ratQ_one_mk : (1 : RatQ) = Quot.mk QRel qOneRaw := rfl
private theorem ratQ_add_mk (a b : QRaw) :
    (Quot.mk QRel a : RatQ) + Quot.mk QRel b = Quot.mk QRel (qAddRaw a b) := rfl
private theorem ratQ_neg_mk (a : QRaw) :
    -(Quot.mk QRel a : RatQ) = Quot.mk QRel (qNegRaw a) := rfl
private theorem ratQ_sub_mk (a b : QRaw) :
    (Quot.mk QRel a : RatQ) - Quot.mk QRel b = Quot.mk QRel (qSubRaw a b) := rfl
private theorem ratQ_mul_mk (a b : QRaw) :
    (Quot.mk QRel a : RatQ) * Quot.mk QRel b = Quot.mk QRel (qMulRaw a b) := rfl

theorem ratQ_ofNat_eq (n : Nat) : (Alg.ofNat n : RatQ) = qFrac (Int.ofNat n) 1 (by decide) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Alg.ofNat_succ, ih]
    change (Quot.mk QRel ⟨(k : Int), 0⟩ : RatQ) + Quot.mk QRel qOneRaw =
      Quot.mk QRel ⟨((k + 1 : Nat) : Int), 0⟩
    rw [ratQ_add_mk]
    apply Quot.sound
    change ((k : Int) * 1 + 1 * 1) * 1 = ((k + 1 : Nat) : Int) * 1
    omega

theorem ratQ_archimedean (x : RatQ) : ∃ n : Nat, x < Alg.ofNat n := by
  obtain ⟨a, rfl⟩ := q_rep x
  cases hnum : a.num with
  | ofNat k =>
    refine ⟨k + 1, ?_⟩
    rw [ratQ_ofNat_eq]
    change qLtRaw a ⟨((k + 1 : Nat) : Int), 0⟩
    change a.num * 1 < ((k + 1 : Nat) : Int) * a.den
    change a.num = (k : Int) at hnum
    rw [hnum, int_mul_one]
    have hpos := qraw_den_pos a
    have hs1 : (k : Int) ≤ (k : Int) * a.den := by
      rcases (by omega : 0 < (k : Int) ∨ (k : Int) = 0) with hkp | hkz
      · by_cases he : a.den = 1
        · rw [he, int_mul_one]; omega
        · have h1d : (1 : Int) < a.den := by unfold QRaw.den at *; omega
          have := int_mul_lt_mul_pos hkp h1d
          rw [Int.one_mul, Int.mul_comm] at this
          omega
      · rw [hkz, int_zero_mul]; omega
    have hs2 : (k : Int) * a.den < ((k + 1 : Nat) : Int) * a.den :=
      int_mul_lt_mul_pos hpos (by omega)
    omega
  | negSucc k =>
    refine ⟨1, ?_⟩
    rw [ratQ_ofNat_eq]
    change qLtRaw a ⟨(1 : Int), 0⟩
    change a.num * 1 < (1 : Int) * a.den
    rw [hnum, int_mul_one, Int.one_mul]
    have hden := qraw_den_pos a
    omega

-- Canonical order-preserving embedding of RatQ into any OrderedField F
private def intToRing {R : Type} [Ring R] : Int → R
  | Int.ofNat n => Alg.ofNat n
  | Int.negSucc n => -(Alg.ofNat (n + 1))

private theorem intToRing_ofNat {R : Type} [Ring R] (n : Nat) :
    (intToRing (Int.ofNat n) : R) = Alg.ofNat n := rfl
private theorem intToRing_zero {R : Type} [Ring R] : (intToRing 0 : R) = 0 := rfl
private theorem intToRing_one {R : Type} [Ring R] : (intToRing 1 : R) = 1 := rfl

private theorem intToRing_neg {R : Type} [Ring R] (a : Int) :
    (intToRing (-a) : R) = -(intToRing a) := by
  cases a with
  | ofNat m =>
    cases m with
    | zero =>
      have h0 : -(Int.ofNat 0) = Int.ofNat 0 := by
        change -(0 : Int) = (0 : Int)
        omega
      rw [h0]
      exact Alg.neg_zero.symm
    | succ k =>
      have h1 : -(Int.ofNat (k + 1)) = Int.negSucc k := by
        change -((k + 1 : Nat) : Int) = Int.negSucc k
        omega
      rw [h1]
      rfl
  | negSucc k =>
    have h1 : -(Int.negSucc k) = Int.ofNat (k + 1) := by
      change -(Int.negSucc k) = ((k + 1 : Nat) : Int)
      omega
    rw [h1]
    unfold intToRing
    exact (Alg.neg_neg _).symm

private theorem intToRing_add_ofNat {R : Type} [Ring R] (m : Nat) (b : Int) :
    (intToRing (Int.ofNat m + b) : R) = intToRing (Int.ofNat m) + intToRing b := by
  cases b with
  | ofNat n =>
    have h : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) := by
      change (m : Int) + (n : Int) = ((m + n : Nat) : Int)
      omega
    rw [h]
    exact Alg.ofNat_add m n
  | negSucc n =>
    by_cases hle : n + 1 ≤ m
    · have h : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
        change (m : Int) + Int.negSucc n = ((m - (n + 1) : Nat) : Int)
        omega
      rw [h]
      unfold intToRing
      have hsum : m - (n + 1) + (n + 1) = m := by omega
      have heq : (Alg.ofNat (m - (n + 1)) : R) + Alg.ofNat (n + 1) = Alg.ofNat m := by
        rw [← Alg.ofNat_add, hsum]
      have heq2 := congrArg (fun x => x + -(Alg.ofNat (n + 1) : R)) heq
      rw [Alg.add_assoc, Alg.add_neg, Alg.add_zero] at heq2
      exact heq2
    · have h : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
        change (m : Int) + Int.negSucc n = Int.negSucc (n - m)
        omega
      rw [h]
      unfold intToRing
      have hsum : m + (n - m + 1) = n + 1 := by omega
      have heq : (Alg.ofNat m : R) + Alg.ofNat (n - m + 1) = Alg.ofNat (n + 1) := by
        rw [← Alg.ofNat_add, hsum]
      have h2 := congrArg (fun x => x + -(Alg.ofNat m : R)) heq
      rw [Alg.add_comm (Alg.ofNat m) _, Alg.add_assoc, Alg.add_neg, Alg.add_zero] at h2
      have h3 := congrArg Neg.neg h2
      rw [Alg.neg_add_distrib, Alg.neg_neg, Alg.add_comm] at h3
      exact h3

private theorem intToRing_add {R : Type} [Ring R] (a b : Int) :
    (intToRing (a + b) : R) = intToRing a + intToRing b := by
  cases a with
  | ofNat m => exact intToRing_add_ofNat m b
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, Alg.add_comm]
      exact intToRing_add_ofNat n (Int.negSucc m)
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      dsimp only [intToRing]
      have hsum : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hsum, Alg.ofNat_add, Alg.neg_add_distrib]

private theorem intToRing_mul {R : Type} [Ring R] (a b : Int) :
    (intToRing (a * b) : R) = intToRing a * intToRing b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      rw [int_ofNat_mul, intToRing_ofNat, intToRing_ofNat, intToRing_ofNat, Alg.ofNat_mul]
    | negSucc n =>
      have hn : Int.negSucc n = -(Int.ofNat (n + 1)) := by
        change Int.negSucc n = -((n + 1 : Nat) : Int)
        omega
      rw [hn, int_mul_neg, intToRing_neg, int_ofNat_mul, intToRing_neg,
          intToRing_ofNat, intToRing_ofNat, intToRing_ofNat, Alg.ofNat_mul, Alg.mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have hm : Int.negSucc m = -(Int.ofNat (m + 1)) := by
        change Int.negSucc m = -((m + 1 : Nat) : Int)
        omega
      rw [hm, int_neg_mul, intToRing_neg, int_ofNat_mul, intToRing_neg,
          intToRing_ofNat, intToRing_ofNat, intToRing_ofNat, Alg.ofNat_mul, Alg.neg_mul]
    | negSucc n =>
      have hm : Int.negSucc m = -(Int.ofNat (m + 1)) := by
        change Int.negSucc m = -((m + 1 : Nat) : Int)
        omega
      have hn : Int.negSucc n = -(Int.ofNat (n + 1)) := by
        change Int.negSucc n = -((n + 1 : Nat) : Int)
        omega
      rw [hm, hn, int_neg_mul, int_mul_neg]
      have hnn : -(-(Int.ofNat (m + 1) * Int.ofNat (n + 1))) =
          Int.ofNat (m + 1) * Int.ofNat (n + 1) := by omega
      rw [hnn, int_ofNat_mul, intToRing_neg, intToRing_neg,
          intToRing_ofNat, intToRing_ofNat, intToRing_ofNat,
          Alg.ofNat_mul, Alg.neg_mul, Alg.mul_neg, Alg.neg_neg]

private def qrawToField {F : Type} [OrderedField F] (a : QRaw) : F :=
  intToRing a.num * OrderedField.inv (Alg.ofNat (a.denPred + 1))

private theorem qrawToField_den {F : Type} [OrderedField F] (a : QRaw) :
    (intToRing a.den : F) = Alg.ofNat (a.denPred + 1) := by
  unfold QRaw.den
  have h : (a.denPred : Int) + 1 = Int.ofNat (a.denPred + 1) := by
    change (a.denPred : Int) + 1 = ((a.denPred + 1 : Nat) : Int)
    omega
  rw [h]
  rfl

private theorem qrawToField_wd {F : Type} [OrderedField F] (a b : QRaw) (h : QRel a b) :
    (qrawToField a : F) = qrawToField b := by
  unfold QRel at h
  have heq : (intToRing a.num : F) * intToRing b.den = intToRing b.num * intToRing a.den := by
    rw [← intToRing_mul, ← intToRing_mul, h]
  rw [qrawToField_den, qrawToField_den] at heq
  have hda : (Alg.ofNat (a.denPred + 1) : F) ≠ 0 :=
    Alg.ne_of_gt (Alg.ofNat_pos (by omega))
  have hdb : (Alg.ofNat (b.denPred + 1) : F) ≠ 0 :=
    Alg.ne_of_gt (Alg.ofNat_pos (by omega))
  have hmul := congrArg (fun x =>
    x * (OrderedField.inv (Alg.ofNat (a.denPred + 1)) * OrderedField.inv (Alg.ofNat (b.denPred + 1)))) heq
  have lhs_eq : ((intToRing a.num : F) * Alg.ofNat (b.denPred + 1)) *
      (OrderedField.inv (Alg.ofNat (a.denPred + 1)) * OrderedField.inv (Alg.ofNat (b.denPred + 1))) =
      qrawToField a := by
    unfold qrawToField
    rw [Alg.mul_assoc, Alg.mul_left_comm (Alg.ofNat (b.denPred + 1)) _ _,
        ← Alg.mul_assoc (intToRing a.num), Alg.mul_inv_cancel hdb, Alg.mul_one]
  have rhs_eq : ((intToRing b.num : F) * Alg.ofNat (a.denPred + 1)) *
      (OrderedField.inv (Alg.ofNat (a.denPred + 1)) * OrderedField.inv (Alg.ofNat (b.denPred + 1))) =
      qrawToField b := by
    unfold qrawToField
    rw [Alg.mul_assoc, ← Alg.mul_assoc (Alg.ofNat (a.denPred + 1)),
        Alg.mul_inv_cancel hda, Alg.one_mul]
  rw [lhs_eq, rhs_eq] at hmul
  exact hmul

def ratToField (F : Type) [OrderedField F] : RingHom RatQ F where
  toFun := Quot.lift (qrawToField (F := F)) qrawToField_wd
  map_zero := by
    change qrawToField qZeroRaw = (0 : F)
    unfold qrawToField qZeroRaw
    dsimp only
    rw [intToRing_zero, Alg.zero_mul]
  map_one := by
    change qrawToField qOneRaw = (1 : F)
    unfold qrawToField qOneRaw
    dsimp only
    rw [intToRing_one, Alg.ofNat_one]
    exact Alg.mul_inv_cancel IntegralDomain.one_ne_zero
  map_add := fun x y => by
    obtain ⟨a, rfl⟩ := q_rep x
    obtain ⟨b, rfl⟩ := q_rep y
    change qrawToField (qAddRaw a b) = qrawToField a + qrawToField b
    unfold qrawToField qAddRaw
    dsimp only
    have hnat : a.denPred * b.denPred + a.denPred + b.denPred + 1 =
        (a.denPred + 1) * (b.denPred + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hden : (Alg.ofNat (a.denPred * b.denPred + a.denPred + b.denPred + 1) : F) =
        Alg.ofNat (a.denPred + 1) * Alg.ofNat (b.denPred + 1) := by
      rw [hnat, Alg.ofNat_mul]
    have hda : (Alg.ofNat (a.denPred + 1) : F) ≠ 0 := Alg.ne_of_gt (Alg.ofNat_pos (by omega))
    have hdb : (Alg.ofNat (b.denPred + 1) : F) ≠ 0 := Alg.ne_of_gt (Alg.ofNat_pos (by omega))
    rw [hden, Alg.inv_mul hda hdb, intToRing_add, intToRing_mul, intToRing_mul,
        qrawToField_den, qrawToField_den, Alg.add_mul]
    have t1 : ((intToRing a.num : F) * Alg.ofNat (b.denPred + 1)) *
        (OrderedField.inv (Alg.ofNat (a.denPred + 1)) * OrderedField.inv (Alg.ofNat (b.denPred + 1))) =
        intToRing a.num * OrderedField.inv (Alg.ofNat (a.denPred + 1)) := by
      rw [Alg.mul_assoc, Alg.mul_left_comm (Alg.ofNat (b.denPred + 1)) _ _,
          ← Alg.mul_assoc (intToRing a.num), Alg.mul_inv_cancel hdb, Alg.mul_one]
    have t2 : ((intToRing b.num : F) * Alg.ofNat (a.denPred + 1)) *
        (OrderedField.inv (Alg.ofNat (a.denPred + 1)) * OrderedField.inv (Alg.ofNat (b.denPred + 1))) =
        intToRing b.num * OrderedField.inv (Alg.ofNat (b.denPred + 1)) := by
      rw [Alg.mul_assoc, ← Alg.mul_assoc (Alg.ofNat (a.denPred + 1)),
          Alg.mul_inv_cancel hda, Alg.one_mul]
    rw [t1, t2]
  map_mul := fun x y => by
    obtain ⟨a, rfl⟩ := q_rep x
    obtain ⟨b, rfl⟩ := q_rep y
    change qrawToField (qMulRaw a b) = qrawToField a * qrawToField b
    unfold qrawToField qMulRaw
    dsimp only
    have hnat : a.denPred * b.denPred + a.denPred + b.denPred + 1 =
        (a.denPred + 1) * (b.denPred + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hden : (Alg.ofNat (a.denPred * b.denPred + a.denPred + b.denPred + 1) : F) =
        Alg.ofNat (a.denPred + 1) * Alg.ofNat (b.denPred + 1) := by
      rw [hnat, Alg.ofNat_mul]
    have hda : (Alg.ofNat (a.denPred + 1) : F) ≠ 0 := Alg.ne_of_gt (Alg.ofNat_pos (by omega))
    have hdb : (Alg.ofNat (b.denPred + 1) : F) ≠ 0 := Alg.ne_of_gt (Alg.ofNat_pos (by omega))
    rw [hden, Alg.inv_mul hda hdb, intToRing_mul]
    rw [Alg.mul_assoc, Alg.mul_left_comm (intToRing b.num) _ _, ← Alg.mul_assoc (intToRing a.num)]

theorem ratToField_lt {F : Type} [OrderedField F] {x y : RatQ} (h : x < y) :
    (ratToField F).toFun x < (ratToField F).toFun y := by
  obtain ⟨a, rfl⟩ := q_rep x
  obtain ⟨b, rfl⟩ := q_rep y
  change qLtRaw a b at h
  unfold qLtRaw at h
  change qrawToField a < qrawToField b
  have hex : ∃ k : Nat, b.num * a.den - a.num * b.den = ((k + 1 : Nat) : Int) := by
    cases hval : b.num * a.den - a.num * b.den with
    | ofNat m =>
      cases m with
      | zero =>
        change b.num * a.den - a.num * b.den = (0 : Int) at hval
        exfalso; omega
      | succ k => exact ⟨k, rfl⟩
    | negSucc _ => exfalso; omega
  rcases hex with ⟨k, hk⟩
  have hdiff : b.num * a.den = a.num * b.den + ((k + 1 : Nat) : Int) := by omega
  have hf := congrArg (intToRing (R := F)) hdiff
  rw [intToRing_mul, intToRing_add, intToRing_mul] at hf
  change (intToRing b.num : F) * intToRing a.den =
      intToRing a.num * intToRing b.den + intToRing (Int.ofNat (k + 1)) at hf
  rw [intToRing_ofNat, qrawToField_den, qrawToField_den] at hf
  have hposF : (0 : F) < Alg.ofNat (k + 1) := Alg.ofNat_pos (by omega)
  have hlt1 : (intToRing a.num : F) * Alg.ofNat (b.denPred + 1) <
      (intToRing b.num : F) * Alg.ofNat (a.denPred + 1) := by
    rw [hf]
    have hlt' := Alg.add_lt_add_left hposF ((intToRing a.num : F) * Alg.ofNat (b.denPred + 1))
    rw [Alg.add_zero] at hlt'
    exact hlt'
  have hda_pos : (0 : F) < Alg.ofNat (a.denPred + 1) := Alg.ofNat_pos (by omega)
  have hdb_pos : (0 : F) < Alg.ofNat (b.denPred + 1) := Alg.ofNat_pos (by omega)
  have hda : (Alg.ofNat (a.denPred + 1) : F) ≠ 0 := Alg.ne_of_gt hda_pos
  have hdb : (Alg.ofNat (b.denPred + 1) : F) ≠ 0 := Alg.ne_of_gt hdb_pos
  have hinv_pos : (0 : F) <
      OrderedField.inv (Alg.ofNat (a.denPred + 1)) * OrderedField.inv (Alg.ofNat (b.denPred + 1)) :=
    Alg.mul_pos (Alg.inv_pos hda_pos) (Alg.inv_pos hdb_pos)
  have hlt2 := Alg.mul_lt_mul_of_pos_right hlt1 hinv_pos
  have lhs_eq : ((intToRing a.num : F) * Alg.ofNat (b.denPred + 1)) *
      (OrderedField.inv (Alg.ofNat (a.denPred + 1)) * OrderedField.inv (Alg.ofNat (b.denPred + 1))) =
      qrawToField a := by
    unfold qrawToField
    rw [Alg.mul_assoc, Alg.mul_left_comm (Alg.ofNat (b.denPred + 1)) _ _,
        ← Alg.mul_assoc (intToRing a.num), Alg.mul_inv_cancel hdb, Alg.mul_one]
  have rhs_eq : ((intToRing b.num : F) * Alg.ofNat (a.denPred + 1)) *
      (OrderedField.inv (Alg.ofNat (a.denPred + 1)) * OrderedField.inv (Alg.ofNat (b.denPred + 1))) =
      qrawToField b := by
    unfold qrawToField
    rw [Alg.mul_assoc, ← Alg.mul_assoc (Alg.ofNat (a.denPred + 1)),
        Alg.mul_inv_cancel hda, Alg.one_mul]
  rw [lhs_eq, rhs_eq] at hlt2
  exact hlt2

-- ============================================================================
-- 3. 2x2 Matrices, Spectral Bounds, and Asynchronous Delay Operator
-- ============================================================================

abbrev Vec2 (R : Type) := Fin 2 → R
abbrev Mat2 (R : Type) := Fin 2 → Fin 2 → R
abbrev DelayMat := Fin 2 → Fin 2 → Nat
abbrev HistVec (R : Type) (κ : Nat) := Fin (κ + 1) → Vec2 R

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  cases v with
  | zero => exact Or.inl rfl
  | succ v' =>
    cases v' with
    | zero => exact Or.inr rfl
    | succ _ => exfalso; omega

private theorem ite_zero_eq {α : Type} (a b : α) : (if (0 : Nat) = 0 then a else b) = a := rfl
private theorem ite_one_eq {α : Type} (a b : α) : (if (1 : Nat) = 0 then a else b) = b := rfl

private theorem ite_pos' {α : Type} {c : Prop} [d : Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases d with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

private theorem ite_neg' {α : Type} {c : Prop} [d : Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  cases d with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

private theorem dite_pos' {α : Type} {c : Prop} [d : Decidable c] {t : c → α} {e : ¬c → α}
    (h : c) : (if hc : c then t hc else e hc) = t h := by
  cases d with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

private theorem dite_neg' {α : Type} {c : Prop} [d : Decidable c] {t : c → α} {e : ¬c → α}
    (h : ¬c) : (if hc : c then t hc else e hc) = e h := by
  cases d with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

def idMat2 {R : Type} [Ring R] : Mat2 R :=
  fun i j => if i = j then 1 else 0

def scaleMat {R : Type} [Ring R] (c : R) (A : Mat2 R) : Mat2 R :=
  fun i j => c * A i j

def subMat {R : Type} [Ring R] (A B : Mat2 R) : Mat2 R :=
  fun i j => A i j - B i j

def matMul {R : Type} [Ring R] (A B : Mat2 R) : Mat2 R :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j

def matVec {R : Type} [Ring R] (A : Mat2 R) (v : Vec2 R) : Vec2 R :=
  fun i => A i 0 * v 0 + A i 1 * v 1

def scaleVec {R : Type} [Ring R] (c : R) (v : Vec2 R) : Vec2 R :=
  fun i => c * v i

def mapVec {A B : Type} (f : A → B) (v : Vec2 A) : Vec2 B :=
  fun i => f (v i)

def mapMat {A B : Type} (f : A → B) (M : Mat2 A) : Mat2 B :=
  fun i j => f (M i j)

def scaleHist {R : Type} [Ring R] {κ : Nat} (c : R) (v : HistVec R κ) : HistVec R κ :=
  fun s i => c * v s i

def mapHist {A B : Type} {κ : Nat} (f : A → B) (v : HistVec A κ) : HistVec B κ :=
  fun s i => f (v s i)

theorem mapMat_mapVec {A B : Type} [Ring A] [Ring B] (f : RingHom A B)
    (M : Mat2 A) (v : Vec2 A) :
    mapVec f.toFun (matVec M v) = matVec (mapMat f.toFun M) (mapVec f.toFun v) := by
  funext i
  unfold mapVec matVec mapMat
  rw [f.map_add, f.map_mul, f.map_mul]

theorem mapMat_matMul {A B : Type} [Ring A] [Ring B] (f : RingHom A B)
    (M N : Mat2 A) :
    mapMat f.toFun (matMul M N) = matMul (mapMat f.toFun M) (mapMat f.toFun N) := by
  funext i j
  unfold mapMat matMul
  rw [f.map_add, f.map_mul, f.map_mul]

theorem mapMat_id {A B : Type} [Ring A] [Ring B] (f : RingHom A B) :
    mapMat f.toFun (idMat2 (R := A)) = idMat2 (R := B) := by
  funext i j
  unfold mapMat idMat2
  by_cases hij : i = j
  · rw [ite_pos' hij, ite_pos' hij, f.map_one]
  · rw [ite_neg' hij, ite_neg' hij, f.map_zero]

theorem mapMat_scale {A B : Type} [Ring A] [Ring B] (f : RingHom A B)
    (c : A) (M : Mat2 A) :
    mapMat f.toFun (scaleMat c M) = scaleMat (f.toFun c) (mapMat f.toFun M) := by
  funext i j
  exact f.map_mul c (M i j)

theorem mapMat_sub {A B : Type} [Ring A] [Ring B] (f : RingHom A B)
    (M N : Mat2 A) :
    mapMat f.toFun (subMat M N) = subMat (mapMat f.toFun M) (mapMat f.toFun N) := by
  funext i j
  exact f.map_sub (M i j) (N i j)

theorem mapVec_scale {A B : Type} [Ring A] [Ring B] (f : RingHom A B)
    (c : A) (v : Vec2 A) :
    mapVec f.toFun (scaleVec c v) = scaleVec (f.toFun c) (mapVec f.toFun v) := by
  funext i
  exact f.map_mul c (v i)

theorem mapHist_scale {A B : Type} [Ring A] [Ring B] {κ : Nat} (f : RingHom A B)
    (c : A) (v : HistVec A κ) :
    mapHist f.toFun (scaleHist c v) = scaleHist (f.toFun c) (mapHist f.toFun v) := by
  funext s i
  exact f.map_mul c (v s i)

theorem matMul_vec {R : Type} [Ring R] (A B : Mat2 R) (v : Vec2 R) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  unfold matVec matMul
  rw [Alg.add_mul, Alg.add_mul, Alg.mul_add, Alg.mul_add]
  rw [Alg.mul_assoc, Alg.mul_assoc, Alg.mul_assoc, Alg.mul_assoc]
  rw [Alg.add_assoc, Alg.add_left_comm (A i 1 * (B 1 0 * v 0)) (A i 0 * (B 0 1 * v 1)) _,
      ← Alg.add_assoc]

theorem matVec_subMat_scalar {R : Type} [Ring R] (M : Mat2 R) (r : R) (v : Vec2 R) :
    matVec (subMat M (scaleMat r idMat2)) v = fun i => matVec M v i - r * v i := by
  funext i
  unfold matVec subMat scaleMat idMat2
  rcases fin2_cases i with rfl | rfl
  · have h00 : ((0 : Fin 2) = 0) := rfl
    have h01 : ((0 : Fin 2) ≠ 1) := by decide
    rw [ite_pos' h00, ite_neg' h01, Alg.mul_one, Alg.mul_zero, Alg.sub_zero]
    rw [Alg.sub_mul, Alg.sub_eq_add_neg, Alg.sub_eq_add_neg, Alg.add_right_comm]
  · have h10 : ((1 : Fin 2) ≠ 0) := by decide
    have h11 : ((1 : Fin 2) = 1) := rfl
    rw [ite_neg' h10, ite_pos' h11, Alg.mul_zero, Alg.mul_one, Alg.sub_zero]
    rw [Alg.sub_mul, Alg.sub_eq_add_neg, Alg.sub_eq_add_neg, Alg.add_assoc]

def IsEigenvalue2 {K : Type} [Ring K] (M : Mat2 K) (μ : K) : Prop :=
  ∃ v : Vec2 K, (v 0 ≠ 0 ∨ v 1 ≠ 0) ∧ matVec M v = scaleVec μ v

theorem eig_of_factor_zero {K : Type} [IntegralDomain K] (M : Mat2 K) (r₁ r₂ : K)
    (hCH : matMul (subMat M (scaleMat r₁ idMat2)) (subMat M (scaleMat r₂ idMat2)) =
      fun _ _ => (0 : K))
    {μ : K} (hμ : IsEigenvalue2 M μ) :
    μ = r₁ ∨ μ = r₂ := by
  rcases hμ with ⟨v, hv_ne, hv_eq⟩
  have hstep (r : K) : matVec (subMat M (scaleMat r idMat2)) v = scaleVec (μ - r) v := by
    funext i
    rw [matVec_subMat_scalar]
    have hvi := congrArg (fun f => f i) hv_eq
    dsimp only [scaleVec] at hvi ⊢
    rw [hvi, ← Alg.sub_mul]
  have hscale (c : K) (A : Mat2 K) : matVec A (scaleVec c v) = scaleVec c (matVec A v) := by
    funext i
    unfold matVec scaleVec
    rw [Alg.mul_left_comm (A i 0) c (v 0), Alg.mul_left_comm (A i 1) c (v 1), ← Alg.mul_add]
  have hzero : scaleVec ((μ - r₁) * (μ - r₂)) v = fun _ => (0 : K) := by
    calc
      scaleVec ((μ - r₁) * (μ - r₂)) v
          = scaleVec (μ - r₂) (scaleVec (μ - r₁) v) := by
            funext i; unfold scaleVec; rw [Alg.mul_comm (μ - r₁) (μ - r₂), Alg.mul_assoc]
      _ = scaleVec (μ - r₂) (matVec (subMat M (scaleMat r₁ idMat2)) v) := by
            rw [hstep r₁]
      _ = matVec (subMat M (scaleMat r₁ idMat2)) (scaleVec (μ - r₂) v) :=
            (hscale _ _).symm
      _ = matVec (subMat M (scaleMat r₁ idMat2)) (matVec (subMat M (scaleMat r₂ idMat2)) v) := by
            rw [hstep r₂]
      _ = matVec (matMul (subMat M (scaleMat r₁ idMat2)) (subMat M (scaleMat r₂ idMat2))) v :=
            (matMul_vec _ _ _).symm
      _ = matVec (fun _ _ => (0 : K)) v := by rw [hCH]
      _ = fun _ => (0 : K) := by
            funext i; unfold matVec; rw [Alg.zero_mul, Alg.zero_mul, Alg.add_zero]
  have hprod_zero : (μ - r₁) * (μ - r₂) = 0 := by
    rcases hv_ne with h0 | h1
    · have hpt := congrArg (fun f => f 0) hzero
      dsimp only [scaleVec] at hpt
      rcases IntegralDomain.mul_eq_zero _ _ hpt with h | h
      · exact h
      · exact absurd h h0
    · have hpt := congrArg (fun f => f 1) hzero
      dsimp only [scaleVec] at hpt
      rcases IntegralDomain.mul_eq_zero _ _ hpt with h | h
      · exact h
      · exact absurd h h1
  rcases IntegralDomain.mul_eq_zero _ _ hprod_zero with h1 | h2
  · exact Or.inl ((Alg.sub_eq_zero_iff μ r₁).mp h1)
  · exact Or.inr ((Alg.sub_eq_zero_iff μ r₂).mp h2)

theorem cayley_hamilton_2x2 {R : Type} [Ring R] (a b c d r₁ r₂ : R)
    (hTr : a + d = r₁ + r₂) (hDet : a * d - b * c = r₁ * r₂) :
    let M : Mat2 R := fun i j =>
      if i.val = 0 then (if j.val = 0 then a else b) else (if j.val = 0 then c else d)
    matMul (subMat M (scaleMat r₁ idMat2)) (subMat M (scaleMat r₂ idMat2)) = fun _ _ => 0 := by
  intro M
  have hd_eq : d = r₁ + r₂ - a := by
    have h1 := congrArg (fun x => x - a) hTr
    rw [Alg.sub_eq_add_neg, Alg.add_comm a d, Alg.add_assoc, Alg.add_neg, Alg.add_zero] at h1
    exact h1
  have hbc_eq : b * c = a * d - r₁ * r₂ := by
    have h1 := congrArg (fun x => x + b * c - r₁ * r₂) hDet
    rw [Alg.sub_eq_add_neg (a * d) (b * c), Alg.add_assoc, Alg.neg_add, Alg.add_zero] at h1
    rw [Alg.sub_eq_add_neg (a * d) (r₁ * r₂), Alg.add_comm (r₁ * r₂) (b * c),
        Alg.sub_eq_add_neg (b * c + r₁ * r₂) (r₁ * r₂), Alg.add_assoc, Alg.add_neg,
        Alg.add_zero, ← Alg.sub_eq_add_neg (a * d) (r₁ * r₂)] at h1
    exact h1.symm
  have h00_id : (a - r₁) * (a - r₂) + b * c = 0 := by
    rw [hbc_eq, hd_eq]
    rw [Alg.mul_sub a (r₁ + r₂) a, Alg.mul_add a r₁ r₂]
    rw [Alg.sub_mul a r₁ (a - r₂), Alg.mul_sub a a r₂, Alg.mul_sub r₁ a r₂]
    rw [Alg.sub_eq_add_neg, Alg.sub_eq_add_neg, Alg.sub_eq_add_neg, Alg.sub_eq_add_neg,
        Alg.sub_eq_add_neg]
    rw [Alg.neg_add_distrib, Alg.neg_neg, Alg.mul_comm r₁ a]
    exact Alg.sum4_cancel (a * a) (a * r₂) (a * r₁) (r₁ * r₂)
  funext i j
  unfold matMul subMat scaleMat idMat2
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · have h00 : ((0 : Fin 2) = 0) := rfl
    have h01 : ((0 : Fin 2) ≠ 1) := by decide
    have h10 : ((1 : Fin 2) ≠ 0) := by decide
    rw [ite_pos' h00, ite_neg' h01, ite_neg' h10,
        Alg.mul_one, Alg.mul_one, Alg.mul_zero, Alg.mul_zero, Alg.sub_zero, Alg.sub_zero]
    change (a - r₁) * (a - r₂) + b * c = 0
    exact h00_id
  · have h00 : ((0 : Fin 2) = 0) := rfl
    have h01 : ((0 : Fin 2) ≠ 1) := by decide
    have h11 : ((1 : Fin 2) = 1) := rfl
    rw [ite_pos' h00, ite_neg' h01, ite_pos' h11,
        Alg.mul_one, Alg.mul_one, Alg.mul_zero, Alg.mul_zero, Alg.sub_zero]
    change (a - r₁) * b + b * (d - r₂) = 0
    rw [Alg.mul_comm (a - r₁) b, ← Alg.mul_add]
    have hsum : (a - r₁) + (d - r₂) = 0 := by
      rw [hd_eq, Alg.sub_eq_add_neg a r₁, Alg.sub_eq_add_neg _ r₂, Alg.sub_eq_add_neg (r₁ + r₂) a]
      rw [Alg.add_assoc (r₁ + r₂) (-a) (-r₂), Alg.add_comm (-a) (-r₂),
          ← Alg.add_assoc (r₁ + r₂) (-r₂) (-a), Alg.add_assoc r₁ r₂ (-r₂),
          Alg.add_neg, Alg.add_zero]
      rw [Alg.add_assoc a (-r₁) (r₁ + -a), ← Alg.add_assoc (-r₁) r₁ (-a),
          Alg.neg_add, Alg.zero_add, Alg.add_neg]
    rw [hsum, Alg.mul_zero]
  · have h00 : ((0 : Fin 2) = 0) := rfl
    have h10 : ((1 : Fin 2) ≠ 0) := by decide
    have h11 : ((1 : Fin 2) = 1) := rfl
    rw [ite_neg' h10, ite_pos' h00, ite_pos' h11,
        Alg.mul_one, Alg.mul_one, Alg.mul_zero, Alg.mul_zero, Alg.sub_zero]
    change c * (a - r₂) + (d - r₁) * c = 0
    rw [Alg.mul_comm (d - r₁) c, ← Alg.mul_add]
    have hsum : (a - r₂) + (d - r₁) = 0 := by
      rw [hd_eq, Alg.add_comm r₁ r₂, Alg.sub_eq_add_neg a r₂, Alg.sub_eq_add_neg _ r₁,
          Alg.sub_eq_add_neg (r₂ + r₁) a]
      rw [Alg.add_assoc (r₂ + r₁) (-a) (-r₁), Alg.add_comm (-a) (-r₁),
          ← Alg.add_assoc (r₂ + r₁) (-r₁) (-a), Alg.add_assoc r₂ r₁ (-r₁),
          Alg.add_neg, Alg.add_zero]
      rw [Alg.add_assoc a (-r₂) (r₂ + -a), ← Alg.add_assoc (-r₂) r₂ (-a),
          Alg.neg_add, Alg.zero_add, Alg.add_neg]
    rw [hsum, Alg.mul_zero]
  · have h01 : ((0 : Fin 2) ≠ 1) := by decide
    have h10 : ((1 : Fin 2) ≠ 0) := by decide
    have h11 : ((1 : Fin 2) = 1) := rfl
    rw [ite_neg' h10, ite_neg' h01, ite_pos' h11,
        Alg.mul_one, Alg.mul_one, Alg.mul_zero, Alg.mul_zero, Alg.sub_zero, Alg.sub_zero]
    change c * b + (d - r₁) * (d - r₂) = 0
    have hd1 : d - r₁ = -(a - r₂) := by
      rw [hd_eq, Alg.neg_sub, Alg.sub_eq_add_neg _ r₁, Alg.sub_eq_add_neg (r₁ + r₂) a,
          Alg.add_comm r₁ r₂, Alg.add_assoc r₂ r₁ (-a),
          Alg.add_assoc r₂ (r₁ + -a) (-r₁), Alg.add_comm r₁ (-a),
          Alg.add_assoc (-a) r₁ (-r₁), Alg.add_neg, Alg.add_zero, ← Alg.sub_eq_add_neg]
    have hd2 : d - r₂ = -(a - r₁) := by
      rw [hd_eq, Alg.neg_sub, Alg.sub_eq_add_neg _ r₂, Alg.sub_eq_add_neg (r₁ + r₂) a,
          Alg.add_assoc r₁ r₂ (-a),
          Alg.add_assoc r₁ (r₂ + -a) (-r₂), Alg.add_comm r₂ (-a),
          Alg.add_assoc (-a) r₂ (-r₂), Alg.add_neg, Alg.add_zero, ← Alg.sub_eq_add_neg]
    rw [hd1, hd2, Alg.neg_mul, Alg.mul_neg, Alg.neg_neg, Alg.mul_comm (a - r₂) (a - r₁),
        Alg.mul_comm c b, Alg.add_comm (b * c)]
    exact h00_id

def IsValidDelay (k : Nat) (δ : DelayMat) : Prop :=
  (∀ i : Fin 2, δ i i = 0) ∧ (∀ i j : Fin 2, δ i j ≤ k)

def IsPositiveOffDiagDelay (k : Nat) (δ : DelayMat) : Prop :=
  IsValidDelay k δ ∧ (∀ i j : Fin 2, i ≠ j → 1 ≤ δ i j)

def IsSymmetricDelay (δ : DelayMat) : Prop :=
  ∀ i j : Fin 2, δ i j = δ j i

def asyncOp {R : Type} [Ring R] (M : Mat2 R) (δ : DelayMat) {κ : Nat}
    (hκ : ∀ i j : Fin 2, δ i j ≤ κ) (x : HistVec R κ) : HistVec R κ :=
  fun s =>
    if hs : s.val = 0 then
      fun i =>
        M i 0 * x ⟨δ 0 i, by have := hκ 0 i; omega⟩ 0 +
        M i 1 * x ⟨δ 1 i, by have := hκ 1 i; omega⟩ 1
    else
      x ⟨s.val - 1, by have := s.isLt; omega⟩

def iterAsync {R : Type} [Ring R] (M : Mat2 R) (δ : DelayMat) {κ : Nat}
    (hκ : ∀ i j : Fin 2, δ i j ≤ κ) : Nat → HistVec R κ → HistVec R κ
  | 0, x => x
  | t + 1, x => asyncOp M δ hκ (iterAsync M δ hκ t x)

def IsEigenvalueAsync {K : Type} [Ring K] (M : Mat2 K) (δ : DelayMat) {κ : Nat}
    (hκ : ∀ i j : Fin 2, δ i j ≤ κ) (μ : K) : Prop :=
  ∃ v : HistVec K κ, (∃ s : Fin (κ + 1), ∃ i : Fin 2, v s i ≠ 0) ∧
    asyncOp M δ hκ v = scaleHist μ v

theorem mapHist_asyncOp {A B : Type} [Ring A] [Ring B] (f : RingHom A B)
    (M : Mat2 A) (δ : DelayMat) {κ : Nat} (hκ : ∀ i j : Fin 2, δ i j ≤ κ)
    (x : HistVec A κ) :
    mapHist f.toFun (asyncOp M δ hκ x) =
      asyncOp (mapMat f.toFun M) δ hκ (mapHist f.toFun x) := by
  funext s i
  unfold mapHist asyncOp
  by_cases hs : s.val = 0
  · rw [dite_pos' hs, dite_pos' hs]
    change f.toFun (M i 0 * x ⟨δ 0 i, by have := hκ 0 i; omega⟩ 0 +
        M i 1 * x ⟨δ 1 i, by have := hκ 1 i; omega⟩ 1) =
      f.toFun (M i 0) * f.toFun (x ⟨δ 0 i, by have := hκ 0 i; omega⟩ 0) +
        f.toFun (M i 1) * f.toFun (x ⟨δ 1 i, by have := hκ 1 i; omega⟩ 1)
    rw [f.map_add, f.map_mul, f.map_mul]
  · rw [dite_neg' hs, dite_neg' hs]

theorem iterAsync_eigenvector {K : Type} [Ring K] (M : Mat2 K) (δ : DelayMat) {κ : Nat}
    (hκ : ∀ i j : Fin 2, δ i j ≤ κ) {μ : K} {v : HistVec K κ}
    (heig : asyncOp M δ hκ v = scaleHist μ v) (t : Nat) :
    iterAsync M δ hκ t v = scaleHist (Alg.rpow μ t) v := by
  induction t with
  | zero =>
    funext s i
    unfold iterAsync scaleHist
    rw [Alg.rpow_zero, Alg.one_mul]
  | succ n ih =>
    unfold iterAsync
    rw [ih]
    have hscale : asyncOp M δ hκ (scaleHist (Alg.rpow μ n) v) =
        scaleHist (Alg.rpow μ n) (asyncOp M δ hκ v) := by
      funext s i
      unfold asyncOp scaleHist
      dsimp only
      by_cases hs : s.val = 0
      · rw [dite_pos' hs, dite_pos' hs]
        change M i 0 * (Alg.rpow μ n * v ⟨δ 0 i, by have := hκ 0 i; omega⟩ 0) +
            M i 1 * (Alg.rpow μ n * v ⟨δ 1 i, by have := hκ 1 i; omega⟩ 1) =
          Alg.rpow μ n * (M i 0 * v ⟨δ 0 i, by have := hκ 0 i; omega⟩ 0 +
            M i 1 * v ⟨δ 1 i, by have := hκ 1 i; omega⟩ 1)
        rw [Alg.mul_left_comm (M i 0) (Alg.rpow μ n) _,
            Alg.mul_left_comm (M i 1) (Alg.rpow μ n) _, ← Alg.mul_add]
      · rw [dite_neg' hs, dite_neg' hs]
    rw [hscale, heig]
    funext s i
    unfold scaleHist
    rw [Alg.rpow_succ, Alg.mul_assoc]

-- ============================================================================
-- 4. Parametric Counterexample Family over any OrderedField `F`
-- ============================================================================

def pDelta (k : Nat) : DelayMat :=
  fun i j => if i = j then 0 else k

theorem pDelta_valid (k : Nat) (hk : 1 ≤ k) :
    IsPositiveOffDiagDelay k (pDelta k) ∧ IsSymmetricDelay (pDelta k) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i; unfold pDelta; rw [ite_pos' rfl]
  · intro i j; unfold pDelta
    by_cases h : i = j
    · rw [ite_pos' h]; omega
    · rw [ite_neg' h]; exact Nat.le_refl k
  · intro i j hij; unfold pDelta; rw [ite_neg' hij]; exact hk
  · intro i j; unfold pDelta
    by_cases h : i = j
    · rw [h, ite_pos' rfl]
    · have hji : j ≠ i := fun h' => h h'.symm
      rw [ite_neg' h, ite_neg' hji]

def pDenom {F : Type} [OrderedField F] (lam : F) (k m : Nat) : F :=
  (Alg.ofNat 2 * Alg.ofNat m - lam) * Alg.rpow (Alg.ofNat m) (2 * k - 1) - 1

def pNu {F : Type} [OrderedField F] (lam : F) (k m : Nat) : F :=
  (Alg.ofNat m - lam) * OrderedField.inv (pDenom lam k m)

def pMat {F : Type} [OrderedField F] (lam : F) (k m : Nat) : Mat2 F :=
  fun i j =>
    let a := lam - Alg.ofNat m
    let d := Alg.ofNat m + pNu lam k m
    if i.val = 0 then
      if j.val = 0 then a else 1
    else
      if j.val = 0 then a * d - lam * pNu lam k m else d

def pVec0 {F : Type} [OrderedField F] (lam : F) (k m : Nat) : Vec2 F :=
  fun i => if i.val = 0 then 1 else Alg.rpow (Alg.ofNat m) k * (Alg.ofNat 2 * Alg.ofNat m - lam)

private theorem pVec0_zero {F : Type} [OrderedField F] (lam : F) (k m : Nat) :
    pVec0 lam k m 0 = 1 := rfl

private theorem pVec0_one {F : Type} [OrderedField F] (lam : F) (k m : Nat) :
    pVec0 lam k m 1 = Alg.rpow (Alg.ofNat m) k * (Alg.ofNat 2 * Alg.ofNat m - lam) := rfl

def pHistVec {F : Type} [OrderedField F] (lam : F) (k m κ : Nat) : HistVec F κ :=
  fun s => scaleVec (Alg.rpow (Alg.ofNat m) (κ - s.val)) (pVec0 lam k m)

theorem pDenom_pos {F : Type} [OrderedField F] {lam : F} (h1 : lam < 1)
    {k m : Nat} (hk : 1 ≤ k) (hm : 3 ≤ m) : 0 < pDenom lam k m := by
  unfold pDenom
  have hm3 : (Alg.ofNat 3 : F) ≤ Alg.ofNat m := Alg.ofNat_le_ofNat hm
  have h13 : (1 : F) < Alg.ofNat 3 := by
    rw [← Alg.ofNat_one]
    exact Alg.ofNat_lt_ofNat (by decide)
  have h1m : (1 : F) < Alg.ofNat m := Alg.lt_of_lt_of_le h13 hm3
  have hpow : (1 : F) < Alg.rpow (Alg.ofNat m) (2 * k - 1) :=
    Alg.lt_of_lt_of_le h1m (Alg.le_rpow_of_pos (Alg.le_of_lt h1m) (by omega))
  have h2m : (1 : F) < Alg.ofNat 2 * Alg.ofNat m - lam := by
    have h2eq : (Alg.ofNat 2 : F) * Alg.ofNat m = Alg.ofNat m + Alg.ofNat m := by
      have h2 : (Alg.ofNat 2 : F) = 1 + 1 := rfl
      rw [h2, Alg.add_mul, Alg.one_mul]
    rw [h2eq]
    apply (Alg.sub_pos_iff 1 (Alg.ofNat m + Alg.ofNat m - lam)).mp
    have hsub1 : (0 : F) < Alg.ofNat m - 1 := (Alg.sub_pos_iff 1 (Alg.ofNat m)).mpr h1m
    have hsub2 : (0 : F) < Alg.ofNat m - lam :=
      (Alg.sub_pos_iff lam (Alg.ofNat m)).mpr (Alg.lt_trans h1 h1m)
    have hsum : (Alg.ofNat m + Alg.ofNat m - lam) - 1 = (Alg.ofNat m - 1) + (Alg.ofNat m - lam) := by
      rw [Alg.sub_eq_add_neg, Alg.sub_eq_add_neg, Alg.sub_eq_add_neg, Alg.sub_eq_add_neg]
      rw [Alg.add_assoc (Alg.ofNat m) (-1) (Alg.ofNat m + -lam)]
      rw [Alg.add_left_comm (-1) (Alg.ofNat m) (-lam), ← Alg.add_assoc (Alg.ofNat m) (Alg.ofNat m) (-1 + -lam)]
      rw [Alg.add_comm (-1) (-lam), ← Alg.add_assoc (Alg.ofNat m + Alg.ofNat m) (-lam) (-1)]
    rw [hsum]
    exact Alg.lt_trans hsub1 (by
      have := Alg.add_lt_add_left hsub2 (Alg.ofNat m - 1)
      rw [Alg.add_zero] at this
      exact this)
  have hprod : (1 : F) < (Alg.ofNat 2 * Alg.ofNat m - lam) * Alg.rpow (Alg.ofNat m) (2 * k - 1) :=
    Alg.one_lt_mul_of_one_lt h2m hpow
  exact (Alg.sub_pos_iff 1 _).mpr hprod

theorem pNu_mul_denom {F : Type} [OrderedField F] {lam : F} (h1 : lam < 1)
    {k m : Nat} (hk : 1 ≤ k) (hm : 3 ≤ m) :
    pNu lam k m * pDenom lam k m = Alg.ofNat m - lam := by
  have hd_pos := pDenom_pos h1 hk hm
  have hd_ne := Alg.ne_of_gt hd_pos
  unfold pNu
  rw [Alg.mul_assoc, Alg.mul_comm (OrderedField.inv (pDenom lam k m)) (pDenom lam k m),
      Alg.mul_inv_cancel hd_ne, Alg.mul_one]

theorem pNu_bounds {F : Type} [OrderedField F] {lam : F} (_h0 : 0 < lam) (h1 : lam < 1)
    {k m : Nat} (hk : 1 ≤ k) (hm : 3 ≤ m)
    (hcond : 1 < lam * (Alg.ofNat 2 * Alg.ofNat m - lam)) :
    0 < pNu lam k m ∧ pNu lam k m < lam := by
  have hm3 : (Alg.ofNat 3 : F) ≤ Alg.ofNat m := Alg.ofNat_le_ofNat hm
  have h13 : (1 : F) < Alg.ofNat 3 := by
    rw [← Alg.ofNat_one]
    exact Alg.ofNat_lt_ofNat (by decide)
  have h1m : (1 : F) < Alg.ofNat m := Alg.lt_of_lt_of_le h13 hm3
  have h0m : (0 : F) < Alg.ofNat m := Alg.lt_trans Alg.zero_lt_one h1m
  have hd_pos := pDenom_pos h1 hk hm
  have hnum_pos : (0 : F) < Alg.ofNat m - lam :=
    (Alg.sub_pos_iff lam (Alg.ofNat m)).mpr (Alg.lt_trans h1 h1m)
  refine ⟨Alg.mul_pos hnum_pos (Alg.inv_pos hd_pos), ?_⟩
  apply Alg.lt_of_mul_lt_mul_pos_right _ hd_pos
  rw [pNu_mul_denom h1 hk hm]
  apply (Alg.sub_pos_iff (Alg.ofNat m - lam) (lam * pDenom lam k m)).mp
  have hk_pow : 2 * k - 1 = (2 * k - 2) + 1 := by omega
  have hpow_fac : Alg.rpow (Alg.ofNat m : F) (2 * k - 1) =
      Alg.rpow (Alg.ofNat m) (2 * k - 2) * Alg.ofNat m := by
    rw [hk_pow, Alg.rpow_succ]
  have hdiff : lam * pDenom lam k m - (Alg.ofNat m - lam) =
      (lam * (Alg.ofNat 2 * Alg.ofNat m - lam) * Alg.rpow (Alg.ofNat m) (2 * k - 2) - 1) *
        Alg.ofNat m := by
    unfold pDenom
    rw [hpow_fac, Alg.mul_sub, Alg.mul_one]
    rw [← Alg.mul_assoc lam (Alg.ofNat 2 * Alg.ofNat m - lam) _,
        ← Alg.mul_assoc (lam * (Alg.ofNat 2 * Alg.ofNat m - lam)) _ (Alg.ofNat m)]
    rw [Alg.sub_mul _ 1 (Alg.ofNat m), Alg.one_mul]
    rw [Alg.sub_eq_add_neg _ lam, Alg.sub_eq_add_neg (Alg.ofNat m) lam,
        Alg.sub_eq_add_neg _ (Alg.ofNat m + -lam), Alg.sub_eq_add_neg _ (Alg.ofNat m),
        Alg.neg_add_distrib, Alg.neg_neg]
    rw [Alg.add_assoc _ (-lam) (-Alg.ofNat m + lam)]
    rw [Alg.add_left_comm (-lam) (-Alg.ofNat m) lam, Alg.neg_add lam, Alg.add_zero]
  rw [hdiff]
  have hpow_ge : (1 : F) ≤ Alg.rpow (Alg.ofNat m) (2 * k - 2) :=
    Alg.one_le_rpow (Alg.le_of_lt h1m) (2 * k - 2)
  have hcond_pos : (0 : F) < lam * (Alg.ofNat 2 * Alg.ofNat m - lam) :=
    Alg.lt_trans Alg.zero_lt_one hcond
  have hmul_ge : lam * (Alg.ofNat 2 * Alg.ofNat m - lam) ≤
      lam * (Alg.ofNat 2 * Alg.ofNat m - lam) * Alg.rpow (Alg.ofNat m) (2 * k - 2) := by
    have := Alg.mul_le_mul_of_nonneg_left hpow_ge (Alg.le_of_lt hcond_pos)
    rw [Alg.mul_one] at this
    exact this
  have hlt1 : (1 : F) < lam * (Alg.ofNat 2 * Alg.ofNat m - lam) * Alg.rpow (Alg.ofNat m) (2 * k - 2) :=
    Alg.lt_of_lt_of_le hcond hmul_ge
  exact Alg.mul_pos ((Alg.sub_pos_iff 1 _).mpr hlt1) h0m

theorem pMat_cayley_hamilton {F : Type} [OrderedField F] (lam : F) (k m : Nat) :
    matMul (subMat (pMat lam k m) (scaleMat lam idMat2))
      (subMat (pMat lam k m) (scaleMat (pNu lam k m) idMat2)) = fun _ _ => 0 := by
  let a : F := lam - Alg.ofNat m
  let d : F := Alg.ofNat m + pNu lam k m
  let c : F := a * d - lam * pNu lam k m
  have hTr : a + d = lam + pNu lam k m := by
    dsimp only [a, d]
    rw [Alg.sub_eq_add_neg, Alg.add_assoc, Alg.add_left_comm (-Alg.ofNat m) (Alg.ofNat m) (pNu lam k m),
        ← Alg.add_assoc (Alg.ofNat m) (-Alg.ofNat m) (pNu lam k m), Alg.add_neg, Alg.zero_add]
  have hDet : a * d - (1 : F) * c = lam * pNu lam k m := by
    dsimp only [c]
    rw [Alg.one_mul, Alg.sub_eq_add_neg (a * d), Alg.sub_eq_add_neg, Alg.neg_add_distrib,
        Alg.neg_neg, ← Alg.add_assoc, Alg.add_neg, Alg.zero_add]
  exact cayley_hamilton_2x2 a 1 c d lam (pNu lam k m) hTr hDet

theorem pMat_all_eigs {F K : Type} [OrderedField F] [IntegralDomain K]
    (ι : RingHom F K) (lam : F) (k m : Nat)
    {μ : K} (hμ : IsEigenvalue2 (mapMat ι.toFun (pMat lam k m)) μ) :
    μ = ι.toFun lam ∨ μ = ι.toFun (pNu lam k m) := by
  apply eig_of_factor_zero (mapMat ι.toFun (pMat lam k m)) (ι.toFun lam) (ι.toFun (pNu lam k m)) _ hμ
  rw [← mapMat_id ι, ← mapMat_scale ι, ← mapMat_scale ι, ← mapMat_sub ι, ← mapMat_sub ι,
      ← mapMat_matMul ι, pMat_cayley_hamilton]
  funext i j
  exact ι.map_zero

theorem pMat_eig_lam {F K : Type} [OrderedField F] [IntegralDomain K]
    (ι : RingHom F K) (lam : F) (k m : Nat) :
    IsEigenvalue2 (mapMat ι.toFun (pMat lam k m)) (ι.toFun lam) := by
  let u : Vec2 F := fun i => if i.val = 0 then 1 else Alg.ofNat m
  have hu : matVec (pMat lam k m) u = scaleVec lam u := by
    funext i
    unfold matVec scaleVec
    rcases fin2_cases i with rfl | rfl
    · have hu0 : u 0 = 1 := rfl
      have hu1 : u 1 = Alg.ofNat m := rfl
      have h00 : pMat lam k m 0 0 = lam - Alg.ofNat m := rfl
      have h01 : pMat lam k m 0 1 = 1 := rfl
      rw [hu0, hu1, h00, h01, Alg.mul_one, Alg.mul_one, Alg.one_mul, Alg.sub_eq_add_neg,
          Alg.add_assoc, Alg.neg_add, Alg.add_zero]
    · have hu0 : u 0 = 1 := rfl
      have hu1 : u 1 = Alg.ofNat m := rfl
      have h10 : pMat lam k m 1 0 =
          (lam - Alg.ofNat m) * (Alg.ofNat m + pNu lam k m) - lam * pNu lam k m := rfl
      have h11 : pMat lam k m 1 1 = Alg.ofNat m + pNu lam k m := rfl
      rw [hu0, hu1, h10, h11, Alg.mul_one, Alg.mul_comm (Alg.ofNat m + pNu lam k m) (Alg.ofNat m)]
      rw [Alg.sub_eq_add_neg, Alg.add_right_comm ((lam - Alg.ofNat m) * _) _ _,
          ← Alg.add_mul (lam - Alg.ofNat m) (Alg.ofNat m) (Alg.ofNat m + pNu lam k m)]
      rw [Alg.sub_eq_add_neg lam (Alg.ofNat m), Alg.add_assoc lam (-Alg.ofNat m) (Alg.ofNat m),
          Alg.neg_add, Alg.add_zero]
      rw [Alg.mul_add lam (Alg.ofNat m) (pNu lam k m), Alg.add_assoc, Alg.add_neg, Alg.add_zero]
  refine ⟨mapVec ι.toFun u, Or.inl ?_, ?_⟩
  · unfold mapVec
    have hu0 : u 0 = 1 := rfl
    rw [hu0, ι.map_one]
    exact IntegralDomain.one_ne_zero
  · rw [← mapMat_mapVec ι, hu, mapVec_scale ι]

theorem pMat_async_eig_field {F : Type} [OrderedField F] {lam : F} (h1 : lam < 1)
    {k m κ : Nat} (hk : 1 ≤ k) (hm : 3 ≤ m) (hκ : ∀ i j : Fin 2, pDelta k i j ≤ κ) :
    asyncOp (pMat lam k m) (pDelta k) hκ (pHistVec lam k m κ) =
      scaleHist (Alg.ofNat m) (pHistVec lam k m κ) := by
  have hkκ : k ≤ κ := by
    have h01 := hκ 0 1
    unfold pDelta at h01
    have hne : (0 : Fin 2) ≠ 1 := by decide
    rw [ite_neg' hne] at h01
    exact h01
  funext s i
  unfold asyncOp scaleHist
  by_cases hs : s.val = 0
  · rw [dite_pos' hs]
    rcases fin2_cases i with rfl | rfl
    · have hd00 : pDelta k 0 0 = 0 := by unfold pDelta; rw [ite_pos' rfl]
      have hd10 : pDelta k 1 0 = k := by unfold pDelta; rw [ite_neg' (by decide)]
      have hx0 : pHistVec lam k m κ ⟨pDelta k 0 0, by have := hκ 0 0; omega⟩ 0 =
          Alg.rpow (Alg.ofNat m) κ := by
        change Alg.rpow (Alg.ofNat m) (κ - pDelta k 0 0) * pVec0 lam k m 0 = Alg.rpow (Alg.ofNat m) κ
        rw [pVec0_zero, hd00, Nat.sub_zero, Alg.mul_one]
      have hx1 : pHistVec lam k m κ ⟨pDelta k 1 0, by have := hκ 1 0; omega⟩ 1 =
          Alg.rpow (Alg.ofNat m) (κ - k) * (Alg.rpow (Alg.ofNat m) k * (Alg.ofNat 2 * Alg.ofNat m - lam)) := by
        change Alg.rpow (Alg.ofNat m) (κ - pDelta k 1 0) * pVec0 lam k m 1 = _
        rw [pVec0_one, hd10]
      have hpow_comb : Alg.rpow (Alg.ofNat m : F) (κ - k) * Alg.rpow (Alg.ofNat m) k =
          Alg.rpow (Alg.ofNat m) κ := by
        have hsum : κ - k + k = κ := by omega
        rw [← Alg.rpow_add, hsum]
      have h00 : pMat lam k m 0 0 = lam - Alg.ofNat m := rfl
      have h01 : pMat lam k m 0 1 = 1 := rfl
      have hrhs : Alg.ofNat m * pHistVec lam k m κ s 0 =
          Alg.ofNat m * Alg.rpow (Alg.ofNat m) κ := by
        change Alg.ofNat m * (Alg.rpow (Alg.ofNat m) (κ - s.val) * pVec0 lam k m 0) = _
        rw [pVec0_zero, hs, Nat.sub_zero, Alg.mul_one]
      change pMat lam k m 0 0 * pHistVec lam k m κ ⟨pDelta k 0 0, by have := hκ 0 0; omega⟩ 0 +
          pMat lam k m 0 1 * pHistVec lam k m κ ⟨pDelta k 1 0, by have := hκ 1 0; omega⟩ 1 =
        Alg.ofNat m * pHistVec lam k m κ s 0
      rw [hx0, hx1, h00, h01, hrhs, Alg.one_mul, ← Alg.mul_assoc, hpow_comb]
      rw [Alg.mul_comm (lam - Alg.ofNat m) (Alg.rpow (Alg.ofNat m) κ), ← Alg.mul_add]
      have h2m : (lam - Alg.ofNat m) + (Alg.ofNat 2 * Alg.ofNat m - lam) = Alg.ofNat m := by
        have h2 : (Alg.ofNat 2 : F) = 1 + 1 := rfl
        rw [h2, Alg.add_mul, Alg.one_mul, Alg.sub_eq_add_neg, Alg.sub_eq_add_neg]
        rw [Alg.add_comm lam (-Alg.ofNat m), Alg.add_assoc (-Alg.ofNat m) lam _,
            Alg.add_comm (Alg.ofNat m + Alg.ofNat m) (-lam),
            ← Alg.add_assoc lam (-lam) (Alg.ofNat m + Alg.ofNat m), Alg.add_neg, Alg.zero_add]
        rw [← Alg.add_assoc (-Alg.ofNat m) (Alg.ofNat m) (Alg.ofNat m), Alg.neg_add, Alg.zero_add]
      rw [h2m, Alg.mul_comm]
    · have hd01 : pDelta k 0 1 = k := by unfold pDelta; rw [ite_neg' (by decide)]
      have hd11 : pDelta k 1 1 = 0 := by unfold pDelta; rw [ite_pos' rfl]
      have hx0 : pHistVec lam k m κ ⟨pDelta k 0 1, by have := hκ 0 1; omega⟩ 0 =
          Alg.rpow (Alg.ofNat m) (κ - k) := by
        change Alg.rpow (Alg.ofNat m) (κ - pDelta k 0 1) * pVec0 lam k m 0 = _
        rw [pVec0_zero, hd01, Alg.mul_one]
      have hx1 : pHistVec lam k m κ ⟨pDelta k 1 1, by have := hκ 1 1; omega⟩ 1 =
          Alg.rpow (Alg.ofNat m) κ * (Alg.rpow (Alg.ofNat m) k * (Alg.ofNat 2 * Alg.ofNat m - lam)) := by
        change Alg.rpow (Alg.ofNat m) (κ - pDelta k 1 1) * pVec0 lam k m 1 = _
        rw [pVec0_one, hd11, Nat.sub_zero]
      have hrhs : Alg.ofNat m * pHistVec lam k m κ s 1 =
          Alg.ofNat m * (Alg.rpow (Alg.ofNat m) κ *
            (Alg.rpow (Alg.ofNat m) k * (Alg.ofNat 2 * Alg.ofNat m - lam))) := by
        change Alg.ofNat m * (Alg.rpow (Alg.ofNat m) (κ - s.val) * pVec0 lam k m 1) = _
        rw [pVec0_one, hs, Nat.sub_zero]
      let mF : F := Alg.ofNat m
      let nu : F := pNu lam k m
      let P : F := Alg.rpow mF (2 * k - 1) * (Alg.ofNat 2 * mF - lam)
      let Q : F := Alg.rpow mF (κ - k)
      have hpow_k : Alg.rpow mF κ = Q * Alg.rpow mF k := by
        have hsum : κ - k + k = κ := by omega
        dsimp only [Q, mF]
        rw [← Alg.rpow_add, hsum]
      have hpow_2k : Alg.rpow mF k * Alg.rpow mF k = mF * Alg.rpow mF (2 * k - 1) := by
        have hsum : k + k = (2 * k - 1) + 1 := by omega
        rw [← Alg.rpow_add, hsum, Alg.rpow_succ, Alg.mul_comm]
      have hx1_fac : Alg.rpow mF κ * (Alg.rpow mF k * (Alg.ofNat 2 * mF - lam)) =
          Q * (mF * P) := by
        rw [hpow_k, Alg.mul_assoc Q, ← Alg.mul_assoc (Alg.rpow mF k) (Alg.rpow mF k),
            hpow_2k, Alg.mul_assoc mF (Alg.rpow mF (2 * k - 1))]
      have h10 : pMat lam k m 1 0 = (lam - mF) * (mF + nu) - lam * nu := rfl
      have h11 : pMat lam k m 1 1 = mF + nu := rfl
      have h10_simp : pMat lam k m 1 0 = (lam - mF) * mF - mF * nu := by
        rw [h10, Alg.mul_add (lam - mF) mF nu, Alg.sub_mul lam mF nu]
        rw [Alg.sub_eq_add_neg (lam * nu) (mF * nu),
            Alg.sub_eq_add_neg ((lam - mF) * mF + (lam * nu + -(mF * nu))) (lam * nu),
            Alg.sub_eq_add_neg ((lam - mF) * mF) (mF * nu)]
        rw [Alg.add_assoc ((lam - mF) * mF) (lam * nu + -(mF * nu)) (-(lam * nu))]
        rw [Alg.add_assoc (lam * nu) (-(mF * nu)) (-(lam * nu)),
            Alg.add_comm (-(mF * nu)) (-(lam * nu)),
            ← Alg.add_assoc (lam * nu) (-(lam * nu)) (-(mF * nu)),
            Alg.add_neg, Alg.zero_add]
      have hnu_rel : nu * (P - 1) = mF - lam := by
        have hP : P - 1 = pDenom lam k m := by
          unfold pDenom
          dsimp only [P, mF]
          rw [Alg.mul_comm (Alg.rpow (Alg.ofNat m) (2 * k - 1)) (Alg.ofNat 2 * Alg.ofNat m - lam)]
        rw [hP]
        exact pNu_mul_denom h1 hk hm
      change pMat lam k m 1 0 * pHistVec lam k m κ ⟨pDelta k 0 1, by have := hκ 0 1; omega⟩ 0 +
          pMat lam k m 1 1 * pHistVec lam k m κ ⟨pDelta k 1 1, by have := hκ 1 1; omega⟩ 1 =
        Alg.ofNat m * pHistVec lam k m κ s 1
      rw [hx0, hx1, hrhs, hx1_fac, h11, h10_simp]
      rw [Alg.mul_comm ((lam - mF) * mF - mF * nu) Q, ← Alg.mul_assoc (mF + nu) Q (mF * P),
          Alg.mul_comm (mF + nu) Q, Alg.mul_assoc Q (mF + nu) (mF * P), ← Alg.mul_add Q]
      rw [← Alg.mul_assoc mF Q (mF * P), Alg.mul_comm mF Q, Alg.mul_assoc Q mF (mF * P)]
      apply congrArg (Q * ·)
      calc
        ((lam - mF) * mF - mF * nu) + (mF + nu) * (mF * P)
            = ((lam - mF) * mF - mF * nu) + (mF * (mF * P) + nu * (mF * P)) := by
              rw [Alg.add_mul]
        _ = mF * (mF * P) + (mF * (lam - mF) + mF * (nu * (P - 1))) := by
              rw [Alg.mul_comm (lam - mF) mF, Alg.mul_sub nu P 1, Alg.mul_one,
                  Alg.mul_sub mF (nu * P) nu, Alg.mul_left_comm mF nu P]
              rw [Alg.sub_eq_add_neg (mF * (lam - mF)) (mF * nu),
                  Alg.sub_eq_add_neg (nu * (mF * P)) (mF * nu)]
              have h4 {A B C D : F} : (A + B) + (C + D) = C + (A + (D + B)) := by
                have hstep : C + ((A + B) + D) = (A + B) + (C + D) := by
                  rw [Alg.add_comm C ((A + B) + D), Alg.add_assoc (A + B) D C, Alg.add_comm D C]
                rw [← hstep, Alg.add_assoc A B D, Alg.add_comm B D]
              exact h4
        _ = mF * (mF * P) + mF * ((lam - mF) + (mF - lam)) := by
              rw [hnu_rel, ← Alg.mul_add]
        _ = mF * (mF * P) := by
              rw [Alg.sub_eq_add_neg, Alg.sub_eq_add_neg,
                  Alg.add_assoc lam (-mF) (mF + -lam),
                  ← Alg.add_assoc (-mF) mF (-lam), Alg.neg_add, Alg.zero_add,
                  Alg.add_neg, Alg.mul_zero, Alg.add_zero]
  · rw [dite_neg' hs]
    have hlt := s.isLt
    have hsub : κ - (s.val - 1) = (κ - s.val) + 1 := by omega
    unfold pHistVec scaleVec
    dsimp only
    rw [hsub, Alg.rpow_succ, Alg.mul_comm (Alg.rpow (Alg.ofNat m) (κ - s.val)) (Alg.ofNat m),
        Alg.mul_assoc]

theorem pMat_async_eig {F K : Type} [OrderedField F] [IntegralDomain K]
    (ι : RingHom F K) {lam : F} (h1 : lam < 1) {k m κ : Nat}
    (hk : 1 ≤ k) (hm : 3 ≤ m) (hκ : ∀ i j : Fin 2, pDelta k i j ≤ κ) :
    IsEigenvalueAsync (mapMat ι.toFun (pMat lam k m)) (pDelta k) hκ (ι.toFun (Alg.ofNat m)) := by
  refine ⟨mapHist ι.toFun (pHistVec lam k m κ), ⟨⟨κ, by omega⟩, 0, ?_⟩, ?_⟩
  · change ι.toFun (Alg.rpow (Alg.ofNat m) (κ - κ) * pVec0 lam k m 0) ≠ 0
    rw [pVec0_zero, Nat.sub_self, Alg.rpow_zero, Alg.mul_one, ι.map_one]
    exact IntegralDomain.one_ne_zero
  · rw [← mapHist_asyncOp ι, pMat_async_eig_field h1 hk hm hκ, mapHist_scale ι]

-- ============================================================================
-- 5. Concrete Counterexamples & Refutations of Open Problem 6.1 (Parts 1 & 2)
-- ============================================================================

def lam1_5 : RatQ := qFrac 1 5 (by decide)
def nu7_41 : RatQ := qFrac 7 41 (by decide)

def M0 : Mat2 RatQ :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then qFrac (-14) 5 (by decide) else 1
    else
      if j.val = 0 then qFrac (-1827) 205 (by decide) else qFrac 130 41 (by decide)

def delta0 : DelayMat := pDelta 1

theorem lam1_5_bounds : (0 : RatQ) < lam1_5 ∧ lam1_5 < 1 := by
  constructor
  · change qLtRaw qZeroRaw ⟨1, 4⟩
    unfold qLtRaw qZeroRaw QRaw.den
    decide
  · change qLtRaw ⟨1, 4⟩ qOneRaw
    unfold qLtRaw qOneRaw QRaw.den
    decide

theorem lam1_5_cond : (1 : RatQ) < lam1_5 * (Alg.ofNat 2 * Alg.ofNat 3 - lam1_5) := by
  have h23 : (Alg.ofNat 2 : RatQ) * Alg.ofNat 3 = qFrac 6 1 (by decide) := by
    rw [← Alg.ofNat_mul, ratQ_ofNat_eq]
    rfl
  rw [h23]
  change qLtRaw qOneRaw (qMulRaw ⟨1, 4⟩ (qSubRaw ⟨6, 0⟩ ⟨1, 4⟩))
  unfold qLtRaw qOneRaw qMulRaw qSubRaw qAddRaw qNegRaw QRaw.den
  decide

theorem pNu_1_5_1_3 : pNu lam1_5 1 3 = nu7_41 := by
  have hden_pos : (0 : RatQ) < pDenom lam1_5 1 3 :=
    pDenom_pos lam1_5_bounds.2 (by decide) (by decide)
  have hmul : pNu lam1_5 1 3 * pDenom lam1_5 1 3 = nu7_41 * pDenom lam1_5 1 3 := by
    rw [pNu_mul_denom lam1_5_bounds.2 (by decide) (by decide)]
    have h2 : (Alg.ofNat 2 : RatQ) = qFrac 2 1 (by decide) := ratQ_ofNat_eq 2
    have h3 : (Alg.ofNat 3 : RatQ) = qFrac 3 1 (by decide) := ratQ_ofNat_eq 3
    have hpow : Alg.rpow (Alg.ofNat 3 : RatQ) (2 * 1 - 1) = qFrac 3 1 (by decide) := by
      have h1 : 2 * 1 - 1 = 1 := rfl
      rw [h1, Alg.rpow_one, h3]
    unfold pDenom
    rw [hpow, h2, h3]
    unfold lam1_5 nu7_41 qFrac
    rw [ratQ_one_mk]
    simp only [ratQ_mul_mk, ratQ_sub_mk]
    apply Quot.sound
    unfold QRel qSubRaw qAddRaw qNegRaw qMulRaw qOneRaw QRaw.den
    decide
  have hd_ne := Alg.ne_of_gt hden_pos
  have h1 := congrArg (fun x => x * OrderedField.inv (pDenom lam1_5 1 3)) hmul
  rw [Alg.mul_assoc, Alg.mul_assoc, Alg.mul_inv_cancel hd_ne, Alg.mul_one, Alg.mul_one] at h1
  exact h1

theorem pMat_1_5_eq_M0 : pMat lam1_5 1 3 = M0 := by
  funext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · change lam1_5 - Alg.ofNat 3 = qFrac (-14) 5 (by decide)
    rw [ratQ_ofNat_eq 3]
    unfold lam1_5 qFrac
    rw [ratQ_sub_mk]
    apply Quot.sound
    unfold QRel qSubRaw qAddRaw qNegRaw QRaw.den
    decide
  · rfl
  · change (lam1_5 - Alg.ofNat 3) * (Alg.ofNat 3 + pNu lam1_5 1 3) - lam1_5 * pNu lam1_5 1 3 =
      qFrac (-1827) 205 (by decide)
    rw [pNu_1_5_1_3, ratQ_ofNat_eq 3]
    unfold lam1_5 nu7_41 qFrac
    simp only [ratQ_add_mk, ratQ_sub_mk, ratQ_mul_mk]
    apply Quot.sound
    unfold QRel qSubRaw qAddRaw qNegRaw qMulRaw QRaw.den
    decide
  · change Alg.ofNat 3 + pNu lam1_5 1 3 = qFrac 130 41 (by decide)
    rw [pNu_1_5_1_3, ratQ_ofNat_eq 3]
    unfold nu7_41 qFrac
    rw [ratQ_add_mk]
    apply Quot.sound
    unfold QRel qAddRaw QRaw.den
    decide

-- Explicit integer eigenvector check for M0^{(delta0, 1)} at (15, 261, 5, 87)
def v0_int_hist : HistVec RatQ 1 :=
  fun s i =>
    if s.val = 0 then (if i.val = 0 then Alg.ofNat 15 else Alg.ofNat 261)
    else (if i.val = 0 then Alg.ofNat 5 else Alg.ofNat 87)

theorem M0_async_kappa1_int_eigenvector :
    let h1 : ∀ i j : Fin 2, delta0 i j ≤ 1 := (pDelta_valid 1 (by decide)).1.1.2
    asyncOp M0 delta0 h1 v0_int_hist = scaleHist (Alg.ofNat 3) v0_int_hist := by
  intro h1
  funext s i
  unfold asyncOp scaleHist
  rcases s with ⟨sv, hsv⟩
  cases sv with
  | zero =>
    have hs : (⟨0, hsv⟩ : Fin 2).val = 0 := rfl
    rw [dite_pos' hs]
    rcases fin2_cases i with rfl | rfl
    · have hd00 : delta0 0 0 = 0 := by unfold delta0 pDelta; rw [ite_pos' rfl]
      have hd10 : delta0 1 0 = 1 := by unfold delta0 pDelta; rw [ite_neg' (by decide)]
      have hx0 : v0_int_hist ⟨delta0 0 0, by have := h1 0 0; omega⟩ 0 = Alg.ofNat 15 := by
        change (if delta0 0 0 = 0 then Alg.ofNat 15 else Alg.ofNat 5) = Alg.ofNat 15
        rw [hd00, ite_pos' rfl]
      have hx1 : v0_int_hist ⟨delta0 1 0, by have := h1 1 0; omega⟩ 1 = Alg.ofNat 87 := by
        change (if delta0 1 0 = 0 then Alg.ofNat 261 else Alg.ofNat 87) = Alg.ofNat 87
        rw [hd10, ite_neg' (by decide)]
      have h00 : M0 0 0 = qFrac (-14) 5 (by decide) := rfl
      have h01 : M0 0 1 = (1 : RatQ) := rfl
      have hrhs : v0_int_hist ⟨0, hsv⟩ 0 = Alg.ofNat 15 := rfl
      change M0 0 0 * v0_int_hist ⟨delta0 0 0, by have := h1 0 0; omega⟩ 0 +
          M0 0 1 * v0_int_hist ⟨delta0 1 0, by have := h1 1 0; omega⟩ 1 =
        Alg.ofNat 3 * v0_int_hist ⟨0, hsv⟩ 0
      rw [hx0, hx1, h00, h01, hrhs]
      rw [ratQ_ofNat_eq 15, ratQ_ofNat_eq 87, ratQ_ofNat_eq 3]
      unfold qFrac
      rw [ratQ_one_mk]
      simp only [ratQ_add_mk, ratQ_mul_mk]
      apply Quot.sound
      unfold QRel qAddRaw qMulRaw qOneRaw QRaw.den
      decide
    · have hd01 : delta0 0 1 = 1 := by unfold delta0 pDelta; rw [ite_neg' (by decide)]
      have hd11 : delta0 1 1 = 0 := by unfold delta0 pDelta; rw [ite_pos' rfl]
      have hx0 : v0_int_hist ⟨delta0 0 1, by have := h1 0 1; omega⟩ 0 = Alg.ofNat 5 := by
        change (if delta0 0 1 = 0 then Alg.ofNat 15 else Alg.ofNat 5) = Alg.ofNat 5
        rw [hd01, ite_neg' (by decide)]
      have hx1 : v0_int_hist ⟨delta0 1 1, by have := h1 1 1; omega⟩ 1 = Alg.ofNat 261 := by
        change (if delta0 1 1 = 0 then Alg.ofNat 261 else Alg.ofNat 87) = Alg.ofNat 261
        rw [hd11, ite_pos' rfl]
      have h10 : M0 1 0 = qFrac (-1827) 205 (by decide) := rfl
      have h11 : M0 1 1 = qFrac 130 41 (by decide) := rfl
      have hrhs : v0_int_hist ⟨0, hsv⟩ 1 = Alg.ofNat 261 := rfl
      change M0 1 0 * v0_int_hist ⟨delta0 0 1, by have := h1 0 1; omega⟩ 0 +
          M0 1 1 * v0_int_hist ⟨delta0 1 1, by have := h1 1 1; omega⟩ 1 =
        Alg.ofNat 3 * v0_int_hist ⟨0, hsv⟩ 1
      rw [hx0, hx1, h10, h11, hrhs]
      rw [ratQ_ofNat_eq 5, ratQ_ofNat_eq 261, ratQ_ofNat_eq 3]
      unfold qFrac
      simp only [ratQ_add_mk, ratQ_mul_mk]
      apply Quot.sound
      unfold QRel qAddRaw qMulRaw QRaw.den
      decide
  | succ sv' =>
    cases sv' with
    | zero =>
      have hs : ¬ ((⟨Nat.succ 0, hsv⟩ : Fin 2).val = 0) := by
        change ¬ ((1 : Nat) = 0)
        decide
      rw [dite_neg' hs]
      rcases fin2_cases i with rfl | rfl
      · change Alg.ofNat 15 = Alg.ofNat 3 * Alg.ofNat 5
        rw [ratQ_ofNat_eq 15, ratQ_ofNat_eq 5, ratQ_ofNat_eq 3]
        unfold qFrac
        rw [ratQ_mul_mk]
        apply Quot.sound
        unfold QRel qMulRaw QRaw.den
        decide
      · change Alg.ofNat 261 = Alg.ofNat 3 * Alg.ofNat 87
        rw [ratQ_ofNat_eq 261, ratQ_ofNat_eq 87, ratQ_ofNat_eq 3]
        unfold qFrac
        rw [ratQ_mul_mk]
        apply Quot.sound
        unfold QRel qMulRaw QRaw.den
        decide
    | succ _ => exfalso; omega

theorem concrete_refutation_part1 {F K : Type} [OrderedField F] [IntegralDomain K]
    (ι : RingHom F K) (r : F) (hr : Alg.rpow r 2 = (ratToField F).toFun lam1_5) :
    let lamF := (ratToField F).toFun lam1_5
    let nuF := (ratToField F).toFun nu7_41
    let MF := mapMat (ratToField F).toFun M0
    let MK := mapMat ι.toFun MF
    (0 < lamF ∧ lamF < 1) ∧
    (0 < nuF ∧ nuF < lamF) ∧
    (∀ μ : K, IsEigenvalue2 MK μ → μ = ι.toFun lamF ∨ μ = ι.toFun nuF) ∧
    IsEigenvalue2 MK (ι.toFun lamF) ∧
    (IsPositiveOffDiagDelay 1 delta0 ∧ IsSymmetricDelay delta0) ∧
    (∀ (κ : Nat) (hκ : ∀ i j : Fin 2, delta0 i j ≤ κ),
      IsEigenvalueAsync MK delta0 hκ (ι.toFun (Alg.ofNat 3))) ∧
    r < Alg.ofNat 3 := by
  intro lamF nuF MF MK
  have h0lam : 0 < lamF := by
    rw [← (ratToField F).map_zero]
    exact ratToField_lt lam1_5_bounds.1
  have hlam1 : lamF < 1 := by
    rw [← (ratToField F).map_one]
    exact ratToField_lt lam1_5_bounds.2
  have h0nu : 0 < nuF := by
    rw [← (ratToField F).map_zero]
    exact ratToField_lt (by
      change qLtRaw qZeroRaw ⟨7, 40⟩
      unfold qLtRaw qZeroRaw QRaw.den
      decide)
  have hnulam : nuF < lamF :=
    ratToField_lt (by
      change qLtRaw ⟨7, 40⟩ ⟨1, 4⟩
      unfold qLtRaw QRaw.den
      decide)
  have hcondF : (1 : F) < lamF * (Alg.ofNat 2 * Alg.ofNat 3 - lamF) := by
    have hlt := ratToField_lt (F := F) lam1_5_cond
    rw [(ratToField F).map_one, (ratToField F).map_mul, (ratToField F).map_sub,
        (ratToField F).map_mul, (ratToField F).map_ofNat, (ratToField F).map_ofNat] at hlt
    exact hlt
  have hnu_eq : nuF = pNu lamF 1 3 := by
    have hmul : nuF * pDenom lamF 1 3 = Alg.ofNat 3 - lamF := by
      have h1 : nu7_41 * pDenom lam1_5 1 3 = Alg.ofNat 3 - lam1_5 := by
        rw [← pNu_1_5_1_3]
        exact pNu_mul_denom lam1_5_bounds.2 (by decide) (by decide)
      have h2 := congrArg (ratToField F).toFun h1
      rw [(ratToField F).map_mul, (ratToField F).map_sub, (ratToField F).map_ofNat] at h2
      have hd : (ratToField F).toFun (pDenom lam1_5 1 3) = pDenom lamF 1 3 := by
        unfold pDenom
        rw [(ratToField F).map_sub, (ratToField F).map_mul, (ratToField F).map_sub,
            (ratToField F).map_mul, (ratToField F).map_rpow, (ratToField F).map_ofNat,
            (ratToField F).map_ofNat, (ratToField F).map_one]
      rw [hd] at h2
      exact h2
    have hmul2 : pNu lamF 1 3 * pDenom lamF 1 3 = Alg.ofNat 3 - lamF :=
      pNu_mul_denom hlam1 (by decide) (by decide)
    have hd_ne : pDenom lamF 1 3 ≠ 0 :=
      Alg.ne_of_gt (pDenom_pos hlam1 (k := 1) (m := 3) (by decide) (by decide))
    have h3 := congrArg (fun x => x * OrderedField.inv (pDenom lamF 1 3)) (hmul.trans hmul2.symm)
    rw [Alg.mul_assoc, Alg.mul_assoc, Alg.mul_inv_cancel hd_ne, Alg.mul_one, Alg.mul_one] at h3
    exact h3
  have hM_eq : MF = pMat lamF 1 3 := by
    dsimp only [MF]
    rw [← pMat_1_5_eq_M0]
    funext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · change (ratToField F).toFun (lam1_5 - Alg.ofNat 3) = lamF - Alg.ofNat 3
      rw [(ratToField F).map_sub, (ratToField F).map_ofNat]
    · change (ratToField F).toFun 1 = (1 : F)
      exact (ratToField F).map_one
    · change (ratToField F).toFun ((lam1_5 - Alg.ofNat 3) * (Alg.ofNat 3 + pNu lam1_5 1 3) -
          lam1_5 * pNu lam1_5 1 3) =
        (lamF - Alg.ofNat 3) * (Alg.ofNat 3 + pNu lamF 1 3) - lamF * pNu lamF 1 3
      rw [(ratToField F).map_sub, (ratToField F).map_mul, (ratToField F).map_sub,
          (ratToField F).map_add, (ratToField F).map_mul, (ratToField F).map_ofNat,
          pNu_1_5_1_3]
      change (lamF - Alg.ofNat 3) * (Alg.ofNat 3 + nuF) - lamF * nuF = _
      rw [hnu_eq]
    · change (ratToField F).toFun (Alg.ofNat 3 + pNu lam1_5 1 3) = Alg.ofNat 3 + pNu lamF 1 3
      rw [(ratToField F).map_add, (ratToField F).map_ofNat, pNu_1_5_1_3]
      change Alg.ofNat 3 + nuF = _
      rw [hnu_eq]
  have hMK : MK = mapMat ι.toFun (pMat lamF 1 3) := congrArg (mapMat ι.toFun) hM_eq
  refine ⟨⟨h0lam, hlam1⟩, ⟨h0nu, hnulam⟩, ?_, ?_, pDelta_valid 1 (by decide), ?_, ?_⟩
  · intro μ hμ
    rw [hMK] at hμ
    rcases pMat_all_eigs ι lamF 1 3 hμ with h | h
    · exact Or.inl h
    · rw [← hnu_eq] at h; exact Or.inr h
  · rw [hMK]
    exact pMat_eig_lam ι lamF 1 3
  · intro κ hκ
    rw [hMK]
    exact pMat_async_eig ι hlam1 (k := 1) (m := 3) (by decide) (by decide) hκ
  · have hpow_lt : Alg.rpow r (1 + 1) < 1 := by
      change Alg.rpow r 2 < 1
      rw [hr]
      exact hlam1
    have hr1 : r < 1 := Alg.lt_one_of_rpow_lt_one 1 hpow_lt
    have h13 : (1 : F) < Alg.ofNat 3 := by
      rw [← Alg.ofNat_one]
      exact Alg.ofNat_lt_ofNat (by decide)
    exact Alg.lt_trans hr1 h13

-- Auxiliary involution witness: MA^2 = (1/25) I_2, deltaA = [[0, 1], [0, 0]]
def MA : Mat2 RatQ :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then qFrac 13 5 (by decide) else qFrac 14 5 (by decide)
    else
      if j.val = 0 then qFrac (-12) 5 (by decide) else qFrac (-13) 5 (by decide)

def deltaA : DelayMat :=
  fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0

theorem MA_sq_eq : matMul MA MA = scaleMat (qFrac 1 25 (by decide)) idMat2 := by
  funext i j
  unfold matMul scaleMat idMat2 MA
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · rw [ite_pos' (rfl : (0 : Fin 2) = 0)]
    change qFrac 13 5 (by decide) * qFrac 13 5 (by decide) +
        qFrac 14 5 (by decide) * qFrac (-12) 5 (by decide) =
      qFrac 1 25 (by decide) * 1
    unfold qFrac; rw [ratQ_one_mk]; simp only [ratQ_add_mk, ratQ_mul_mk]
    apply Quot.sound; unfold QRel qAddRaw qMulRaw qOneRaw QRaw.den; decide
  · rw [ite_neg' (by decide : (0 : Fin 2) ≠ 1)]
    change qFrac 13 5 (by decide) * qFrac 14 5 (by decide) +
        qFrac 14 5 (by decide) * qFrac (-13) 5 (by decide) =
      qFrac 1 25 (by decide) * 0
    unfold qFrac; rw [ratQ_zero_mk]; simp only [ratQ_add_mk, ratQ_mul_mk]
    apply Quot.sound; unfold QRel qAddRaw qMulRaw qZeroRaw QRaw.den; decide
  · rw [ite_neg' (by decide : (1 : Fin 2) ≠ 0)]
    change qFrac (-12) 5 (by decide) * qFrac 13 5 (by decide) +
        qFrac (-13) 5 (by decide) * qFrac (-12) 5 (by decide) =
      qFrac 1 25 (by decide) * 0
    unfold qFrac; rw [ratQ_zero_mk]; simp only [ratQ_add_mk, ratQ_mul_mk]
    apply Quot.sound; unfold QRel qAddRaw qMulRaw qZeroRaw QRaw.den; decide
  · rw [ite_pos' (rfl : (1 : Fin 2) = 1)]
    change qFrac (-12) 5 (by decide) * qFrac 14 5 (by decide) +
        qFrac (-13) 5 (by decide) * qFrac (-13) 5 (by decide) =
      qFrac 1 25 (by decide) * 1
    unfold qFrac; rw [ratQ_one_mk]; simp only [ratQ_add_mk, ratQ_mul_mk]
    apply Quot.sound; unfold QRel qAddRaw qMulRaw qOneRaw QRaw.den; decide

theorem MA_all_eigs {K : Type} [IntegralDomain K] (ι : RingHom RatQ K)
    {μ : K} (hμ : IsEigenvalue2 (mapMat ι.toFun MA) μ) :
    μ = ι.toFun lam1_5 ∨ μ = ι.toFun (-lam1_5) := by
  apply eig_of_factor_zero (mapMat ι.toFun MA) (ι.toFun lam1_5) (ι.toFun (-lam1_5)) _ hμ
  have hCH_Q : matMul (subMat MA (scaleMat lam1_5 idMat2))
      (subMat MA (scaleMat (-lam1_5) idMat2)) = fun _ _ => 0 := by
    have hTr : qFrac 13 5 (by decide) + qFrac (-13) 5 (by decide) = lam1_5 + (-lam1_5) := by
      unfold lam1_5 qFrac
      rw [ratQ_neg_mk, ratQ_add_mk, ratQ_add_mk]
      apply Quot.sound
      unfold QRel qAddRaw qNegRaw QRaw.den
      decide
    have hDet : qFrac 13 5 (by decide) * qFrac (-13) 5 (by decide) -
        qFrac 14 5 (by decide) * qFrac (-12) 5 (by decide) = lam1_5 * (-lam1_5) := by
      unfold lam1_5 qFrac
      simp only [ratQ_neg_mk, ratQ_sub_mk, ratQ_mul_mk]
      apply Quot.sound
      unfold QRel qSubRaw qAddRaw qNegRaw qMulRaw QRaw.den
      decide
    exact cayley_hamilton_2x2 (qFrac 13 5 (by decide)) (qFrac 14 5 (by decide))
      (qFrac (-12) 5 (by decide)) (qFrac (-13) 5 (by decide)) lam1_5 (-lam1_5) hTr hDet
  rw [← mapMat_id ι, ← mapMat_scale ι, ← mapMat_scale ι, ← mapMat_sub ι, ← mapMat_sub ι,
      ← mapMat_matMul ι, hCH_Q]
  funext i j
  exact ι.map_zero

theorem MA_eig_lam {K : Type} [IntegralDomain K] (ι : RingHom RatQ K) :
    IsEigenvalue2 (mapMat ι.toFun MA) (ι.toFun lam1_5) := by
  let u : Vec2 RatQ := fun i => if i.val = 0 then Alg.ofNat 7 else -(Alg.ofNat 6)
  have hu : matVec MA u = scaleVec lam1_5 u := by
    funext i
    rcases fin2_cases i with rfl | rfl
    · change qFrac 13 5 (by decide) * Alg.ofNat 7 + qFrac 14 5 (by decide) * -(Alg.ofNat 6) =
        lam1_5 * Alg.ofNat 7
      rw [ratQ_ofNat_eq 7, ratQ_ofNat_eq 6]
      unfold lam1_5 qFrac
      simp only [ratQ_neg_mk, ratQ_mul_mk, ratQ_add_mk]
      apply Quot.sound
      unfold QRel qAddRaw qNegRaw qMulRaw QRaw.den
      decide
    · change qFrac (-12) 5 (by decide) * Alg.ofNat 7 +
          qFrac (-13) 5 (by decide) * -(Alg.ofNat 6) =
        lam1_5 * -(Alg.ofNat 6)
      rw [ratQ_ofNat_eq 7, ratQ_ofNat_eq 6]
      unfold lam1_5 qFrac
      simp only [ratQ_neg_mk, ratQ_mul_mk, ratQ_add_mk]
      apply Quot.sound
      unfold QRel qAddRaw qNegRaw qMulRaw QRaw.den
      decide
  refine ⟨mapVec ι.toFun u, Or.inl ?_, ?_⟩
  · unfold mapVec
    have hu0 : u 0 = Alg.ofNat 7 := rfl
    rw [hu0, ratQ_ofNat_eq 7]
    intro h0
    have hne : qFrac (Int.ofNat 7) 1 (by decide) ≠ 0 := by
      intro hz
      have hpos : (0 : RatQ) < qFrac (Int.ofNat 7) 1 (by decide) := by
        rw [← ratQ_ofNat_eq 7]
        exact Alg.ofNat_pos (by decide)
      rw [hz] at hpos
      exact Alg.lt_irrefl 0 hpos
    -- Direct non-vanishing in K via inverse in RatQ!
    have hmul : qFrac (Int.ofNat 7) 1 (by decide) *
        OrderedField.inv (qFrac (Int.ofNat 7) 1 (by decide)) = 1 :=
      Alg.mul_inv_cancel hne
    have hmulK := congrArg ι.toFun hmul
    rw [ι.map_mul, h0, Alg.zero_mul, ι.map_one] at hmulK
    exact IntegralDomain.one_ne_zero hmulK.symm
  · rw [← mapMat_mapVec ι, hu, mapVec_scale ι]

theorem MA_async_eig {K : Type} [IntegralDomain K] (ι : RingHom RatQ K)
    {κ : Nat} (hκ : ∀ i j : Fin 2, deltaA i j ≤ κ) :
    IsEigenvalueAsync (mapMat ι.toFun MA) deltaA hκ (ι.toFun (-(Alg.ofNat 3))) := by
  have hd01_val : deltaA 0 1 = 1 := by unfold deltaA; rw [ite_pos' (by decide)]
  have hkκ : 1 ≤ κ := by have := hκ 0 1; rw [hd01_val] at this; exact this
  let v0 : Vec2 RatQ := fun i => if i.val = 0 then 1 else -(Alg.ofNat 2)
  let v : HistVec RatQ κ := fun s => scaleVec (Alg.rpow (-(Alg.ofNat 3)) (κ - s.val)) v0
  have hv : asyncOp MA deltaA hκ v = scaleHist (-(Alg.ofNat 3)) v := by
    funext s i
    unfold asyncOp scaleHist
    by_cases hs : s.val = 0
    · rw [dite_pos' hs]
      rcases fin2_cases i with rfl | rfl
      · have hd00 : deltaA 0 0 = 0 := by unfold deltaA; rw [ite_neg' (by decide)]
        have hd10 : deltaA 1 0 = 0 := by unfold deltaA; rw [ite_neg' (by decide)]
        have hx0 : v ⟨deltaA 0 0, by have := hκ 0 0; omega⟩ 0 = Alg.rpow (-(Alg.ofNat 3)) κ := by
          change Alg.rpow (-(Alg.ofNat 3)) (κ - deltaA 0 0) * 1 = _
          rw [hd00, Nat.sub_zero, Alg.mul_one]
        have hx1 : v ⟨deltaA 1 0, by have := hκ 1 0; omega⟩ 1 =
            Alg.rpow (-(Alg.ofNat 3)) κ * -(Alg.ofNat 2) := by
          change Alg.rpow (-(Alg.ofNat 3)) (κ - deltaA 1 0) * -(Alg.ofNat 2) = _
          rw [hd10, Nat.sub_zero]
        have hrhs : -(Alg.ofNat 3 : RatQ) * v s 0 =
            -(Alg.ofNat 3) * Alg.rpow (-(Alg.ofNat 3)) κ := by
          change -(Alg.ofNat 3 : RatQ) * (Alg.rpow (-(Alg.ofNat 3)) (κ - s.val) * 1) = _
          rw [hs, Nat.sub_zero, Alg.mul_one]
        change MA 0 0 * v ⟨deltaA 0 0, by have := hκ 0 0; omega⟩ 0 +
            MA 0 1 * v ⟨deltaA 1 0, by have := hκ 1 0; omega⟩ 1 =
          -(Alg.ofNat 3) * v s 0
        rw [hx0, hx1, hrhs]
        have h00 : MA 0 0 = qFrac 13 5 (by decide) := rfl
        have h01 : MA 0 1 = qFrac 14 5 (by decide) := rfl
        rw [h00, h01, Alg.mul_comm (qFrac 13 5 _) (Alg.rpow _ κ),
            ← Alg.mul_assoc (qFrac 14 5 _) (Alg.rpow _ κ) _,
            Alg.mul_comm (qFrac 14 5 _) (Alg.rpow _ κ),
            Alg.mul_assoc (Alg.rpow _ κ) (qFrac 14 5 _) _,
            ← Alg.mul_add (Alg.rpow _ κ), Alg.mul_comm (-(Alg.ofNat 3)) (Alg.rpow _ κ)]
        apply congrArg (Alg.rpow (-(Alg.ofNat 3)) κ * ·)
        rw [ratQ_ofNat_eq 2, ratQ_ofNat_eq 3]
        unfold qFrac
        simp only [ratQ_neg_mk, ratQ_mul_mk, ratQ_add_mk]
        apply Quot.sound
        unfold QRel qAddRaw qNegRaw qMulRaw QRaw.den
        decide
      · have hd01 : deltaA 0 1 = 1 := hd01_val
        have hd11 : deltaA 1 1 = 0 := by unfold deltaA; rw [ite_neg' (by decide)]
        have hx0 : v ⟨deltaA 0 1, by have := hκ 0 1; omega⟩ 0 =
            Alg.rpow (-(Alg.ofNat 3)) (κ - 1) := by
          change Alg.rpow (-(Alg.ofNat 3)) (κ - deltaA 0 1) * 1 = _
          rw [hd01, Alg.mul_one]
        have hx1 : v ⟨deltaA 1 1, by have := hκ 1 1; omega⟩ 1 =
            Alg.rpow (-(Alg.ofNat 3)) κ * -(Alg.ofNat 2) := by
          change Alg.rpow (-(Alg.ofNat 3)) (κ - deltaA 1 1) * -(Alg.ofNat 2) = _
          rw [hd11, Nat.sub_zero]
        have hrhs : -(Alg.ofNat 3 : RatQ) * v s 1 =
            -(Alg.ofNat 3) * (Alg.rpow (-(Alg.ofNat 3)) κ * -(Alg.ofNat 2)) := by
          change -(Alg.ofNat 3 : RatQ) * (Alg.rpow (-(Alg.ofNat 3)) (κ - s.val) * -(Alg.ofNat 2)) = _
          rw [hs, Nat.sub_zero]
        have hpow_k : Alg.rpow (-(Alg.ofNat 3) : RatQ) κ =
            Alg.rpow (-(Alg.ofNat 3)) (κ - 1) * -(Alg.ofNat 3) := by
          have hsum : (κ - 1) + 1 = κ := by omega
          rw [← Alg.rpow_succ, hsum]
        change MA 1 0 * v ⟨deltaA 0 1, by have := hκ 0 1; omega⟩ 0 +
            MA 1 1 * v ⟨deltaA 1 1, by have := hκ 1 1; omega⟩ 1 =
          -(Alg.ofNat 3) * v s 1
        rw [hx0, hx1, hrhs, hpow_k]
        have h10 : MA 1 0 = qFrac (-12) 5 (by decide) := rfl
        have h11 : MA 1 1 = qFrac (-13) 5 (by decide) := rfl
        rw [h10, h11, Alg.mul_comm (qFrac (-12) 5 _) (Alg.rpow _ (κ - 1)),
            Alg.mul_assoc (Alg.rpow _ (κ - 1)) (-(Alg.ofNat 3)) _,
            Alg.mul_left_comm (qFrac (-13) 5 _) (Alg.rpow _ (κ - 1)) _,
            ← Alg.mul_add (Alg.rpow _ (κ - 1)),
            Alg.mul_left_comm (-(Alg.ofNat 3)) (Alg.rpow _ (κ - 1)) _]
        apply congrArg (Alg.rpow (-(Alg.ofNat 3)) (κ - 1) * ·)
        rw [ratQ_ofNat_eq 2, ratQ_ofNat_eq 3]
        unfold qFrac
        simp only [ratQ_neg_mk, ratQ_mul_mk, ratQ_add_mk]
        apply Quot.sound
        unfold QRel qAddRaw qNegRaw qMulRaw QRaw.den
        decide
    · rw [dite_neg' hs]
      have hlt := s.isLt
      have hsub : κ - (s.val - 1) = (κ - s.val) + 1 := by omega
      dsimp only [v, scaleVec]
      rw [hsub, Alg.rpow_succ,
          Alg.mul_comm (Alg.rpow (-(Alg.ofNat 3)) (κ - s.val)) (-(Alg.ofNat 3)),
          Alg.mul_assoc]
  refine ⟨mapHist ι.toFun v, ⟨⟨κ, by omega⟩, 0, ?_⟩, ?_⟩
  · change ι.toFun (Alg.rpow (-(Alg.ofNat 3)) (κ - κ) * v0 0) ≠ 0
    have hv0 : v0 0 = 1 := rfl
    rw [hv0, Nat.sub_self, Alg.rpow_zero, Alg.mul_one, ι.map_one]
    exact IntegralDomain.one_ne_zero
  · rw [← mapHist_asyncOp ι, hv, mapHist_scale ι]

-- Formal Refutation of Part 2 (both unit-interval codomain and unboundedness)
def HasSpectralRadius {F : Type} [OrderedField F] (M : Mat2 F) (lam : F) : Prop :=
  (∀ {K : Type} [IntegralDomain K] (ι : RingHom F K) (μ : K),
    IsEigenvalue2 (mapMat ι.toFun M) μ →
    ∃ r : F, μ = ι.toFun r ∧ -lam ≤ r ∧ r ≤ lam) ∧
  IsEigenvalue2 M lam

theorem pMat_has_spectral_radius {F : Type} [OrderedField F]
    {lam : F} (h0 : 0 < lam) (h1 : lam < 1) {k m : Nat} (hk : 1 ≤ k) (hm : 3 ≤ m)
    (hcond : 1 < lam * (Alg.ofNat 2 * Alg.ofNat m - lam)) :
    HasSpectralRadius (pMat lam k m) lam := by
  have hnu := pNu_bounds h0 h1 hk hm hcond
  have hneg_lam_lt_lam : -lam < lam :=
    Alg.lt_trans (Alg.neg_lt_zero_of_pos h0) h0
  have hneg_lam_lt_nu : -lam < pNu lam k m :=
    Alg.lt_trans (Alg.neg_lt_zero_of_pos h0) hnu.1
  refine ⟨?_, pMat_eig_lam (RingHom.id F) lam k m⟩
  intro K _ ι μ hμ
  rcases pMat_all_eigs ι lam k m hμ with h | h
  · exact ⟨lam, h, Alg.le_of_lt hneg_lam_lt_lam, Alg.le_refl lam⟩
  · exact ⟨pNu lam k m, h, Alg.le_of_lt hneg_lam_lt_nu, Alg.le_of_lt hnu.2⟩

theorem concrete_refutation_part1_ratQ :
    (0 : RatQ) < lam1_5 ∧ lam1_5 < 1 ∧
    (0 : RatQ) < nu7_41 ∧ nu7_41 < lam1_5 ∧
    HasSpectralRadius M0 lam1_5 ∧
    (IsPositiveOffDiagDelay 1 delta0 ∧ IsSymmetricDelay delta0) ∧
    (∀ (κ : Nat) (hκ : ∀ i j : Fin 2, delta0 i j ≤ κ),
      IsEigenvalueAsync M0 delta0 hκ (Alg.ofNat 3)) ∧
    (1 : RatQ) < Alg.rpow (Alg.ofNat 3) 2 ∧
    lam1_5 < Alg.rpow (Alg.ofNat 3) 2 ∧
    (∀ r : RatQ, Alg.rpow r 2 ≤ lam1_5 → r < Alg.ofNat 3) := by
  have h0nu : (0 : RatQ) < nu7_41 := by
    change qLtRaw qZeroRaw ⟨7, 40⟩
    unfold qLtRaw qZeroRaw QRaw.den
    decide
  have hnulam : nu7_41 < lam1_5 := by
    change qLtRaw ⟨7, 40⟩ ⟨1, 4⟩
    unfold qLtRaw QRaw.den
    decide
  have hspec : HasSpectralRadius M0 lam1_5 := by
    rw [← pMat_1_5_eq_M0]
    exact pMat_has_spectral_radius lam1_5_bounds.1 lam1_5_bounds.2
      (k := 1) (m := 3) (by decide) (by decide) lam1_5_cond
  have h13 : (1 : RatQ) < Alg.ofNat 3 := by
    rw [← Alg.ofNat_one]
    exact Alg.ofNat_lt_ofNat (by decide)
  have h3_sq : (1 : RatQ) < Alg.rpow (Alg.ofNat 3) 2 := by
    rw [show (2 : Nat) = 1 + 1 from rfl, Alg.rpow_succ, Alg.rpow_one]
    exact Alg.one_lt_mul_of_one_lt h13 h13
  refine ⟨lam1_5_bounds.1, lam1_5_bounds.2, h0nu, hnulam, hspec,
      pDelta_valid 1 (by decide), ?_, h3_sq, Alg.lt_trans lam1_5_bounds.2 h3_sq, ?_⟩
  · intro κ hκ
    have h := pMat_async_eig (RingHom.id RatQ) lam1_5_bounds.2
      (k := 1) (m := 3) (by decide) (by decide) hκ
    change IsEigenvalueAsync (pMat lam1_5 1 3) delta0 hκ (Alg.ofNat 3) at h
    rw [pMat_1_5_eq_M0] at h
    exact h
  · intro r hr
    exact Alg.lt_trans (Alg.lt_one_of_rpow_lt_one 1 (Alg.lt_of_le_of_lt hr lam1_5_bounds.2)) h13

theorem refute_part2_unit_interval (F : Type) [OrderedField F] :
    ¬ ∃ f : {lam : F // 0 < lam ∧ lam < 1} → Nat → {y : F // 0 < y ∧ y < 1},
      ∀ (lam : {lam : F // 0 < lam ∧ lam < 1}) (k : Nat) (M : Mat2 F) (δ : DelayMat)
        (_hδ : IsValidDelay k δ) (κ : Nat) (hκ : ∀ i j : Fin 2, δ i j ≤ κ),
        HasSpectralRadius M lam.1 →
        ∀ μ : F, IsEigenvalueAsync M δ hκ μ →
        -(f lam k).1 ≤ μ ∧ μ ≤ (f lam k).1 := by
  rintro ⟨f, hf⟩
  let lamF : F := (ratToField F).toFun lam1_5
  have hlam0 : 0 < lamF := by
    rw [← (ratToField F).map_zero]
    exact ratToField_lt lam1_5_bounds.1
  have hlam1 : lamF < 1 := by
    rw [← (ratToField F).map_one]
    exact ratToField_lt lam1_5_bounds.2
  have hcondF : (1 : F) < lamF * (Alg.ofNat 2 * Alg.ofNat 3 - lamF) := by
    have hlt := ratToField_lt (F := F) lam1_5_cond
    rw [(ratToField F).map_one, (ratToField F).map_mul, (ratToField F).map_sub,
        (ratToField F).map_mul, (ratToField F).map_ofNat, (ratToField F).map_ofNat] at hlt
    exact hlt
  have hspec : HasSpectralRadius (pMat lamF 1 3) lamF :=
    pMat_has_spectral_radius hlam0 hlam1 (k := 1) (m := 3) (by decide) (by decide) hcondF
  have hδ : IsValidDelay 1 (pDelta 1) := (pDelta_valid 1 (by decide)).1.1
  have hκ : ∀ i j : Fin 2, pDelta 1 i j ≤ 1 := hδ.2
  have heig : IsEigenvalueAsync (pMat lamF 1 3) (pDelta 1) hκ (Alg.ofNat 3) := by
    have h := pMat_async_eig (RingHom.id F) hlam1 (k := 1) (m := 3) (by decide) (by decide) hκ
    change IsEigenvalueAsync (pMat lamF 1 3) (pDelta 1) hκ (Alg.ofNat 3) at h
    exact h
  have hbound := hf ⟨lamF, hlam0, hlam1⟩ 1 (pMat lamF 1 3) (pDelta 1) hδ 1 hκ hspec (Alg.ofNat 3) heig
  have hlt1 : (f ⟨lamF, hlam0, hlam1⟩ 1).1 < 1 := (f ⟨lamF, hlam0, hlam1⟩ 1).2.2
  have h13 : (1 : F) < Alg.ofNat 3 := by
    rw [← Alg.ofNat_one]
    exact Alg.ofNat_lt_ofNat (by decide)
  have hbad : (Alg.ofNat 3 : F) < Alg.ofNat 3 :=
    Alg.lt_of_le_of_lt hbound.2 (Alg.lt_trans hlt1 h13)
  exact Alg.lt_irrefl (Alg.ofNat 3) hbad

theorem refute_part2_archimedean_unbounded {F : Type} [OrderedField F]
    (hArch : ∀ x : F, ∃ n : Nat, x < Alg.ofNat n)
    (lam : F) (h0 : 0 < lam) (h1 : lam < 1) (k : Nat) (hk : 1 ≤ k)
    (f : {lam : F // 0 < lam ∧ lam < 1} → Nat → F) :
    ∃ (M : Mat2 F) (δ : DelayMat) (m : Nat),
      IsPositiveOffDiagDelay k δ ∧
      IsSymmetricDelay δ ∧
      HasSpectralRadius M lam ∧
      f ⟨lam, h0, h1⟩ k < Alg.ofNat m ∧
      ∀ (κ : Nat) (hκ : ∀ i j : Fin 2, δ i j ≤ κ),
        IsEigenvalueAsync M δ hκ (Alg.ofNat m) := by
  obtain ⟨n1, hn1⟩ := hArch (OrderedField.inv lam)
  obtain ⟨n2, hn2⟩ := hArch (f ⟨lam, h0, h1⟩ k)
  let m : Nat := 3 + n1 + n2
  have hm3 : 3 ≤ m := by omega
  have hm_inv : OrderedField.inv lam < Alg.ofNat m :=
    Alg.lt_of_lt_of_le hn1 (Alg.ofNat_le_ofNat (a := n1) (b := m) (by omega))
  have hm_f : f ⟨lam, h0, h1⟩ k < Alg.ofNat m :=
    Alg.lt_of_lt_of_le hn2 (Alg.ofNat_le_ofNat (a := n2) (b := m) (by omega))
  have h1m : (1 : F) < Alg.ofNat m :=
    Alg.lt_of_lt_of_le (by rw [← Alg.ofNat_one]; exact Alg.ofNat_lt_ofNat (by decide))
      (Alg.ofNat_le_ofNat (a := 3) (b := m) hm3)
  have h2m_gt : (Alg.ofNat m : F) < Alg.ofNat 2 * Alg.ofNat m - lam := by
    have h2 : (Alg.ofNat 2 : F) * Alg.ofNat m = Alg.ofNat m + Alg.ofNat m := by
      have h2' : (Alg.ofNat 2 : F) = 1 + 1 := rfl
      rw [h2', Alg.add_mul, Alg.one_mul]
    rw [h2]
    apply (Alg.sub_pos_iff (Alg.ofNat m) (Alg.ofNat m + Alg.ofNat m - lam)).mp
    have hsub : (Alg.ofNat m + Alg.ofNat m - lam) - Alg.ofNat m = Alg.ofNat m - lam := by
      rw [Alg.sub_eq_add_neg, Alg.sub_eq_add_neg]
      rw [Alg.add_assoc (Alg.ofNat m) (Alg.ofNat m) (-lam),
          Alg.add_comm (Alg.ofNat m) (-lam),
          ← Alg.add_assoc (Alg.ofNat m) (-lam) (Alg.ofNat m),
          Alg.add_assoc (Alg.ofNat m + -lam) (Alg.ofNat m) (-Alg.ofNat m),
          Alg.add_neg, Alg.add_zero, ← Alg.sub_eq_add_neg]
    rw [hsub]
    exact (Alg.sub_pos_iff lam (Alg.ofNat m)).mpr (Alg.lt_trans h1 h1m)
  have hcond : (1 : F) < lam * (Alg.ofNat 2 * Alg.ofNat m - lam) := by
    have hl1 : (1 : F) < lam * Alg.ofNat m := by
      have hmul := Alg.mul_lt_mul_of_pos_left hm_inv h0
      rw [Alg.mul_inv_cancel (Alg.ne_of_gt h0)] at hmul
      exact hmul
    exact Alg.lt_trans hl1 (Alg.mul_lt_mul_of_pos_left h2m_gt h0)
  refine ⟨pMat lam k m, pDelta k, m, (pDelta_valid k hk).1, (pDelta_valid k hk).2,
      pMat_has_spectral_radius h0 h1 hk hm3 hcond, hm_f, ?_⟩
  intro κ hκ
  have h := pMat_async_eig (RingHom.id F) h1 hk hm3 hκ
  change IsEigenvalueAsync (pMat lam k m) (pDelta k) hκ (Alg.ofNat m) at h
  exact h

theorem refute_part2_ratQ_unbounded
    (lam : RatQ) (h0 : 0 < lam) (h1 : lam < 1) (k : Nat) (hk : 1 ≤ k)
    (f : {lam : RatQ // 0 < lam ∧ lam < 1} → Nat → RatQ) :
    ∃ (M : Mat2 RatQ) (δ : DelayMat) (m : Nat),
      IsPositiveOffDiagDelay k δ ∧
      IsSymmetricDelay δ ∧
      HasSpectralRadius M lam ∧
      f ⟨lam, h0, h1⟩ k < Alg.ofNat m ∧
      ∀ (κ : Nat) (hκ : ∀ i j : Fin 2, δ i j ≤ κ),
        IsEigenvalueAsync M δ hκ (Alg.ofNat m) :=
  refute_part2_archimedean_unbounded ratQ_archimedean lam h0 h1 k hk f

end ARXP30015
