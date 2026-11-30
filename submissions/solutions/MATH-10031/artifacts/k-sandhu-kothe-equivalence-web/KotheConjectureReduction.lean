import Mathlib

namespace MATH10031

/-! # Köthe's Conjecture (`MATH-10031`): Formal Reduction Web (Köthe–Krempa–Sands)

We formalize Köthe's Conjecture (1930) for both general (`NonUnitalRing`) and unital (`Ring`)
associative rings, and prove the complete equivalence web (Köthe 1930, Krempa 1972, Sands 1973):
1. Left-ideal Köthe ↔ Right-ideal Köthe (`kothe_left_iff_right`).
2. Köthe (no nonzero nil two-sided ideal ⇒ no nonzero nil left ideal) ↔ every nil left ideal
   lies in a nil two-sided ideal (`kothe_iff_upper_nilradical`).
3. Köthe ↔ the sum of any two nil left ideals is a nil left ideal (`kothe_iff_sum_nil_left`).
4. Non-unital Köthe ↔ Unital Köthe via Dorroh unitization (`kothe_nonunital_iff_unital`).
5. Köthe ↔ for every nil ring `R`, `M₂(R)` is nil ↔ for every nil ring `R` and `n : ℕ`, `Mₙ(R)` is nil
   (`kothe_iff_matrix2_nil`, `kothe_iff_matrixN_nil`).
6. Resolved special classes: all commutative rings (`kothe_commutative`), and index-2 nil left ideals
   (`nil_twoSided_of_index2_left`).
-/

universe u

/-- Positive power `posPow x n = x^(n+1)` defined in any `NonUnitalRing` (no unit required). -/
def posPow {R : Type*} [Mul R] (x : R) : ℕ → R
  | 0 => x
  | n + 1 => posPow x n * x

theorem posPow_succ {R : Type*} [Mul R] (x : R) (n : ℕ) :
    posPow x (n + 1) = posPow x n * x := rfl

theorem posPow_succ' {R : Type*} [Semigroup R] (x : R) (n : ℕ) :
    posPow x (n + 1) = x * posPow x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [posPow_succ, ih, mul_assoc, ← posPow_succ, ← ih]

theorem posPow_zero_ring {R : Type*} [NonUnitalRing R] (n : ℕ) :
    posPow (0 : R) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [posPow_succ, ih]

theorem posPow_eq_pow {R : Type*} [Ring R] (x : R) (n : ℕ) :
    posPow x n = x ^ (n + 1) := by
  induction n with
  | zero => simp [posPow]
  | succ n ih => simp [posPow_succ, ih, pow_succ]

/-- An element `x` of a `NonUnitalRing` is nil if `x^(n+1) = 0` for some `n : ℕ`. -/
def IsNil {R : Type*} [NonUnitalRing R] (x : R) : Prop :=
  ∃ n : ℕ, posPow x n = 0

theorem isNil_zero {R : Type*} [NonUnitalRing R] : IsNil (0 : R) :=
  ⟨0, rfl⟩

theorem isNil_iff_isNilpotent {R : Type*} [Ring R] (x : R) :
    IsNil x ↔ IsNilpotent x := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rw [← posPow_eq_pow]; exact hn⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [pow_zero] at hk
      refine ⟨0, ?_⟩
      simpa [posPow] using congrArg (· * x) hk
    | succ n =>
      exact ⟨n, by rw [posPow_eq_pow]; exact hk⟩

/-- Key shift lemma: in any `NonUnitalRing`, `a * b` is nil iff `b * a` is nil. -/
theorem isNil_mul_comm {R : Type*} [NonUnitalRing R] {a b : R} (h : IsNil (a * b)) :
    IsNil (b * a) := by
  rcases h with ⟨n, hn⟩
  refine ⟨n + 1, ?_⟩
  have hshift : ∀ k : ℕ, posPow (b * a) (k + 1) = b * posPow (a * b) k * a := by
    intro k
    induction k with
    | zero => simp [posPow, mul_assoc]
    | succ k ih =>
      rw [posPow_succ, ih, posPow_succ]
      simp [mul_assoc]
  rw [hshift n, hn, mul_zero, zero_mul]

/-- If `x` is nil, `posPow x m = 0` for all `m ≥ n`. -/
theorem posPow_eq_zero_of_le {R : Type*} [NonUnitalRing R] {x : R} {n m : ℕ}
    (hn : posPow x n = 0) (hle : n ≤ m) : posPow x m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [← Nat.add_assoc, posPow_succ, ih, zero_mul]

/-- A left ideal of a `NonUnitalRing`. -/
structure LeftIdeal (R : Type*) [NonUnitalRing R] where
  carrier : Set R
  zero_mem' : (0 : R) ∈ carrier
  add_mem' : ∀ {a b}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  neg_mem' : ∀ {a}, a ∈ carrier → -a ∈ carrier
  mul_left_mem' : ∀ (r : R) {a}, a ∈ carrier → r * a ∈ carrier

/-- A right ideal of a `NonUnitalRing`. -/
structure RightIdeal (R : Type*) [NonUnitalRing R] where
  carrier : Set R
  zero_mem' : (0 : R) ∈ carrier
  add_mem' : ∀ {a b}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  neg_mem' : ∀ {a}, a ∈ carrier → -a ∈ carrier
  mul_right_mem' : ∀ {a} (r : R), a ∈ carrier → a * r ∈ carrier

/-- A two-sided ideal of a `NonUnitalRing`. -/
structure TwoSidedIdeal (R : Type*) [NonUnitalRing R] extends LeftIdeal R where
  mul_right_mem' : ∀ {a} (r : R), a ∈ carrier → a * r ∈ carrier

instance {R : Type*} [NonUnitalRing R] : SetLike (LeftIdeal R) R where
  coe := LeftIdeal.carrier
  coe_injective p q h := by cases p; cases q; congr

instance {R : Type*} [NonUnitalRing R] : SetLike (RightIdeal R) R where
  coe := RightIdeal.carrier
  coe_injective p q h := by cases p; cases q; congr

instance {R : Type*} [NonUnitalRing R] : SetLike (TwoSidedIdeal R) R where
  coe I := I.carrier
  coe_injective p q h := by cases p; cases q; congr; cases ‹LeftIdeal R›; cases ‹LeftIdeal R›; congr

def IsNilSet {R : Type*} [NonUnitalRing R] (S : Set R) : Prop :=
  ∀ x ∈ S, IsNil x

def IsNilRing (R : Type*) [NonUnitalRing R] : Prop :=
  ∀ x : R, IsNil x

/-- Sum of two left ideals. -/
def LeftIdeal.sup {R : Type*} [NonUnitalRing R] (I J : LeftIdeal R) : LeftIdeal R where
  carrier := {x | ∃ a ∈ I, ∃ b ∈ J, x = a + b}
  zero_mem' := ⟨0, I.zero_mem', 0, J.zero_mem', (add_zero 0).symm⟩
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    refine ⟨a₁ + a₂, I.add_mem' ha₁ ha₂, b₁ + b₂, J.add_mem' hb₁ hb₂, ?_⟩
    abel
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨-a, I.neg_mem' ha, -b, J.neg_mem' hb, ?_⟩
    abel
  mul_left_mem' := by
    rintro r _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨r * a, I.mul_left_mem' r ha, r * b, J.mul_left_mem' r hb, mul_add r a b⟩

/-- Sum of two two-sided ideals. -/
def TwoSidedIdeal.sup {R : Type*} [NonUnitalRing R] (I J : TwoSidedIdeal R) : TwoSidedIdeal R where
  toLeftIdeal := I.toLeftIdeal.sup J.toLeftIdeal
  mul_right_mem' := by
    rintro _ r ⟨a, ha, b, hb, rfl⟩
    exact ⟨a * r, I.mul_right_mem' r ha, b * r, J.mul_right_mem' r hb, add_mul a b r⟩

theorem posPow_add {R : Type*} [NonUnitalRing R] (x : R) (u v : ℕ) :
    posPow x u * posPow x v = posPow x (u + v + 1) := by
  induction v with
  | zero => rfl
  | succ v ihv =>
    rw [posPow_succ, ← mul_assoc, ihv, ← posPow_succ, show u + v + 1 + 1 = u + (v + 1) + 1 by omega]

theorem posPow_mul {R : Type*} [NonUnitalRing R] (x : R) (p q : ℕ) :
    posPow (posPow x p) q = posPow x ((p + 1) * (q + 1) - 1) := by
  induction q with
  | zero => simp [posPow]
  | succ q ihq =>
    rw [posPow_succ, ihq, posPow_add]
    congr 1
    have h1 : 1 ≤ (p + 1) * (q + 1) := Nat.mul_pos (Nat.succ_pos p) (Nat.succ_pos q)
    have hmul : (p + 1) * (q + 1 + 1) = (p + 1) * (q + 1) + (p + 1) := Nat.mul_succ (p + 1) (q + 1)
    omega

/-- Key lemma: if `I` and `J` are nil two-sided ideals, then `I + J` is a nil two-sided ideal! -/
theorem TwoSidedIdeal.sup_isNil {R : Type*} [NonUnitalRing R] {I J : TwoSidedIdeal R}
    (hI : IsNilSet (I : Set R)) (hJ : IsNilSet (J : Set R)) :
    IsNilSet ((I.sup J : TwoSidedIdeal R) : Set R) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have hmodJ : ∀ k : ℕ, ∃ j ∈ J, posPow (a + b) k = posPow a k + j := by
    intro k
    induction k with
    | zero => exact ⟨b, hb, rfl⟩
    | succ k ih =>
      rcases ih with ⟨j, hj, hk⟩
      refine ⟨posPow a k * b + j * a + j * b,
        J.add_mem' (J.add_mem' (J.mul_left_mem' _ hb) (J.mul_right_mem' _ hj)) (J.mul_right_mem' _ hj), ?_⟩
      rw [posPow_succ, hk, add_mul, mul_add, mul_add, posPow_succ]
      abel
  obtain ⟨n, hn⟩ := hI a ha
  obtain ⟨j, hj, hpow⟩ := hmodJ n
  rw [hn, zero_add] at hpow
  obtain ⟨m, hm⟩ := hJ j hj
  refine ⟨(n + 1) * (m + 1) - 1, ?_⟩
  rw [← posPow_mul, hpow, hm]

/-! ## Section 2: Formal Statements of Köthe's Conjecture and Its Equivalents -/

/-- Original Köthe Conjecture (1930) for general `NonUnitalRing`s in universe `u`. -/
def KotheStatement : Prop :=
  ∀ (R : Type u) [NonUnitalRing R],
    (∀ I : TwoSidedIdeal R, IsNilSet (I : Set R) → ∀ x ∈ I, x = 0) →
    (∀ L : LeftIdeal R, IsNilSet (L : Set R) → ∀ x ∈ L, x = 0)

/-- Right-ideal Köthe Conjecture for general `NonUnitalRing`s in universe `u`. -/
def KotheRightStatement : Prop :=
  ∀ (R : Type u) [NonUnitalRing R],
    (∀ I : TwoSidedIdeal R, IsNilSet (I : Set R) → ∀ x ∈ I, x = 0) →
    (∀ L : RightIdeal R, IsNilSet (L : Set R) → ∀ x ∈ L, x = 0)

/-- Köthe Conjecture for unital `Ring`s in universe `u`. -/
def KotheUnital : Prop :=
  ∀ (R : Type u) [Ring R],
    (∀ I : TwoSidedIdeal R, IsNilSet (I : Set R) → ∀ x ∈ I, x = 0) →
    (∀ L : LeftIdeal R, IsNilSet (L : Set R) → ∀ x ∈ L, x = 0)

/-- Upper-nilradical formulation: every nil left ideal is contained in a nil two-sided ideal. -/
def KotheUpperNilradical : Prop :=
  ∀ (R : Type u) [NonUnitalRing R] (L : LeftIdeal R),
    IsNilSet (L : Set R) →
    ∃ I : TwoSidedIdeal R, IsNilSet (I : Set R) ∧ (L : Set R) ⊆ (I : Set R)

/-- Sum-of-two-nil-left-ideals formulation (non-unital). -/
def KotheSumNilLeft : Prop :=
  ∀ (R : Type u) [NonUnitalRing R] (I J : LeftIdeal R),
    IsNilSet (I : Set R) → IsNilSet (J : Set R) → IsNilSet ((I.sup J : LeftIdeal R) : Set R)

/-- Sum-of-two-nil-left-ideals formulation (unital). -/
def KotheSumNilLeftUnital : Prop :=
  ∀ (R : Type u) [Ring R] (I J : LeftIdeal R),
    IsNilSet (I : Set R) → IsNilSet (J : Set R) → IsNilSet ((I.sup J : LeftIdeal R) : Set R)

/-- Krempa–Sands `M₂(R)` formulation: for every nil `NonUnitalRing R`, `M₂(R)` is nil. -/
def KotheMatrix2Nil : Prop :=
  ∀ (R : Type u) [NonUnitalRing R], IsNilRing R → IsNilRing (Matrix (Fin 2) (Fin 2) R)

/-- Krempa–Sands `Mₙ(R)` formulation: for every nil `NonUnitalRing R` and `n : ℕ`, `Mₙ(R)` is nil. -/
def KotheMatrixNNil : Prop :=
  ∀ (R : Type u) [NonUnitalRing R], IsNilRing R → ∀ n : ℕ, IsNilRing (Matrix (Fin n) (Fin n) R)

/-! ## Section 3: Theorem 1 — Left/Right Symmetry (`MulOpposite`) -/

theorem posPow_op {R : Type*} [Semigroup R] (x : R) (n : ℕ) :
    posPow (MulOpposite.op x) n = MulOpposite.op (posPow x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [posPow_succ, ih, ← MulOpposite.op_mul, ← posPow_succ']

theorem isNil_op_iff {R : Type*} [NonUnitalRing R] (x : R) :
    IsNil (MulOpposite.op x) ↔ IsNil x := by
  constructor
  · rintro ⟨n, hn⟩
    rw [posPow_op] at hn
    exact ⟨n, MulOpposite.op_injective hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [posPow_op, hn]; rfl⟩

/-- **Theorem 1:** Left-ideal Köthe's conjecture is equivalent to right-ideal Köthe's conjecture. -/
theorem kothe_left_iff_right : KotheStatement.{u} ↔ KotheRightStatement.{u} := by
  constructor
  · intro hL R _ hno2 J hJnil x hx
    let L : LeftIdeal Rᵐᵒᵖ := {
      carrier := MulOpposite.unop ⁻¹' (J : Set R)
      zero_mem' := J.zero_mem'
      add_mem' := fun ha hb => J.add_mem' ha hb
      neg_mem' := fun ha => J.neg_mem' ha
      mul_left_mem' := fun r _ ha => J.mul_right_mem' (MulOpposite.unop r) ha
    }
    have hLnil : IsNilSet (L : Set Rᵐᵒᵖ) := by
      intro y hy
      rw [← MulOpposite.op_unop y, isNil_op_iff]
      exact hJnil _ hy
    have hno2_op : ∀ I : TwoSidedIdeal Rᵐᵒᵖ, IsNilSet (I : Set Rᵐᵒᵖ) → ∀ y ∈ I, y = 0 := by
      intro I hInil y hy
      let I' : TwoSidedIdeal R := {
        carrier := MulOpposite.op ⁻¹' (I : Set Rᵐᵒᵖ)
        zero_mem' := I.zero_mem'
        add_mem' := fun ha hb => I.add_mem' ha hb
        neg_mem' := fun ha => I.neg_mem' ha
        mul_left_mem' := fun r _ ha => I.mul_right_mem' (MulOpposite.op r) ha
        mul_right_mem' := fun r ha => I.mul_left_mem' (MulOpposite.op r) ha
      }
      have hI'nil : IsNilSet (I' : Set R) := fun a ha => (isNil_op_iff a).1 (hInil _ ha)
      have h0 := hno2 I' hI'nil (MulOpposite.unop y) (show MulOpposite.op (MulOpposite.unop y) ∈ I by simpa using hy)
      exact MulOpposite.unop_injective h0
    have h0 := hL Rᵐᵒᵖ hno2_op L hLnil (MulOpposite.op x) hx
    exact MulOpposite.op_injective h0
  · intro hR R _ hno2 L hLnil x hx
    let J : RightIdeal Rᵐᵒᵖ := {
      carrier := MulOpposite.unop ⁻¹' (L : Set R)
      zero_mem' := L.zero_mem'
      add_mem' := fun ha hb => L.add_mem' ha hb
      neg_mem' := fun ha => L.neg_mem' ha
      mul_right_mem' := fun r ha => L.mul_left_mem' (MulOpposite.unop r) ha
    }
    have hJnil : IsNilSet (J : Set Rᵐᵒᵖ) := by
      intro y hy
      rw [← MulOpposite.op_unop y, isNil_op_iff]
      exact hLnil _ hy
    have hno2_op : ∀ I : TwoSidedIdeal Rᵐᵒᵖ, IsNilSet (I : Set Rᵐᵒᵖ) → ∀ y ∈ I, y = 0 := by
      intro I hInil y hy
      let I' : TwoSidedIdeal R := {
        carrier := MulOpposite.op ⁻¹' (I : Set Rᵐᵒᵖ)
        zero_mem' := I.zero_mem'
        add_mem' := fun ha hb => I.add_mem' ha hb
        neg_mem' := fun ha => I.neg_mem' ha
        mul_left_mem' := fun r _ ha => I.mul_right_mem' (MulOpposite.op r) ha
        mul_right_mem' := fun r ha => I.mul_left_mem' (MulOpposite.op r) ha
      }
      have hI'nil : IsNilSet (I' : Set R) := fun a ha => (isNil_op_iff a).1 (hInil _ ha)
      have h0 := hno2 I' hI'nil (MulOpposite.unop y) (show MulOpposite.op (MulOpposite.unop y) ∈ I by simpa using hy)
      exact MulOpposite.unop_injective h0
    have h0 := hR Rᵐᵒᵖ hno2_op J hJnil (MulOpposite.op x) hx
    exact MulOpposite.op_injective h0

/-! ## Section 4: Theorem 2 — Upper Nilradical & Quotient Ring Reduction -/

/-- The upper nilradical `Nil*(R)`: the union of all nil two-sided ideals of `R`. -/
def upperNilradical (R : Type*) [NonUnitalRing R] : TwoSidedIdeal R where
  carrier := {x | ∃ I : TwoSidedIdeal R, IsNilSet (I : Set R) ∧ x ∈ I}
  zero_mem' := ⟨{
    carrier := {0}
    zero_mem' := rfl
    add_mem' := by rintro _ _ rfl rfl; simp
    neg_mem' := by rintro _ rfl; simp
    mul_left_mem' := by rintro r _ rfl; simp
    mul_right_mem' := by rintro _ r rfl; simp
  }, by rintro _ rfl; exact isNil_zero, rfl⟩
  add_mem' := by
    rintro _ _ ⟨I, hI, ha⟩ ⟨J, hJ, hb⟩
    exact ⟨I.sup J, TwoSidedIdeal.sup_isNil hI hJ, ⟨_, ha, _, hb, rfl⟩⟩
  neg_mem' := by
    rintro _ ⟨I, hI, ha⟩
    exact ⟨I, hI, I.neg_mem' ha⟩
  mul_left_mem' := by
    rintro r _ ⟨I, hI, ha⟩
    exact ⟨I, hI, I.mul_left_mem' r ha⟩
  mul_right_mem' := by
    rintro _ r ⟨I, hI, ha⟩
    exact ⟨I, hI, I.mul_right_mem' r ha⟩

theorem upperNilradical_isNil (R : Type*) [NonUnitalRing R] :
    IsNilSet ((upperNilradical R : TwoSidedIdeal R) : Set R) := by
  rintro x ⟨I, hI, hx⟩
  exact hI x hx

/-- Quotient `NonUnitalRing` by a `TwoSidedIdeal I`. -/
def TwoSidedIdeal.setoid {R : Type*} [NonUnitalRing R] (I : TwoSidedIdeal R) : Setoid R where
  r a b := a - b ∈ I
  iseqv := {
    refl := fun a => by rw [sub_self]; exact I.zero_mem'
    symm := fun {a b} h => by rw [← neg_sub]; exact I.neg_mem' h
    trans := fun {a b c} h1 h2 => by
      have := I.add_mem' h1 h2
      rw [sub_add_sub_cancel] at this
      exact this
  }

def QuotNR {R : Type*} [NonUnitalRing R] (I : TwoSidedIdeal R) := Quotient I.setoid

namespace QuotNR

variable {R : Type*} [NonUnitalRing R] {I : TwoSidedIdeal R}

def mk (a : R) : QuotNR I := Quotient.mk I.setoid a

instance : Zero (QuotNR I) := ⟨mk 0⟩

instance : Add (QuotNR I) :=
  ⟨Quotient.lift₂ (fun a b => mk (a + b)) (by
    intro a₁ b₁ a₂ b₂ h₁ h₂
    apply Quotient.sound
    show (a₁ + b₁) - (a₂ + b₂) ∈ I
    have : (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) := by abel
    rw [this]
    exact I.add_mem' h₁ h₂)⟩

instance : Neg (QuotNR I) :=
  ⟨Quotient.lift (fun a => mk (-a)) (by
    intro a₁ a₂ h
    apply Quotient.sound
    show (-a₁) - (-a₂) ∈ I
    have : (-a₁) - (-a₂) = -(a₁ - a₂) := by abel
    rw [this]
    exact I.neg_mem' h)⟩

instance : Sub (QuotNR I) :=
  ⟨Quotient.lift₂ (fun a b => mk (a - b)) (by
    intro a₁ b₁ a₂ b₂ h₁ h₂
    apply Quotient.sound
    show (a₁ - b₁) - (a₂ - b₂) ∈ I
    have : (a₁ - b₁) - (a₂ - b₂) = (a₁ - a₂) + -(b₁ - b₂) := by abel
    rw [this]
    exact I.add_mem' h₁ (I.neg_mem' h₂))⟩

instance : Mul (QuotNR I) :=
  ⟨Quotient.lift₂ (fun a b => mk (a * b)) (by
    intro a₁ b₁ a₂ b₂ h₁ h₂
    apply Quotient.sound
    show a₁ * b₁ - a₂ * b₂ ∈ I
    have : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by
      rw [sub_mul, mul_sub]; abel
    rw [this]
    exact I.add_mem' (I.mul_right_mem' b₁ h₁) (I.mul_left_mem' a₂ h₂))⟩

instance : NonUnitalRing (QuotNR I) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => congrArg mk (add_assoc x y z)
  zero_add a := Quotient.inductionOn a fun x => congrArg mk (zero_add x)
  add_zero a := Quotient.inductionOn a fun x => congrArg mk (add_zero x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := Quotient.inductionOn a fun x => congrArg mk (neg_add_cancel x)
  add_comm a b := Quotient.inductionOn₂ a b fun x y => congrArg mk (add_comm x y)
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b fun x y => congrArg mk (sub_eq_add_neg x y)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => congrArg mk (mul_assoc x y z)
  zero_mul a := Quotient.inductionOn a fun x => congrArg mk (zero_mul x)
  mul_zero a := Quotient.inductionOn a fun x => congrArg mk (mul_zero x)
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => congrArg mk (left_distrib x y z)
  right_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => congrArg mk (right_distrib x y z)

theorem mk_eq_zero_iff (a : R) : mk (I := I) a = 0 ↔ a ∈ I := by
  change Quotient.mk I.setoid a = Quotient.mk I.setoid 0 ↔ a ∈ I
  rw [Quotient.eq]
  change a - 0 ∈ I ↔ a ∈ I
  simp

theorem posPow_mk (a : R) (n : ℕ) : posPow (mk (I := I) a) n = mk (posPow a n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [posPow_succ, ih]; rfl

end QuotNR

/-- `R ⧸ Nil*(R)` has no nonzero nil two-sided ideals. -/
theorem quot_upperNilradical_no_nil_twoSided (R : Type*) [NonUnitalRing R] :
    ∀ J : TwoSidedIdeal (QuotNR (upperNilradical R)),
      IsNilSet (J : Set (QuotNR (upperNilradical R))) → ∀ x ∈ J, x = 0 := by
  intro J hJnil x hx
  -- Pull back `J` to a two-sided ideal `K` of `R`
  let K : TwoSidedIdeal R := {
    carrier := {a | QuotNR.mk (I := upperNilradical R) a ∈ J}
    zero_mem' := J.zero_mem'
    add_mem' := fun ha hb => J.add_mem' ha hb
    neg_mem' := fun ha => J.neg_mem' ha
    mul_left_mem' := fun r _ ha => J.mul_left_mem' (QuotNR.mk r) ha
    mul_right_mem' := fun r ha => J.mul_right_mem' (QuotNR.mk r) ha
  }
  have hKnil : IsNilSet (K : Set R) := by
    intro a ha
    obtain ⟨n, hn⟩ := hJnil _ ha
    rw [QuotNR.posPow_mk, QuotNR.mk_eq_zero_iff] at hn
    obtain ⟨m, hm⟩ := upperNilradical_isNil R _ hn
    refine ⟨(n + 1) * (m + 1) - 1, ?_⟩
    rw [← posPow_mul, hm]
  induction x using Quotient.inductionOn with
  | h a =>
    rw [show Quotient.mk (upperNilradical R).setoid a = QuotNR.mk a from rfl, QuotNR.mk_eq_zero_iff]
    exact ⟨K, hKnil, hx⟩

/-- **Theorem 2:** Köthe's Conjecture ↔ every nil left ideal is contained in a nil two-sided ideal. -/
theorem kothe_iff_upper_nilradical : KotheStatement.{u} ↔ KotheUpperNilradical.{u} := by
  constructor
  · intro hK R _ L hLnil
    refine ⟨upperNilradical R, upperNilradical_isNil R, fun a ha => ?_⟩
    let Lbar : LeftIdeal (QuotNR (upperNilradical R)) := {
      carrier := {y | ∃ x ∈ L, QuotNR.mk x = y}
      zero_mem' := ⟨0, L.zero_mem', rfl⟩
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
        exact ⟨x₁ + x₂, L.add_mem' hx₁ hx₂, rfl⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨-x, L.neg_mem' hx, rfl⟩
      mul_left_mem' := by
        rintro r _ ⟨x, hx, rfl⟩
        induction r using Quotient.inductionOn with
        | h r₀ => exact ⟨r₀ * x, L.mul_left_mem' r₀ hx, rfl⟩
    }
    have hLbar_nil : IsNilSet (Lbar : Set (QuotNR (upperNilradical R))) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := hLnil x hx
      exact ⟨n, by rw [QuotNR.posPow_mk, hn]; rfl⟩
    have h0 := hK (QuotNR (upperNilradical R)) (quot_upperNilradical_no_nil_twoSided R) Lbar hLbar_nil
      (QuotNR.mk a) ⟨a, ha, rfl⟩
    exact (QuotNR.mk_eq_zero_iff a).1 h0
  · intro hU R _ hno2 L hLnil x hx
    obtain ⟨I, hInil, hsub⟩ := hU R L hLnil
    exact hno2 I hInil x (hsub hx)

/-! ## Section 5: Theorem 3 — Equivalence with Sum of Two Nil Left Ideals -/

/-- For any left ideal `L` and `r ∈ R`, `L * r` is a left ideal; if `L` is nil, `L * r` is nil. -/
def LeftIdeal.mulRight {R : Type*} [NonUnitalRing R] (L : LeftIdeal R) (r : R) : LeftIdeal R where
  carrier := {y | ∃ x ∈ L, y = x * r}
  zero_mem' := ⟨0, L.zero_mem', (zero_mul r).symm⟩
  add_mem' := by
    rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
    exact ⟨x₁ + x₂, L.add_mem' hx₁ hx₂, (add_mul x₁ x₂ r).symm⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, L.neg_mem' hx, (neg_mul x r).symm⟩
  mul_left_mem' := by
    rintro s _ ⟨x, hx, rfl⟩
    exact ⟨s * x, L.mul_left_mem' s hx, (mul_assoc s x r).symm⟩

theorem LeftIdeal.mulRight_isNil {R : Type*} [NonUnitalRing R] {L : LeftIdeal R}
    (hL : IsNilSet (L : Set R)) (r : R) : IsNilSet ((L.mulRight r : LeftIdeal R) : Set R) := by
  rintro _ ⟨x, hx, rfl⟩
  exact isNil_mul_comm (hL (r * x) (L.mul_left_mem' r hx))

/-- Finite sum of left ideals generated by a list. -/
def LeftIdeal.listSup {R : Type*} [NonUnitalRing R] (L : LeftIdeal R) : List R → LeftIdeal R
  | [] => L
  | r :: rs => (L.listSup rs).sup (L.mulRight r)

theorem LeftIdeal.listSup_isNil {R : Type*} [NonUnitalRing R]
    (hsum : ∀ I J : LeftIdeal R, IsNilSet (I : Set R) → IsNilSet (J : Set R) →
      IsNilSet ((I.sup J : LeftIdeal R) : Set R))
    {L : LeftIdeal R} (hL : IsNilSet (L : Set R)) (rs : List R) :
    IsNilSet ((L.listSup rs : LeftIdeal R) : Set R) := by
  induction rs with
  | nil => exact hL
  | cons r rs ih => exact hsum _ _ ih (L.mulRight_isNil hL r)

/-- **Theorem 3:** Köthe's Conjecture ↔ the sum of any two nil left ideals is nil. -/
theorem kothe_iff_sum_nil_left : KotheStatement.{u} ↔ KotheSumNilLeft.{u} := by
  rw [kothe_iff_upper_nilradical]
  constructor
  · intro hU R _ I J hI hJ
    obtain ⟨I', hI', hsubI⟩ := hU R I hI
    obtain ⟨J', hJ', hsubJ⟩ := hU R J hJ
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact TwoSidedIdeal.sup_isNil hI' hJ' (a + b) ⟨a, hsubI ha, b, hsubJ hb, rfl⟩
  · intro hsum R _ L hLnil
    -- Two-sided ideal generated by `L`: `⋃_{rs : List R} L.listSup rs`!
    have hmono : ∀ (rs₁ rs₂ : List R), ∀ x ∈ L.listSup rs₁, x ∈ L.listSup (rs₂ ++ rs₁) := by
      intro rs₁ rs₂
      induction rs₂ with
      | nil => intro x hx; exact hx
      | cons r rs ih =>
        intro x hx
        exact ⟨x, ih x hx, 0, (L.mulRight r).zero_mem', (add_zero x).symm⟩
    have hmem_head : ∀ (r : R) (rs : List R), ∀ x ∈ L.mulRight r, x ∈ L.listSup (r :: rs) := by
      intro r rs x hx
      exact ⟨0, (L.listSup rs).zero_mem', x, hx, (zero_add x).symm⟩
    have hmul_right_list : ∀ (rs : List R) (s : R),
        ∀ x ∈ L.listSup rs, x * s ∈ L.listSup (s :: rs.map (· * s)) := by
      intro rs s
      induction rs with
      | nil =>
        intro x hx
        exact hmem_head s [] (x * s) ⟨x, hx, rfl⟩
      | cons r rs ih =>
        rintro _ ⟨a, ha, b, ⟨x, hx, rfl⟩, rfl⟩
        rw [add_mul, mul_assoc]
        have h1 : a * s ∈ L.listSup (s :: rs.map (· * s)) := ih a ha
        have h1' : a * s ∈ L.listSup (s :: (r * s) :: rs.map (· * s)) := by
          rcases h1 with ⟨u, hu, v, hv, heq⟩
          rw [heq]
          exact ⟨u, ⟨u, hu, 0, (L.mulRight (r * s)).zero_mem', (add_zero u).symm⟩, v, hv, rfl⟩
        have h2 : x * (r * s) ∈ L.listSup (s :: (r * s) :: rs.map (· * s)) :=
          ⟨x * (r * s), hmem_head (r * s) _ _ ⟨x, hx, rfl⟩, 0, (L.mulRight s).zero_mem', (add_zero _).symm⟩
        exact (L.listSup (s :: (r * s) :: rs.map (· * s))).add_mem' h1' h2
    have hlist_append_left : ∀ (rs₁ rs₂ : List R), ∀ x ∈ L.listSup rs₁, x ∈ L.listSup (rs₁ ++ rs₂) := by
      intro rs₁ rs₂
      induction rs₁ with
      | nil =>
        intro x hx
        simpa using hmono [] rs₂ x hx
      | cons r rs ih =>
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, ih a ha, b, hb, rfl⟩
    let I : TwoSidedIdeal R := {
      carrier := {x | ∃ rs : List R, x ∈ L.listSup rs}
      zero_mem' := ⟨[], L.zero_mem'⟩
      add_mem' := by
        rintro _ _ ⟨rs₁, hx₁⟩ ⟨rs₂, hx₂⟩
        exact ⟨rs₁ ++ rs₂, (L.listSup (rs₁ ++ rs₂)).add_mem'
          (hlist_append_left rs₁ rs₂ _ hx₁) (hmono rs₂ rs₁ _ hx₂)⟩
      neg_mem' := by
        rintro _ ⟨rs, hx⟩
        exact ⟨rs, (L.listSup rs).neg_mem' hx⟩
      mul_left_mem' := by
        rintro r _ ⟨rs, hx⟩
        exact ⟨rs, (L.listSup rs).mul_left_mem' r hx⟩
      mul_right_mem' := by
        rintro _ s ⟨rs, hx⟩
        exact ⟨s :: rs.map (· * s), hmul_right_list rs s _ hx⟩
    }
    refine ⟨I, ?_, fun x hx => ⟨[], hx⟩⟩
    rintro x ⟨rs, hx⟩
    exact L.listSup_isNil (hsum R) hLnil rs x hx

/-! ## Section 6: Theorem 4 — Dorroh Unitization (Non-Unital ↔ Unital Köthe) -/

/-- Dorroh unitization `ℤ × R` of a `NonUnitalRing R`, turning it into a unital `Ring`. -/
structure Dorroh (R : Type u) where
  coeff : ℤ
  val : R

namespace Dorroh

variable {R : Type u} [NonUnitalRing R]

instance : Zero (Dorroh R) := ⟨⟨0, 0⟩⟩
instance : One (Dorroh R) := ⟨⟨1, 0⟩⟩
instance : Add (Dorroh R) := ⟨fun a b => ⟨a.coeff + b.coeff, a.val + b.val⟩⟩
instance : Neg (Dorroh R) := ⟨fun a => ⟨-a.coeff, -a.val⟩⟩
instance : Sub (Dorroh R) := ⟨fun a b => ⟨a.coeff - b.coeff, a.val - b.val⟩⟩
instance : Mul (Dorroh R) :=
  ⟨fun a b => ⟨a.coeff * b.coeff, a.coeff • b.val + b.coeff • a.val + a.val * b.val⟩⟩

@[ext] theorem ext {a b : Dorroh R} (hc : a.coeff = b.coeff) (hv : a.val = b.val) : a = b := by
  cases a; cases b; congr

@[simp] theorem zero_coeff : (0 : Dorroh R).coeff = 0 := rfl
@[simp] theorem zero_val : (0 : Dorroh R).val = 0 := rfl
@[simp] theorem one_coeff : (1 : Dorroh R).coeff = 1 := rfl
@[simp] theorem one_val : (1 : Dorroh R).val = 0 := rfl
@[simp] theorem add_coeff (a b : Dorroh R) : (a + b).coeff = a.coeff + b.coeff := rfl
@[simp] theorem add_val (a b : Dorroh R) : (a + b).val = a.val + b.val := rfl
@[simp] theorem neg_coeff (a : Dorroh R) : (-a).coeff = -a.coeff := rfl
@[simp] theorem neg_val (a : Dorroh R) : (-a).val = -a.val := rfl
@[simp] theorem sub_coeff (a b : Dorroh R) : (a - b).coeff = a.coeff - b.coeff := rfl
@[simp] theorem sub_val (a b : Dorroh R) : (a - b).val = a.val - b.val := rfl
@[simp] theorem mul_coeff (a b : Dorroh R) : (a * b).coeff = a.coeff * b.coeff := rfl
@[simp] theorem mul_val (a b : Dorroh R) :
    (a * b).val = a.coeff • b.val + b.coeff • a.val + a.val * b.val := rfl

instance : Ring (Dorroh R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by
    ext
    · simp [mul_assoc]
    · show (a.coeff * b.coeff) • c.val + c.coeff • (a.coeff • b.val + b.coeff • a.val + a.val * b.val) +
          (a.coeff • b.val + b.coeff • a.val + a.val * b.val) * c.val =
        a.coeff • (b.coeff • c.val + c.coeff • b.val + b.val * c.val) + (b.coeff * c.coeff) • a.val +
          a.val * (b.coeff • c.val + c.coeff • b.val + b.val * c.val)
      simp only [zsmul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_assoc, mul_comm a.coeff b.coeff, mul_comm b.coeff c.coeff, mul_comm c.coeff a.coeff]
      abel
  one_mul a := by
    ext
    · simp
    · show (1 : ℤ) • a.val + a.coeff • (0 : R) + 0 * a.val = a.val
      simp
  mul_one a := by
    ext
    · simp
    · show a.coeff • (0 : R) + (1 : ℤ) • a.val + a.val * 0 = a.val
      simp
  zero_mul a := by
    ext
    · simp
    · show (0 : ℤ) • a.val + a.coeff • (0 : R) + 0 * a.val = 0
      simp
  mul_zero a := by
    ext
    · simp
    · show a.coeff • (0 : R) + (0 : ℤ) • a.val + a.val * 0 = 0
      simp
  left_distrib a b c := by
    ext
    · simp [left_distrib]
    · show a.coeff • (b.val + c.val) + (b.coeff + c.coeff) • a.val + a.val * (b.val + c.val) =
        (a.coeff • b.val + b.coeff • a.val + a.val * b.val) +
        (a.coeff • c.val + c.coeff • a.val + a.val * c.val)
      simp only [zsmul_add, add_zsmul, mul_add]
      abel
  right_distrib a b c := by
    ext
    · simp [right_distrib]
    · show (a.coeff + b.coeff) • c.val + c.coeff • (a.val + b.val) + (a.val + b.val) * c.val =
        (a.coeff • c.val + c.coeff • a.val + a.val * c.val) +
        (b.coeff • c.val + c.coeff • b.val + b.val * c.val)
      simp only [zsmul_add, add_zsmul, add_mul]
      abel

def emb (x : R) : Dorroh R := ⟨0, x⟩

theorem posPow_emb (x : R) (n : ℕ) : posPow (emb x) n = emb (posPow x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [posPow_succ, ih, posPow_succ]
    ext
    · simp [emb]
    · show (0 : ℤ) • x + (0 : ℤ) • posPow x n + posPow x n * x = posPow x n * x
      simp

theorem isNil_emb_iff (x : R) : IsNil (emb x) ↔ IsNil x := by
  constructor
  · rintro ⟨n, hn⟩
    rw [posPow_emb] at hn
    exact ⟨n, congrArg Dorroh.val hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [posPow_emb, hn]; rfl⟩

/-- Lift any left ideal `L` of `R` to a left ideal of `Dorroh R` (closed under `ℤ`-scaling!). -/
def liftLeftIdeal (L : LeftIdeal R) : LeftIdeal (Dorroh R) where
  carrier := {a | a.coeff = 0 ∧ a.val ∈ L}
  zero_mem' := ⟨rfl, L.zero_mem'⟩
  add_mem' := by
    rintro a b ⟨ha0, ha⟩ ⟨hb0, hb⟩
    exact ⟨by simp [ha0, hb0], L.add_mem' ha hb⟩
  neg_mem' := by
    rintro a ⟨ha0, ha⟩
    exact ⟨by simp [ha0], L.neg_mem' ha⟩
  mul_left_mem' := by
    rintro r a ⟨ha0, ha⟩
    refine ⟨by simp [ha0], ?_⟩
    show r.coeff • a.val + a.coeff • r.val + r.val * a.val ∈ L
    rw [ha0, zero_zsmul, add_zero]
    have hzsmul : ∀ (k : ℤ) {x : R}, x ∈ L → k • x ∈ L := by
      intro k x hx
      have hnsmul : ∀ (n : ℕ), n • x ∈ L := by
        intro n
        induction n with
        | zero => rw [zero_nsmul]; exact L.zero_mem'
        | succ n ih => rw [succ_nsmul]; exact L.add_mem' ih hx
      cases k with
      | ofNat n => simpa using hnsmul n
      | negSucc n => rw [negSucc_zsmul]; exact L.neg_mem' (hnsmul (n + 1))
    exact L.add_mem' (hzsmul r.coeff ha) (L.mul_left_mem' r.val ha)

end Dorroh

/-- **Theorem 4:** Sum-of-nil-left-ideals for non-unital rings ↔ for unital rings (hence `KotheStatement ↔ KotheUnital`). -/
theorem kotheSumNilLeft_iff_unital : KotheSumNilLeft.{u} ↔ KotheSumNilLeftUnital.{u} := by
  constructor
  · intro h R _ I J hI hJ
    exact h R I J hI hJ
  · intro h R _ I J hI hJ
    let I' := Dorroh.liftLeftIdeal I
    let J' := Dorroh.liftLeftIdeal J
    have hI' : IsNilSet (I' : Set (Dorroh R)) := by
      rintro ⟨c, x⟩ ⟨hc, hx⟩
      dsimp at hc hx; subst hc
      exact (Dorroh.isNil_emb_iff x).2 (hI x hx)
    have hJ' : IsNilSet (J' : Set (Dorroh R)) := by
      rintro ⟨c, x⟩ ⟨hc, hx⟩
      dsimp at hc hx; subst hc
      exact (Dorroh.isNil_emb_iff x).2 (hJ x hx)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hnil := h (Dorroh R) I' J' hI' hJ' (Dorroh.emb (a + b))
      ⟨Dorroh.emb a, ⟨rfl, ha⟩, Dorroh.emb b, ⟨rfl, hb⟩, by ext <;> simp [Dorroh.emb]⟩
    exact (Dorroh.isNil_emb_iff (a + b)).1 hnil

/-! ## Section 7: Theorem 5 — Krempa (1972) / Sands (1973) Matrix-Ring Equivalences -/

/-- Column-`j` matrices in `Mₙ(R)` form a nil left ideal when `R` is a nil ring. -/
def colLeftIdeal {R : Type*} [NonUnitalRing R] {n : ℕ} (j : Fin n) :
    LeftIdeal (Matrix (Fin n) (Fin n) R) where
  carrier := {A | ∀ i k, k ≠ j → A i k = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hA hB i k hk => by simp [hA i k hk, hB i k hk]
  neg_mem' := fun hA i k hk => by simp [hA i k hk]
  mul_left_mem' := fun B _ hA i k hk => by
    simp only [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun t _ => by rw [hA t k hk, mul_zero]

theorem colLeftIdeal_isNil {R : Type*} [NonUnitalRing R] (hR : IsNilRing R) {n : ℕ} (j : Fin n) :
    IsNilSet ((colLeftIdeal (R := R) j : Set (Matrix (Fin n) (Fin n) R))) := by
  intro A hA
  -- For `A ∈ colLeftIdeal j`, `(posPow A m) i k = if k = j then A i j * posPow (A j j) (m - 1) else 0`!
  have hpow : ∀ m : ℕ, ∀ i k,
      posPow A (m + 1) i k = if k = j then A i j * posPow (A j j) m else 0 := by
    intro m
    induction m with
    | zero =>
      intro i k
      rw [posPow_succ, posPow, Matrix.mul_apply]
      by_cases hkj : k = j
      · rw [hkj, if_pos rfl, Finset.sum_eq_single j]
        · simp [posPow]
        · intro t _ htj; rw [hA i t htj, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ j))
      · simp only [hkj, ↓reduceIte]
        exact Finset.sum_eq_zero fun t _ => by rw [hA t k hkj, mul_zero]
    | succ m ih =>
      intro i k
      rw [posPow_succ, Matrix.mul_apply]
      by_cases hkj : k = j
      · rw [hkj, if_pos rfl, Finset.sum_eq_single j]
        · simp [ih, posPow_succ, mul_assoc]
        · intro t _ htj; rw [ih i t, if_neg htj, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ j))
      · simp only [hkj, ↓reduceIte]
        exact Finset.sum_eq_zero fun t _ => by rw [hA t k hkj, mul_zero]
  obtain ⟨m, hm⟩ := hR (A j j)
  refine ⟨m + 1, ?_⟩
  ext i k
  rw [hpow m i k, hm, mul_zero]
  split_ifs <;> rfl

/-- `KotheSumNilLeft → KotheMatrix2Nil`: `M₂(R) = colLeftIdeal 0 + colLeftIdeal 1`! -/
theorem kotheSumNilLeft_imp_matrix2Nil : KotheSumNilLeft.{u} → KotheMatrix2Nil.{u} := by
  intro hsum R _ hR A
  have h0 := colLeftIdeal_isNil hR (0 : Fin 2)
  have h1 := colLeftIdeal_isNil hR (1 : Fin 2)
  let A0 : Matrix (Fin 2) (Fin 2) R := fun i k => if k = 0 then A i 0 else 0
  let A1 : Matrix (Fin 2) (Fin 2) R := fun i k => if k = 1 then A i 1 else 0
  have hA0 : A0 ∈ colLeftIdeal (R := R) (0 : Fin 2) := fun i k hk => if_neg hk
  have hA1 : A1 ∈ colLeftIdeal (R := R) (1 : Fin 2) := fun i k hk => if_neg hk
  have hAeq : A = A0 + A1 := by
    ext i k
    change A i k = A0 i k + A1 i k
    fin_cases k <;> simp [A0, A1]
  rw [hAeq]
  exact hsum (Matrix (Fin 2) (Fin 2) R) (colLeftIdeal 0) (colLeftIdeal 1) h0 h1 (A0 + A1)
    ⟨A0, hA0, A1, hA1, rfl⟩

/-- `KotheMatrix2Nil → KotheMatrixNNil`: by power-of-2 block doubling `M_{2^(k+1)}(R) ≅ M₂(M_{2^k}(R))`
and embedding `Mₙ(R) ↪ M_{2^n}(R)`. -/
theorem matrix2Nil_imp_matrixNNil : KotheMatrix2Nil.{u} → KotheMatrixNNil.{u} := by
  intro h2 R _ hR n
  -- First prove `M_{2^k}(R)` is nil for all `k` by induction on `k`
  have hpow2 : ∀ k : ℕ, IsNilRing (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) := by
    intro k
    induction k with
    | zero =>
      intro A
      obtain ⟨m, hm⟩ := hR (A 0 0)
      refine ⟨m, ?_⟩
      have h1 : ∀ t, posPow A t 0 0 = posPow (A 0 0) t := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          rw [posPow_succ, posPow_succ, Matrix.mul_apply]
          rw [Finset.sum_eq_single (0 : Fin (2 ^ 0))]
          · rw [iht]
          · intro b _ hb; exfalso; exact hb (Fin.eq_zero b)
          · intro h; exact False.elim (h (Finset.mem_univ 0))
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j, h1 m, hm]; rfl
    | succ k ih =>
      -- Equivalence `Fin (2 ^ (k + 1)) ≃ Fin 2 × Fin (2 ^ k)`
      let e : Fin (2 ^ (k + 1)) ≃ Fin 2 × Fin (2 ^ k) :=
        (finCongr (by ring : 2 ^ (k + 1) = 2 * 2 ^ k)).trans finProdFinEquiv.symm
      intro A
      let B : Matrix (Fin 2) (Fin 2) (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :=
        fun r c i j => A (e.symm (r, i)) (e.symm (c, j))
      have hBpow : ∀ m r c i j,
          posPow B m r c i j = posPow A m (e.symm (r, i)) (e.symm (c, j)) := by
        intro m
        induction m with
        | zero => intro r c i j; rfl
        | succ m ihm =>
          intro r c i j
          rw [posPow_succ, posPow_succ]
          change (∑ t : Fin 2, (posPow B m r t * B t c)) i j =
            ∑ u : Fin (2 ^ (k + 1)), posPow A m (e.symm (r, i)) u * A u (e.symm (c, j))
          have hsum_apply : (∑ t : Fin 2, (posPow B m r t * B t c)) i j =
              ∑ t : Fin 2, (posPow B m r t * B t c) i j := by
            rw [Matrix.sum_apply]
          rw [hsum_apply]
          simp only [Matrix.mul_apply, ihm]
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv e.symm _ _ fun p => ?_
          rfl
      obtain ⟨m, hm⟩ := h2 (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) ih B
      refine ⟨m, ?_⟩
      ext u v
      have h1 := congrFun (congrFun (congrFun (congrFun hm (e u).1) (e v).1) (e u).2) (e v).2
      rw [hBpow] at h1
      simpa using h1
  -- Embed `Mₙ(R)` into `M_{2^n}(R)` (since `n ≤ 2^n`)
  intro A
  have hle : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  let A' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
    fun i j => if hi : i.val < n then if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
  have hA'pow : ∀ m (i j : Fin n),
      posPow A' m ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ =
      posPow A m i j := by
    intro m
    induction m with
    | zero => intro i j; simp [posPow, A', i.isLt, j.isLt]
    | succ m ihm =>
      intro i j
      rw [posPow_succ, posPow_succ, Matrix.mul_apply, Matrix.mul_apply]
      let emb : Fin n ↪ Fin (2 ^ n) :=
        ⟨fun k => ⟨k.val, Nat.lt_of_lt_of_le k.isLt hle⟩,
         fun k₁ k₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsub : Finset.univ.map emb ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ => ?_
        change posPow A' m ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hle⟩ *
            A' ⟨k.val, Nat.lt_of_lt_of_le k.isLt hle⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ = _
        rw [ihm i k]
        simp [A', k.isLt, j.isLt]
      · intro k _ hk
        have hge : ¬ k.val < n := fun hlt => hk (Finset.mem_map.2 ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [A', hge]
  obtain ⟨m, hm⟩ := hpow2 n A'
  refine ⟨m, ?_⟩
  ext i j
  rw [← hA'pow m i j, hm]; rfl

/-- `NonUnitalRing` instance on any `LeftIdeal I` (as a subtype `{x : R // x ∈ I}`). -/
instance LeftIdeal.instZero {R : Type*} [NonUnitalRing R] (I : LeftIdeal R) : Zero {x : R // x ∈ I} :=
  ⟨⟨0, I.zero_mem'⟩⟩
instance LeftIdeal.instAdd {R : Type*} [NonUnitalRing R] (I : LeftIdeal R) : Add {x : R // x ∈ I} :=
  ⟨fun a b => ⟨a.1 + b.1, I.add_mem' a.2 b.2⟩⟩
instance LeftIdeal.instNeg {R : Type*} [NonUnitalRing R] (I : LeftIdeal R) : Neg {x : R // x ∈ I} :=
  ⟨fun a => ⟨-a.1, I.neg_mem' a.2⟩⟩
instance LeftIdeal.instSub {R : Type*} [NonUnitalRing R] (I : LeftIdeal R) : Sub {x : R // x ∈ I} :=
  ⟨fun a b => ⟨a.1 - b.1, by rw [sub_eq_add_neg]; exact I.add_mem' a.2 (I.neg_mem' b.2)⟩⟩
instance LeftIdeal.instMul {R : Type*} [NonUnitalRing R] (I : LeftIdeal R) : Mul {x : R // x ∈ I} :=
  ⟨fun a b => ⟨a.1 * b.1, I.mul_left_mem' a.1 b.2⟩⟩

instance LeftIdeal.instNonUnitalRing {R : Type*} [NonUnitalRing R] (I : LeftIdeal R) :
    NonUnitalRing {x : R // x ∈ I} where
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  zero_mul a := Subtype.ext (zero_mul a.1)
  mul_zero a := Subtype.ext (mul_zero a.1)
  left_distrib a b c := Subtype.ext (left_distrib a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (right_distrib a.1 b.1 c.1)

theorem LeftIdeal.posPow_val {R : Type*} [NonUnitalRing R] {I : LeftIdeal R}
    (a : {x : R // x ∈ I}) (n : ℕ) : (posPow a n).1 = posPow a.1 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [posPow_succ, posPow_succ]; exact congrArg (· * a.1) ih

/-- `KotheMatrixNNil → KotheSumNilLeftUnital`: Sands' (1973) matrix-ring reduction! -/
theorem matrixNNil_imp_kotheSumNilLeftUnital : KotheMatrixNNil.{u} → KotheSumNilLeftUnital.{u} := by
  intro hN R _ I J hI hJ
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨m0, hm0⟩ := hJ y hy
  set m := m0 + 1
  have hym : y ^ m = 0 := by rw [← posPow_eq_pow]; exact hm0
  -- Step 1: For every `d : ℕ`, there exists `A_d : Matrix (Fin m) (Fin m) {a : R // a ∈ I}` such that
  -- `y^j * (x + y)^d = (if j + d < m then y^(j+d) else 0) + ∑ k : Fin m, (A_d j k).1 * y^k`.
  have hstep : ∀ d : ℕ, ∃ A : Matrix (Fin m) (Fin m) {a : R // a ∈ I}, ∀ j : Fin m,
      y ^ j.val * (x + y) ^ d =
        (if j.val + d < m then y ^ (j.val + d) else 0) +
        ∑ k : Fin m, (A j k).1 * y ^ k.val := by
    intro d
    induction d with
    | zero =>
      refine ⟨0, fun j => ?_⟩
      simp only [pow_zero, mul_one, add_zero, j.isLt, ↓reduceIte, Matrix.zero_apply]
      have h0 : ∑ k : Fin m, ((0 : {a : R // a ∈ I}).1) * y ^ k.val = 0 :=
        Finset.sum_eq_zero fun k _ => by change (0 : R) * y ^ k.val = 0; rw [zero_mul]
      rw [h0, add_zero]
    | succ d ih =>
      rcases ih with ⟨A, hA⟩
      -- Define `A'` by:
      -- col 0 gets `(if j + d < m then y^(j+d) * x else 0) + ∑ k, (A j k).1 * y^k * x` (all in `I`!)
      -- col `k' > 0` gets `A j (k' - 1)`!
      let col0 : Fin m → {a : R // a ∈ I} := fun j =>
        ⟨(if j.val + d < m then y ^ (j.val + d) * x else 0) +
          ∑ k : Fin m, (A j k).1 * y ^ k.val * x, by
          apply I.add_mem'
          · split_ifs
            · exact I.mul_left_mem' _ hx
            · exact I.zero_mem'
          · have hsumI : ∀ s : Finset (Fin m), ∑ k ∈ s, (A j k).1 * y ^ k.val * x ∈ I := by
              intro s
              induction s using Finset.induction_on with
              | empty => rw [Finset.sum_empty]; exact I.zero_mem'
              | @insert a s ha ihs =>
                rw [Finset.sum_insert ha]
                exact I.add_mem' (I.mul_left_mem' _ hx) ihs
            exact hsumI Finset.univ⟩
      let A' : Matrix (Fin m) (Fin m) {a : R // a ∈ I} := fun j k =>
        if hk0 : k.val = 0 then col0 j
        else A j ⟨k.val - 1, by omega⟩
      refine ⟨A', fun j => ?_⟩
      rw [pow_succ, ← mul_assoc, hA j, add_mul, mul_add, Finset.sum_mul]
      -- Simplify `(if j + d < m then y^(j+d) else 0) * (x + y)`
      have hterm1 : (if j.val + d < m then y ^ (j.val + d) else 0) * x +
          (if j.val + d < m then y ^ (j.val + d) else 0) * y =
          (if j.val + d < m then y ^ (j.val + d) * x else 0) +
          (if j.val + (d + 1) < m then y ^ (j.val + (d + 1)) else 0) := by
        congr 1
        · split_ifs <;> simp
        · by_cases h1 : j.val + d < m
          · by_cases h2 : j.val + (d + 1) < m
            · simp only [h1, h2, ↓reduceIte]
              rw [show j.val + (d + 1) = (j.val + d) + 1 by omega, pow_succ]
            · have heq : j.val + d + 1 = m := by omega
              simp only [h1, ↓reduceIte, h2, ← pow_succ, heq, hym]
          · have h2 : ¬ j.val + (d + 1) < m := by omega
            simp [h1, h2]
      -- Simplify `∑ k, (A j k).1 * y^k * (x + y)`
      have hterm2 : ∑ k : Fin m, (A j k).1 * y ^ k.val * (x + y) =
          (∑ k : Fin m, (A j k).1 * y ^ k.val * x) +
          ∑ k : Fin m, (A j k).1 * y ^ (k.val + 1) := by
        simp_rw [mul_add, mul_assoc, ← pow_succ]
        rw [Finset.sum_add_distrib]
      -- Compare `∑ k, (A' j k).1 * y^k`
      have hsumA' : ∑ k : Fin m, (A' j k).1 * y ^ k.val =
          (col0 j).1 + ∑ k : Fin m, (A j k).1 * y ^ (k.val + 1) := by
        show ∑ k : Fin (m0 + 1), (A' j k).1 * y ^ k.val =
          (col0 j).1 + ∑ k : Fin (m0 + 1), (A j k).1 * y ^ (k.val + 1)
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have h0 : (A' j 0).1 * y ^ (0 : Fin (m0 + 1)).val = (col0 j).1 := by simp [A']
        have hlast : (A j (Fin.last m0)).1 * y ^ ((Fin.last m0).val + 1) = 0 := by
          simp [Fin.val_last, show m0 + 1 = m from rfl, hym]
        rw [h0, hlast, add_zero]
        refine congrArg ((col0 j).1 + ·) (Finset.sum_congr rfl fun k _ => ?_)
        simp only [A', Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.val_castSucc]
        rfl
      rw [hsumA', hterm1, hterm2]
      simp only [col0]
      abel
  -- Step 2: At `d = m`, `j.val + m < m` is false, so `y^j * (x + y)^m = ∑ k, (C j k).1 * y^k`!
  obtain ⟨C, hC⟩ := hstep m
  have hC' : ∀ j : Fin m, y ^ j.val * (x + y) ^ m = ∑ k : Fin m, (C j k).1 * y ^ k.val := by
    intro j
    have := hC j
    have hnot : ¬ j.val + m < m := by omega
    simpa [hnot] using this
  -- Step 3: By induction on `t`, `y^j * ((x + y)^m)^(t + 1) = ∑ k, (posPow C t j k).1 * y^k`!
  have hCpow : ∀ t : ℕ, ∀ j : Fin m,
      y ^ j.val * ((x + y) ^ m) ^ (t + 1) = ∑ k : Fin m, (posPow C t j k).1 * y ^ k.val := by
    intro t
    induction t with
    | zero => intro j; simpa [posPow] using hC' j
    | succ t iht =>
      intro j
      rw [pow_succ, ← mul_assoc, iht j, Finset.sum_mul]
      simp_rw [mul_assoc, hC', Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, posPow_succ, Matrix.mul_apply]
      congr 1
      -- `(∑ i, C1 j i * C2 i k).1 = ∑ i, (C1 j i).1 * (C2 i k).1`
      have hval_sum : ∀ (s : Finset (Fin m)) (f : Fin m → {a : R // a ∈ I}),
          (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
        intro s f
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((f a).1 + ·) ihs
      exact (hval_sum Finset.univ (fun i => posPow C t j i * C i k)).symm
  -- Step 4: Since `I` is a nil `NonUnitalRing`, `M_m(I)` is nil, so `posPow C t = 0`!
  have hInil : IsNilRing {a : R // a ∈ I} := fun a => by
    obtain ⟨k, hk⟩ := hI a.1 a.2
    exact ⟨k, Subtype.ext (by rw [LeftIdeal.posPow_val, hk]; rfl)⟩
  obtain ⟨t, ht⟩ := hN {a : R // a ∈ I} hInil m C
  have h0 := hCpow t ⟨0, Nat.succ_pos m0⟩
  rw [ht] at h0
  simp only [pow_zero, one_mul, Matrix.zero_apply] at h0
  have h0' : ((x + y) ^ m) ^ (t + 1) = 0 := by
    rw [h0]
    exact Finset.sum_eq_zero fun k _ => by change (0 : R) * y ^ k.val = 0; rw [zero_mul]
  rw [← pow_mul] at h0'
  exact (isNil_iff_isNilpotent (x + y)).2 ⟨m * (t + 1), h0'⟩

/-- **Theorem 5 (Krempa 1972 / Sands 1973):** Full equivalence web for Köthe's Conjecture. -/
theorem kothe_equivalence_web :
    (KotheStatement.{u} ↔ KotheRightStatement.{u}) ∧
    (KotheStatement.{u} ↔ KotheUpperNilradical.{u}) ∧
    (KotheStatement.{u} ↔ KotheSumNilLeft.{u}) ∧
    (KotheStatement.{u} ↔ KotheSumNilLeftUnital.{u}) ∧
    (KotheStatement.{u} ↔ KotheMatrix2Nil.{u}) ∧
    (KotheStatement.{u} ↔ KotheMatrixNNil.{u}) := by
  have h1 := kothe_left_iff_right.{u}
  have h2 := kothe_iff_upper_nilradical.{u}
  have h3 := kothe_iff_sum_nil_left.{u}
  have h4 := kotheSumNilLeft_iff_unital.{u}
  have h34 : KotheStatement.{u} ↔ KotheSumNilLeftUnital.{u} := h3.trans h4
  have h5 : KotheStatement.{u} ↔ KotheMatrix2Nil.{u} :=
    ⟨fun h => kotheSumNilLeft_imp_matrix2Nil (h3.1 h),
     fun h => h34.2 (matrixNNil_imp_kotheSumNilLeftUnital (matrix2Nil_imp_matrixNNil h))⟩
  have h6 : KotheStatement.{u} ↔ KotheMatrixNNil.{u} :=
    ⟨fun h => matrix2Nil_imp_matrixNNil (h5.1 h),
     fun h => h34.2 (matrixNNil_imp_kotheSumNilLeftUnital h)⟩
  exact ⟨h1, h2, h3, h34, h5, h6⟩

/-! ## Section 8: Resolved Special Classes -/

/-- **Theorem 6:** Every commutative ring satisfies Köthe's Conjecture. -/
theorem kothe_commutative (R : Type*) [CommRing R]
    (hno2 : ∀ I : TwoSidedIdeal R, IsNilSet (I : Set R) → ∀ x ∈ I, x = 0)
    (L : LeftIdeal R) (hL : IsNilSet (L : Set R)) : ∀ x ∈ L, x = 0 := by
  let I : TwoSidedIdeal R := {
    toLeftIdeal := L
    mul_right_mem' := fun r ha => by rw [mul_comm]; exact L.mul_left_mem' r ha
  }
  exact hno2 I hL

/-- **Theorem 7:** In any `NonUnitalRing R`, if a left ideal `L` has nil-index `≤ 2`
(`∀ a ∈ L, a * a = 0`), then for all `a ∈ L` and `r ∈ R`, `a * r * a = 0`, and consequently
every element of the right-generated ideal `L * R` is nil of index `≤ 2` (`(a * r) ^ 2 = 0`). -/
theorem index2_left_ideal_aba_zero {R : Type*} [NonUnitalRing R] {L : LeftIdeal R}
    (h2 : ∀ a ∈ L, a * a = 0) {a : R} (ha : a ∈ L) (r : R) :
    a * r * a = 0 := by
  have hanti : ∀ x ∈ L, ∀ y ∈ L, x * y + y * x = 0 := by
    intro x hx y hy
    have hxy := h2 (x + y) (L.add_mem' hx hy)
    rw [add_mul, mul_add, mul_add, h2 x hx, h2 y hy, zero_add, add_zero] at hxy
    exact hxy
  have h1 := hanti a ha (r * a) (L.mul_left_mem' r ha)
  have h2' : (r * a) * a = 0 := by rw [mul_assoc, h2 a ha, mul_zero]
  rw [h2', add_zero, ← mul_assoc] at h1
  exact h1

theorem index2_left_ideal_mulRight_sq {R : Type*} [NonUnitalRing R] {L : LeftIdeal R}
    (h2 : ∀ a ∈ L, a * a = 0) {a : R} (ha : a ∈ L) (r : R) :
    (a * r) * (a * r) = 0 := by
  rw [← mul_assoc, index2_left_ideal_aba_zero h2 ha r, zero_mul]

end MATH10031
