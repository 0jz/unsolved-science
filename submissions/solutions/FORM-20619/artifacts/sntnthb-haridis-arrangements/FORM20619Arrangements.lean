/-!
# FORM-20619: Exact Upper Bounds on Lines and Slopes & Linear-Space Classification
# for Planar Arrangements of Construction Lines and Registration Marks

Pure Lean 4.36.0 core formalization (zero imports, zero unfinished proofs,
standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
-/

namespace FORM20619

/-! ## Section 1: Algebraic Hierarchy (`CommField`, `LinearOrderedField`) -/

class CommField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_neg_cancel : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  zero_ne_one : zero ≠ one

class LinearOrderedField (K : Type) extends CommField K where
  le : K → K → Prop
  lt : K → K → Prop
  le_refl : ∀ a : K, le a a
  le_trans : ∀ a b c : K, le a b → le b c → le a c
  le_antisymm : ∀ a b : K, le a b → le b a → a = b
  le_total : ∀ a b : K, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : K, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c : K, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : K, le zero a → le zero b → le zero (mul a b)

section FieldNotations

scoped notation "𝟘" => CommField.zero
scoped notation "𝟙" => CommField.one
scoped infixl:65 " +ₖ " => CommField.add
scoped prefix:75 "negₖ " => CommField.neg
scoped infixl:70 " *ₖ " => CommField.mul

def fsub {K : Type} [CommField K] (a b : K) : K := a +ₖ (negₖ b)
def fdiv {K : Type} [CommField K] (a b : K) : K := a *ₖ (CommField.inv b)
def ofNatK {K : Type} [CommField K] : Nat → K
  | 0 => 𝟘
  | n + 1 => ofNatK n +ₖ 𝟙

scoped infixl:65 " -ₖ " => fsub
scoped infixl:70 " /ₖ " => fdiv
scoped infixl:50 " ≤ₖ " => LinearOrderedField.le
scoped infixl:50 " <ₖ " => LinearOrderedField.lt

end FieldNotations

section FieldLemmas

variable {K : Type} [F : CommField K]

@[simp] theorem add_zero (a : K) : a +ₖ 𝟘 = a := by
  rw [CommField.add_comm, CommField.zero_add]

@[simp] theorem zero_add (a : K) : 𝟘 +ₖ a = a :=
  CommField.zero_add a

@[simp] theorem mul_one (a : K) : a *ₖ 𝟙 = a := by
  rw [CommField.mul_comm, CommField.one_mul]

@[simp] theorem one_mul (a : K) : 𝟙 *ₖ a = a :=
  CommField.one_mul a

theorem right_distrib (a b c : K) : (a +ₖ b) *ₖ c = (a *ₖ c) +ₖ (b *ₖ c) := by
  rw [CommField.mul_comm, CommField.left_distrib, CommField.mul_comm c a, CommField.mul_comm c b]

@[simp] theorem zero_mul (a : K) : 𝟘 *ₖ a = 𝟘 := by
  have h : (𝟘 *ₖ a) +ₖ (𝟘 *ₖ a) = (𝟘 *ₖ a) +ₖ 𝟘 := by
    rw [← right_distrib, add_zero, add_zero]
  calc 𝟘 *ₖ a
      = 𝟘 *ₖ a +ₖ 𝟘 := (add_zero _).symm
    _ = 𝟘 *ₖ a +ₖ (𝟘 *ₖ a +ₖ negₖ (𝟘 *ₖ a)) := by rw [CommField.add_neg_cancel]
    _ = (𝟘 *ₖ a +ₖ 𝟘 *ₖ a) +ₖ negₖ (𝟘 *ₖ a) := by rw [← CommField.add_assoc]
    _ = (𝟘 *ₖ a +ₖ 𝟘) +ₖ negₖ (𝟘 *ₖ a) := by rw [h]
    _ = 𝟘 := by rw [add_zero, CommField.add_neg_cancel]

@[simp] theorem mul_zero (a : K) : a *ₖ 𝟘 = 𝟘 := by
  rw [CommField.mul_comm, zero_mul]

@[simp] theorem add_neg_cancel (a : K) : a +ₖ (negₖ a) = 𝟘 :=
  CommField.add_neg_cancel a

@[simp] theorem neg_add_cancel (a : K) : (negₖ a) +ₖ a = 𝟘 := by
  rw [CommField.add_comm, CommField.add_neg_cancel]

theorem add_left_cancel {a b c : K} (h : c +ₖ a = c +ₖ b) : a = b := by
  have h1 := congrArg (fun x => (negₖ c) +ₖ x) h
  rw [← CommField.add_assoc, ← CommField.add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a +ₖ c = b +ₖ c) : a = b := by
  rw [CommField.add_comm a c, CommField.add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : K} (h : a +ₖ b = 𝟘) : negₖ a = b := by
  apply add_left_cancel (c := a)
  rw [add_neg_cancel, h]

@[simp] theorem neg_zero : (negₖ (𝟘 : K)) = 𝟘 :=
  neg_eq_of_add_eq_zero (zero_add 𝟘)

@[simp] theorem neg_neg (a : K) : negₖ (negₖ a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem add_left_comm (a b c : K) : a +ₖ (b +ₖ c) = b +ₖ (a +ₖ c) := by
  rw [← CommField.add_assoc, CommField.add_comm a b, CommField.add_assoc]

theorem add_right_comm (a b c : K) : (a +ₖ b) +ₖ c = (a +ₖ c) +ₖ b := by
  rw [CommField.add_assoc, CommField.add_comm b c, ← CommField.add_assoc]

theorem mul_left_comm (a b c : K) : a *ₖ (b *ₖ c) = b *ₖ (a *ₖ c) := by
  rw [← CommField.mul_assoc, CommField.mul_comm a b, CommField.mul_assoc]

theorem mul_right_comm (a b c : K) : (a *ₖ b) *ₖ c = (a *ₖ c) *ₖ b := by
  rw [CommField.mul_assoc, CommField.mul_comm b c, ← CommField.mul_assoc]

theorem neg_add (a b : K) : negₖ (a +ₖ b) = (negₖ a) +ₖ (negₖ b) := by
  apply neg_eq_of_add_eq_zero
  rw [CommField.add_assoc, add_left_comm b (negₖ a) (negₖ b), add_neg_cancel, add_zero, add_neg_cancel]

@[simp] theorem neg_mul (a b : K) : (negₖ a) *ₖ b = negₖ (a *ₖ b) := by
  apply Eq.symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_neg_cancel, zero_mul]

@[simp] theorem mul_neg (a b : K) : a *ₖ (negₖ b) = negₖ (a *ₖ b) := by
  rw [CommField.mul_comm, neg_mul, CommField.mul_comm]

theorem neg_mul_neg (a b : K) : (negₖ a) *ₖ (negₖ b) = a *ₖ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_eq_add_neg (a b : K) : a -ₖ b = a +ₖ (negₖ b) := rfl

@[simp] theorem sub_self (a : K) : a -ₖ a = 𝟘 :=
  add_neg_cancel a

@[simp] theorem sub_zero (a : K) : a -ₖ 𝟘 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

@[simp] theorem zero_sub (a : K) : 𝟘 -ₖ a = negₖ a := by
  rw [sub_eq_add_neg, zero_add]

theorem sub_eq_zero_iff {a b : K} : a -ₖ b = 𝟘 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x +ₖ b) h
    dsimp [fsub] at h1
    rw [CommField.add_assoc, neg_add_cancel, add_zero, zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self]

theorem neg_sub (a b : K) : negₖ (a -ₖ b) = b -ₖ a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, CommField.add_comm]; rfl

theorem mul_sub (a b c : K) : a *ₖ (b -ₖ c) = (a *ₖ b) -ₖ (a *ₖ c) := by
  rw [sub_eq_add_neg, CommField.left_distrib, mul_neg]; rfl

theorem sub_mul (a b c : K) : (a -ₖ b) *ₖ c = (a *ₖ c) -ₖ (b *ₖ c) := by
  rw [sub_eq_add_neg, right_distrib, neg_mul]; rfl

theorem mul_inv_cancel {a : K} (ha : a ≠ 𝟘) : a *ₖ CommField.inv a = 𝟙 :=
  CommField.mul_inv_cancel a ha

theorem inv_mul_cancel {a : K} (ha : a ≠ 𝟘) : CommField.inv a *ₖ a = 𝟙 := by
  rw [CommField.mul_comm, mul_inv_cancel ha]

theorem div_self {a : K} (ha : a ≠ 𝟘) : a /ₖ a = 𝟙 :=
  mul_inv_cancel ha

theorem div_mul_cancel {a b : K} (hb : b ≠ 𝟘) : (a /ₖ b) *ₖ b = a := by
  rw [fdiv, CommField.mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ 𝟘) : b *ₖ (a /ₖ b) = a := by
  rw [CommField.mul_comm, div_mul_cancel hb]

theorem mul_eq_zero {a b : K} : a *ₖ b = 𝟘 ↔ a = 𝟘 ∨ b = 𝟘 := by
  constructor
  · intro h
    by_cases ha : a = 𝟘
    · exact Or.inl ha
    · right
      have h1 := congrArg (fun x => CommField.inv a *ₖ x) h
      rw [← CommField.mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul _
    · exact mul_zero _

theorem mul_ne_zero {a b : K} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) : a *ₖ b ≠ 𝟘 := by
  intro h; rcases mul_eq_zero.mp h with rfl | rfl <;> contradiction

theorem inv_ne_zero {a : K} (ha : a ≠ 𝟘) : CommField.inv a ≠ 𝟘 := by
  intro h
  have h1 := mul_inv_cancel ha
  rw [h, mul_zero] at h1
  exact CommField.zero_ne_one h1

theorem div_ne_zero {a b : K} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) : a /ₖ b ≠ 𝟘 :=
  mul_ne_zero ha (inv_ne_zero hb)

theorem one_ne_zero : (𝟙 : K) ≠ 𝟘 :=
  Ne.symm CommField.zero_ne_one

theorem add_div (a b c : K) : (a +ₖ b) /ₖ c = (a /ₖ c) +ₖ (b /ₖ c) := by
  exact right_distrib a b (CommField.inv c)

theorem sub_div (a b c : K) : (a -ₖ b) /ₖ c = (a /ₖ c) -ₖ (b /ₖ c) := by
  exact sub_mul a b (CommField.inv c)

theorem mul_div_assoc (a b c : K) : (a *ₖ b) /ₖ c = a *ₖ (b /ₖ c) :=
  CommField.mul_assoc a b (CommField.inv c)

theorem div_add_div_same (a b c : K) : (a /ₖ c) +ₖ (b /ₖ c) = (a +ₖ b) /ₖ c :=
  (add_div a b c).symm

theorem eq_div_of_mul_eq {a b c : K} (hc : c ≠ 𝟘) (h : a *ₖ c = b) : a = b /ₖ c := by
  rw [← h, fdiv, CommField.mul_assoc, mul_inv_cancel hc, mul_one]

theorem div_eq_iff {a b c : K} (hb : b ≠ 𝟘) : a /ₖ b = c ↔ a = c *ₖ b := by
  constructor
  · intro h; rw [← h, div_mul_cancel hb]
  · intro h; rw [h, fdiv, CommField.mul_assoc, mul_inv_cancel hb, mul_one]

theorem inv_mul_rev (a b : K) : CommField.inv (a *ₖ b) = CommField.inv b *ₖ CommField.inv a := by
  by_cases ha : a = 𝟘
  · subst ha; rw [zero_mul, CommField.inv_zero, mul_zero]
  by_cases hb : b = 𝟘
  · subst hb; rw [mul_zero, CommField.inv_zero, zero_mul]
  have hab : a *ₖ b ≠ 𝟘 := mul_ne_zero ha hb
  have h1 : (CommField.inv b *ₖ CommField.inv a) *ₖ (a *ₖ b) = 𝟙 := by
    calc (CommField.inv b *ₖ CommField.inv a) *ₖ (a *ₖ b)
        = CommField.inv b *ₖ ((CommField.inv a *ₖ a) *ₖ b) := by
            rw [CommField.mul_assoc, ← CommField.mul_assoc (CommField.inv a)]
      _ = CommField.inv b *ₖ b := by rw [inv_mul_cancel ha, one_mul]
      _ = 𝟙 := inv_mul_cancel hb
  have h2 := congrArg (fun x => x *ₖ CommField.inv (a *ₖ b)) h1
  rw [CommField.mul_assoc, mul_inv_cancel hab, mul_one, one_mul] at h2
  exact h2.symm

end FieldLemmas

section OrderedFieldLemmas

variable {K : Type} [O : LinearOrderedField K]

theorem le_refl (a : K) : a ≤ₖ a := LinearOrderedField.le_refl a
theorem le_trans {a b c : K} : a ≤ₖ b → b ≤ₖ c → a ≤ₖ c := LinearOrderedField.le_trans a b c
theorem le_antisymm {a b : K} : a ≤ₖ b → b ≤ₖ a → a = b := LinearOrderedField.le_antisymm a b
theorem le_total (a b : K) : a ≤ₖ b ∨ b ≤ₖ a := LinearOrderedField.le_total a b
theorem lt_iff_le_not_le {a b : K} : a <ₖ b ↔ a ≤ₖ b ∧ ¬ b ≤ₖ a := LinearOrderedField.lt_iff_le_not_le a b
theorem add_le_add_left {a b : K} (h : a ≤ₖ b) (c : K) : (c +ₖ a) ≤ₖ (c +ₖ b) :=
  LinearOrderedField.add_le_add_left a b c h
theorem add_le_add_right {a b : K} (h : a ≤ₖ b) (c : K) : (a +ₖ c) ≤ₖ (b +ₖ c) := by
  rw [CommField.add_comm a c, CommField.add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : K} (h1 : a ≤ₖ b) (h2 : c ≤ₖ d) : (a +ₖ c) ≤ₖ (b +ₖ d) :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem le_of_lt {a b : K} (h : a <ₖ b) : a ≤ₖ b := (lt_iff_le_not_le.mp h).1
theorem ne_of_lt {a b : K} (h : a <ₖ b) : a ≠ b := by
  intro heq; subst heq; exact (lt_iff_le_not_le.mp h).2 (le_refl a)
theorem not_le_of_lt {a b : K} (h : a <ₖ b) : ¬ (b ≤ₖ a) := (lt_iff_le_not_le.mp h).2
theorem not_lt_of_le {a b : K} (h : a ≤ₖ b) : ¬ (b <ₖ a) := fun hlt => not_le_of_lt hlt h

theorem lt_of_not_le {a b : K} (h : ¬ (b ≤ₖ a)) : a <ₖ b := by
  rcases le_total a b with hab | hba
  · exact lt_iff_le_not_le.mpr ⟨hab, h⟩
  · exact absurd hba h

theorem lt_or_ge (a b : K) : a <ₖ b ∨ b ≤ₖ a := by
  by_cases h : b ≤ₖ a
  · exact Or.inr h
  · exact Or.inl (lt_of_not_le h)

theorem lt_trans {a b c : K} (h1 : a <ₖ b) (h2 : b <ₖ c) : a <ₖ c := by
  refine lt_iff_le_not_le.mpr ⟨le_trans (le_of_lt h1) (le_of_lt h2), ?_⟩
  intro hca
  exact (not_le_of_lt h1) (le_trans (le_of_lt h2) hca)

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≤ₖ b) (h2 : b <ₖ c) : a <ₖ c := by
  refine lt_iff_le_not_le.mpr ⟨le_trans h1 (le_of_lt h2), ?_⟩
  intro hca
  exact not_le_of_lt h2 (le_trans hca h1)

theorem lt_of_lt_of_le {a b c : K} (h1 : a <ₖ b) (h2 : b ≤ₖ c) : a <ₖ c := by
  refine lt_iff_le_not_le.mpr ⟨le_trans (le_of_lt h1) h2, ?_⟩
  intro hca
  exact not_le_of_lt h1 (le_trans h2 hca)

theorem add_lt_add_left {a b : K} (h : a <ₖ b) (c : K) : (c +ₖ a) <ₖ (c +ₖ b) := by
  refine lt_iff_le_not_le.mpr ⟨add_le_add_left (le_of_lt h) c, ?_⟩
  intro hcb
  have h1 := add_le_add_left hcb (negₖ c)
  rw [← CommField.add_assoc, ← CommField.add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {a b : K} (h : a <ₖ b) (c : K) : (a +ₖ c) <ₖ (b +ₖ c) := by
  rw [CommField.add_comm a c, CommField.add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add {a b c d : K} (h1 : a <ₖ b) (h2 : c <ₖ d) : (a +ₖ c) <ₖ (b +ₖ d) :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem neg_nonneg_of_nonpos {a : K} (h : a ≤ₖ 𝟘) : 𝟘 ≤ₖ (negₖ a) := by
  have h1 := add_le_add_right h (negₖ a)
  rw [add_neg_cancel, zero_add] at h1
  exact h1

theorem nonpos_of_neg_nonneg {a : K} (h : 𝟘 ≤ₖ (negₖ a)) : a ≤ₖ 𝟘 := by
  have h1 := add_le_add_right h a
  rw [zero_add, neg_add_cancel] at h1
  exact h1

theorem neg_pos_of_neg {a : K} (h : a <ₖ 𝟘) : 𝟘 <ₖ (negₖ a) := by
  have h1 := add_lt_add_right h (negₖ a)
  rw [add_neg_cancel, zero_add] at h1
  exact h1

theorem sub_nonneg {a b : K} : 𝟘 ≤ₖ (a -ₖ b) ↔ b ≤ₖ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    dsimp [fsub] at h1
    rw [zero_add, CommField.add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (negₖ b)
    rw [add_neg_cancel] at h1
    exact h1

theorem sub_pos {a b : K} : 𝟘 <ₖ (a -ₖ b) ↔ b <ₖ a := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    dsimp [fsub] at h1
    rw [zero_add, CommField.add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (negₖ b)
    rw [add_neg_cancel] at h1
    exact h1

theorem mul_nonneg {a b : K} (ha : 𝟘 ≤ₖ a) (hb : 𝟘 ≤ₖ b) : 𝟘 ≤ₖ (a *ₖ b) :=
  LinearOrderedField.mul_nonneg a b ha hb

theorem sq_nonneg (a : K) : 𝟘 ≤ₖ (a *ₖ a) := by
  rcases le_total 𝟘 a with ha | ha
  · exact mul_nonneg ha ha
  · have hna : 𝟘 ≤ₖ (negₖ a) := neg_nonneg_of_nonpos ha
    have h := mul_nonneg hna hna
    rw [neg_mul_neg] at h
    exact h

theorem zero_le_one : (𝟘 : K) ≤ₖ 𝟙 := by
  have h := sq_nonneg (𝟙 : K)
  rw [mul_one] at h
  exact h

theorem zero_lt_one : (𝟘 : K) <ₖ 𝟙 := by
  refine lt_iff_le_not_le.mpr ⟨zero_le_one, ?_⟩
  intro h10
  exact CommField.zero_ne_one (le_antisymm zero_le_one h10)

theorem ofNatK_pos (n : Nat) (hn : 0 < n) : (𝟘 : K) <ₖ ofNatK n := by
  induction n with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero => simpa [ofNatK] using zero_lt_one
    | succ m =>
      have hm := ih (Nat.succ_pos m)
      have h1 : (𝟘 : K) +ₖ 𝟙 <ₖ ofNatK (m + 1) +ₖ 𝟙 := add_lt_add_right hm 𝟙
      rw [zero_add] at h1
      exact lt_trans zero_lt_one h1

theorem ofNatK_ne_zero (n : Nat) (hn : 0 < n) : (ofNatK n : K) ≠ 𝟘 :=
  (ne_of_lt (ofNatK_pos n hn)).symm

theorem add_nonneg {a b : K} (ha : 𝟘 ≤ₖ a) (hb : 𝟘 ≤ₖ b) : 𝟘 ≤ₖ (a +ₖ b) := by
  have h := add_le_add ha hb
  rw [zero_add] at h
  exact h

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : 𝟘 <ₖ a) (hb : 𝟘 ≤ₖ b) : 𝟘 <ₖ (a +ₖ b) :=
  lt_of_lt_of_le ha (by simpa [add_zero] using add_le_add_left hb a)

theorem add_pos_of_nonneg_of_pos {a b : K} (ha : 𝟘 ≤ₖ a) (hb : 𝟘 <ₖ b) : 𝟘 <ₖ (a +ₖ b) := by
  rw [CommField.add_comm]; exact add_pos_of_pos_of_nonneg hb ha

theorem add_pos {a b : K} (ha : 𝟘 <ₖ a) (hb : 𝟘 <ₖ b) : 𝟘 <ₖ (a +ₖ b) :=
  add_pos_of_pos_of_nonneg ha (le_of_lt hb)

theorem mul_pos {a b : K} (ha : 𝟘 <ₖ a) (hb : 𝟘 <ₖ b) : 𝟘 <ₖ (a *ₖ b) := by
  refine lt_iff_le_not_le.mpr ⟨mul_nonneg (le_of_lt ha) (le_of_lt hb), ?_⟩
  intro hle
  have heq : a *ₖ b = 𝟘 := le_antisymm hle (mul_nonneg (le_of_lt ha) (le_of_lt hb))
  rcases mul_eq_zero.mp heq with rfl | rfl
  · exact ne_of_lt ha rfl
  · exact ne_of_lt hb rfl

theorem inv_pos {a : K} (ha : 𝟘 <ₖ a) : 𝟘 <ₖ CommField.inv a := by
  rcases lt_or_ge 𝟘 (CommField.inv a) with hpos | hle
  · exact hpos
  · exfalso
    have hna : 𝟘 ≤ₖ negₖ (CommField.inv a) := neg_nonneg_of_nonpos hle
    have hprod : 𝟘 ≤ₖ a *ₖ (negₖ (CommField.inv a)) := mul_nonneg (le_of_lt ha) hna
    rw [mul_neg, mul_inv_cancel (ne_of_lt ha).symm] at hprod
    have h1 := add_le_add_left hprod 𝟙
    rw [add_zero, add_neg_cancel] at h1
    exact not_le_of_lt zero_lt_one h1

theorem div_pos {a b : K} (ha : 𝟘 <ₖ a) (hb : 𝟘 <ₖ b) : 𝟘 <ₖ (a /ₖ b) :=
  mul_pos ha (inv_pos hb)

theorem mul_le_mul_of_nonneg_right {a b c : K} (hab : a ≤ₖ b) (hc : 𝟘 ≤ₖ c) : (a *ₖ c) ≤ₖ (b *ₖ c) := by
  apply sub_nonneg.mp
  rw [← sub_mul]
  exact mul_nonneg (sub_nonneg.mpr hab) hc

theorem mul_le_mul_of_nonneg_left {a b c : K} (hab : a ≤ₖ b) (hc : 𝟘 ≤ₖ c) : (c *ₖ a) ≤ₖ (c *ₖ b) := by
  rw [CommField.mul_comm c a, CommField.mul_comm c b]
  exact mul_le_mul_of_nonneg_right hab hc

theorem mul_lt_mul_of_pos_right {a b c : K} (hab : a <ₖ b) (hc : 𝟘 <ₖ c) : (a *ₖ c) <ₖ (b *ₖ c) :=
  sub_pos.mp (by rw [← sub_mul]; exact mul_pos (sub_pos.mpr hab) hc)

theorem mul_lt_mul_of_pos_left {a b c : K} (hab : a <ₖ b) (hc : 𝟘 <ₖ c) : (c *ₖ a) <ₖ (c *ₖ b) := by
  rw [CommField.mul_comm c a, CommField.mul_comm c b]
  exact mul_lt_mul_of_pos_right hab hc

theorem div_lt_div_of_pos_right {a b c : K} (hab : a <ₖ b) (hc : 𝟘 <ₖ c) : (a /ₖ c) <ₖ (b /ₖ c) :=
  mul_lt_mul_of_pos_right hab (inv_pos hc)

theorem lt_of_mul_lt_mul_of_nonneg_right {a b c : K} (h : a *ₖ c <ₖ b *ₖ c) (hc : 𝟘 ≤ₖ c) : a <ₖ b := by
  by_cases hc0 : c = 𝟘
  · subst hc0; rw [mul_zero, mul_zero] at h; exact absurd rfl (ne_of_lt h)
  · have hcpos : 𝟘 <ₖ c := lt_iff_le_not_le.mpr ⟨hc, fun hc' => hc0 (le_antisymm hc' hc)⟩
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hcpos)
    rw [CommField.mul_assoc, mul_inv_cancel hc0, mul_one, CommField.mul_assoc, mul_inv_cancel hc0, mul_one] at h1
    exact h1

theorem sq_eq_zero_iff {a : K} : a *ₖ a = 𝟘 ↔ a = 𝟘 :=
  ⟨fun h => (mul_eq_zero.mp h).elim id id, fun h => by rw [h, zero_mul]⟩

theorem add_eq_zero_of_nonneg {a b : K} (ha : 𝟘 ≤ₖ a) (hb : 𝟘 ≤ₖ b) (hab : a +ₖ b = 𝟘) :
    a = 𝟘 ∧ b = 𝟘 := by
  have ha0 : a ≤ₖ 𝟘 := by
    have h1 := add_le_add_left hb a
    rw [add_zero, hab] at h1
    exact h1
  have haeq : a = 𝟘 := le_antisymm ha0 ha
  subst haeq
  rw [zero_add] at hab
  exact ⟨rfl, hab⟩

theorem sum_sq_nonneg {α : Type} (l : List α) (f : α → K) :
    𝟘 ≤ₖ (l.map (fun x => f x *ₖ f x)).foldr (· +ₖ ·) 𝟘 := by
  induction l with
  | nil => exact le_refl 𝟘
  | cons x xs ih => exact add_nonneg (sq_nonneg (f x)) ih

theorem sum_sq_eq_zero_iff {α : Type} (l : List α) (f : α → K) :
    (l.map (fun x => f x *ₖ f x)).foldr (· +ₖ ·) 𝟘 = 𝟘 ↔ ∀ x ∈ l, f x = 𝟘 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    dsimp only [List.map, List.foldr]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := add_eq_zero_of_nonneg (sq_nonneg (f x)) (sum_sq_nonneg xs f) h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hys
      · exact sq_eq_zero_iff.mp h1
      · exact ih.mp h2 y hys
    · intro h
      have hx := h x (List.mem_cons_self)
      have hxs : ∀ y ∈ xs, f y = 𝟘 := fun y hy => h y (List.mem_cons_of_mem _ hy)
      rw [hx, zero_mul, zero_add, ih.mpr hxs]

end OrderedFieldLemmas

/-! ## Section 2: Concrete Fields `MyRat` (`ℚ`) and `F2` (`𝔽₂`) -/

structure RatRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def ratEquiv (a b : RatRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem ratEquiv_refl (a : RatRaw) : ratEquiv a a := rfl
theorem ratEquiv_symm {a b : RatRaw} (h : ratEquiv a b) : ratEquiv b a := h.symm
theorem ratEquiv_trans {a b c : RatRaw} (h1 : ratEquiv a b) (h2 : ratEquiv b c) : ratEquiv a c := by
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  apply Int.eq_of_mul_eq_mul_right hb
  calc a.num * (c.den : Int) * (b.den : Int)
      = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
    _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]

instance ratSetoid : Setoid RatRaw where
  r := ratEquiv
  iseqv := ⟨ratEquiv_refl, ratEquiv_symm, ratEquiv_trans⟩

abbrev MyRat : Type := Quotient ratSetoid

namespace MyRat

def mk (n : Int) (d : Nat) (hd : 0 < d := by decide) : MyRat :=
  Quotient.mk ratSetoid ⟨n, d, hd⟩

def zeroR : MyRat := mk 0 1 (by decide)
def oneR : MyRat := mk 1 1 (by decide)

def addRaw (a b : RatRaw) : RatRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : RatRaw) : RatRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : RatRaw) : RatRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def invRaw (a : RatRaw) : RatRaw :=
  if h : a.num > 0 then ⟨a.den, a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else ⟨0, 1, by decide⟩

def leRaw (a b : RatRaw) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem int_pos_of_mul_pos_right {a b : Int} (hb : 0 < b) (hab : 0 < a * b) : 0 < a := by
  by_cases ha : 0 < a
  · exact ha
  · have hle : a ≤ 0 := by omega
    have hm : a * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hb)
    exact False.elim (by omega)

theorem int_neg_of_mul_neg_right {a b : Int} (hb : 0 < b) (hab : a * b < 0) : a < 0 := by
  by_cases ha : a < 0
  · exact ha
  · have hge : 0 ≤ a := by omega
    have hm : 0 ≤ a * b := Int.mul_nonneg hge (Int.le_of_lt hb)
    exact False.elim (by omega)

theorem int_eq_zero_of_mul_eq_zero_right {a b : Int} (hb : b ≠ 0) (hab : a * b = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp hab with ha | hb0
  · exact ha
  · exact absurd hb0 hb

theorem int_le_of_mul_le_mul_right {x y k : Int} (hk : 0 < k) (h : x * k ≤ y * k) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hgt : y < x := by omega
    have h1 : y * k < x * k := Int.mul_lt_mul_of_pos_right hgt hk
    exact False.elim (by omega)

theorem natCast_pos_of_pos {n : Nat} (hn : 0 < n) : (0 : Int) < (n : Int) := by
  omega

theorem add_wd {a1 a2 b1 b2 : RatRaw} (ha : ratEquiv a1 a2) (hb : ratEquiv b1 b2) :
    ratEquiv (addRaw a1 b1) (addRaw a2 b2) := by
  dsimp [ratEquiv, addRaw] at *
  have h1 : (a1.num * ↑b1.den + b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) =
      (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) + (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by
    rw [Int.add_mul]
    congr 1 <;> ac_rfl
  have h2 : (a2.num * ↑b2.den + b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) =
      (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) + (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by
    rw [Int.add_mul]
    congr 1 <;> ac_rfl
  rw [h1, h2, ha, hb]

theorem neg_wd {a1 a2 : RatRaw} (ha : ratEquiv a1 a2) : ratEquiv (negRaw a1) (negRaw a2) := by
  dsimp [ratEquiv, negRaw] at *
  rw [Int.neg_mul, ha, Int.neg_mul]

theorem mul_wd {a1 a2 b1 b2 : RatRaw} (ha : ratEquiv a1 a2) (hb : ratEquiv b1 b2) :
    ratEquiv (mulRaw a1 b1) (mulRaw a2 b2) := by
  dsimp [ratEquiv, mulRaw] at *
  calc (a1.num * b1.num) * (↑a2.den * ↑b2.den)
      = (a1.num * ↑a2.den) * (b1.num * ↑b2.den) := by ac_rfl
    _ = (a2.num * ↑a1.den) * (b2.num * ↑b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (↑a1.den * ↑b1.den) := by ac_rfl

theorem inv_wd {a1 a2 : RatRaw} (ha : ratEquiv a1 a2) : ratEquiv (invRaw a1) (invRaw a2) := by
  dsimp [ratEquiv, invRaw] at *
  have hd1 : (0 : Int) < a1.den := natCast_pos_of_pos a1.den_pos
  have hd2 : (0 : Int) < a2.den := natCast_pos_of_pos a2.den_pos
  by_cases h1p : a1.num > 0
  · have hpos : 0 < a2.num * ↑a1.den := by rw [← ha]; exact Int.mul_pos h1p hd2
    have h2p : a2.num > 0 := int_pos_of_mul_pos_right hd1 hpos
    simp only [h1p, ↓reduceDIte, h2p]
    have e1 : ((a1.num.toNat : Nat) : Int) = a1.num := by omega
    have e2 : ((a2.num.toNat : Nat) : Int) = a2.num := by omega
    rw [e1, e2, Int.mul_comm (↑a1.den) a2.num, Int.mul_comm (↑a2.den) a1.num, ha]
  · by_cases h1n : a1.num < 0
    · have hneg : a2.num * ↑a1.den < 0 := by rw [← ha]; exact Int.mul_neg_of_neg_of_pos h1n hd2
      have h2n : a2.num < 0 := int_neg_of_mul_neg_right hd1 hneg
      have h2p : ¬ a2.num > 0 := by omega
      simp only [h1p, ↓reduceDIte, h1n, h2p, h2n]
      have e1 : (((-a1.num).toNat : Nat) : Int) = -a1.num := by omega
      have e2 : (((-a2.num).toNat : Nat) : Int) = -a2.num := by omega
      rw [e1, e2, Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.mul_neg,
          Int.mul_comm (↑a1.den) a2.num, Int.mul_comm (↑a2.den) a1.num, ha]
    · have h1z : a1.num = 0 := by omega
      rw [h1z, Int.zero_mul] at ha
      have h2z : a2.num = 0 := int_eq_zero_of_mul_eq_zero_right (by omega) ha.symm
      have h2p : ¬ a2.num > 0 := by omega
      have h2n : ¬ a2.num < 0 := by omega
      simp [h1p, h1n, h2p, h2n]

theorem le_wd {a1 a2 b1 b2 : RatRaw} (ha : ratEquiv a1 a2) (hb : ratEquiv b1 b2) :
    leRaw a1 b1 ↔ leRaw a2 b2 := by
  dsimp [ratEquiv, leRaw] at *
  have hd1 : (0 : Int) < ↑a1.den * ↑b1.den := Int.mul_pos (natCast_pos_of_pos a1.den_pos) (natCast_pos_of_pos b1.den_pos)
  have hd2 : (0 : Int) < ↑a2.den * ↑b2.den := Int.mul_pos (natCast_pos_of_pos a2.den_pos) (natCast_pos_of_pos b2.den_pos)
  have mul_pos_iff : ∀ {x y k : Int}, 0 < k → (x ≤ y ↔ x * k ≤ y * k) := fun hk =>
    ⟨fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hk), int_le_of_mul_le_mul_right hk⟩
  rw [mul_pos_iff hd2]
  have eL : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) := by
    calc a1.num * ↑b1.den * (↑a2.den * ↑b2.den)
        = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) := by ac_rfl
      _ = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) := by rw [ha]
      _ = (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) := by ac_rfl
  have eR : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by
    calc b1.num * ↑a1.den * (↑a2.den * ↑b2.den)
        = (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by ac_rfl
      _ = (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by rw [hb]
      _ = (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by ac_rfl
  rw [eL, eR, ← mul_pos_iff hd1]

def addR : MyRat → MyRat → MyRat :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (addRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (add_wd ha hb))

def negR : MyRat → MyRat :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (negRaw a))
    (fun _ _ ha => Quotient.sound (neg_wd ha))

def mulR : MyRat → MyRat → MyRat :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (mulRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mul_wd ha hb))

def invR : MyRat → MyRat :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (invRaw a))
    (fun _ _ ha => Quotient.sound (inv_wd ha))

def leR : MyRat → MyRat → Prop :=
  Quotient.lift₂ leRaw (fun _ _ _ _ ha hb => propext (le_wd ha hb))

def ltR (a b : MyRat) : Prop := leR a b ∧ ¬ leR b a

theorem add_assocR (a b c : MyRat) : addR (addR a b) c = addR a (addR b c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change ratEquiv _ _
  dsimp [ratEquiv, addRaw]
  simp only [Int.add_mul]
  rw [Int.add_assoc]
  congr 1
  · ac_rfl
  · congr 1 <;> ac_rfl

theorem add_commR (a b : MyRat) : addR a b = addR b a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  change ratEquiv _ _
  dsimp [ratEquiv, addRaw]
  rw [Int.add_comm (x.num * ↑y.den), Int.mul_comm ↑y.den ↑x.den]

theorem zero_addR (a : MyRat) : addR zeroR a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change ratEquiv _ _
  dsimp [ratEquiv, addRaw, zeroR, mk]
  simp [Int.zero_mul, Int.one_mul]

theorem add_neg_cancelR (a : MyRat) : addR a (negR a) = zeroR := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change ratEquiv _ _
  dsimp [ratEquiv, addRaw, negRaw, zeroR, mk]
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem mul_assocR (a b c : MyRat) : mulR (mulR a b) c = mulR a (mulR b c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change ratEquiv _ _
  dsimp [ratEquiv, mulRaw]
  ac_rfl

theorem mul_commR (a b : MyRat) : mulR a b = mulR b a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  change ratEquiv _ _
  dsimp [ratEquiv, mulRaw]
  ac_rfl

theorem one_mulR (a : MyRat) : mulR oneR a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change ratEquiv _ _
  dsimp [ratEquiv, mulRaw, oneR, mk]
  simp [Int.one_mul]

theorem left_distribR (a b c : MyRat) : mulR a (addR b c) = addR (mulR a b) (mulR a c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change ratEquiv _ _
  dsimp [ratEquiv, mulRaw, addRaw]
  simp only [Int.mul_add, Int.add_mul]
  congr 1 <;> ac_rfl

theorem mul_inv_cancelR (a : MyRat) (ha : a ≠ zeroR) : mulR a (invR a) = oneR := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  have hx0 : x.num ≠ 0 := by
    intro hz
    apply hx
    apply Quotient.sound
    change ratEquiv _ _
    dsimp [ratEquiv, zeroR, mk]
    rw [hz, Int.zero_mul, Int.zero_mul]
  apply Quotient.sound
  change ratEquiv _ _
  dsimp [ratEquiv, mulRaw, invRaw, oneR, mk]
  by_cases hxp : x.num > 0
  · simp only [hxp, ↓reduceDIte]
    have ex : ((x.num.toNat : Nat) : Int) = x.num := by omega
    rw [Int.mul_one, Int.one_mul, ex, Int.mul_comm]
  · have hxn : x.num < 0 := by omega
    simp only [hxp, ↓reduceDIte, hxn]
    have ex : (((-x.num).toNat : Nat) : Int) = -x.num := by omega
    rw [Int.mul_one, Int.one_mul, ex, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem inv_zeroR : invR zeroR = zeroR := by
  apply Quotient.sound
  change ratEquiv _ _
  dsimp [ratEquiv, invRaw, zeroR, mk]

theorem zero_ne_oneR : zeroR ≠ oneR := by
  intro h
  have h1 := Quotient.exact h
  change ratEquiv _ _ at h1
  dsimp [ratEquiv, zeroR, oneR, mk] at h1
  omega

theorem le_reflR (a : MyRat) : leR a a :=
  Quotient.inductionOn a (fun x => by change leRaw x x; exact Int.le_refl _)

theorem le_transR (a b c : MyRat) : leR a b → leR b c → leR a c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_)
  change leRaw x y at h1
  change leRaw y z at h2
  change leRaw x z
  dsimp [leRaw] at *
  have hy : (0 : Int) < ↑y.den := natCast_pos_of_pos y.den_pos
  have m1 : (x.num * ↑y.den) * ↑z.den ≤ (y.num * ↑x.den) * ↑z.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (natCast_pos_of_pos z.den_pos))
  have m2 : (y.num * ↑z.den) * ↑x.den ≤ (z.num * ↑y.den) * ↑x.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (natCast_pos_of_pos x.den_pos))
  rw [show (y.num * ↑x.den) * ↑z.den = (y.num * ↑z.den) * ↑x.den by ac_rfl] at m1
  have m3 : (x.num * ↑z.den) * ↑y.den ≤ (z.num * ↑x.den) * ↑y.den := by
    calc (x.num * ↑z.den) * ↑y.den
        = (x.num * ↑y.den) * ↑z.den := by ac_rfl
      _ ≤ (y.num * ↑z.den) * ↑x.den := m1
      _ ≤ (z.num * ↑y.den) * ↑x.den := m2
      _ = (z.num * ↑x.den) * ↑y.den := by ac_rfl
  exact int_le_of_mul_le_mul_right hy m3

theorem le_antisymmR (a b : MyRat) : leR a b → leR b a → a = b := by
  refine Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound ?_)
  change leRaw x y at h1
  change leRaw y x at h2
  change ratEquiv x y
  dsimp [leRaw, ratEquiv] at *
  exact Int.le_antisymm h1 h2

theorem le_totalR (a b : MyRat) : leR a b ∨ leR b a := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  change leRaw x y ∨ leRaw y x
  dsimp [leRaw]
  exact Int.le_total _ _

theorem add_le_add_leftR (a b c : MyRat) : leR a b → leR (addR c a) (addR c b) := by
  refine Quotient.inductionOn₃ a b c (fun x y z h => ?_)
  change leRaw x y at h
  change leRaw (addRaw z x) (addRaw z y)
  dsimp [leRaw, addRaw] at *
  rw [Int.add_mul, Int.add_mul]
  have h1 : (z.num * ↑x.den) * (↑z.den * ↑y.den) = (z.num * ↑y.den) * (↑z.den * ↑x.den) := by ac_rfl
  have h2 : (x.num * ↑z.den) * (↑z.den * ↑y.den) ≤ (y.num * ↑z.den) * (↑z.den * ↑x.den) := by
    have hzd : (0 : Int) ≤ ↑z.den * ↑z.den := Int.mul_nonneg (Int.le_of_lt (natCast_pos_of_pos z.den_pos)) (Int.le_of_lt (natCast_pos_of_pos z.den_pos))
    have hm := Int.mul_le_mul_of_nonneg_right h hzd
    rw [show (x.num * ↑y.den) * (↑z.den * ↑z.den) = (x.num * ↑z.den) * (↑z.den * ↑y.den) by ac_rfl,
        show (y.num * ↑x.den) * (↑z.den * ↑z.den) = (y.num * ↑z.den) * (↑z.den * ↑x.den) by ac_rfl] at hm
    exact hm
  rw [h1]
  exact Int.add_le_add_left h2 _

theorem mul_nonnegR (a b : MyRat) : leR zeroR a → leR zeroR b → leR zeroR (mulR a b) := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_)
  change leRaw ⟨0, 1, by decide⟩ x at hx
  change leRaw ⟨0, 1, by decide⟩ y at hy
  change leRaw ⟨0, 1, by decide⟩ (mulRaw x y)
  dsimp [leRaw, mulRaw] at *
  rw [Int.zero_mul, Int.mul_one] at *
  exact Int.mul_nonneg hx hy

instance : LinearOrderedField MyRat where
  zero := zeroR
  one := oneR
  add := addR
  neg := negR
  mul := mulR
  inv := invR
  add_assoc := add_assocR
  add_comm := add_commR
  zero_add := zero_addR
  add_neg_cancel := add_neg_cancelR
  mul_assoc := mul_assocR
  mul_comm := mul_commR
  one_mul := one_mulR
  left_distrib := left_distribR
  mul_inv_cancel := mul_inv_cancelR
  inv_zero := inv_zeroR
  zero_ne_one := zero_ne_oneR
  le := leR
  lt := ltR
  le_refl := le_reflR
  le_trans := le_transR
  le_antisymm := le_antisymmR
  le_total := le_totalR
  lt_iff_le_not_le _ _ := Iff.rfl
  add_le_add_left := add_le_add_leftR
  mul_nonneg := mul_nonnegR

end MyRat

/-- Finite field `𝔽₂` implemented on `Bool`. -/
abbrev F2 : Type := Bool

instance : CommField F2 where
  zero := false
  one := true
  add := xor
  neg := fun x => x
  mul := and
  inv := fun x => x
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg_cancel := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  inv_zero := rfl
  zero_ne_one := by decide

section ACInstances

instance {K : Type} [CommField K] : Std.Associative (CommField.add (K := K)) :=
  ⟨CommField.add_assoc⟩
instance {K : Type} [CommField K] : Std.Commutative (CommField.add (K := K)) :=
  ⟨CommField.add_comm⟩
instance {K : Type} [CommField K] : Std.Associative (CommField.mul (K := K)) :=
  ⟨CommField.mul_assoc⟩
instance {K : Type} [CommField K] : Std.Commutative (CommField.mul (K := K)) :=
  ⟨CommField.mul_comm⟩

end ACInstances

/-! ## Section 3: Planar Incidence Geometry & Arrangements -/

theorem ite_pos {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem ite_neg {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by simp [h]

section Geometry

open Classical

variable {K : Type} [CommField K]

/-- A point in `K²`. -/
abbrev Point (K : Type) := K × K

/-- A straight line `a*x + b*y = c` in `K²` with `(a, b) ≠ (0, 0)`. -/
structure Line (K : Type) [CommField K] where
  a : K
  b : K
  c : K
  nonzero : a ≠ 𝟘 ∨ b ≠ 𝟘

/-- Point `p` lies on line `l`. -/
def onLine (p : Point K) (l : Line K) : Prop :=
  l.a *ₖ p.1 +ₖ l.b *ₖ p.2 = l.c

/-- Lines `l1` and `l2` are parallel (or coincide): `a1*b2 = a2*b1`. -/
def parallel (l1 l2 : Line K) : Prop :=
  l1.a *ₖ l2.b = l2.a *ₖ l1.b

/-- Lines `l1` and `l2` represent the same geometric line (nonzero scalar multiple). -/
def sameLine (l1 l2 : Line K) : Prop :=
  ∃ t : K, t ≠ 𝟘 ∧ l2.a = t *ₖ l1.a ∧ l2.b = t *ₖ l1.b ∧ l2.c = t *ₖ l1.c

theorem sameLine_refl (l : Line K) : sameLine l l :=
  ⟨𝟙, one_ne_zero, (one_mul _).symm, (one_mul _).symm, (one_mul _).symm⟩

theorem sameLine_symm {l1 l2 : Line K} (h : sameLine l1 l2) : sameLine l2 l1 := by
  obtain ⟨t, ht, ha, hb, hc⟩ := h
  refine ⟨CommField.inv t, inv_ne_zero ht, ?_, ?_, ?_⟩
  · rw [ha, ← CommField.mul_assoc, inv_mul_cancel ht, one_mul]
  · rw [hb, ← CommField.mul_assoc, inv_mul_cancel ht, one_mul]
  · rw [hc, ← CommField.mul_assoc, inv_mul_cancel ht, one_mul]

theorem sameLine_trans {l1 l2 l3 : Line K} (h12 : sameLine l1 l2) (h23 : sameLine l2 l3) :
    sameLine l1 l3 := by
  obtain ⟨t1, ht1, ha1, hb1, hc1⟩ := h12
  obtain ⟨t2, ht2, ha2, hb2, hc2⟩ := h23
  refine ⟨t2 *ₖ t1, mul_ne_zero ht2 ht1, ?_, ?_, ?_⟩
  · rw [ha2, ha1, CommField.mul_assoc]
  · rw [hb2, hb1, CommField.mul_assoc]
  · rw [hc2, hc1, CommField.mul_assoc]

theorem onLine_congr {l1 l2 : Line K} (h : sameLine l1 l2) (p : Point K) :
    onLine p l1 ↔ onLine p l2 := by
  obtain ⟨t, ht, ha, hb, hc⟩ := h
  constructor
  · intro hp
    dsimp [onLine] at *
    rw [ha, hb, hc, CommField.mul_assoc, CommField.mul_assoc, ← CommField.left_distrib, hp]
  · intro hp
    dsimp [onLine] at *
    rw [ha, hb, hc, CommField.mul_assoc, CommField.mul_assoc, ← CommField.left_distrib] at hp
    have h1 := congrArg (CommField.inv t *ₖ ·) hp
    rw [← CommField.mul_assoc, inv_mul_cancel ht, one_mul,
        ← CommField.mul_assoc, inv_mul_cancel ht, one_mul] at h1
    exact h1

theorem parallel_refl (l : Line K) : parallel l l := rfl
theorem parallel_symm {l1 l2 : Line K} (h : parallel l1 l2) : parallel l2 l1 := h.symm

theorem parallel_trans {l1 l2 l3 : Line K} (h12 : parallel l1 l2) (h23 : parallel l2 l3) :
    parallel l1 l3 := by
  rcases l2.nonzero with ha2 | hb2
  · have hmul : l2.a *ₖ (l1.a *ₖ l3.b) = l2.a *ₖ (l3.a *ₖ l1.b) := by
      calc l2.a *ₖ (l1.a *ₖ l3.b)
          = l1.a *ₖ (l2.a *ₖ l3.b) := by ac_rfl
        _ = l1.a *ₖ (l3.a *ₖ l2.b) := by rw [h23]
        _ = l3.a *ₖ (l1.a *ₖ l2.b) := by ac_rfl
        _ = l3.a *ₖ (l2.a *ₖ l1.b) := by rw [h12]
        _ = l2.a *ₖ (l3.a *ₖ l1.b) := by ac_rfl
    have hinv := congrArg (CommField.inv l2.a *ₖ ·) hmul
    rw [← CommField.mul_assoc, inv_mul_cancel ha2, one_mul,
        ← CommField.mul_assoc, inv_mul_cancel ha2, one_mul] at hinv
    exact hinv
  · have hmul : l2.b *ₖ (l1.a *ₖ l3.b) = l2.b *ₖ (l3.a *ₖ l1.b) := by
      calc l2.b *ₖ (l1.a *ₖ l3.b)
          = l3.b *ₖ (l1.a *ₖ l2.b) := by ac_rfl
        _ = l3.b *ₖ (l2.a *ₖ l1.b) := by rw [h12]
        _ = l1.b *ₖ (l2.a *ₖ l3.b) := by ac_rfl
        _ = l1.b *ₖ (l3.a *ₖ l2.b) := by rw [h23]
        _ = l2.b *ₖ (l3.a *ₖ l1.b) := by ac_rfl
    have hinv := congrArg (CommField.inv l2.b *ₖ ·) hmul
    rw [← CommField.mul_assoc, inv_mul_cancel hb2, one_mul,
        ← CommField.mul_assoc, inv_mul_cancel hb2, one_mul] at hinv
    exact hinv

theorem parallel_congr_left {l1 l1' l2 : Line K} (hs : sameLine l1 l1') :
    parallel l1 l2 ↔ parallel l1' l2 := by
  obtain ⟨t, ht, ha, hb, _⟩ := hs
  dsimp [parallel]
  constructor
  · intro h; rw [ha, hb]; calc t *ₖ l1.a *ₖ l2.b = t *ₖ (l1.a *ₖ l2.b) := by ac_rfl
      _ = t *ₖ (l2.a *ₖ l1.b) := by rw [h]
      _ = l2.a *ₖ (t *ₖ l1.b) := by ac_rfl
  · intro h
    rw [ha, hb] at h
    have hmul : t *ₖ (l1.a *ₖ l2.b) = t *ₖ (l2.a *ₖ l1.b) := by
      calc t *ₖ (l1.a *ₖ l2.b) = t *ₖ l1.a *ₖ l2.b := by ac_rfl
        _ = l2.a *ₖ (t *ₖ l1.b) := h
        _ = t *ₖ (l2.a *ₖ l1.b) := by ac_rfl
    have hinv := congrArg (CommField.inv t *ₖ ·) hmul
    rw [← CommField.mul_assoc, inv_mul_cancel ht, one_mul,
        ← CommField.mul_assoc, inv_mul_cancel ht, one_mul] at hinv
    exact hinv

theorem parallel_congr_right {l1 l2 l2' : Line K} (hs : sameLine l2 l2') :
    parallel l1 l2 ↔ parallel l1 l2' := by
  rw [show parallel l1 l2 ↔ parallel l2 l1 from ⟨parallel_symm, parallel_symm⟩,
      show parallel l1 l2' ↔ parallel l2' l1 from ⟨parallel_symm, parallel_symm⟩]
  exact parallel_congr_left hs

theorem sameLine_of_parallel_of_onLine {l1 l2 : Line K} (hp : parallel l1 l2)
    {p : Point K} (h1 : onLine p l1) (h2 : onLine p l2) : sameLine l1 l2 := by
  dsimp [parallel, onLine] at *
  rcases l1.nonzero with ha1 | hb1
  · have ha2 : l2.a ≠ 𝟘 := by
      intro haz
      rw [haz, zero_mul] at hp
      rcases mul_eq_zero.mp hp with ha1z | hb2z
      · exact ha1 ha1z
      · exact l2.nonzero.elim (· haz) (· hb2z)
    refine ⟨l2.a /ₖ l1.a, div_ne_zero ha2 ha1, (div_mul_cancel ha1).symm, ?_, ?_⟩
    · calc l2.b
          = (l1.a *ₖ l2.b) /ₖ l1.a := by rw [CommField.mul_comm, fdiv, CommField.mul_assoc, mul_inv_cancel ha1, mul_one]
        _ = (l2.a *ₖ l1.b) /ₖ l1.a := by rw [hp]
        _ = (l2.a /ₖ l1.a) *ₖ l1.b := by rw [fdiv, fdiv]; ac_rfl
    · have hmul : l1.a *ₖ l2.c = l2.a *ₖ l1.c := by
        calc l1.a *ₖ l2.c
            = l1.a *ₖ (l2.a *ₖ p.1 +ₖ l2.b *ₖ p.2) := by rw [h2]
          _ = l2.a *ₖ (l1.a *ₖ p.1) +ₖ (l1.a *ₖ l2.b) *ₖ p.2 := by
              rw [CommField.left_distrib]; congr 1 <;> ac_rfl
          _ = l2.a *ₖ (l1.a *ₖ p.1) +ₖ (l2.a *ₖ l1.b) *ₖ p.2 := by rw [hp]
          _ = l2.a *ₖ (l1.a *ₖ p.1 +ₖ l1.b *ₖ p.2) := by
              rw [CommField.left_distrib]; congr 1 <;> ac_rfl
          _ = l2.a *ₖ l1.c := by rw [h1]
      calc l2.c = (l1.a *ₖ l2.c) /ₖ l1.a := by rw [CommField.mul_comm, fdiv, CommField.mul_assoc, mul_inv_cancel ha1, mul_one]
        _ = (l2.a *ₖ l1.c) /ₖ l1.a := by rw [hmul]
        _ = (l2.a /ₖ l1.a) *ₖ l1.c := by rw [fdiv, fdiv]; ac_rfl
  · have hb2 : l2.b ≠ 𝟘 := by
      intro hbz
      rw [hbz, mul_zero] at hp
      rcases mul_eq_zero.mp hp.symm with ha2z | hb1z
      · exact l2.nonzero.elim (· ha2z) (· hbz)
      · exact hb1 hb1z
    refine ⟨l2.b /ₖ l1.b, div_ne_zero hb2 hb1, ?_, (div_mul_cancel hb1).symm, ?_⟩
    · calc l2.a = (l2.a *ₖ l1.b) /ₖ l1.b := by rw [fdiv, CommField.mul_assoc, mul_inv_cancel hb1, mul_one]
        _ = (l1.a *ₖ l2.b) /ₖ l1.b := by rw [hp]
        _ = (l2.b /ₖ l1.b) *ₖ l1.a := by rw [fdiv, fdiv]; ac_rfl
    · have hmul : l1.b *ₖ l2.c = l2.b *ₖ l1.c := by
        calc l1.b *ₖ l2.c
            = l1.b *ₖ (l2.a *ₖ p.1 +ₖ l2.b *ₖ p.2) := by rw [h2]
          _ = (l2.a *ₖ l1.b) *ₖ p.1 +ₖ l2.b *ₖ (l1.b *ₖ p.2) := by
              rw [CommField.left_distrib]; congr 1 <;> ac_rfl
          _ = (l1.a *ₖ l2.b) *ₖ p.1 +ₖ l2.b *ₖ (l1.b *ₖ p.2) := by rw [hp]
          _ = l2.b *ₖ (l1.a *ₖ p.1 +ₖ l1.b *ₖ p.2) := by
              rw [CommField.left_distrib]; congr 1 <;> ac_rfl
          _ = l2.b *ₖ l1.c := by rw [h1]
      calc l2.c = (l1.b *ₖ l2.c) /ₖ l1.b := by rw [CommField.mul_comm, fdiv, CommField.mul_assoc, mul_inv_cancel hb1, mul_one]
        _ = (l2.b *ₖ l1.c) /ₖ l1.b := by rw [hmul]
        _ = (l2.b /ₖ l1.b) *ₖ l1.c := by rw [fdiv, fdiv]; ac_rfl

theorem parallel_disjoint {l1 l2 : Line K} (hne : ¬ sameLine l1 l2) (hp : parallel l1 l2)
    (p : Point K) (h1 : onLine p l1) (h2 : onLine p l2) : False :=
  hne (sameLine_of_parallel_of_onLine hp h1 h2)

theorem cramer_id1 (a1 b1 c1 a2 b2 c2 : K) :
    a1 *ₖ (c1 *ₖ b2 -ₖ c2 *ₖ b1) +ₖ b1 *ₖ (a1 *ₖ c2 -ₖ a2 *ₖ c1) = c1 *ₖ (a1 *ₖ b2 -ₖ a2 *ₖ b1) := by
  dsimp [fsub]
  rw [CommField.left_distrib, CommField.left_distrib, CommField.left_distrib,
      mul_neg, mul_neg, mul_neg]
  calc (a1 *ₖ (c1 *ₖ b2) +ₖ negₖ (a1 *ₖ (c2 *ₖ b1))) +ₖ
        (b1 *ₖ (a1 *ₖ c2) +ₖ negₖ (b1 *ₖ (a2 *ₖ c1)))
      = (c1 *ₖ (a1 *ₖ b2) +ₖ negₖ (c1 *ₖ (a2 *ₖ b1))) +ₖ
        (b1 *ₖ (a1 *ₖ c2) +ₖ negₖ (b1 *ₖ (a1 *ₖ c2))) := by
          rw [show a1 *ₖ (c1 *ₖ b2) = c1 *ₖ (a1 *ₖ b2) by ac_rfl,
              show a1 *ₖ (c2 *ₖ b1) = b1 *ₖ (a1 *ₖ c2) by ac_rfl,
              show b1 *ₖ (a2 *ₖ c1) = c1 *ₖ (a2 *ₖ b1) by ac_rfl]
          ac_rfl
    _ = c1 *ₖ (a1 *ₖ b2) +ₖ negₖ (c1 *ₖ (a2 *ₖ b1)) := by
          rw [add_neg_cancel, add_zero]

theorem cramer_id2 (a1 b1 c1 a2 b2 c2 : K) :
    a2 *ₖ (c1 *ₖ b2 -ₖ c2 *ₖ b1) +ₖ b2 *ₖ (a1 *ₖ c2 -ₖ a2 *ₖ c1) = c2 *ₖ (a1 *ₖ b2 -ₖ a2 *ₖ b1) := by
  dsimp [fsub]
  rw [CommField.left_distrib, CommField.left_distrib, CommField.left_distrib,
      mul_neg, mul_neg, mul_neg]
  calc (a2 *ₖ (c1 *ₖ b2) +ₖ negₖ (a2 *ₖ (c2 *ₖ b1))) +ₖ
        (b2 *ₖ (a1 *ₖ c2) +ₖ negₖ (b2 *ₖ (a2 *ₖ c1)))
      = (c2 *ₖ (a1 *ₖ b2) +ₖ negₖ (c2 *ₖ (a2 *ₖ b1))) +ₖ
        (a2 *ₖ (c1 *ₖ b2) +ₖ negₖ (a2 *ₖ (c1 *ₖ b2))) := by
          rw [show a2 *ₖ (c2 *ₖ b1) = c2 *ₖ (a2 *ₖ b1) by ac_rfl,
              show b2 *ₖ (a1 *ₖ c2) = c2 *ₖ (a1 *ₖ b2) by ac_rfl,
              show b2 *ₖ (a2 *ₖ c1) = a2 *ₖ (c1 *ₖ b2) by ac_rfl]
          ac_rfl
    _ = c2 *ₖ (a1 *ₖ b2) +ₖ negₖ (c2 *ₖ (a2 *ₖ b1)) := by
          rw [add_neg_cancel, add_zero]

theorem cramer_uniq_x (a1 b1 c1 a2 b2 c2 x y : K)
    (h1 : a1 *ₖ x +ₖ b1 *ₖ y = c1) (h2 : a2 *ₖ x +ₖ b2 *ₖ y = c2) :
    (a1 *ₖ b2 -ₖ a2 *ₖ b1) *ₖ x = c1 *ₖ b2 -ₖ c2 *ₖ b1 := by
  rw [← h1, ← h2]
  dsimp [fsub]
  rw [right_distrib, right_distrib, right_distrib, neg_mul, neg_add,
      show (a1 *ₖ x) *ₖ b2 = (a1 *ₖ b2) *ₖ x by ac_rfl,
      show (b1 *ₖ y) *ₖ b2 = (b1 *ₖ b2) *ₖ y by ac_rfl,
      show (a2 *ₖ x) *ₖ b1 = (a2 *ₖ b1) *ₖ x by ac_rfl,
      show (b2 *ₖ y) *ₖ b1 = (b1 *ₖ b2) *ₖ y by ac_rfl]
  apply Eq.symm
  calc (a1 *ₖ b2) *ₖ x +ₖ (b1 *ₖ b2) *ₖ y +ₖ (negₖ ((a2 *ₖ b1) *ₖ x) +ₖ negₖ ((b1 *ₖ b2) *ₖ y))
      = ((a1 *ₖ b2) *ₖ x +ₖ negₖ ((a2 *ₖ b1) *ₖ x)) +ₖ ((b1 *ₖ b2) *ₖ y +ₖ negₖ ((b1 *ₖ b2) *ₖ y)) := by ac_rfl
    _ = (a1 *ₖ b2) *ₖ x +ₖ negₖ ((a2 *ₖ b1) *ₖ x) := by rw [add_neg_cancel, add_zero]

theorem cramer_uniq_y (a1 b1 c1 a2 b2 c2 x y : K)
    (h1 : a1 *ₖ x +ₖ b1 *ₖ y = c1) (h2 : a2 *ₖ x +ₖ b2 *ₖ y = c2) :
    (a1 *ₖ b2 -ₖ a2 *ₖ b1) *ₖ y = a1 *ₖ c2 -ₖ a2 *ₖ c1 := by
  rw [← h1, ← h2]
  dsimp [fsub]
  rw [right_distrib, neg_mul, CommField.left_distrib, CommField.left_distrib, neg_add,
      show a1 *ₖ (a2 *ₖ x) = (a1 *ₖ a2) *ₖ x by ac_rfl,
      show a1 *ₖ (b2 *ₖ y) = (a1 *ₖ b2) *ₖ y by ac_rfl,
      show a2 *ₖ (a1 *ₖ x) = (a1 *ₖ a2) *ₖ x by ac_rfl,
      show a2 *ₖ (b1 *ₖ y) = (a2 *ₖ b1) *ₖ y by ac_rfl]
  apply Eq.symm
  calc (a1 *ₖ a2) *ₖ x +ₖ (a1 *ₖ b2) *ₖ y +ₖ (negₖ ((a1 *ₖ a2) *ₖ x) +ₖ negₖ ((a2 *ₖ b1) *ₖ y))
      = ((a1 *ₖ b2) *ₖ y +ₖ negₖ ((a2 *ₖ b1) *ₖ y)) +ₖ ((a1 *ₖ a2) *ₖ x +ₖ negₖ ((a1 *ₖ a2) *ₖ x)) := by ac_rfl
    _ = (a1 *ₖ b2) *ₖ y +ₖ negₖ ((a2 *ₖ b1) *ₖ y) := by rw [add_neg_cancel, add_zero]

theorem unique_intersection_of_not_parallel {l1 l2 : Line K} (hnp : ¬ parallel l1 l2) :
    ∃ p : Point K, onLine p l1 ∧ onLine p l2 ∧ ∀ q : Point K, onLine q l1 → onLine q l2 → q = p := by
  let det : K := l1.a *ₖ l2.b -ₖ l2.a *ₖ l1.b
  have hdet : det ≠ 𝟘 := fun hd => hnp (sub_eq_zero_iff.mp hd)
  let px : K := (l1.c *ₖ l2.b -ₖ l2.c *ₖ l1.b) /ₖ det
  let py : K := (l1.a *ₖ l2.c -ₖ l2.a *ₖ l1.c) /ₖ det
  refine ⟨(px, py), ?_, ?_, ?_⟩
  · dsimp [onLine, px, py]
    rw [← mul_div_assoc, ← mul_div_assoc, div_add_div_same]
    exact (div_eq_iff hdet).mpr (cramer_id1 l1.a l1.b l1.c l2.a l2.b l2.c)
  · dsimp [onLine, px, py]
    rw [← mul_div_assoc, ← mul_div_assoc, div_add_div_same]
    exact (div_eq_iff hdet).mpr (cramer_id2 l1.a l1.b l1.c l2.a l2.b l2.c)
  · intro q hq1 hq2
    have hx : px = q.1 := by
      apply Eq.symm; apply eq_div_of_mul_eq hdet
      rw [CommField.mul_comm]
      exact cramer_uniq_x l1.a l1.b l1.c l2.a l2.b l2.c q.1 q.2 hq1 hq2
    have hy : py = q.2 := by
      apply Eq.symm; apply eq_div_of_mul_eq hdet
      rw [CommField.mul_comm]
      exact cramer_uniq_y l1.a l1.b l1.c l2.a l2.b l2.c q.1 q.2 hq1 hq2
    cases q; exact Prod.ext hx.symm hy.symm

/-- An arrangement of construction lines and registration marks in `K²` (Haridis, Rules 1 & 2). -/
structure Arrangement (K : Type) [CommField K] where
  lines : List (Line K)
  points : List (Point K)
  lines_distinct : lines.Pairwise (fun l1 l2 => ¬ sameLine l1 l2)
  points_nodup : points.Nodup
  rule1 : ∀ p ∈ points, ∃ l1 ∈ lines, ∃ l2 ∈ lines, ¬ sameLine l1 l2 ∧ onLine p l1 ∧ onLine p l2
  rule2 : ∀ l1 ∈ lines, ∀ l2 ∈ lines, ¬ parallel l1 l2 → ∃ p ∈ points, onLine p l1 ∧ onLine p l2

/-- An arrangement is a finite linear space if every line has ≥ 2 points of `P` and every
    two distinct points of `P` lie on a line of `L`. -/
def IsLinearSpace (A : Arrangement K) : Prop :=
  (∀ p1 ∈ A.points, ∀ p2 ∈ A.points, p1 ≠ p2 → ∃ l ∈ A.lines, onLine p1 l ∧ onLine p2 l) ∧
  (∀ l ∈ A.lines, ∃ p1 ∈ A.points, ∃ p2 ∈ A.points, p1 ≠ p2 ∧ onLine p1 l ∧ onLine p2 l)

/-- A near-pencil arrangement: one line `l0` passes through `k - 1` points `P \ {p0}`, and
    all other lines connect `p0` to one of those `k - 1` points and contain no other point of `P`. -/
def IsNearPencil (A : Arrangement K) : Prop :=
  ∃ l0 ∈ A.lines, ∃ p0 ∈ A.points, ¬ onLine p0 l0 ∧
    (∀ p ∈ A.points, p ≠ p0 → onLine p l0) ∧
    (∀ l ∈ A.lines, ¬ sameLine l l0 →
      onLine p0 l ∧ ∃ p1 ∈ A.points, p1 ≠ p0 ∧ onLine p1 l0 ∧ onLine p1 l ∧
        ∀ q ∈ A.points, onLine q l → q = p0 ∨ q = p1)

/-- Distinct slope (parallel) representatives of a list of lines. -/
noncomputable def slopeReps : List (Line K) → List (Line K)
  | [] => []
  | l :: ls => if ∃ l' ∈ ls, parallel l l' then slopeReps ls else l :: slopeReps ls

/-- Number of distinct slopes/directions among `L`. -/
noncomputable def numSlopes (L : List (Line K)) : Nat :=
  (slopeReps L).length

theorem slopeReps_sub (L : List (Line K)) : ∀ l ∈ slopeReps L, l ∈ L := by
  induction L with
  | nil => simp [slopeReps]
  | cons x xs ih =>
    intro l hl
    dsimp [slopeReps] at hl
    by_cases h : ∃ l' ∈ xs, parallel x l'
    · rw [ite_pos h] at hl; exact List.mem_cons_of_mem _ (ih l hl)
    · rw [ite_neg h] at hl
      rcases List.mem_cons.mp hl with rfl | hxs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih l hxs)

theorem slopeReps_cov (L : List (Line K)) : ∀ l ∈ L, ∃ r ∈ slopeReps L, parallel l r := by
  induction L with
  | nil => intro l hl; cases hl
  | cons x xs ih =>
    intro l hl
    dsimp [slopeReps]
    by_cases h : ∃ l' ∈ xs, parallel x l'
    · rw [ite_pos h]
      rcases List.mem_cons.mp hl with rfl | hxs
      · obtain ⟨l', hl', hpar⟩ := h
        obtain ⟨r, hr, hpr⟩ := ih l' hl'
        exact ⟨r, hr, parallel_trans hpar hpr⟩
      · exact ih l hxs
    · rw [ite_neg h]
      rcases List.mem_cons.mp hl with rfl | hxs
      · exact ⟨l, List.mem_cons_self, parallel_refl l⟩
      · obtain ⟨r, hr, hpr⟩ := ih l hxs
        exact ⟨r, List.mem_cons_of_mem _ hr, hpr⟩

theorem slopeReps_pairwise (L : List (Line K)) :
    (slopeReps L).Pairwise (fun l1 l2 => ¬ parallel l1 l2) := by
  induction L with
  | nil => simp [slopeReps]
  | cons x xs ih =>
    dsimp [slopeReps]
    by_cases h : ∃ l' ∈ xs, parallel x l'
    · rw [ite_pos h]; exact ih
    · rw [ite_neg h]
      refine List.pairwise_cons.mpr ⟨?_, ih⟩
      intro y hy hpar
      exact h ⟨y, slopeReps_sub xs y hy, hpar⟩

theorem numSlopes_le_length (L : List (Line K)) : numSlopes L ≤ L.length := by
  dsimp [numSlopes]
  induction L with
  | nil => simp [slopeReps]
  | cons x xs ih =>
    dsimp [slopeReps]
    by_cases h : ∃ l' ∈ xs, parallel x l'
    · rw [ite_pos h]; exact Nat.le_trans ih (Nat.le_succ _)
    · rw [ite_neg h]; exact Nat.succ_le_succ ih

theorem numSlopes_eq_of_pairwise_nonparallel {L : List (Line K)}
    (hpw : L.Pairwise (fun l1 l2 => ¬ parallel l1 l2)) : numSlopes L = L.length := by
  dsimp [numSlopes]
  induction L with
  | nil => simp [slopeReps]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
    dsimp [slopeReps]
    have hnot : ¬ ∃ l' ∈ xs, parallel x l' := by
      rintro ⟨l', hl', hpar⟩
      exact hx l' hl' hpar
    rw [ite_neg hnot]
    simp [ih hxs]

end Geometry

/-! ## Section 4: Homogeneous Linear Systems (`m < n → ∃ w ≠ 0, M w = 0`) -/

section LinearAlgebra

open Classical

variable {K : Type} [CommField K]

def sumFin : (n : Nat) → (Fin n → K) → K
  | 0, _ => 𝟘
  | n + 1, f => f 0 +ₖ sumFin n (fun i => f i.succ)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (𝟘 : K)) = 𝟘 := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp [sumFin]; rw [ih, add_zero]

theorem sumFin_add (n : Nat) (f g : Fin n → K) :
    sumFin n (fun i => f i +ₖ g i) = sumFin n f +ₖ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    dsimp [sumFin]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ac_rfl

theorem sumFin_sub (n : Nat) (f g : Fin n → K) :
    sumFin n (fun i => f i -ₖ g i) = sumFin n f -ₖ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    dsimp [sumFin, fsub] at *
    rw [ih (fun i => f i.succ) (fun i => g i.succ), neg_add]
    ac_rfl

theorem sumFin_mul_left (n : Nat) (c : K) (f : Fin n → K) :
    sumFin n (fun i => c *ₖ f i) = c *ₖ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    dsimp [sumFin]
    rw [ih (fun i => f i.succ), CommField.left_distrib]

theorem sumFin_mul_right (n : Nat) (f : Fin n → K) (c : K) :
    sumFin n (fun i => f i *ₖ c) = sumFin n f *ₖ c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    dsimp [sumFin]
    rw [ih (fun i => f i.succ), right_distrib]

theorem sumFin_ite_eq : ∀ (n : Nat) (j0 : Fin n) (c : K),
    sumFin n (fun j => if j = j0 then c else 𝟘) = c
  | 0, j0, _ => Fin.elim0 j0
  | n + 1, j0, c => by
    dsimp [sumFin]
    by_cases h0 : (0 : Fin (n + 1)) = j0
    · rw [ite_pos h0]
      have hz : (fun i : Fin n => if i.succ = j0 then c else (𝟘 : K)) = fun _ => 𝟘 := by
        funext i
        have hne : i.succ ≠ j0 := by
          intro heq
          rw [← h0] at heq
          exact Nat.succ_ne_zero i.1 (congrArg Fin.val heq)
        exact ite_neg hne
      rw [hz, sumFin_zero, add_zero]
    · rw [ite_neg h0, zero_add]
      have hj0p : 0 < j0.1 := by
        rcases j0 with ⟨v, hv⟩
        cases v with
        | zero => exact absurd rfl h0
        | succ m => exact Nat.zero_lt_succ m
      let j0' : Fin n := ⟨j0.1 - 1, by omega⟩
      have heq : (fun i : Fin n => if i.succ = j0 then c else (𝟘 : K)) =
          (fun i : Fin n => if i = j0' then c else 𝟘) := by
        funext i
        have hiff : i.succ = j0 ↔ i = j0' := by
          constructor
          · intro h; ext; have := congrArg Fin.val h; dsimp [Fin.succ] at this; dsimp [j0']; omega
          · intro h; ext; have := congrArg Fin.val h; dsimp [j0'] at this; dsimp [Fin.succ]; omega
        by_cases hi : i = j0'
        · rw [ite_pos (hiff.mpr hi), ite_pos hi]
        · rw [ite_neg (fun h => hi (hiff.mp h)), ite_neg hi]
      rw [heq]
      exact sumFin_ite_eq n j0' c

def swap0 {n : Nat} (j0 : Fin (n + 1)) (j : Fin (n + 1)) : Fin (n + 1) :=
  if j = 0 then j0 else if j = j0 then 0 else j

theorem swap0_invol {n : Nat} (j0 : Fin (n + 1)) (j : Fin (n + 1)) :
    swap0 j0 (swap0 j0 j) = j := by
  dsimp [swap0]
  by_cases hj : j = 0
  · subst hj
    by_cases hj0 : (0 : Fin (n + 1)) = j0
    · simp [hj0.symm]
    · simp [Ne.symm hj0]
  · by_cases hjj0 : j = j0
    · subst hjj0; simp [hj]
    · simp [hj, hjj0]

theorem sumFin_swap0 {n : Nat} (j0 : Fin (n + 1)) (f : Fin (n + 1) → K) :
    sumFin (n + 1) (fun j => f (swap0 j0 j)) = sumFin (n + 1) f := by
  by_cases hz : j0 = 0
  · subst hz
    have hfun : (fun j : Fin (n + 1) => f (swap0 0 j)) = f := by
      funext j
      dsimp [swap0]
      by_cases hj : j = 0 <;> simp [hj]
    rw [hfun]
  · have hdecomp : ∀ j : Fin (n + 1),
        f (swap0 j0 j) = f j +ₖ (if j = 0 then f j0 -ₖ f 0 else 𝟘) +ₖ (if j = j0 then f 0 -ₖ f j0 else 𝟘) := by
      intro j
      dsimp [swap0]
      by_cases hj : j = 0
      · subst hj
        rw [ite_pos rfl, ite_pos rfl,
            ite_neg (Ne.symm hz), add_zero]
        dsimp [fsub]; rw [CommField.add_comm (f j0), ← CommField.add_assoc, add_neg_cancel, zero_add]
      · by_cases hjj0 : j = j0
        · subst hjj0
          rw [ite_neg hj, ite_pos rfl,
              ite_neg hj, ite_pos rfl, add_zero]
          dsimp [fsub]; rw [CommField.add_comm (f 0), ← CommField.add_assoc, add_neg_cancel, zero_add]
        · rw [ite_neg hj, ite_neg hjj0,
              ite_neg hj, ite_neg hjj0, add_zero, add_zero]
    have hsum : sumFin (n + 1) (fun j => f (swap0 j0 j)) =
        sumFin (n + 1) (fun j => f j +ₖ (if j = 0 then f j0 -ₖ f 0 else 𝟘) +ₖ (if j = j0 then f 0 -ₖ f j0 else 𝟘)) := by
      congr 1; funext j; exact hdecomp j
    rw [hsum, sumFin_add, sumFin_add, sumFin_ite_eq (n + 1) 0 (f j0 -ₖ f 0),
        sumFin_ite_eq (n + 1) j0 (f 0 -ₖ f j0), CommField.add_assoc]
    dsimp [fsub]
    calc sumFin (n + 1) f +ₖ ((f j0 +ₖ negₖ (f 0)) +ₖ (f 0 +ₖ negₖ (f j0)))
        = sumFin (n + 1) f +ₖ ((f j0 +ₖ negₖ (f j0)) +ₖ (f 0 +ₖ negₖ (f 0))) := by
            congr 1; ac_rfl
      _ = sumFin (n + 1) f := by rw [add_neg_cancel, add_neg_cancel, add_zero, add_zero]

theorem exists_nonzero_sol_of_more_vars_than_eqs :
    ∀ (m n : Nat) (M : Fin m → Fin n → K), m < n →
      ∃ w : Fin n → K, (∃ j : Fin n, w j ≠ 𝟘) ∧ ∀ i : Fin m, sumFin n (fun j => M i j *ₖ w j) = 𝟘
  | 0, n, _, hlt => by
    refine ⟨fun j => if j.1 = 0 then 𝟙 else 𝟘, ⟨⟨0, hlt⟩, ?_⟩, fun i => Fin.elim0 i⟩
    simp [one_ne_zero]
  | m + 1, n, M, hlt => by
    cases n with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ n' =>
      by_cases hall0 : ∀ j : Fin (n' + 1), M 0 j = 𝟘
      · have hlt' : m < n' + 1 := Nat.lt_of_succ_lt hlt
        obtain ⟨w, hwne, hweq⟩ := exists_nonzero_sol_of_more_vars_than_eqs m (n' + 1) (fun i j => M i.succ j) hlt'
        refine ⟨w, hwne, fun i => ?_⟩
        rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
        · have hi0 : i = 0 := Fin.ext h0
          rw [hi0]
          have hz : (fun j => M 0 j *ₖ w j) = fun _ => 𝟘 := by
            funext j; rw [hall0 j, zero_mul]
          rw [hz, sumFin_zero]
        · have hi : i = Fin.succ ⟨i.1 - 1, by omega⟩ := by ext; dsimp [Fin.succ]; omega
          rw [hi]
          exact hweq ⟨i.1 - 1, by omega⟩
      · obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (n' + 1), M 0 j0 ≠ 𝟘 := by
          by_cases h : ∃ j0, M 0 j0 ≠ 𝟘
          · exact h
          · exfalso; apply hall0; intro j
            by_cases hj : M 0 j = 𝟘
            · exact hj
            · exact absurd ⟨j, hj⟩ h
        let M' : Fin (m + 1) → Fin (n' + 1) → K := fun i j => M i (swap0 j0 j)
        have hpivot : M' 0 0 ≠ 𝟘 := by dsimp [M', swap0]; simp [hj0]
        let piv := M' 0 0
        let Mred : Fin m → Fin n' → K := fun i k =>
          M' i.succ k.succ -ₖ (M' i.succ 0 /ₖ piv) *ₖ M' 0 k.succ
        have hlt' : m < n' := Nat.lt_of_succ_lt_succ hlt
        obtain ⟨w', ⟨k0, hk0⟩, hw'eq⟩ := exists_nonzero_sol_of_more_vars_than_eqs m n' Mred hlt'
        let w0 : K := negₖ (sumFin n' (fun k => M' 0 k.succ *ₖ w' k)) /ₖ piv
        let u : Fin (n' + 1) → K := fun j =>
          if j = 0 then w0 else w' ⟨j.1 - 1, by omega⟩
        have hu0 : u 0 = w0 := by simp [u]
        have hus : ∀ k : Fin n', u k.succ = w' k := by
          intro k
          have hne : k.succ ≠ 0 := by intro heq; exact Nat.succ_ne_zero k.1 (congrArg Fin.val heq)
          dsimp [u]
          rw [ite_neg hne]
        have hu_row0 : sumFin (n' + 1) (fun j => M' 0 j *ₖ u j) = 𝟘 := by
          dsimp [sumFin]
          rw [hu0]
          have htail : (fun k : Fin n' => M' 0 k.succ *ₖ u k.succ) = fun k => M' 0 k.succ *ₖ w' k := by
            funext k; rw [hus k]
          rw [htail]
          dsimp [w0]
          rw [CommField.mul_comm piv, div_mul_cancel hpivot, neg_add_cancel]
        have hu_rows : ∀ i : Fin m, sumFin (n' + 1) (fun j => M' i.succ j *ₖ u j) = 𝟘 := by
          intro i
          dsimp [sumFin]
          rw [hu0]
          have htail : (fun k : Fin n' => M' i.succ k.succ *ₖ u k.succ) = fun k => M' i.succ k.succ *ₖ w' k := by
            funext k; rw [hus k]
          rw [htail]
          have hred := hw'eq i
          dsimp [Mred] at hred
          have hsub : (fun k : Fin n' => (M' i.succ k.succ -ₖ (M' i.succ 0 /ₖ piv) *ₖ M' 0 k.succ) *ₖ w' k) =
              fun k => M' i.succ k.succ *ₖ w' k -ₖ (M' i.succ 0 /ₖ piv) *ₖ (M' 0 k.succ *ₖ w' k) := by
            funext k; rw [sub_mul, CommField.mul_assoc]
          rw [hsub, sumFin_sub, sumFin_mul_left, sub_eq_zero_iff] at hred
          rw [hred]
          dsimp [w0]
          rw [fdiv, fdiv, neg_mul, mul_neg, show M' i.succ 0 *ₖ (sumFin n' (fun k => M' 0 k.succ *ₖ w' k) *ₖ CommField.inv piv) =
            (M' i.succ 0 *ₖ CommField.inv piv) *ₖ sumFin n' (fun k => M' 0 k.succ *ₖ w' k) by ac_rfl, neg_add_cancel]
        let w : Fin (n' + 1) → K := fun j => u (swap0 j0 j)
        refine ⟨w, ⟨swap0 j0 k0.succ, ?_⟩, fun i => ?_⟩
        · dsimp [w]; rw [swap0_invol, hus k0]; exact hk0
        · have heq : sumFin (n' + 1) (fun j => M i j *ₖ w j) =
              sumFin (n' + 1) (fun j => M' i j *ₖ u j) := by
            rw [← sumFin_swap0 j0 (fun j => M i j *ₖ w j)]
            congr 1; funext j; dsimp [M', w]; rw [swap0_invol]
          rw [heq]
          rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
          · have hi0 : i = 0 := Fin.ext h0
            rw [hi0]; exact hu_row0
          · have hi : i = Fin.succ ⟨i.1 - 1, by omega⟩ := by ext; dsimp [Fin.succ]; omega
            rw [hi]; exact hu_rows ⟨i.1 - 1, by omega⟩

theorem sumFin_ext {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g :=
  congrArg (sumFin n) (funext h)

theorem sumFin_comm (m n : Nat) (F : Fin m → Fin n → K) :
    sumFin m (fun i => sumFin n (fun j => F i j)) =
      sumFin n (fun j => sumFin m (fun i => F i j)) := by
  induction m with
  | zero =>
    dsimp [sumFin]
    exact (sumFin_zero n).symm
  | succ m' ih =>
    dsimp [sumFin]
    rw [ih (fun i j => F i.succ j), ← sumFin_add]

theorem sumFin_split (n : Nat) (P : Fin n → Prop) (f : Fin n → K) :
    sumFin n f = sumFin n (fun i => if P i then f i else 𝟘) +ₖ
      sumFin n (fun i => if ¬ P i then f i else 𝟘) := by
  rw [← sumFin_add]
  apply sumFin_ext
  intro i
  by_cases h : P i
  · rw [ite_pos h, ite_neg (not_not_intro h), add_zero]
  · rw [ite_neg h, ite_pos h, zero_add]

theorem ofNatK_inj {K : Type} [LinearOrderedField K] :
    ∀ {a b : Nat}, (ofNatK a : K) = ofNatK b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => absurd h.symm (ofNatK_ne_zero (b + 1) (Nat.succ_pos b))
  | a + 1, 0, h => absurd h (ofNatK_ne_zero (a + 1) (Nat.succ_pos a))
  | a + 1, b + 1, h => by
    dsimp [ofNatK] at h
    exact congrArg Nat.succ (ofNatK_inj (add_right_cancel h))

theorem sumFin_sq_nonneg {K : Type} [LinearOrderedField K] (n : Nat) (f : Fin n → K) :
    𝟘 ≤ₖ sumFin n (fun i => f i *ₖ f i) := by
  induction n with
  | zero => exact le_refl 𝟘
  | succ k ih =>
    dsimp [sumFin]
    exact add_nonneg (sq_nonneg (f 0)) (ih (fun i => f i.succ))

theorem sumFin_sq_eq_zero_iff {K : Type} [LinearOrderedField K] (n : Nat) (f : Fin n → K) :
    sumFin n (fun i => f i *ₖ f i) = 𝟘 ↔ ∀ i : Fin n, f i = 𝟘 := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ k ih =>
    dsimp [sumFin]
    constructor
    · intro h
      obtain ⟨h0, htail⟩ := add_eq_zero_of_nonneg (sq_nonneg (f 0)) (sumFin_sq_nonneg k (fun i => f i.succ)) h
      intro i
      rcases Nat.eq_zero_or_pos i.1 with hz | hp
      · have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hz
        rw [hi0]; exact sq_eq_zero_iff.mp h0
      · have hi : i = Fin.succ ⟨i.1 - 1, by omega⟩ := Fin.ext (Nat.sub_add_cancel hp).symm
        rw [hi]
        exact (ih (fun i => f i.succ)).mp htail ⟨i.1 - 1, by omega⟩
    · intro h
      rw [h 0, zero_mul, zero_add, (ih (fun i => f i.succ)).mpr (fun i => h i.succ)]

end LinearAlgebra

/-! ## Section 5: Haridis Conjecture 1, Slope Bounds & Dual de Bruijn–Erdős -/

section Conjecture1

open Classical

section ListHelpers

theorem mem_of_getElem {α : Type} {l : List α} (i : Fin l.length) : l[i] ∈ l :=
  List.getElem_mem i.isLt

theorem exists_fin_of_mem {α : Type} {l : List α} {x : α} (hx : x ∈ l) :
    ∃ i : Fin l.length, l[i] = x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
    · obtain ⟨i, hi⟩ := ih hys
      exact ⟨i.succ, hi⟩

theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup) {i j : Fin l.length}
    (heq : l[i] = l[j]) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hip
    · rcases Nat.eq_zero_or_pos j.1 with hj0 | hjp
      · exact Fin.ext (hi0.trans hj0.symm)
      · have hi' : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
        have hj_lt : j.1 - 1 < ys.length := by have := j.isLt; dsimp [List.length] at this; omega
        have hj' : j = Fin.succ ⟨j.1 - 1, hj_lt⟩ := Fin.ext (Nat.sub_add_cancel hjp).symm
        rw [hi', hj'] at heq
        have heq' : y = ys[j.1 - 1] := heq
        exact absurd (heq' ▸ List.getElem_mem hj_lt) hy
    · have hi_lt : i.1 - 1 < ys.length := by have := i.isLt; dsimp [List.length] at this; omega
      have hi' : i = Fin.succ ⟨i.1 - 1, hi_lt⟩ := Fin.ext (Nat.sub_add_cancel hip).symm
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjp
      · have hj' : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj0
        rw [hi', hj'] at heq
        have heq' : y = ys[i.1 - 1] := heq.symm
        exact absurd (heq' ▸ List.getElem_mem hi_lt) hy
      · have hj_lt : j.1 - 1 < ys.length := by have := j.isLt; dsimp [List.length] at this; omega
        have hj' : j = Fin.succ ⟨j.1 - 1, hj_lt⟩ := Fin.ext (Nat.sub_add_cancel hjp).symm
        rw [hi', hj'] at heq ⊢
        exact congrArg Fin.succ (ih hys (i := ⟨i.1 - 1, hi_lt⟩) (j := ⟨j.1 - 1, hj_lt⟩) heq)

theorem pairwise_getElem {α : Type} {R : α → α → Prop} {l : List α}
    (hpw : l.Pairwise R) {i j : Fin l.length} (hij : i ≠ j) :
    R l[i] l[j] ∨ R l[j] l[i] := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hpw
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hip
    · rcases Nat.eq_zero_or_pos j.1 with hj0 | hjp
      · exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
      · left
        have hi' : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
        have hj_lt : j.1 - 1 < ys.length := by have := j.isLt; dsimp [List.length] at this; omega
        have hj' : j = Fin.succ ⟨j.1 - 1, hj_lt⟩ := Fin.ext (Nat.sub_add_cancel hjp).symm
        rw [hi', hj']
        exact hy _ (mem_of_getElem (l := ys) ⟨j.1 - 1, hj_lt⟩)
    · have hi_lt : i.1 - 1 < ys.length := by have := i.isLt; dsimp [List.length] at this; omega
      have hi' : i = Fin.succ ⟨i.1 - 1, hi_lt⟩ := Fin.ext (Nat.sub_add_cancel hip).symm
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjp
      · right
        have hj' : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj0
        rw [hi', hj']
        exact hy _ (mem_of_getElem (l := ys) ⟨i.1 - 1, hi_lt⟩)
      · have hj_lt : j.1 - 1 < ys.length := by have := j.isLt; dsimp [List.length] at this; omega
        have hj' : j = Fin.succ ⟨j.1 - 1, hj_lt⟩ := Fin.ext (Nat.sub_add_cancel hjp).symm
        rw [hi', hj']
        exact ih hys (i := ⟨i.1 - 1, hi_lt⟩) (j := ⟨j.1 - 1, hj_lt⟩) (fun heq => hij (by rw [hi', hj', heq]))

theorem nodup_sublist_length_le {α : Type} {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    have hx2 : x ∈ l2 := hsub x List.mem_cons_self
    have hlen : (l2.erase x).length + 1 = l2.length := by
      have hpos : 0 < l2.length := by cases l2 with | nil => cases hx2 | cons _ _ => exact Nat.zero_lt_succ _
      rw [List.length_erase_of_mem hx2]
      omega
    have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hne : y ≠ x := fun heq => hx (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy))
    have hih := ih hxs hsub'
    dsimp [List.length]
    omega

theorem listMin_exists {K : Type} [LinearOrderedField K] :
    ∀ (l : List K), l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, m ≤ₖ x
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hnil
      · exact le_refl y
      · cases hnil⟩
  | x :: y :: ys, _ => by
    obtain ⟨m, hm_mem, hm_le⟩ := listMin_exists (y :: ys) (by simp)
    rcases le_total x m with hxm | hmx
    · refine ⟨x, List.mem_cons_self, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact le_refl z
      · exact le_trans hxm (hm_le z hzs)
    · refine ⟨m, List.mem_cons_of_mem _ hm_mem, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hmx
      · exact hm_le z hzs

theorem listMax_exists {K : Type} [LinearOrderedField K] :
    ∀ (l : List K), l ≠ [] → ∃ M ∈ l, ∀ x ∈ l, x ≤ₖ M
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hnil
      · exact le_refl y
      · cases hnil⟩
  | x :: y :: ys, _ => by
    obtain ⟨M, hM_mem, hM_ge⟩ := listMax_exists (y :: ys) (by simp)
    rcases le_total x M with hxM | hMx
    · refine ⟨M, List.mem_cons_of_mem _ hM_mem, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hxM
      · exact hM_ge z hzs
    · refine ⟨x, List.mem_cons_self, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact le_refl z
      · exact le_trans (hM_ge z hzs) hMx

end ListHelpers

variable {K : Type} [LinearOrderedField K]

noncomputable def incK (l : Line K) (p : Point K) : K :=
  if onLine p l then 𝟙 else 𝟘

theorem incK_pos {l : Line K} {p : Point K} (h : onLine p l) : incK l p = 𝟙 := by
  dsimp [incK]; exact ite_pos h

theorem incK_neg {l : Line K} {p : Point K} (h : ¬ onLine p l) : incK l p = 𝟘 := by
  dsimp [incK]; exact ite_neg h

noncomputable def lineDeg (A : Arrangement K) (l : Line K) : Nat :=
  (A.points.filter (fun p => decide (onLine p l))).length

theorem sumFin_list_cons {α : Type} (x : α) (xs : List α) (f : α → K) :
    sumFin (x :: xs).length (fun p => f (x :: xs)[p]) =
      f x +ₖ sumFin xs.length (fun p => f xs[p]) := rfl

theorem sumFin_inc_self (A : Arrangement K) (i : Fin A.lines.length) :
    sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[i] A.points[p]) =
      ofNatK (lineDeg A A.lines[i]) := by
  have hsq : ∀ p : Fin A.points.length,
      incK A.lines[i] A.points[p] *ₖ incK A.lines[i] A.points[p] = incK A.lines[i] A.points[p] := by
    intro p
    by_cases h : onLine A.points[p] A.lines[i]
    · rw [incK_pos h, mul_one]
    · rw [incK_neg h, zero_mul]
  rw [sumFin_ext hsq]
  have gen : ∀ (pts : List (Point K)),
      sumFin pts.length (fun p => incK A.lines[i] pts[p]) =
        ofNatK (pts.filter (fun p => decide (onLine p A.lines[i]))).length := by
    intro pts
    induction pts with
    | nil => rfl
    | cons x xs ih =>
      rw [sumFin_list_cons, ih]
      dsimp only [List.filter]
      by_cases hx : onLine x A.lines[i]
      · have hdec : decide (onLine x A.lines[i]) = true := decide_eq_true hx
        rw [incK_pos hx, hdec]
        dsimp only [List.length, ofNatK]
        rw [CommField.add_comm]
      · have hdec : decide (onLine x A.lines[i]) = false := decide_eq_false hx
        rw [incK_neg hx, hdec, zero_add]
  exact gen A.points

theorem lines_getElem_not_sameLine (A : Arrangement K) {i j : Fin A.lines.length} (hij : i ≠ j) :
    ¬ sameLine A.lines[i] A.lines[j] := by
  rcases pairwise_getElem A.lines_distinct hij with h | h
  · exact h
  · exact fun hs => h (sameLine_symm hs)

theorem sumFin_inc_parallel (A : Arrangement K) {i j : Fin A.lines.length} (hij : i ≠ j)
    (hpar : parallel A.lines[i] A.lines[j]) :
    sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p]) = 𝟘 := by
  have hns : ¬ sameLine A.lines[i] A.lines[j] := lines_getElem_not_sameLine A hij
  have hz : ∀ p : Fin A.points.length,
      incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p] = 𝟘 := by
    intro p
    by_cases h1 : onLine A.points[p] A.lines[i]
    · by_cases h2 : onLine A.points[p] A.lines[j]
      · exact absurd h2 (fun h2' => parallel_disjoint hns hpar A.points[p] h1 h2')
      · rw [incK_neg h2, mul_zero]
    · rw [incK_neg h1, zero_mul]
  rw [sumFin_ext hz, sumFin_zero]

theorem sumFin_inc_not_parallel (A : Arrangement K) {i j : Fin A.lines.length}
    (hnp : ¬ parallel A.lines[i] A.lines[j]) :
    sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p]) = 𝟙 := by
  obtain ⟨p, hp_mem, hp1, hp2⟩ := A.rule2 A.lines[i] (mem_of_getElem i) A.lines[j] (mem_of_getElem j) hnp
  obtain ⟨q, hq1, hq2, huniq⟩ := unique_intersection_of_not_parallel hnp
  have hpq : p = q := huniq p hp1 hp2
  subst hpq
  obtain ⟨idx, hidx⟩ := exists_fin_of_mem hp_mem
  have hfun : ∀ p' : Fin A.points.length,
      incK A.lines[i] A.points[p'] *ₖ incK A.lines[j] A.points[p'] =
        if p' = idx then 𝟙 else 𝟘 := by
    intro p'
    by_cases hp' : p' = idx
    · subst hp'
      rw [ite_pos rfl, hidx, incK_pos hq1, incK_pos hq2, mul_one]
    · rw [ite_neg hp']
      have hne : A.points[p'] ≠ p := by
        intro heq
        apply hp'
        exact nodup_getElem_inj A.points_nodup (heq.trans hidx.symm)
      by_cases h1 : onLine A.points[p'] A.lines[i]
      · by_cases h2 : onLine A.points[p'] A.lines[j]
        · exact absurd (huniq A.points[p'] h1 h2) hne
        · rw [incK_neg h2, mul_zero]
      · rw [incK_neg h1, zero_mul]
  rw [sumFin_ext hfun, sumFin_ite_eq]

theorem lineDeg_pos_of_three_points (A : Arrangement K) (hk : 3 ≤ A.points.length)
    (l : Line K) (hl : l ∈ A.lines) : 0 < lineDeg A l := by
  by_cases hpos : 0 < lineDeg A l
  · exact hpos
  · exfalso
    have hzero : lineDeg A l = 0 := by omega
    have hno_pt : ∀ p ∈ A.points, ¬ onLine p l := by
      intro p hp hon
      have hmem : p ∈ A.points.filter (fun q => decide (onLine q l)) :=
        List.mem_filter.mpr ⟨hp, decide_eq_true hon⟩
      have hpos' : 0 < lineDeg A l := by
        dsimp [lineDeg]
        cases hflt : A.points.filter (fun q => decide (onLine q l)) with
        | nil => rw [hflt] at hmem; cases hmem
        | cons _ _ => exact Nat.zero_lt_succ _
      omega
    have hall_par : ∀ l' ∈ A.lines, parallel l l' := by
      intro l' hl'
      by_cases hpar : parallel l l'
      · exact hpar
      · obtain ⟨p, hp, h1, _⟩ := A.rule2 l hl l' hl' hpar
        exact absurd h1 (hno_pt p hp)
    have hsub : A.points.length = 0 := by
      cases hpts : A.points with
      | nil => rfl
      | cons p0 ps =>
        have hp0 : p0 ∈ A.points := by rw [hpts]; exact List.mem_cons_self
        obtain ⟨l1, hl1, l2, hl2, hns, h1, h2⟩ := A.rule1 p0 hp0
        have hp12 : parallel l1 l2 := parallel_trans (parallel_symm (hall_par l1 hl1)) (hall_par l2 hl2)
        exact absurd h2 (fun h2' => parallel_disjoint hns hp12 p0 h1 h2')
    omega

theorem arrangement_two_slopes_of_three_points (A : Arrangement K) (hk : 3 ≤ A.points.length) :
    2 ≤ numSlopes A.lines := by
  by_cases h2 : 2 ≤ numSlopes A.lines
  · exact h2
  · exfalso
    have hle1 : numSlopes A.lines ≤ 1 := by omega
    cases hreps : slopeReps A.lines with
    | nil =>
      have hp0 : 0 < A.points.length := by omega
      cases hpts : A.points with
      | nil => rw [hpts] at hp0; cases hp0
      | cons p0 _ =>
        obtain ⟨l1, hl1, _⟩ := A.rule1 p0 (by rw [hpts]; exact List.mem_cons_self)
        obtain ⟨r, hr, _⟩ := slopeReps_cov A.lines l1 hl1
        rw [hreps] at hr; cases hr
    | cons r0 rs =>
      have hrs : rs = [] := by
        dsimp [numSlopes] at hle1
        rw [hreps] at hle1
        cases rs with
        | nil => rfl
        | cons _ _ => simp at hle1
      subst hrs
      have hall_par : ∀ l ∈ A.lines, parallel l r0 := by
        intro l hl
        obtain ⟨r, hr, hpr⟩ := slopeReps_cov A.lines l hl
        rw [hreps] at hr
        rcases List.mem_cons.mp hr with rfl | hnil
        · exact hpr
        · cases hnil
      have hpts_le1 : A.points.length ≤ 1 := by
        cases hpts : A.points with
        | nil => simp
        | cons p0 ps =>
          have hp0 : p0 ∈ A.points := by rw [hpts]; exact List.mem_cons_self
          obtain ⟨l1, hl1, l2, hl2, hns12, h01, h02⟩ := A.rule1 p0 hp0
          have h12par : parallel l1 l2 := parallel_trans (hall_par l1 hl1) (parallel_symm (hall_par l2 hl2))
          exact absurd h02 (fun h02' => parallel_disjoint hns12 h12par p0 h01 h02')
      omega

noncomputable def classSum (A : Arrangement K) (w : Fin A.lines.length → K) (c : Line K) : K :=
  sumFin A.lines.length (fun j => if parallel A.lines[j] c then w j else 𝟘)

noncomputable def mu (A : Arrangement K) (c : Line K) : K :=
  sumFin A.lines.length (fun j => if parallel A.lines[j] c then 𝟙 /ₖ ofNatK (lineDeg A A.lines[j]) else 𝟘)

theorem classSum_congr (A : Arrangement K) (w : Fin A.lines.length → K) {c1 c2 : Line K}
    (hp : parallel c1 c2) : classSum A w c1 = classSum A w c2 := by
  dsimp only [classSum]
  apply sumFin_ext
  intro j
  have hiff : parallel A.lines[j] c1 ↔ parallel A.lines[j] c2 :=
    ⟨fun h => parallel_trans h hp, fun h => parallel_trans h (parallel_symm hp)⟩
  by_cases h2 : parallel A.lines[j] c2
  · rw [ite_pos (hiff.mpr h2), ite_pos h2]
  · rw [ite_neg (fun h => h2 (hiff.mp h)), ite_neg h2]

theorem mu_congr (A : Arrangement K) {c1 c2 : Line K}
    (hp : parallel c1 c2) : mu A c1 = mu A c2 := by
  dsimp only [mu]
  apply sumFin_ext
  intro j
  have hiff : parallel A.lines[j] c1 ↔ parallel A.lines[j] c2 :=
    ⟨fun h => parallel_trans h hp, fun h => parallel_trans h (parallel_symm hp)⟩
  by_cases h2 : parallel A.lines[j] c2
  · rw [ite_pos (hiff.mpr h2), ite_pos h2]
  · rw [ite_neg (fun h => h2 (hiff.mp h)), ite_neg h2]

/-- Fundamental incidence equation: if `M^T w = 0`, then `A w = 0`, i.e.,
    for every `i`, `d_i * w_i + S - S_i = 0`, hence `w_i = (S_i - S) / d_i`. -/
theorem kernel_eq_class_formula (A : Arrangement K) (w : Fin A.lines.length → K)
    (hw : ∀ p : Fin A.points.length, sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w j) = 𝟘)
    (hk : 3 ≤ A.points.length) :
    ∀ i : Fin A.lines.length,
      w i = (classSum A w A.lines[i] -ₖ sumFin A.lines.length w) /ₖ ofNatK (lineDeg A A.lines[i]) := by
  intro i
  have hAw : sumFin A.lines.length (fun j =>
      sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p]) *ₖ w j) = 𝟘 := by
    have h1 : sumFin A.lines.length (fun j =>
        sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p]) *ₖ w j) =
        sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ
          sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w j)) := by
      calc sumFin A.lines.length (fun j =>
              sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p]) *ₖ w j)
          = sumFin A.lines.length (fun j => sumFin A.points.length (fun p =>
              (incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p]) *ₖ w j)) :=
              sumFin_ext (fun j => (sumFin_mul_right _ _ _).symm)
        _ = sumFin A.points.length (fun p => sumFin A.lines.length (fun j =>
              (incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p]) *ₖ w j)) := sumFin_comm _ _ _
        _ = sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ
              sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w j)) := by
              apply sumFin_ext; intro p
              rw [← sumFin_mul_left]
              apply sumFin_ext; intro j; ac_rfl
    rw [h1]
    have hz : ∀ p : Fin A.points.length,
        incK A.lines[i] A.points[p] *ₖ sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w j) = 𝟘 := by
      intro p; rw [hw p, mul_zero]
    rw [sumFin_ext hz, sumFin_zero]
  have hterm : ∀ j : Fin A.lines.length,
      sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p]) *ₖ w j =
        (if j = i then ofNatK (lineDeg A A.lines[i]) *ₖ w i else 𝟘) +ₖ
        (if ¬ parallel A.lines[j] A.lines[i] then w j else 𝟘) := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [ite_pos rfl, ite_neg (not_not_intro (parallel_refl _)), add_zero, sumFin_inc_self]
    · rw [ite_neg hji, zero_add]
      by_cases hpar : parallel A.lines[j] A.lines[i]
      · rw [ite_neg (not_not_intro hpar), sumFin_inc_parallel A (Ne.symm hji) (parallel_symm hpar), zero_mul]
      · rw [ite_pos hpar, sumFin_inc_not_parallel A (fun h => hpar (parallel_symm h)), one_mul]
  rw [sumFin_ext hterm, sumFin_add, sumFin_ite_eq] at hAw
  have hsplit : sumFin A.lines.length w =
      classSum A w A.lines[i] +ₖ sumFin A.lines.length (fun j => if ¬ parallel A.lines[j] A.lines[i] then w j else 𝟘) :=
    sumFin_split A.lines.length (fun j => parallel A.lines[j] A.lines[i]) w
  have hnonpar : sumFin A.lines.length (fun j => if ¬ parallel A.lines[j] A.lines[i] then w j else 𝟘) =
      sumFin A.lines.length w -ₖ classSum A w A.lines[i] := by
    apply Eq.symm; rw [sub_eq_add_neg]
    calc sumFin A.lines.length w +ₖ negₖ (classSum A w A.lines[i])
        = (classSum A w A.lines[i] +ₖ sumFin A.lines.length (fun j => if ¬ parallel A.lines[j] A.lines[i] then w j else 𝟘)) +ₖ
            negₖ (classSum A w A.lines[i]) := by rw [hsplit]
      _ = sumFin A.lines.length (fun j => if ¬ parallel A.lines[j] A.lines[i] then w j else 𝟘) +ₖ
            (classSum A w A.lines[i] +ₖ negₖ (classSum A w A.lines[i])) := by ac_rfl
      _ = sumFin A.lines.length (fun j => if ¬ parallel A.lines[j] A.lines[i] then w j else 𝟘) := by
            rw [add_neg_cancel, add_zero]
  rw [hnonpar] at hAw
  have hd_pos : 0 < lineDeg A A.lines[i] := lineDeg_pos_of_three_points A hk A.lines[i] (mem_of_getElem i)
  have hd_ne : (ofNatK (lineDeg A A.lines[i]) : K) ≠ 𝟘 := ofNatK_ne_zero _ hd_pos
  apply eq_div_of_mul_eq hd_ne
  rw [CommField.mul_comm]
  have hneg : ofNatK (lineDeg A A.lines[i]) *ₖ w i = negₖ (sumFin A.lines.length w -ₖ classSum A w A.lines[i]) := by
    have h1 := congrArg (· +ₖ negₖ (sumFin A.lines.length w -ₖ classSum A w A.lines[i])) hAw
    rw [CommField.add_assoc, add_neg_cancel, add_zero, zero_add] at h1
    exact h1
  rw [hneg, neg_sub]

theorem classSum_mu_eq (A : Arrangement K) (w : Fin A.lines.length → K)
    (hw : ∀ p : Fin A.points.length, sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w j) = 𝟘)
    (hk : 3 ≤ A.points.length) (c : Line K) :
    (𝟙 -ₖ mu A c) *ₖ classSum A w c = negₖ (mu A c *ₖ sumFin A.lines.length w) := by
  have hform := kernel_eq_class_formula A w hw hk
  have hcs : classSum A w c = (classSum A w c -ₖ sumFin A.lines.length w) *ₖ mu A c := by
    have hterm : ∀ j : Fin A.lines.length,
        (if parallel A.lines[j] c then w j else 𝟘) =
          (classSum A w c -ₖ sumFin A.lines.length w) *ₖ
          (if parallel A.lines[j] c then 𝟙 /ₖ ofNatK (lineDeg A A.lines[j]) else 𝟘) := by
      intro j
      by_cases hp : parallel A.lines[j] c
      · rw [ite_pos hp, ite_pos hp, hform j, classSum_congr A w hp, fdiv, fdiv, one_mul, CommField.mul_comm]
      · rw [ite_neg hp, ite_neg hp, mul_zero]
    calc classSum A w c
        = sumFin A.lines.length (fun j => (classSum A w c -ₖ sumFin A.lines.length w) *ₖ
            (if parallel A.lines[j] c then 𝟙 /ₖ ofNatK (lineDeg A A.lines[j]) else 𝟘)) := sumFin_ext hterm
      _ = (classSum A w c -ₖ sumFin A.lines.length w) *ₖ mu A c := by
            rw [sumFin_mul_left]; rfl
  rw [sub_mul, one_mul]
  calc classSum A w c -ₖ mu A c *ₖ classSum A w c
      = (classSum A w c -ₖ sumFin A.lines.length w) *ₖ mu A c -ₖ mu A c *ₖ classSum A w c := by rw [← hcs]
    _ = (classSum A w c *ₖ mu A c -ₖ sumFin A.lines.length w *ₖ mu A c) -ₖ mu A c *ₖ classSum A w c := by rw [sub_mul]
    _ = negₖ (mu A c *ₖ sumFin A.lines.length w) := by
        dsimp [fsub]
        rw [CommField.mul_comm (classSum A w c) (mu A c), CommField.mul_comm (sumFin A.lines.length w) (mu A c)]
        calc (mu A c *ₖ classSum A w c +ₖ negₖ (mu A c *ₖ sumFin A.lines.length w)) +ₖ negₖ (mu A c *ₖ classSum A w c)
            = (mu A c *ₖ classSum A w c +ₖ negₖ (mu A c *ₖ classSum A w c)) +ₖ negₖ (mu A c *ₖ sumFin A.lines.length w) := by ac_rfl
          _ = negₖ (mu A c *ₖ sumFin A.lines.length w) := by rw [add_neg_cancel, zero_add]

theorem sumFin_classSum_eq_S (A : Arrangement K) (w : Fin A.lines.length → K) :
    sumFin (slopeReps A.lines).length (fun r => classSum A w (slopeReps A.lines)[r]) =
      sumFin A.lines.length w := by
  calc sumFin (slopeReps A.lines).length (fun r => classSum A w (slopeReps A.lines)[r])
      = sumFin A.lines.length (fun j => sumFin (slopeReps A.lines).length (fun r =>
          if parallel A.lines[j] (slopeReps A.lines)[r] then w j else 𝟘)) := sumFin_comm _ _ _
    _ = sumFin A.lines.length w := by
        apply sumFin_ext
        intro j
        obtain ⟨r0, hr0_mem, hr0_par⟩ := slopeReps_cov A.lines A.lines[j] (mem_of_getElem j)
        obtain ⟨idx, hidx⟩ := exists_fin_of_mem hr0_mem
        have hfun : ∀ r : Fin (slopeReps A.lines).length,
            (if parallel A.lines[j] (slopeReps A.lines)[r] then w j else 𝟘) =
              if r = idx then w j else 𝟘 := by
          intro r
          by_cases hr : r = idx
          · subst hr; rw [ite_pos rfl, ite_pos (hidx ▸ hr0_par)]
          · rw [ite_neg hr]
            have hnp : ¬ parallel A.lines[j] (slopeReps A.lines)[r] := by
              intro hpar
              have hpr : parallel (slopeReps A.lines)[r] (slopeReps A.lines)[idx] := by
                rw [hidx]; exact parallel_trans (parallel_symm hpar) hr0_par
              rcases pairwise_getElem (slopeReps_pairwise A.lines) hr with h | h
              · exact h hpr
              · exact h (parallel_symm hpr)
            rw [ite_neg hnp]
        exact (sumFin_ext hfun).trans (sumFin_ite_eq _ idx _)

theorem sameLine_of_two_points {l1 l2 : Line K} {p q : Point K} (hpq : p ≠ q)
    (h1p : onLine p l1) (h1q : onLine q l1) (h2p : onLine p l2) (h2q : onLine q l2) :
    sameLine l1 l2 := by
  by_cases hpar : parallel l1 l2
  · exact sameLine_of_parallel_of_onLine hpar h1p h2p
  · obtain ⟨r, _, _, huniq⟩ := unique_intersection_of_not_parallel hpar
    exact absurd ((huniq p h1p h2p).trans (huniq q h1q h2q).symm) hpq

theorem sumFin_nonneg {n : Nat} {f : Fin n → K} (hf : ∀ i : Fin n, 𝟘 ≤ₖ f i) :
    𝟘 ≤ₖ sumFin n f := by
  induction n with
  | zero => exact le_refl 𝟘
  | succ k ih =>
    dsimp only [sumFin]
    exact add_nonneg (hf 0) (ih (fun i => hf i.succ))

theorem sumFin_pos_of_pos_at {n : Nat} {f : Fin n → K} (hf : ∀ i : Fin n, 𝟘 ≤ₖ f i)
    (i0 : Fin n) (hi0 : 𝟘 <ₖ f i0) : 𝟘 <ₖ sumFin n f := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    dsimp only [sumFin]
    rcases Nat.eq_zero_or_pos i0.1 with hz | hp
    · have h0 : i0 = 0 := Fin.ext hz
      rw [h0] at hi0
      exact add_pos_of_pos_of_nonneg hi0 (sumFin_nonneg (fun i => hf i.succ))
    · have hk_lt : i0.1 - 1 < k := by have := i0.isLt; omega
      have hs : i0 = Fin.succ ⟨i0.1 - 1, hk_lt⟩ := Fin.ext (Nat.sub_add_cancel hp).symm
      rw [hs] at hi0
      exact add_pos_of_nonneg_of_pos (hf 0) (ih (fun i => hf i.succ) ⟨i0.1 - 1, hk_lt⟩ hi0)

theorem mem_filter_length_eq_one_uniq (A : Arrangement K) (l : Line K)
    (hdeg : lineDeg A l ≤ 1) {p q : Point K}
    (hp : p ∈ A.points) (honp : onLine p l) (hq : q ∈ A.points) (honq : onLine q l) :
    q = p := by
  by_cases hne : q = p
  · exact hne
  · exfalso
    have hnd : [p, q].Nodup :=
      List.nodup_cons.mpr ⟨fun hm => hne (List.mem_singleton.mp hm).symm, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    have hsub : ∀ x ∈ [p, q], x ∈ A.points.filter (fun z => decide (onLine z l)) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxq
      · exact List.mem_filter.mpr ⟨hp, decide_eq_true honp⟩
      · rcases List.mem_singleton.mp hxq with rfl
        exact List.mem_filter.mpr ⟨hq, decide_eq_true honq⟩
    have hle := nodup_sublist_length_le hnd hsub
    dsimp only [List.length] at hle
    change 2 ≤ lineDeg A l at hle
    omega

omit [LinearOrderedField K] in
theorem exists_other_point_on_ne (pts : List (Point K)) (hnd : pts.Nodup) (hk : 2 ≤ pts.length)
    (p : Point K) : ∃ q ∈ pts, q ≠ p := by
  cases pts with
  | nil => simp at hk
  | cons x xs =>
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      by_cases hxp : x = p
      · refine ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        intro hyp
        obtain ⟨hx, _⟩ := List.nodup_cons.mp hnd
        apply hx
        rw [hxp, ← hyp]
        exact List.mem_cons_self
      · exact ⟨x, List.mem_cons_self, hxp⟩

theorem lineDeg_ge_two_of_unique_in_class (A : Arrangement K) (hk : 3 ≤ A.points.length)
    (l : Line K) (hl : l ∈ A.lines)
    (huniq : ∀ l' ∈ A.lines, parallel l l' → sameLine l' l) : 2 ≤ lineDeg A l := by
  by_cases h2 : 2 ≤ lineDeg A l
  · exact h2
  · exfalso
    have hpos : 0 < lineDeg A l := lineDeg_pos_of_three_points A hk l hl
    have hdeg1 : lineDeg A l ≤ 1 := by omega
    have hflt_ne : A.points.filter (fun q => decide (onLine q l)) ≠ [] := by
      intro heq
      dsimp only [lineDeg] at hpos
      rw [heq] at hpos
      cases hpos
    obtain ⟨p0, hp0_mem_flt⟩ := List.exists_mem_of_ne_nil _ hflt_ne
    have hp0_mem : p0 ∈ A.points := (List.mem_filter.mp hp0_mem_flt).1
    have hp0_on : onLine p0 l := of_decide_eq_true (List.mem_filter.mp hp0_mem_flt).2
    obtain ⟨p1, hp1_mem, hp1_ne⟩ := exists_other_point_on_ne A.points A.points_nodup (by omega) p0
    have hp1_not_on : ¬ onLine p1 l := fun hon =>
      hp1_ne (mem_filter_length_eq_one_uniq A l hdeg1 hp0_mem hp0_on hp1_mem hon)
    obtain ⟨l1, hl1, l2, hl2, hns12, h11, h12⟩ := A.rule1 p1 hp1_mem
    have hnp1 : ¬ parallel l l1 := by
      intro hpar
      have hs := huniq l1 hl1 hpar
      exact hp1_not_on ((onLine_congr hs p1).mp h11)
    have hnp2 : ¬ parallel l l2 := by
      intro hpar
      have hs := huniq l2 hl2 hpar
      exact hp1_not_on ((onLine_congr hs p1).mp h12)
    obtain ⟨q1, hq1_mem, hq1_l, hq1_1⟩ := A.rule2 l hl l1 hl1 hnp1
    obtain ⟨q2, hq2_mem, hq2_l, hq2_2⟩ := A.rule2 l hl l2 hl2 hnp2
    have hq1_eq : q1 = p0 := mem_filter_length_eq_one_uniq A l hdeg1 hp0_mem hp0_on hq1_mem hq1_l
    have hq2_eq : q2 = p0 := mem_filter_length_eq_one_uniq A l hdeg1 hp0_mem hp0_on hq2_mem hq2_l
    subst hq1_eq hq2_eq
    exact hns12 (sameLine_of_two_points hp1_ne h11 hq1_1 h12 hq2_2)

theorem mu_pos (A : Arrangement K) (hk : 3 ≤ A.points.length)
    {c : Line K} (hc : c ∈ slopeReps A.lines) : 𝟘 <ₖ mu A c := by
  have hc_mem : c ∈ A.lines := slopeReps_sub A.lines c hc
  obtain ⟨idx, hidx⟩ := exists_fin_of_mem hc_mem
  dsimp only [mu]
  refine sumFin_pos_of_pos_at ?_ idx ?_
  · intro j
    by_cases hp : parallel A.lines[j] c
    · rw [ite_pos hp]
      exact le_of_lt (div_pos zero_lt_one (ofNatK_pos _ (lineDeg_pos_of_three_points A hk A.lines[j] (mem_of_getElem j))))
    · rw [ite_neg hp]; exact le_refl 𝟘
  · rw [ite_pos (hidx ▸ parallel_refl c)]
    exact div_pos zero_lt_one (ofNatK_pos _ (lineDeg_pos_of_three_points A hk A.lines[idx] (mem_of_getElem idx)))

noncomputable def T_list (A : Arrangement K) : List (Line K) :=
  (slopeReps A.lines).filter (fun c => decide (mu A c = 𝟙))

theorem ker_S_eq_zero_of_mu_eq_one (A : Arrangement K) (w : Fin A.lines.length → K)
    (hw : ∀ p : Fin A.points.length, sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w j) = 𝟘)
    (hk : 3 ≤ A.points.length) {c : Line K} (hmu : mu A c = 𝟙) :
    sumFin A.lines.length w = 𝟘 := by
  have heq := classSum_mu_eq A w hw hk c
  rw [hmu, sub_self, zero_mul, one_mul] at heq
  calc sumFin A.lines.length w
      = negₖ (negₖ (sumFin A.lines.length w)) := (neg_neg _).symm
    _ = negₖ 𝟘 := congrArg (fun x => negₖ x) heq.symm
    _ = 𝟘 := neg_zero

theorem w_zero_of_all_classSum_zero (A : Arrangement K) (w : Fin A.lines.length → K)
    (hw : ∀ p : Fin A.points.length, sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w j) = 𝟘)
    (hk : 3 ≤ A.points.length)
    (hS : sumFin A.lines.length w = 𝟘)
    (hcs : ∀ r ∈ slopeReps A.lines, classSum A w r = 𝟘) :
    ∀ j : Fin A.lines.length, w j = 𝟘 := by
  intro j
  rw [kernel_eq_class_formula A w hw hk j, hS]
  obtain ⟨r, hr_mem, hr_par⟩ := slopeReps_cov A.lines A.lines[j] (mem_of_getElem j)
  rw [classSum_congr A w hr_par, hcs r hr_mem, sub_zero, fdiv, zero_mul]

theorem classSum_eq_zero_of_mu_ne_one (A : Arrangement K) (w : Fin A.lines.length → K)
    (hw : ∀ p : Fin A.points.length, sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w j) = 𝟘)
    (hk : 3 ≤ A.points.length)
    (hS : sumFin A.lines.length w = 𝟘)
    {c : Line K} (hne : mu A c ≠ 𝟙) :
    classSum A w c = 𝟘 := by
  have heq := classSum_mu_eq A w hw hk c
  rw [hS, mul_zero, neg_zero] at heq
  have hnz : 𝟙 -ₖ mu A c ≠ 𝟘 := fun hz => hne (sub_eq_zero_iff.mp hz).symm
  rcases mul_eq_zero.mp heq with h | h
  · exact absurd h hnz
  · exact h

theorem parallel_filter_unique_through_point (A : Arrangement K) (r : Line K) (p : Point K)
    {i j : Fin A.lines.length} (hij : i ≠ j)
    (hpi : parallel A.lines[i] r) (hpj : parallel A.lines[j] r)
    (hoi : onLine p A.lines[i]) (hoj : onLine p A.lines[j]) : False := by
  have hns : ¬ sameLine A.lines[i] A.lines[j] := lines_getElem_not_sameLine A hij
  have hpar : parallel A.lines[i] A.lines[j] := parallel_trans hpi (parallel_symm hpj)
  exact parallel_disjoint hns hpar p hoi hoj

theorem inv_eq_inv_imp {a b : K} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) (h : 𝟙 /ₖ a = 𝟙 /ₖ b) : a = b := by
  have h1 := congrArg (fun x => a *ₖ (x *ₖ b)) h
  rw [fdiv, one_mul, fdiv, one_mul,
      CommField.mul_comm (CommField.inv a) b, ← CommField.mul_assoc a b,
      CommField.mul_comm a b, CommField.mul_assoc b a, mul_inv_cancel ha, mul_one,
      inv_mul_cancel hb, mul_one] at h1
  exact h1.symm

theorem filter_len_of_mu_eq_one (A : Arrangement K) (d : Nat) (hd : 0 < d) (r : Line K)
    (hmur : mu A r = 𝟙) (hdegr : ∀ l ∈ A.lines, parallel l r → lineDeg A l = d) :
    (A.lines.filter (fun l => decide (parallel l r))).length = d := by
  have hsum : mu A r = ofNatK ((A.lines.filter (fun l => decide (parallel l r))).length) /ₖ ofNatK d := by
    dsimp only [mu]
    have hterm : ∀ j : Fin A.lines.length,
        (if parallel A.lines[j] r then 𝟙 /ₖ ofNatK (lineDeg A A.lines[j]) else (𝟘 : K)) =
          (if parallel A.lines[j] r then (𝟙 : K) else 𝟘) *ₖ (𝟙 /ₖ ofNatK d) := by
      intro j
      by_cases hjr : parallel A.lines[j] r
      · rw [ite_pos hjr, ite_pos hjr, one_mul, hdegr A.lines[j] (mem_of_getElem j) hjr]
      · rw [ite_neg hjr, ite_neg hjr, zero_mul]
    rw [sumFin_ext hterm, sumFin_mul_right]
    have gen : ∀ (ls : List (Line K)),
        sumFin ls.length (fun j => if parallel ls[j] r then (𝟙 : K) else 𝟘) =
          ofNatK (ls.filter (fun l => decide (parallel l r))).length := by
      intro ls
      induction ls with
      | nil => rfl
      | cons x xs ih =>
        rw [sumFin_list_cons x xs (fun l => if parallel l r then (𝟙 : K) else 𝟘), ih]
        dsimp only [List.filter]
        by_cases hx : parallel x r
        · rw [ite_pos hx, decide_eq_true hx]
          dsimp only [List.length, ofNatK]; rw [CommField.add_comm]
        · rw [ite_neg hx, decide_eq_false hx, zero_add]
    rw [gen A.lines, fdiv, one_mul]; rfl
  rw [hmur] at hsum
  have hd_ne : (ofNatK d : K) ≠ 𝟘 := ofNatK_ne_zero _ hd
  have hmul := congrArg (· *ₖ ofNatK d) hsum
  rw [one_mul, div_mul_cancel hd_ne] at hmul
  exact (ofNatK_inj hmul).symm

theorem sumFin_par_on_single (A : Arrangement K) (r : Line K) (p : Point K) (g : Line K → K)
    (l : Line K) (hl : l ∈ A.lines) (hpar : parallel l r) (hon : onLine p l) :
    sumFin A.lines.length (fun j => if parallel A.lines[j] r ∧ onLine p A.lines[j] then g A.lines[j] else 𝟘) = g l := by
  obtain ⟨idx, hidx⟩ := exists_fin_of_mem hl
  have hfun : ∀ j : Fin A.lines.length,
      (if parallel A.lines[j] r ∧ onLine p A.lines[j] then g A.lines[j] else 𝟘) =
        if j = idx then g l else 𝟘 := by
    intro j
    by_cases hji : j = idx
    · subst hji; rw [ite_pos rfl, ite_pos ⟨hidx.symm ▸ hpar, hidx.symm ▸ hon⟩, hidx]
    · rw [ite_neg hji]
      have hnot : ¬ (parallel A.lines[j] r ∧ onLine p A.lines[j]) := fun ⟨hjr, hjon⟩ =>
        parallel_filter_unique_through_point A r p hji hjr (hidx.symm ▸ hpar) hjon (hidx.symm ▸ hon)
      rw [ite_neg hnot]
  exact (sumFin_ext hfun).trans (sumFin_ite_eq A.lines.length idx (g l))

theorem sumFin_par_on_zero (A : Arrangement K) (r : Line K) (p : Point K) (g : Line K → K)
    (hnone : ¬ ∃ l ∈ A.lines, parallel l r ∧ onLine p l) :
    sumFin A.lines.length (fun j => if parallel A.lines[j] r ∧ onLine p A.lines[j] then g A.lines[j] else 𝟘) = 𝟘 := by
  have hz : ∀ j : Fin A.lines.length,
      (if parallel A.lines[j] r ∧ onLine p A.lines[j] then g A.lines[j] else 𝟘) = 𝟘 := by
    intro j
    exact ite_neg (fun ⟨hjr, hjon⟩ => hnone ⟨A.lines[j], mem_of_getElem j, hjr, hjon⟩)
  exact (sumFin_ext hz).trans (sumFin_zero A.lines.length)

theorem T_pair_grid_structure (A : Arrangement K) (hk : 3 ≤ A.points.length)
    {r1 r2 : Line K} (hr1 : r1 ∈ slopeReps A.lines) (hr2 : r2 ∈ slopeReps A.lines)
    (hnp : ¬ parallel r1 r2) (hmu1 : mu A r1 = 𝟙) (hmu2 : mu A r2 = 𝟙) :
    ∃ d : Nat, 2 ≤ d ∧
      (A.lines.filter (fun l => decide (parallel l r1))).length = d ∧
      (A.lines.filter (fun l => decide (parallel l r2))).length = d ∧
      (∀ l ∈ A.lines, parallel l r1 → lineDeg A l = d) ∧
      (∀ l ∈ A.lines, parallel l r2 → lineDeg A l = d) ∧
      (∀ p ∈ A.points,
        (∃ l1 ∈ A.lines, parallel l1 r1 ∧ onLine p l1) ↔
        (∃ l2 ∈ A.lines, parallel l2 r2 ∧ onLine p l2)) := by
  let w12 : Fin A.lines.length → K := fun j =>
    if parallel A.lines[j] r1 then 𝟙 /ₖ ofNatK (lineDeg A A.lines[j])
    else if parallel A.lines[j] r2 then negₖ (𝟙 /ₖ ofNatK (lineDeg A A.lines[j]))
    else 𝟘
  have hdisj_par : ∀ l : Line K, parallel l r1 → ¬ parallel l r2 := fun l h1 h2 =>
    hnp (parallel_trans (parallel_symm h1) h2)
  have hw12_quad :
      sumFin A.points.length (fun p =>
        (sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w12 j)) *ₖ
        (sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w12 j))) = 𝟘 := by
    have hexp :
        sumFin A.points.length (fun p =>
          (sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w12 j)) *ₖ
          (sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w12 j))) =
        sumFin A.lines.length (fun i => w12 i *ₖ sumFin A.lines.length (fun j =>
          (sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p])) *ₖ w12 j)) := by
      calc sumFin A.points.length (fun p =>
              (sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w12 j)) *ₖ
              (sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w12 j)))
          = sumFin A.points.length (fun p => sumFin A.lines.length (fun i =>
              (incK A.lines[i] A.points[p] *ₖ w12 i) *ₖ
              (sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w12 j)))) :=
              sumFin_ext (fun p => (sumFin_mul_right _ _ _).symm)
        _ = sumFin A.lines.length (fun i => sumFin A.points.length (fun p =>
              (incK A.lines[i] A.points[p] *ₖ w12 i) *ₖ
              (sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w12 j)))) := sumFin_comm _ _ _
        _ = sumFin A.lines.length (fun i => sumFin A.points.length (fun p => w12 i *ₖ
              sumFin A.lines.length (fun j => (incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p]) *ₖ w12 j))) := by
              apply sumFin_ext; intro i; apply sumFin_ext; intro p
              rw [CommField.mul_comm (incK A.lines[i] A.points[p]) (w12 i), CommField.mul_assoc (w12 i)]
              congr 1
              rw [← sumFin_mul_left]
              apply sumFin_ext; intro j; ac_rfl
        _ = sumFin A.lines.length (fun i => w12 i *ₖ sumFin A.points.length (fun p =>
              sumFin A.lines.length (fun j => (incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p]) *ₖ w12 j))) :=
              sumFin_ext (fun i => sumFin_mul_left _ _ _)
        _ = sumFin A.lines.length (fun i => w12 i *ₖ sumFin A.lines.length (fun j =>
              sumFin A.points.length (fun p => (incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p]) *ₖ w12 j))) := by
              apply sumFin_ext; intro i; rw [sumFin_comm]
        _ = sumFin A.lines.length (fun i => w12 i *ₖ sumFin A.lines.length (fun j =>
              (sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p])) *ₖ w12 j)) := by
              apply sumFin_ext; intro i; congr 1
              apply sumFin_ext; intro j; rw [sumFin_mul_right]
    rw [hexp]
    have hzero_row : ∀ i : Fin A.lines.length,
        w12 i *ₖ sumFin A.lines.length (fun j =>
          (sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p])) *ₖ w12 j) = 𝟘 := by
      intro i
      by_cases hp1 : parallel A.lines[i] r1
      · have hinner : sumFin A.lines.length (fun j =>
            (sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p])) *ₖ w12 j) = 𝟘 := by
          have hterm : ∀ j : Fin A.lines.length,
              (sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p])) *ₖ w12 j =
                (if j = i then 𝟙 else 𝟘) +ₖ
                (if parallel A.lines[j] r2 then negₖ (𝟙 /ₖ ofNatK (lineDeg A A.lines[j])) else 𝟘) := by
            intro j
            by_cases hji : j = i
            · subst hji
              have hnp2 : ¬ parallel A.lines[j] r2 := hdisj_par _ hp1
              rw [ite_pos rfl, ite_neg hnp2, add_zero, sumFin_inc_self]
              dsimp only [w12]; rw [ite_pos hp1]
              have hd_ne : (ofNatK (lineDeg A A.lines[j]) : K) ≠ 𝟘 :=
                ofNatK_ne_zero _ (lineDeg_pos_of_three_points A hk A.lines[j] (mem_of_getElem j))
              rw [fdiv, one_mul, mul_inv_cancel hd_ne]
            · rw [ite_neg hji, zero_add]
              by_cases hj1 : parallel A.lines[j] r1
              · have hnp2 : ¬ parallel A.lines[j] r2 := hdisj_par _ hj1
                rw [ite_neg hnp2]
                have hpij : parallel A.lines[i] A.lines[j] := parallel_trans hp1 (parallel_symm hj1)
                rw [sumFin_inc_parallel A (Ne.symm hji) hpij, zero_mul]
              · by_cases hj2 : parallel A.lines[j] r2
                · rw [ite_pos hj2]
                  have hnpij : ¬ parallel A.lines[i] A.lines[j] := fun h =>
                    hdisj_par A.lines[i] hp1 (parallel_trans h hj2)
                  rw [sumFin_inc_not_parallel A hnpij, one_mul]
                  dsimp only [w12]; rw [ite_neg hj1, ite_pos hj2]
                · rw [ite_neg hj2]
                  have hw0 : w12 j = 𝟘 := by dsimp only [w12]; rw [ite_neg hj1, ite_neg hj2]
                  rw [hw0, mul_zero]
          rw [sumFin_ext hterm, sumFin_add, sumFin_ite_eq]
          have hneg : sumFin A.lines.length (fun j => if parallel A.lines[j] r2 then negₖ (𝟙 /ₖ ofNatK (lineDeg A A.lines[j])) else 𝟘) =
              negₖ (mu A r2) := by
            have h1 : ∀ j : Fin A.lines.length,
                (if parallel A.lines[j] r2 then negₖ (𝟙 /ₖ ofNatK (lineDeg A A.lines[j])) else (𝟘 : K)) =
                  negₖ (𝟙 : K) *ₖ (if parallel A.lines[j] r2 then 𝟙 /ₖ ofNatK (lineDeg A A.lines[j]) else (𝟘 : K)) := by
              intro j
              by_cases hj2 : parallel A.lines[j] r2
              · rw [ite_pos hj2, ite_pos hj2, neg_mul, one_mul]
              · rw [ite_neg hj2, ite_neg hj2, mul_zero]
            rw [sumFin_ext h1, sumFin_mul_left, neg_mul, one_mul]; rfl
          rw [hneg, hmu2, add_neg_cancel]
        rw [hinner, mul_zero]
      · by_cases hp2 : parallel A.lines[i] r2
        · have hinner : sumFin A.lines.length (fun j =>
              (sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p])) *ₖ w12 j) = 𝟘 := by
            have hterm : ∀ j : Fin A.lines.length,
                (sumFin A.points.length (fun p => incK A.lines[i] A.points[p] *ₖ incK A.lines[j] A.points[p])) *ₖ w12 j =
                  (if j = i then negₖ 𝟙 else 𝟘) +ₖ
                  (if parallel A.lines[j] r1 then 𝟙 /ₖ ofNatK (lineDeg A A.lines[j]) else 𝟘) := by
              intro j
              by_cases hji : j = i
              · subst hji
                rw [ite_pos rfl, ite_neg hp1, add_zero, sumFin_inc_self]
                dsimp only [w12]; rw [ite_neg hp1, ite_pos hp2, mul_neg]
                have hd_ne : (ofNatK (lineDeg A A.lines[j]) : K) ≠ 𝟘 :=
                  ofNatK_ne_zero _ (lineDeg_pos_of_three_points A hk A.lines[j] (mem_of_getElem j))
                rw [fdiv, one_mul, mul_inv_cancel hd_ne]
              · rw [ite_neg hji, zero_add]
                by_cases hj1 : parallel A.lines[j] r1
                · rw [ite_pos hj1]
                  have hnpij : ¬ parallel A.lines[i] A.lines[j] := fun h =>
                    hdisj_par A.lines[j] hj1 (parallel_trans (parallel_symm h) hp2)
                  rw [sumFin_inc_not_parallel A hnpij, one_mul]
                  dsimp only [w12]; rw [ite_pos hj1]
                · rw [ite_neg hj1]
                  by_cases hj2 : parallel A.lines[j] r2
                  · have hpij : parallel A.lines[i] A.lines[j] := parallel_trans hp2 (parallel_symm hj2)
                    rw [sumFin_inc_parallel A (Ne.symm hji) hpij, zero_mul]
                  · have hw0 : w12 j = 𝟘 := by dsimp only [w12]; rw [ite_neg hj1, ite_neg hj2]
                    rw [hw0, mul_zero]
            rw [sumFin_ext hterm, sumFin_add, sumFin_ite_eq]
            change negₖ 𝟙 +ₖ mu A r1 = 𝟘
            rw [hmu1, neg_add_cancel]
          rw [hinner, mul_zero]
        · have hw0 : w12 i = 𝟘 := by dsimp only [w12]; rw [ite_neg hp1, ite_neg hp2]
          rw [hw0, zero_mul]
    rw [sumFin_ext hzero_row, sumFin_zero]
  have hw12_pt : ∀ p : Fin A.points.length,
      sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w12 j) = 𝟘 :=
    (sumFin_sq_eq_zero_iff A.points.length _).mp hw12_quad
  have hp_equiv : ∀ p ∈ A.points,
      ((∃ l1 ∈ A.lines, parallel l1 r1 ∧ onLine p l1) ↔
       (∃ l2 ∈ A.lines, parallel l2 r2 ∧ onLine p l2)) ∧
      (∀ l1 ∈ A.lines, parallel l1 r1 → onLine p l1 →
       ∀ l2 ∈ A.lines, parallel l2 r2 → onLine p l2 → lineDeg A l1 = lineDeg A l2) := by
    intro p hp_mem
    obtain ⟨idx, hidx⟩ := exists_fin_of_mem hp_mem
    have hrow := hw12_pt idx
    rw [hidx] at hrow
    have hsplit_pt :
        sumFin A.lines.length (fun j => incK A.lines[j] p *ₖ w12 j) =
        sumFin A.lines.length (fun j => if parallel A.lines[j] r1 ∧ onLine p A.lines[j] then 𝟙 /ₖ ofNatK (lineDeg A A.lines[j]) else 𝟘) +ₖ
        sumFin A.lines.length (fun j => if parallel A.lines[j] r2 ∧ onLine p A.lines[j] then negₖ (𝟙 /ₖ ofNatK (lineDeg A A.lines[j])) else 𝟘) := by
      rw [← sumFin_add]
      apply sumFin_ext; intro j
      by_cases hon : onLine p A.lines[j]
      · rw [incK_pos hon, one_mul]
        by_cases hj1 : parallel A.lines[j] r1
        · have hj2 : ¬ parallel A.lines[j] r2 := hdisj_par _ hj1
          rw [ite_pos ⟨hj1, hon⟩, ite_neg (fun h => hj2 h.1), add_zero]
          dsimp only [w12]; rw [ite_pos hj1]
        · by_cases hj2 : parallel A.lines[j] r2
          · rw [ite_neg (fun h => hj1 h.1), ite_pos ⟨hj2, hon⟩, zero_add]
            dsimp only [w12]; rw [ite_neg hj1, ite_pos hj2]
          · rw [ite_neg (fun h => hj1 h.1), ite_neg (fun h => hj2 h.1), add_zero]
            dsimp only [w12]; rw [ite_neg hj1, ite_neg hj2]
      · rw [incK_neg hon, zero_mul, ite_neg (fun h => hon h.2), ite_neg (fun h => hon h.2), add_zero]
    rw [hsplit_pt] at hrow
    constructor
    · constructor
      · rintro ⟨l1, hl1, h1r, h1on⟩
        rw [sumFin_par_on_single A r1 p (fun l => 𝟙 /ₖ ofNatK (lineDeg A l)) l1 hl1 h1r h1on] at hrow
        by_cases h2ex : ∃ l2 ∈ A.lines, parallel l2 r2 ∧ onLine p l2
        · exact h2ex
        · exfalso
          rw [sumFin_par_on_zero A r2 p (fun l => negₖ (𝟙 /ₖ ofNatK (lineDeg A l))) h2ex, add_zero] at hrow
          have hpos : (𝟘 : K) <ₖ 𝟙 /ₖ ofNatK (lineDeg A l1) :=
            div_pos zero_lt_one (ofNatK_pos _ (lineDeg_pos_of_three_points A hk l1 hl1))
          exact ne_of_lt hpos hrow.symm
      · rintro ⟨l2, hl2, h2r, h2on⟩
        rw [sumFin_par_on_single A r2 p (fun l => negₖ (𝟙 /ₖ ofNatK (lineDeg A l))) l2 hl2 h2r h2on] at hrow
        by_cases h1ex : ∃ l1 ∈ A.lines, parallel l1 r1 ∧ onLine p l1
        · exact h1ex
        · exfalso
          rw [sumFin_par_on_zero A r1 p (fun l => 𝟙 /ₖ ofNatK (lineDeg A l)) h1ex, zero_add] at hrow
          have hpos : (𝟘 : K) <ₖ 𝟙 /ₖ ofNatK (lineDeg A l2) :=
            div_pos zero_lt_one (ofNatK_pos _ (lineDeg_pos_of_three_points A hk l2 hl2))
          have hneg_zero := congrArg CommField.neg hrow
          rw [neg_neg, neg_zero] at hneg_zero
          exact ne_of_lt hpos hneg_zero.symm
    · intro l1 hl1 h1r h1on l2 hl2 h2r h2on
      rw [sumFin_par_on_single A r1 p (fun l => 𝟙 /ₖ ofNatK (lineDeg A l)) l1 hl1 h1r h1on,
          sumFin_par_on_single A r2 p (fun l => negₖ (𝟙 /ₖ ofNatK (lineDeg A l))) l2 hl2 h2r h2on,
          ← sub_eq_add_neg, sub_eq_zero_iff] at hrow
      have hne1 : (ofNatK (lineDeg A l1) : K) ≠ 𝟘 := ofNatK_ne_zero _ (lineDeg_pos_of_three_points A hk l1 hl1)
      have hne2 : (ofNatK (lineDeg A l2) : K) ≠ 𝟘 := ofNatK_ne_zero _ (lineDeg_pos_of_three_points A hk l2 hl2)
      exact ofNatK_inj (inv_eq_inv_imp hne1 hne2 hrow)
  -- Now all lines in C1 and C2 share common degree d
  have hr1_mem : r1 ∈ A.lines := slopeReps_sub A.lines r1 hr1
  have hr2_mem : r2 ∈ A.lines := slopeReps_sub A.lines r2 hr2
  let d := lineDeg A r1
  have hd_pos : 0 < d := lineDeg_pos_of_three_points A hk r1 hr1_mem
  have hdeg1 : ∀ l1 ∈ A.lines, parallel l1 r1 → lineDeg A l1 = d := by
    intro l1 hl1 h1r
    have hnp12 : ¬ parallel l1 r2 := hdisj_par l1 h1r
    obtain ⟨p, hp_mem, hp1, hp2⟩ := A.rule2 l1 hl1 r2 hr2_mem hnp12
    obtain ⟨q, hq_mem, hqr1, hqr2⟩ := A.rule2 r1 hr1_mem r2 hr2_mem hnp
    have h12 : lineDeg A l1 = lineDeg A r2 := (hp_equiv p hp_mem).2 l1 hl1 h1r hp1 r2 hr2_mem (parallel_refl r2) hp2
    have hr12 : lineDeg A r1 = lineDeg A r2 := (hp_equiv q hq_mem).2 r1 hr1_mem (parallel_refl r1) hqr1 r2 hr2_mem (parallel_refl r2) hqr2
    exact h12.trans hr12.symm
  have hdeg2 : ∀ l2 ∈ A.lines, parallel l2 r2 → lineDeg A l2 = d := by
    intro l2 hl2 h2r
    have hnp12 : ¬ parallel r1 l2 := fun h => hdisj_par l2 (parallel_symm h) h2r
    obtain ⟨p, hp_mem, hp1, hp2⟩ := A.rule2 r1 hr1_mem l2 hl2 hnp12
    exact ((hp_equiv p hp_mem).2 r1 hr1_mem (parallel_refl r1) hp1 l2 hl2 h2r hp2).symm
  have hlen1 := filter_len_of_mu_eq_one A d hd_pos r1 hmu1 hdeg1
  have hlen2 := filter_len_of_mu_eq_one A d hd_pos r2 hmu2 hdeg2
  have hd_ge2 : 2 ≤ d := by
    by_cases h2 : 2 ≤ d
    · exact h2
    · exfalso
      have hd1 : d = 1 := by omega
      have huniq1 : ∀ l' ∈ A.lines, parallel r1 l' → sameLine l' r1 := by
        intro l' hl' hpar
        by_cases hs : sameLine l' r1
        · exact hs
        · exfalso
          have hne_rl : r1 ≠ l' := fun heq => hs (heq ▸ sameLine_refl r1)
          have hnd2' : [r1, l'].Nodup :=
            List.nodup_cons.mpr ⟨fun hm => hne_rl (List.mem_singleton.mp hm),
              List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
          have hsub2 : ∀ x ∈ [r1, l'], x ∈ A.lines.filter (fun l => decide (parallel l r1)) := by
            intro x hx
            rcases List.mem_cons.mp hx with hx1 | hx2
            · rw [hx1]; exact List.mem_filter.mpr ⟨hr1_mem, decide_eq_true (parallel_refl r1)⟩
            · rcases List.mem_singleton.mp hx2 with hx2'
              rw [hx2']; exact List.mem_filter.mpr ⟨hl', decide_eq_true (parallel_symm hpar)⟩
          have hle2 := nodup_sublist_length_le hnd2' hsub2
          dsimp only [List.length] at hle2
          omega
      have hd_ge2' := lineDeg_ge_two_of_unique_in_class A hk r1 hr1_mem huniq1
      change 2 ≤ d at hd_ge2'
      omega
  exact ⟨d, hd_ge2, hlen1, hlen2, hdeg1, hdeg2, fun p hp => (hp_equiv p hp).1⟩

noncomputable def lineScale (l r : Line K) : K :=
  if l.a ≠ 𝟘 then r.a /ₖ l.a else r.b /ₖ l.b

noncomputable def cNorm (l r : Line K) : K :=
  lineScale l r *ₖ l.c

theorem cNorm_onLine_iff {l r : Line K} (hp : parallel l r) (p : Point K) :
    onLine p l ↔ r.a *ₖ p.1 +ₖ r.b *ₖ p.2 = cNorm l r := by
  have hsc : lineScale l r ≠ 𝟘 ∧ lineScale l r *ₖ l.a = r.a ∧ lineScale l r *ₖ l.b = r.b := by
    dsimp only [lineScale]
    by_cases hla : l.a ≠ 𝟘
    · rw [ite_pos hla]
      have hra : r.a ≠ 𝟘 := by
        intro hz
        dsimp only [parallel] at hp
        rw [hz, zero_mul] at hp
        rcases mul_eq_zero.mp hp with ha0 | hb0
        · exact hla ha0
        · exact r.nonzero.elim (· hz) (· hb0)
      refine ⟨div_ne_zero hra hla, div_mul_cancel hla, ?_⟩
      calc (r.a /ₖ l.a) *ₖ l.b
          = (r.a *ₖ l.b) /ₖ l.a := by rw [fdiv, fdiv]; ac_rfl
        _ = (l.a *ₖ r.b) /ₖ l.a := by rw [hp]
        _ = r.b := by rw [CommField.mul_comm l.a r.b, fdiv, CommField.mul_assoc, mul_inv_cancel hla, mul_one]
    · rw [ite_neg hla]
      have hla0 : l.a = 𝟘 := by by_cases h : l.a = 𝟘; exact h; exact absurd h hla
      have hlb : l.b ≠ 𝟘 := l.nonzero.elim (fun h => absurd hla0 h) id
      have hra0 : r.a = 𝟘 := by
        dsimp only [parallel] at hp
        rw [hla0, zero_mul] at hp
        rcases mul_eq_zero.mp hp.symm with h1 | h2
        · exact h1
        · exact absurd h2 hlb
      have hrb : r.b ≠ 𝟘 := r.nonzero.elim (fun h => absurd hra0 h) id
      refine ⟨div_ne_zero hrb hlb, ?_, div_mul_cancel hlb⟩
      rw [hla0, hra0, mul_zero]
  obtain ⟨ht_ne, hta, htb⟩ := hsc
  have hlin : r.a *ₖ p.1 +ₖ r.b *ₖ p.2 = lineScale l r *ₖ (l.a *ₖ p.1 +ₖ l.b *ₖ p.2) := by
    rw [← hta, ← htb, CommField.left_distrib]
    congr 1 <;> ac_rfl
  dsimp only [onLine, cNorm]
  rw [hlin]
  constructor
  · intro hon; rw [hon]
  · intro heq
    have hinv := congrArg (CommField.inv (lineScale l r) *ₖ ·) heq
    rw [← CommField.mul_assoc, inv_mul_cancel ht_ne, one_mul,
        ← CommField.mul_assoc, inv_mul_cancel ht_ne, one_mul] at hinv
    exact hinv

theorem cNorm_inj_of_distinct {l1 l2 r : Line K} (h1 : parallel l1 r) (h2 : parallel l2 r)
    (hns : ¬ sameLine l1 l2) (heq : cNorm l1 r = cNorm l2 r) : False := by
  have hp12 : parallel l1 l2 := parallel_trans h1 (parallel_symm h2)
  have hpt : ∃ p : Point K, onLine p l1 := by
    rcases l1.nonzero with ha | hb
    · refine ⟨(l1.c /ₖ l1.a, 𝟘), ?_⟩
      dsimp only [onLine]; rw [mul_zero, add_zero, CommField.mul_comm, div_mul_cancel ha]
    · refine ⟨(𝟘, l1.c /ₖ l1.b), ?_⟩
      dsimp only [onLine]; rw [mul_zero, zero_add, CommField.mul_comm, div_mul_cancel hb]
  obtain ⟨p, hp1⟩ := hpt
  have hp2 : onLine p l2 := (cNorm_onLine_iff h2 p).mpr (((cNorm_onLine_iff h1 p).mp hp1).trans heq)
  exact hns (sameLine_of_parallel_of_onLine hp12 hp1 hp2)

theorem basis_coeff_decomp (r1 r2 r3 : Line K) (hnp : ¬ parallel r1 r2) :
    let det := r1.a *ₖ r2.b -ₖ r2.a *ₖ r1.b
    let alpha := (r3.a *ₖ r2.b -ₖ r2.a *ₖ r3.b) /ₖ det
    let beta := (r1.a *ₖ r3.b -ₖ r3.a *ₖ r1.b) /ₖ det
    det ≠ 𝟘 ∧
    alpha *ₖ r1.a +ₖ beta *ₖ r2.a = r3.a ∧
    alpha *ₖ r1.b +ₖ beta *ₖ r2.b = r3.b := by
  intro det alpha beta
  have hdet : det ≠ 𝟘 := fun hz => hnp (sub_eq_zero_iff.mp hz)
  refine ⟨hdet, ?_, ?_⟩
  · rw [CommField.mul_comm alpha r1.a, CommField.mul_comm beta r2.a]
    dsimp only [alpha, beta]
    rw [← mul_div_assoc, ← mul_div_assoc, div_add_div_same]
    apply (div_eq_iff hdet).mpr
    dsimp only [fsub, det]
    rw [CommField.left_distrib, CommField.left_distrib, CommField.left_distrib,
        mul_neg, mul_neg, mul_neg]
    rw [show r1.a *ₖ (r3.a *ₖ r2.b) = r3.a *ₖ (r1.a *ₖ r2.b) by ac_rfl,
        show r1.a *ₖ (r2.a *ₖ r3.b) = r2.a *ₖ r1.a *ₖ r3.b by ac_rfl,
        show r2.a *ₖ (r1.a *ₖ r3.b) = r2.a *ₖ r1.a *ₖ r3.b by ac_rfl,
        show r2.a *ₖ (r3.a *ₖ r1.b) = r3.a *ₖ (r2.a *ₖ r1.b) by ac_rfl]
    calc (r3.a *ₖ (r1.a *ₖ r2.b) +ₖ negₖ (r2.a *ₖ r1.a *ₖ r3.b)) +ₖ
          (r2.a *ₖ r1.a *ₖ r3.b +ₖ negₖ (r3.a *ₖ (r2.a *ₖ r1.b)))
        = (r3.a *ₖ (r1.a *ₖ r2.b) +ₖ negₖ (r3.a *ₖ (r2.a *ₖ r1.b))) +ₖ
          (r2.a *ₖ r1.a *ₖ r3.b +ₖ negₖ (r2.a *ₖ r1.a *ₖ r3.b)) := by ac_rfl
      _ = r3.a *ₖ (r1.a *ₖ r2.b) +ₖ negₖ (r3.a *ₖ (r2.a *ₖ r1.b)) := by rw [add_neg_cancel, add_zero]
  · rw [CommField.mul_comm alpha r1.b, CommField.mul_comm beta r2.b]
    dsimp only [alpha, beta]
    rw [← mul_div_assoc, ← mul_div_assoc, div_add_div_same]
    apply (div_eq_iff hdet).mpr
    dsimp only [fsub, det]
    rw [CommField.left_distrib, CommField.left_distrib, CommField.left_distrib,
        mul_neg, mul_neg, mul_neg]
    rw [show r1.b *ₖ (r3.a *ₖ r2.b) = r2.b *ₖ r1.b *ₖ r3.a by ac_rfl,
        show r1.b *ₖ (r2.a *ₖ r3.b) = r3.b *ₖ (r2.a *ₖ r1.b) by ac_rfl,
        show r2.b *ₖ (r1.a *ₖ r3.b) = r3.b *ₖ (r1.a *ₖ r2.b) by ac_rfl,
        show r2.b *ₖ (r3.a *ₖ r1.b) = r2.b *ₖ r1.b *ₖ r3.a by ac_rfl]
    calc (r2.b *ₖ r1.b *ₖ r3.a +ₖ negₖ (r3.b *ₖ (r2.a *ₖ r1.b))) +ₖ
          (r3.b *ₖ (r1.a *ₖ r2.b) +ₖ negₖ (r2.b *ₖ r1.b *ₖ r3.a))
        = (r3.b *ₖ (r1.a *ₖ r2.b) +ₖ negₖ (r3.b *ₖ (r2.a *ₖ r1.b))) +ₖ
          (r2.b *ₖ r1.b *ₖ r3.a +ₖ negₖ (r2.b *ₖ r1.b *ₖ r3.a)) := by ac_rfl
      _ = r3.b *ₖ (r1.a *ₖ r2.b) +ₖ negₖ (r3.b *ₖ (r2.a *ₖ r1.b)) := by rw [add_neg_cancel, add_zero]

omit [LinearOrderedField K] in
theorem nodup_of_pairwise_irrefl {α : Type} {R : α → α → Prop} {l : List α}
    (hir : ∀ x, ¬ R x x) (hpw : l.Pairwise R) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
    exact List.nodup_cons.mpr ⟨fun hm => hir x (hx x hm), ih hxs⟩

omit [LinearOrderedField K] in
theorem map_nodup_of_inj {α β : Type} {l : List α} {f : α → β} (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih has (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hm
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    have heq := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb
    rw [heq] at hb
    exact ha hb

omit [LinearOrderedField K] in
theorem filter_nodup_of_mem {α : Type} (l : List α) (hnd : l.Nodup) (p : α → Bool) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    dsimp only [List.filter]
    cases hpx : p x
    · exact ih hxs
    · refine List.nodup_cons.mpr ⟨fun hm => hx (List.mem_filter.mp hm).1, ih hxs⟩

omit [LinearOrderedField K] in
theorem filter_ne_eq_self_of_not_mem {α : Type} [DecidableEq α] (l : List α) {a : α} (ha : ¬ a ∈ l) :
    l.filter (fun x => decide (x ≠ a)) = l := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    have hz : z ≠ a := fun heq => ha (heq ▸ List.mem_cons_self)
    have hzs : ¬ a ∈ zs := fun hm => ha (List.mem_cons_of_mem _ hm)
    dsimp only [List.filter]
    rw [decide_eq_true hz, ih hzs]

omit [LinearOrderedField K] in
theorem length_filter_ne_of_mem {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) : (l.filter (fun x => decide (x ≠ a))).length + 1 = l.length := by
  induction l with
  | nil => cases ha
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
    dsimp only [List.filter]
    rcases List.mem_cons.mp ha with rfl | hays
    · rw [decide_eq_false (fun h => h rfl), filter_ne_eq_self_of_not_mem ys hy]; rfl
    · have hne : y ≠ a := fun heq => hy (heq ▸ hays)
      rw [decide_eq_true hne]
      dsimp only [List.length]
      have := ih hys hays
      omega

omit [LinearOrderedField K] in
theorem pairwise_distinct_of_sublist_nodup {α : Type} {l : List α} (hnd : l.Nodup)
    (hle : 3 ≤ l.length) :
    ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  cases l with
  | nil => simp at hle
  | cons a ls =>
    cases ls with
    | nil => simp at hle
    | cons b ls' =>
      cases ls' with
      | nil => simp at hle
      | cons c _ =>
        obtain ⟨ha, hnd1⟩ := List.nodup_cons.mp hnd
        obtain ⟨hb, _⟩ := List.nodup_cons.mp hnd1
        refine ⟨a, List.mem_cons_self,
                b, List.mem_cons_of_mem _ List.mem_cons_self,
                c, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_, ?_, ?_⟩
        · intro heq; exact ha (heq ▸ List.mem_cons_self)
        · intro heq; exact ha (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        · intro heq; exact hb (heq ▸ List.mem_cons_self)

theorem T_length_le_two (A : Arrangement K) (hk : 3 ≤ A.points.length) :
    (T_list A).length ≤ 2 := by
  by_cases hle : (T_list A).length ≤ 2
  · exact hle
  · exfalso
    have hge3 : 3 ≤ (T_list A).length := by omega
    have hnd_reps : (slopeReps A.lines).Nodup :=
      nodup_of_pairwise_irrefl (fun x hx => hx (parallel_refl x)) (slopeReps_pairwise A.lines)
    have hnd_T : (T_list A).Nodup := filter_nodup_of_mem _ hnd_reps _
    obtain ⟨r1, hr1_T, r2, hr2_T, r3, hr3_T, h12, h13, h23⟩ := pairwise_distinct_of_sublist_nodup hnd_T hge3
    have hr1 : r1 ∈ slopeReps A.lines := (List.mem_filter.mp hr1_T).1
    have hmu1 : mu A r1 = 𝟙 := of_decide_eq_true (List.mem_filter.mp hr1_T).2
    have hr2 : r2 ∈ slopeReps A.lines := (List.mem_filter.mp hr2_T).1
    have hmu2 : mu A r2 = 𝟙 := of_decide_eq_true (List.mem_filter.mp hr2_T).2
    have hr3 : r3 ∈ slopeReps A.lines := (List.mem_filter.mp hr3_T).1
    have hmu3 : mu A r3 = 𝟙 := of_decide_eq_true (List.mem_filter.mp hr3_T).2
    have hnp_of_ne : ∀ {x y}, x ∈ slopeReps A.lines → y ∈ slopeReps A.lines → x ≠ y → ¬ parallel x y := by
      intro x y hx hy hxy
      obtain ⟨ix, hix⟩ := exists_fin_of_mem hx
      obtain ⟨iy, hiy⟩ := exists_fin_of_mem hy
      have hij : ix ≠ iy := fun heq => hxy (hix.symm.trans (heq ▸ hiy))
      rcases pairwise_getElem (slopeReps_pairwise A.lines) hij with h | h
      · exact hix ▸ hiy ▸ h
      · exact fun hp => h (hix ▸ hiy ▸ parallel_symm hp)
    have hnp12 : ¬ parallel r1 r2 := hnp_of_ne hr1 hr2 h12
    have hnp13 : ¬ parallel r1 r3 := hnp_of_ne hr1 hr3 h13
    have hnp23 : ¬ parallel r2 r3 := hnp_of_ne hr2 hr3 h23
    obtain ⟨d, hd_ge2, hlen1, hlen2, hdeg1, hdeg2, heq12⟩ :=
      T_pair_grid_structure A hk hr1 hr2 hnp12 hmu1 hmu2
    obtain ⟨d', _, hlen1', hlen3, _, hdeg3, heq13⟩ :=
      T_pair_grid_structure A hk hr1 hr3 hnp13 hmu1 hmu3
    have hdeq : d = d' := hlen1.symm.trans hlen1'
    subst hdeq
    let det : K := r1.a *ₖ r2.b -ₖ r2.a *ₖ r1.b
    let alpha : K := (r3.a *ₖ r2.b -ₖ r2.a *ₖ r3.b) /ₖ det
    let beta : K := (r1.a *ₖ r3.b -ₖ r3.a *ₖ r1.b) /ₖ det
    obtain ⟨hdet_ne, hbas_a, hbas_b⟩ := basis_coeff_decomp r1 r2 r3 hnp12
    have hba : alpha *ₖ r1.a +ₖ beta *ₖ r2.a = r3.a := hbas_a
    have hbb : alpha *ₖ r1.b +ₖ beta *ₖ r2.b = r3.b := hbas_b
    have halpha_ne : alpha ≠ 𝟘 := by
      dsimp only [alpha]
      apply div_ne_zero _ hdet_ne
      intro hz
      apply hnp23
      dsimp only [parallel]
      exact (sub_eq_zero_iff.mp hz).symm
    have hbeta_ne : beta ≠ 𝟘 := by
      dsimp only [beta]
      apply div_ne_zero _ hdet_ne
      intro hz
      exact hnp13 (sub_eq_zero_iff.mp hz)
    let C1 := A.lines.filter (fun l => decide (parallel l r1))
    let C2 := A.lines.filter (fun l => decide (parallel l r2))
    let C3 := A.lines.filter (fun l => decide (parallel l r3))
    let u : Line K → K := fun l => alpha *ₖ cNorm l r1
    let v : Line K → K := fun l => beta *ₖ cNorm l r2
    let t : Line K → K := fun l => cNorm l r3
    let X : List K := C1.map u
    let Y : List K := C2.map v
    let Z : List K := C3.map t
    have hlines_nd : A.lines.Nodup :=
      nodup_of_pairwise_irrefl (fun l hl => hl (sameLine_refl l)) A.lines_distinct
    have hc_nodup : ∀ (r : Line K) (s : K), s ≠ 𝟘 →
        ((A.lines.filter (fun l => decide (parallel l r))).map (fun l => s *ₖ cNorm l r)).Nodup := by
      intro r s hs
      apply map_nodup_of_inj (filter_nodup_of_mem A.lines hlines_nd _)
      intro l1 hl1 l2 hl2 hfeq
      by_cases heq_l : l1 = l2
      · exact heq_l
      · exfalso
        have hl1_mem := (List.mem_filter.mp hl1).1
        have hl1_par := of_decide_eq_true (List.mem_filter.mp hl1).2
        have hl2_mem := (List.mem_filter.mp hl2).1
        have hl2_par := of_decide_eq_true (List.mem_filter.mp hl2).2
        obtain ⟨i1, hi1⟩ := exists_fin_of_mem hl1_mem
        obtain ⟨i2, hi2⟩ := exists_fin_of_mem hl2_mem
        have hij : i1 ≠ i2 := fun h => heq_l (hi1.symm.trans (h ▸ hi2))
        have hns := hi1 ▸ hi2 ▸ lines_getElem_not_sameLine A hij
        have hc_eq : cNorm l1 r = cNorm l2 r := by
          have hinv := congrArg (CommField.inv s *ₖ ·) hfeq
          rw [← CommField.mul_assoc, inv_mul_cancel hs, one_mul,
              ← CommField.mul_assoc, inv_mul_cancel hs, one_mul] at hinv
          exact hinv
        exact cNorm_inj_of_distinct hl1_par hl2_par hns hc_eq
    have hX_nd : X.Nodup := hc_nodup r1 alpha halpha_ne
    have hY_nd : Y.Nodup := hc_nodup r2 beta hbeta_ne
    have hZ_nd : Z.Nodup := by
      have := hc_nodup r3 𝟙 one_ne_zero
      have hmap : Z = C3.map (fun l => 𝟙 *ₖ cNorm l r3) := by
        dsimp only [Z, C3, t]; congr 1; funext l; rw [one_mul]
      rw [hmap]; exact this
    have hsum_mem : ∀ x ∈ X, ∀ y ∈ Y, x +ₖ y ∈ Z := by
      intro x hx y hy
      obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp hx
      obtain ⟨l2, hl2, rfl⟩ := List.mem_map.mp hy
      have hl1_mem := (List.mem_filter.mp hl1).1
      have hl1_par := of_decide_eq_true (List.mem_filter.mp hl1).2
      have hl2_mem := (List.mem_filter.mp hl2).1
      have hl2_par := of_decide_eq_true (List.mem_filter.mp hl2).2
      have hnp_l12 : ¬ parallel l1 l2 := fun hp =>
        hnp12 (parallel_trans (parallel_symm hl1_par) (parallel_trans hp hl2_par))
      obtain ⟨p, hp_mem, hp1, hp2⟩ := A.rule2 l1 hl1_mem l2 hl2_mem hnp_l12
      obtain ⟨l3, hl3_mem, hl3_par, hp3⟩ := (heq13 p hp_mem).mp ⟨l1, hl1_mem, hl1_par, hp1⟩
      refine List.mem_map.mpr ⟨l3, List.mem_filter.mpr ⟨hl3_mem, decide_eq_true hl3_par⟩, ?_⟩
      dsimp only [u, v, t]
      have hc1 : r1.a *ₖ p.1 +ₖ r1.b *ₖ p.2 = cNorm l1 r1 := (cNorm_onLine_iff hl1_par p).mp hp1
      have hc2 : r2.a *ₖ p.1 +ₖ r2.b *ₖ p.2 = cNorm l2 r2 := (cNorm_onLine_iff hl2_par p).mp hp2
      have hc3 : r3.a *ₖ p.1 +ₖ r3.b *ₖ p.2 = cNorm l3 r3 := (cNorm_onLine_iff hl3_par p).mp hp3
      rw [← hc1, ← hc2, ← hc3, ← hba, ← hbb]
      rw [CommField.left_distrib, CommField.left_distrib, right_distrib, right_distrib]
      rw [show alpha *ₖ (r1.a *ₖ p.1) = (alpha *ₖ r1.a) *ₖ p.1 by ac_rfl,
          show alpha *ₖ (r1.b *ₖ p.2) = (alpha *ₖ r1.b) *ₖ p.2 by ac_rfl,
          show beta *ₖ (r2.a *ₖ p.1) = (beta *ₖ r2.a) *ₖ p.1 by ac_rfl,
          show beta *ₖ (r2.b *ₖ p.2) = (beta *ₖ r2.b) *ₖ p.2 by ac_rfl]
      ac_rfl
    have hX_ne : X ≠ [] := by
      intro heq
      have hlen0 : X.length = 0 := by rw [heq]; rfl
      have hlenX : X.length = d := (List.length_map ..).trans hlen1
      omega
    have hY_ne : Y ≠ [] := by
      intro heq
      have hlen0 : Y.length = 0 := by rw [heq]; rfl
      have hlenY : Y.length = d := (List.length_map ..).trans hlen2
      omega
    obtain ⟨x_min, hx_min_mem, hx_min_le⟩ := listMin_exists X hX_ne
    obtain ⟨y_max, hy_max_mem, hy_max_ge⟩ := listMax_exists Y hY_ne
    let X' := X.filter (fun x => decide (x ≠ x_min))
    let L1 := Y.map (fun y => x_min +ₖ y)
    let L2 := X'.map (fun x => x +ₖ y_max)
    let L := L1 ++ L2
    have hL1_nd : L1.Nodup := map_nodup_of_inj hY_nd (fun a _ b _ h => add_left_cancel h)
    have hL2_nd : L2.Nodup := map_nodup_of_inj (filter_nodup_of_mem X hX_nd _) (fun a _ b _ h => add_right_cancel h)
    have hL_disj : ∀ z ∈ L1, z ∉ L2 := by
      intro z hz1 hz2
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz1
      obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hz2
      have hx_X : x ∈ X := (List.mem_filter.mp hx).1
      have hx_ne : x ≠ x_min := of_decide_eq_true (List.mem_filter.mp hx).2
      have hx_lt : x_min <ₖ x := lt_iff_le_not_le.mpr ⟨hx_min_le x hx_X, fun hle' =>
        hx_ne (le_antisymm hle' (hx_min_le x hx_X))⟩
      have hsum_lt : x_min +ₖ y <ₖ x +ₖ y_max :=
        lt_of_le_of_lt (add_le_add_left (hy_max_ge y hy) x_min) (add_lt_add_right hx_lt y_max)
      exact ne_of_lt hsum_lt hxy.symm
    have hL_nd : L.Nodup := by
      have nodup_app : ∀ (l1 l2 : List K), l1.Nodup → l2.Nodup → (∀ z ∈ l1, z ∉ l2) → (l1 ++ l2).Nodup := by
        intro l1 l2 hn1 hn2 hd
        induction l1 with
        | nil => exact hn2
        | cons a as iha =>
          obtain ⟨ha, has⟩ := List.nodup_cons.mp hn1
          refine List.nodup_cons.mpr ⟨?_, iha has (fun z hz => hd z (List.mem_cons_of_mem _ hz))⟩
          intro hm
          rcases List.mem_append.mp hm with h_as | h_l2
          · exact ha h_as
          · exact hd a List.mem_cons_self h_l2
      exact nodup_app L1 L2 hL1_nd hL2_nd hL_disj
    have hL_sub : ∀ z ∈ L, z ∈ Z := by
      intro z hz
      rcases List.mem_append.mp hz with h1 | h2
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        exact hsum_mem x_min hx_min_mem y hy
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h2
        exact hsum_mem x (List.mem_filter.mp hx).1 y_max hy_max_mem
    have hle_Z := nodup_sublist_length_le hL_nd hL_sub
    have hlenX' : X'.length + 1 = X.length := length_filter_ne_of_mem X hX_nd hx_min_mem
    have hlen1_m : L1.length = Y.length := List.length_map ..
    have hlen2_m : L2.length = X'.length := List.length_map ..
    have hlen_L : L.length = Y.length + X'.length := by
      dsimp only [L]; rw [List.length_append, hlen1_m, hlen2_m]
    have hlenX : X.length = d := (List.length_map ..).trans hlen1
    have hlenY : Y.length = d := (List.length_map ..).trans hlen2
    have hlenZ : Z.length = d := (List.length_map ..).trans hlen3
    omega

/-- **Haridis Conjecture 1 (2020) over any LinearOrderedField**:
    Any arrangement `(P, L)` with `|P| ≥ 3` satisfying Rules 1 and 2 has `|L| ≤ |P| + 1`. -/
theorem haridis_conjecture_1 (A : Arrangement K) (hk : 3 ≤ A.points.length) :
    A.lines.length ≤ A.points.length + 1 := by
  by_cases hle : A.lines.length ≤ A.points.length + 1
  · exact hle
  · exfalso
    have hgt : A.points.length + 1 < A.lines.length := by omega
    have hTle : (T_list A).length ≤ 2 := T_length_le_two A hk
    cases hT : T_list A with
    | nil =>
      let M : Fin (A.points.length + 1) → Fin A.lines.length → K := fun i j =>
        if hi : i.1 < A.points.length then incK A.lines[j] A.points[i.1] else 𝟙
      obtain ⟨w, ⟨j0, hj0⟩, hMw⟩ := exists_nonzero_sol_of_more_vars_than_eqs _ _ M hgt
      have hw : ∀ p : Fin A.points.length,
          sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w j) = 𝟘 := by
        intro p
        have hrow := hMw ⟨p.1, Nat.lt_succ_of_lt p.isLt⟩
        have hfun : (fun j : Fin A.lines.length => M ⟨p.1, Nat.lt_succ_of_lt p.isLt⟩ j *ₖ w j) =
            fun j => incK A.lines[j] A.points[p] *ₖ w j := by
          funext j; dsimp only [M]; split
          · rfl
          · exact absurd p.isLt ‹_›
        rw [← hfun]; exact hrow
      have hS : sumFin A.lines.length w = 𝟘 := by
        have hrow := hMw ⟨A.points.length, Nat.lt_succ_self _⟩
        have hfun : (fun j : Fin A.lines.length => M ⟨A.points.length, Nat.lt_succ_self _⟩ j *ₖ w j) = w := by
          funext j; dsimp only [M]; split
          · omega
          · exact one_mul _
        rw [← hfun]; exact hrow
      have hno1 : ∀ r ∈ slopeReps A.lines, mu A r ≠ 𝟙 := by
        intro r hr hmu
        have hmem : r ∈ T_list A := List.mem_filter.mpr ⟨hr, decide_eq_true hmu⟩
        rw [hT] at hmem; cases hmem
      have hcs0 : ∀ r ∈ slopeReps A.lines, classSum A w r = 𝟘 :=
        fun r hr => classSum_eq_zero_of_mu_ne_one A w hw hk hS (hno1 r hr)
      exact hj0 (w_zero_of_all_classSum_zero A w hw hk hS hcs0 j0)
    | cons r0 rs =>
      cases rs with
      | nil =>
        have hlt : A.points.length < A.lines.length := by omega
        let M : Fin A.points.length → Fin A.lines.length → K := fun p j => incK A.lines[j] A.points[p]
        obtain ⟨w, ⟨j0, hj0⟩, hw⟩ := exists_nonzero_sol_of_more_vars_than_eqs _ _ M hlt
        have hr0_T : r0 ∈ T_list A := by rw [hT]; exact List.mem_cons_self
        have hmu0 : mu A r0 = 𝟙 := of_decide_eq_true (List.mem_filter.mp hr0_T).2
        have hS : sumFin A.lines.length w = 𝟘 := ker_S_eq_zero_of_mu_eq_one A w hw hk hmu0
        have hcs_ne : ∀ r ∈ slopeReps A.lines, r ≠ r0 → classSum A w r = 𝟘 := by
          intro r hr hne
          apply classSum_eq_zero_of_mu_ne_one A w hw hk hS
          intro hmu
          have hmem : r ∈ T_list A := List.mem_filter.mpr ⟨hr, decide_eq_true hmu⟩
          rw [hT] at hmem
          rcases List.mem_singleton.mp hmem with rfl
          exact hne rfl
        have hsum_all := sumFin_classSum_eq_S A w
        rw [hS] at hsum_all
        have hr0_reps : r0 ∈ slopeReps A.lines := (List.mem_filter.mp hr0_T).1
        obtain ⟨idx, hidx⟩ := exists_fin_of_mem hr0_reps
        have hnd_reps : (slopeReps A.lines).Nodup :=
          nodup_of_pairwise_irrefl (fun x hx => hx (parallel_refl x)) (slopeReps_pairwise A.lines)
        have hfun : ∀ r : Fin (slopeReps A.lines).length,
            classSum A w (slopeReps A.lines)[r] = if r = idx then classSum A w r0 else 𝟘 := by
          intro r
          by_cases hr : r = idx
          · subst hr; rw [ite_pos rfl, hidx]
          · rw [ite_neg hr]
            have hne : (slopeReps A.lines)[r] ≠ r0 := by
              intro heq
              exact hr (nodup_getElem_inj hnd_reps (heq.trans hidx.symm))
            exact hcs_ne (slopeReps A.lines)[r] (mem_of_getElem r) hne
        rw [sumFin_ext hfun, sumFin_ite_eq] at hsum_all
        have hcs0 : ∀ r ∈ slopeReps A.lines, classSum A w r = 𝟘 := by
          intro r hr
          by_cases heq : r = r0
          · rw [heq]; exact hsum_all
          · exact hcs_ne r hr heq
        exact hj0 (w_zero_of_all_classSum_zero A w hw hk hS hcs0 j0)
      | cons r1 rs' =>
        cases rs' with
        | cons _ _ => rw [hT] at hTle; dsimp only [List.length] at hTle; omega
        | nil =>
          let M : Fin (A.points.length + 1) → Fin A.lines.length → K := fun i j =>
            if hi : i.1 < A.points.length then incK A.lines[j] A.points[i.1]
            else if parallel A.lines[j] r0 then 𝟙 else 𝟘
          obtain ⟨w, ⟨j0, hj0⟩, hMw⟩ := exists_nonzero_sol_of_more_vars_than_eqs _ _ M hgt
          have hw : ∀ p : Fin A.points.length,
              sumFin A.lines.length (fun j => incK A.lines[j] A.points[p] *ₖ w j) = 𝟘 := by
            intro p
            have hrow := hMw ⟨p.1, Nat.lt_succ_of_lt p.isLt⟩
            have hfun : (fun j : Fin A.lines.length => M ⟨p.1, Nat.lt_succ_of_lt p.isLt⟩ j *ₖ w j) =
                fun j => incK A.lines[j] A.points[p] *ₖ w j := by
              funext j; dsimp only [M]; split
              · rfl
              · exact absurd p.isLt ‹_›
            rw [← hfun]; exact hrow
          have hcs_r0 : classSum A w r0 = 𝟘 := by
            have hrow := hMw ⟨A.points.length, Nat.lt_succ_self _⟩
            have hfun : (fun j : Fin A.lines.length => M ⟨A.points.length, Nat.lt_succ_self _⟩ j *ₖ w j) =
                fun j => if parallel A.lines[j] r0 then w j else 𝟘 := by
              funext j; dsimp only [M]; split
              · omega
              · by_cases hp : parallel A.lines[j] r0
                · rw [ite_pos hp, ite_pos hp, one_mul]
                · rw [ite_neg hp, ite_neg hp, zero_mul]
            dsimp only [classSum]; rw [← hfun]; exact hrow
          have hr0_T : r0 ∈ T_list A := by rw [hT]; exact List.mem_cons_self
          have hr1_T : r1 ∈ T_list A := by rw [hT]; exact List.mem_cons_of_mem _ List.mem_cons_self
          have hmu0 : mu A r0 = 𝟙 := of_decide_eq_true (List.mem_filter.mp hr0_T).2
          have hS : sumFin A.lines.length w = 𝟘 := ker_S_eq_zero_of_mu_eq_one A w hw hk hmu0
          have hcs_ne : ∀ r ∈ slopeReps A.lines, r ≠ r0 → r ≠ r1 → classSum A w r = 𝟘 := by
            intro r hr hne0 hne1
            apply classSum_eq_zero_of_mu_ne_one A w hw hk hS
            intro hmu
            have hmem : r ∈ T_list A := List.mem_filter.mpr ⟨hr, decide_eq_true hmu⟩
            rw [hT] at hmem
            rcases List.mem_cons.mp hmem with rfl | hmem1
            · exact hne0 rfl
            · rcases List.mem_singleton.mp hmem1 with rfl
              exact hne1 rfl
          have hnd_reps : (slopeReps A.lines).Nodup :=
            nodup_of_pairwise_irrefl (fun x hx => hx (parallel_refl x)) (slopeReps_pairwise A.lines)
          have hnd_T : (T_list A).Nodup := filter_nodup_of_mem _ hnd_reps _
          have hr01_ne : r0 ≠ r1 := by
            rw [hT] at hnd_T
            obtain ⟨h0, _⟩ := List.nodup_cons.mp hnd_T
            intro heq; exact h0 (heq ▸ List.mem_cons_self)
          have hsum_all := sumFin_classSum_eq_S A w
          rw [hS] at hsum_all
          have hr1_reps : r1 ∈ slopeReps A.lines := (List.mem_filter.mp hr1_T).1
          obtain ⟨idx1, hidx1⟩ := exists_fin_of_mem hr1_reps
          have hfun : ∀ r : Fin (slopeReps A.lines).length,
              classSum A w (slopeReps A.lines)[r] = if r = idx1 then classSum A w r1 else 𝟘 := by
            intro r
            by_cases hr : r = idx1
            · subst hr; rw [ite_pos rfl, hidx1]
            · rw [ite_neg hr]
              have hne1 : (slopeReps A.lines)[r] ≠ r1 := by
                intro heq
                exact hr (nodup_getElem_inj hnd_reps (heq.trans hidx1.symm))
              by_cases heq0 : (slopeReps A.lines)[r] = r0
              · rw [heq0]; exact hcs_r0
              · exact hcs_ne (slopeReps A.lines)[r] (mem_of_getElem r) heq0 hne1
          rw [sumFin_ext hfun, sumFin_ite_eq] at hsum_all
          have hcs0 : ∀ r ∈ slopeReps A.lines, classSum A w r = 𝟘 := by
            intro r hr
            by_cases heq0 : r = r0
            · rw [heq0]; exact hcs_r0
            · by_cases heq1 : r = r1
              · rw [heq1]; exact hsum_all
              · exact hcs_ne r hr heq0 heq1
          exact hj0 (w_zero_of_all_classSum_zero A w hw hk hS hcs0 j0)

/-- **Dual de Bruijn–Erdős Theorem (No Parallel Lines)**:
    If no two distinct lines in `A.lines` are parallel and `|P| ≥ 3`, then `|L| ≤ |P|`. -/
theorem dual_debruijn_erdos_no_parallel (A : Arrangement K) (hk : 3 ≤ A.points.length)
    (hnp : A.lines.Pairwise (fun l1 l2 => ¬ parallel l1 l2)) :
    A.lines.length ≤ A.points.length := by
  by_cases hle : A.lines.length ≤ A.points.length
  · exact hle
  · exfalso
    have hlt : A.points.length < A.lines.length := by omega
    let M : Fin A.points.length → Fin A.lines.length → K := fun p j => incK A.lines[j] A.points[p]
    obtain ⟨w, ⟨j0, hj0⟩, hw⟩ := exists_nonzero_sol_of_more_vars_than_eqs _ _ M hlt
    have hmu_lt1 : ∀ r ∈ slopeReps A.lines, 𝟘 <ₖ mu A r ∧ mu A r <ₖ 𝟙 := by
      intro r hr
      refine ⟨mu_pos A hk hr, ?_⟩
      have hr_mem : r ∈ A.lines := slopeReps_sub A.lines r hr
      obtain ⟨idx, hidx⟩ := exists_fin_of_mem hr_mem
      have huniq_par : ∀ l' ∈ A.lines, parallel r l' → sameLine l' r := by
        intro l' hl' hpar
        obtain ⟨idx', hidx'⟩ := exists_fin_of_mem hl'
        by_cases heq_idx : idx' = idx
        · rw [← hidx', heq_idx, hidx]; exact sameLine_refl r
        · exfalso
          rcases pairwise_getElem hnp heq_idx with h | h
          · exact h (hidx' ▸ hidx ▸ parallel_symm hpar)
          · exact h (hidx' ▸ hidx ▸ hpar)
      have hdeg2 : 2 ≤ lineDeg A r := lineDeg_ge_two_of_unique_in_class A hk r hr_mem huniq_par
      have hmu_eq : mu A r = 𝟙 /ₖ ofNatK (lineDeg A r) := by
        dsimp only [mu]
        have hfun : ∀ j : Fin A.lines.length,
            (if parallel A.lines[j] r then 𝟙 /ₖ ofNatK (lineDeg A A.lines[j]) else (𝟘 : K)) =
              if j = idx then 𝟙 /ₖ ofNatK (lineDeg A r) else (𝟘 : K) := by
          intro j
          by_cases hji : j = idx
          · subst hji; rw [ite_pos rfl, ite_pos (hidx ▸ parallel_refl r), hidx]
          · rw [ite_neg hji]
            have hnp_j : ¬ parallel A.lines[j] r := by
              intro hp
              rcases pairwise_getElem hnp hji with h | h
              · exact h (hidx ▸ hp)
              · exact h (hidx ▸ parallel_symm hp)
            rw [ite_neg hnp_j]
        exact (sumFin_ext hfun).trans (sumFin_ite_eq A.lines.length idx (𝟙 /ₖ ofNatK (lineDeg A r)))
      rw [hmu_eq]
      have h1_lt_2 : (𝟙 : K) <ₖ ofNatK 2 := by
        have : (ofNatK 2 : K) = 𝟙 +ₖ 𝟙 := by dsimp [ofNatK]; rw [zero_add]
        rw [this]
        calc (𝟙 : K) = 𝟙 +ₖ 𝟘 := (add_zero 𝟙).symm
          _ <ₖ 𝟙 +ₖ 𝟙 := add_lt_add_left zero_lt_one 𝟙
      have h2_le_d : (ofNatK 2 : K) ≤ₖ ofNatK (lineDeg A r) := by
        have gen_le : ∀ a b : Nat, a ≤ b → (ofNatK a : K) ≤ₖ ofNatK b := by
          intro a b hab
          induction b with
          | zero => have ha : a = 0 := by omega
                    rw [ha]; exact le_refl 𝟘
          | succ b' ih =>
            rcases Nat.eq_or_lt_of_le hab with rfl | hlt'
            · exact le_refl _
            · have ha_le : a ≤ b' := by omega
              dsimp only [ofNatK]
              exact le_trans (ih ha_le) (by
                have := add_le_add_left (le_of_lt zero_lt_one) (ofNatK b' : K)
                rwa [add_zero] at this)
        exact gen_le 2 (lineDeg A r) hdeg2
      have h1_lt_d : (𝟙 : K) <ₖ ofNatK (lineDeg A r) := lt_of_lt_of_le h1_lt_2 h2_le_d
      have hd_pos : 𝟘 <ₖ (ofNatK (lineDeg A r) : K) := ofNatK_pos _ (by omega)
      have hlt_div := div_lt_div_of_pos_right h1_lt_d hd_pos
      rwa [div_self (ne_of_lt hd_pos).symm] at hlt_div
    have hcoeff : ∀ r ∈ slopeReps A.lines,
        classSum A w r = negₖ (mu A r /ₖ (𝟙 -ₖ mu A r)) *ₖ sumFin A.lines.length w := by
      intro r hr
      have hlt1 := (hmu_lt1 r hr).2
      have hsub_pos : 𝟘 <ₖ 𝟙 -ₖ mu A r := sub_pos.mpr hlt1
      have hsub_ne : 𝟙 -ₖ mu A r ≠ 𝟘 := (ne_of_lt hsub_pos).symm
      have heq := classSum_mu_eq A w hw hk r
      have hdiv := congrArg (· /ₖ (𝟙 -ₖ mu A r)) heq
      rw [CommField.mul_comm (𝟙 -ₖ mu A r), mul_div_assoc, div_self hsub_ne, mul_one] at hdiv
      rw [hdiv, fdiv, fdiv, neg_mul, CommField.mul_assoc (mu A r),
          CommField.mul_comm (sumFin A.lines.length w),
          ← CommField.mul_assoc (mu A r), ← neg_mul]
    have hsum_reps := sumFin_classSum_eq_S A w
    let sumCoeff := sumFin (slopeReps A.lines).length
      (fun r => mu A (slopeReps A.lines)[r] /ₖ (𝟙 -ₖ mu A (slopeReps A.lines)[r]))
    have hlhs : sumFin (slopeReps A.lines).length (fun r => classSum A w (slopeReps A.lines)[r]) =
        negₖ sumCoeff *ₖ sumFin A.lines.length w := by
      have hterm : ∀ r : Fin (slopeReps A.lines).length,
          classSum A w (slopeReps A.lines)[r] =
            negₖ (mu A (slopeReps A.lines)[r] /ₖ (𝟙 -ₖ mu A (slopeReps A.lines)[r])) *ₖ sumFin A.lines.length w :=
        fun r => hcoeff _ (mem_of_getElem r)
      rw [sumFin_ext hterm, sumFin_mul_right]
      congr 1
      have hneg_term : ∀ r : Fin (slopeReps A.lines).length,
          negₖ (mu A (slopeReps A.lines)[r] /ₖ (𝟙 -ₖ mu A (slopeReps A.lines)[r])) =
            negₖ (𝟙) *ₖ (mu A (slopeReps A.lines)[r] /ₖ (𝟙 -ₖ mu A (slopeReps A.lines)[r])) := by
        intro r; rw [neg_mul, one_mul]
      rw [sumFin_ext hneg_term, sumFin_mul_left, neg_mul, one_mul]
    rw [hlhs] at hsum_reps
    have hfactor : (𝟙 +ₖ sumCoeff) *ₖ sumFin A.lines.length w = 𝟘 := by
      rw [right_distrib, one_mul]
      have h1 := congrArg (· +ₖ sumCoeff *ₖ sumFin A.lines.length w) hsum_reps.symm
      rw [← right_distrib, neg_add_cancel, zero_mul] at h1
      exact h1
    have hsumCoeff_nn : 𝟘 ≤ₖ sumCoeff := by
      apply sumFin_nonneg
      intro r
      obtain ⟨hp1, hlt1⟩ := hmu_lt1 _ (mem_of_getElem r)
      exact le_of_lt (div_pos hp1 (sub_pos.mpr hlt1))
    have hfac_pos : 𝟘 <ₖ 𝟙 +ₖ sumCoeff := add_pos_of_pos_of_nonneg zero_lt_one hsumCoeff_nn
    have hS : sumFin A.lines.length w = 𝟘 := by
      rcases mul_eq_zero.mp hfactor with hz | hz
      · exact absurd hz (ne_of_lt hfac_pos).symm
      · exact hz
    have hcs0 : ∀ r ∈ slopeReps A.lines, classSum A w r = 𝟘 := by
      intro r hr; rw [hcoeff r hr, hS, mul_zero]
    exact hj0 (w_zero_of_all_classSum_zero A w hw hk hS hcs0 j0)

theorem pairwise_not_parallel_of_numSlopes_eq_length (L : List (Line K))
    (heq : numSlopes L = L.length) : L.Pairwise (fun l1 l2 => ¬ parallel l1 l2) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    dsimp only [numSlopes, slopeReps] at heq
    by_cases h : ∃ l' ∈ xs, parallel x l'
    · rw [ite_pos h] at heq
      have hle := numSlopes_le_length xs
      dsimp only [numSlopes, List.length] at hle heq
      omega
    · rw [ite_neg h] at heq
      dsimp only [List.length] at heq
      have hxs_eq : numSlopes xs = xs.length := by dsimp only [numSlopes]; omega
      exact List.pairwise_cons.mpr ⟨fun l' hl' hpar => h ⟨l', hl', hpar⟩, ih hxs_eq⟩

/-- **Haridis Slope Bounds (2020)**:
    For every arrangement with `|P| ≥ 3`, `2 ≤ numSlopes A.lines ≤ |P|`. -/
theorem haridis_slope_bounds (A : Arrangement K) (hk : 3 ≤ A.points.length) :
    2 ≤ numSlopes A.lines ∧ numSlopes A.lines ≤ A.points.length := by
  refine ⟨arrangement_two_slopes_of_three_points A hk, ?_⟩
  have h1 := haridis_conjecture_1 A hk
  have h2 := numSlopes_le_length A.lines
  by_cases hlt : numSlopes A.lines ≤ A.points.length
  · exact hlt
  · exfalso
    have heq : numSlopes A.lines = A.lines.length := by omega
    have hpw := pairwise_not_parallel_of_numSlopes_eq_length A.lines heq
    have h3 := dual_debruijn_erdos_no_parallel A hk hpw
    omega

end Conjecture1

/-! ## Section 6: Equality Classification for `|T| = 2` (`|L| = |P| + 1`) -/

section EqualityT2

open Classical

section FilterHelpers

theorem filter_split_length {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.filter]
    cases hpx : p x
    · simp only [Bool.not_false, List.length]
      omega
    · simp only [Bool.not_true, List.length]
      omega

theorem filter_disj_union_length {α : Type} (l : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ l, ¬ (p x = true ∧ q x = true)) :
    (l.filter (fun x => p x || q x)).length = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hrest := ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy))
    have hnot := hpq x List.mem_cons_self
    dsimp only [List.filter]
    cases hpx : p x <;> cases hqx : q x
    · simp only [Bool.false_or, hrest]
    · simp only [Bool.false_or, List.length]; omega
    · simp only [Bool.true_or, List.length]; omega
    · exfalso; exact hnot ⟨hpx, hqx⟩

theorem filter_eq_of_pred_eq {α : Type} (l : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h1 : p x = q x := hpq x List.mem_cons_self
    have h2 := ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy))
    dsimp only [List.filter]
    rw [h1, h2]

theorem filter_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hrest := ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy))
    dsimp only [List.filter]
    cases hpx : p x
    · cases hqx : q x
      · exact hrest
      · exact Nat.le_trans hrest (Nat.le_succ _)
    · have hqx := hpq x List.mem_cons_self hpx
      rw [hqx]
      dsimp only [List.length]
      omega

theorem nodup_length_le_one_of_all_eq {α : Type} (l : List α) (hnd : l.Nodup)
    (heq : ∀ a ∈ l, ∀ b ∈ l, a = b) : l.length ≤ 1 := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y _ =>
      exfalso
      obtain ⟨hx, _⟩ := List.nodup_cons.mp hnd
      have hxy := heq x List.mem_cons_self y (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hxy] at hx
      exact hx List.mem_cons_self

end FilterHelpers

variable {K : Type} [LinearOrderedField K]

noncomputable def lineInter (l1 l2 : Line K) (hnp : ¬ parallel l1 l2) : Point K :=
  Classical.choose (unique_intersection_of_not_parallel hnp)

theorem lineInter_spec {l1 l2 : Line K} (hnp : ¬ parallel l1 l2) :
    onLine (lineInter l1 l2 hnp) l1 ∧ onLine (lineInter l1 l2 hnp) l2 ∧
    ∀ q : Point K, onLine q l1 → onLine q l2 → q = lineInter l1 l2 hnp :=
  Classical.choose_spec (unique_intersection_of_not_parallel hnp)

theorem lineInter_in_arrangement (A : Arrangement K) {l1 l2 : Line K}
    (hl1 : l1 ∈ A.lines) (hl2 : l2 ∈ A.lines) (hnp : ¬ parallel l1 l2) :
    lineInter l1 l2 hnp ∈ A.points := by
  obtain ⟨p, hp_mem, hp1, hp2⟩ := A.rule2 l1 hl1 l2 hl2 hnp
  have heq := (lineInter_spec hnp).2.2 p hp1 hp2
  rw [← heq]; exact hp_mem

theorem grid_line_strip_card_ge (A : Arrangement K) (r1 r2 : Line K) (hnp : ¬ parallel r1 r2)
    (l1 : Line K) (hl1 : l1 ∈ A.lines) (h1r : parallel l1 r1) :
    (A.lines.filter (fun l => decide (parallel l r2))).length ≤
      (A.points.filter (fun p => decide (onLine p l1 ∧ ∃ l2 ∈ A.lines, parallel l2 r2 ∧ onLine p l2))).length := by
  let C2 := A.lines.filter (fun l => decide (parallel l r2))
  let Pl1 := A.points.filter (fun p => decide (onLine p l1 ∧ ∃ l2 ∈ A.lines, parallel l2 r2 ∧ onLine p l2))
  have hin : ∀ l2 ∈ C2, ∃ p ∈ Pl1, onLine p l1 ∧ onLine p l2 := by
    intro l2 hl2
    have hl2_mem := (List.mem_filter.mp hl2).1
    have h2r := of_decide_eq_true (List.mem_filter.mp hl2).2
    have hnp12 : ¬ parallel l1 l2 := fun hp =>
      hnp (parallel_trans (parallel_symm h1r) (parallel_trans hp h2r))
    obtain ⟨p, hp_mem, hp1, hp2⟩ := A.rule2 l1 hl1 l2 hl2_mem hnp12
    exact ⟨p, List.mem_filter.mpr ⟨hp_mem, decide_eq_true ⟨hp1, l2, hl2_mem, h2r, hp2⟩⟩, hp1, hp2⟩
  let f : Line K → Point K := fun l2 =>
    if h : l2 ∈ A.lines ∧ parallel l2 r2 then
      lineInter l1 l2 (fun hp => hnp (parallel_trans (parallel_symm h1r) (parallel_trans hp h.2)))
    else (𝟘, 𝟘)
  have hlines_nd : A.lines.Nodup :=
    nodup_of_pairwise_irrefl (fun l hl => hl (sameLine_refl l)) A.lines_distinct
  have hC2_nd : C2.Nodup := filter_nodup_of_mem A.lines hlines_nd _
  have hf_nd : (C2.map f).Nodup := by
    apply map_nodup_of_inj hC2_nd
    intro a ha b hb hfab
    by_cases hab : a = b
    · exact hab
    · exfalso
      have ha_mem := (List.mem_filter.mp ha).1
      have ha_par := of_decide_eq_true (List.mem_filter.mp ha).2
      have hb_mem := (List.mem_filter.mp hb).1
      have hb_par := of_decide_eq_true (List.mem_filter.mp hb).2
      have hnp_a : ¬ parallel l1 a := fun hp => hnp (parallel_trans (parallel_symm h1r) (parallel_trans hp ha_par))
      have hnp_b : ¬ parallel l1 b := fun hp => hnp (parallel_trans (parallel_symm h1r) (parallel_trans hp hb_par))
      have hfa : f a = lineInter l1 a hnp_a := by
        dsimp only [f]
        split
        · rfl
        · exact False.elim (‹¬ (a ∈ A.lines ∧ parallel a r2)› ⟨ha_mem, ha_par⟩)
      have hfb : f b = lineInter l1 b hnp_b := by
        dsimp only [f]
        split
        · rfl
        · exact False.elim (‹¬ (b ∈ A.lines ∧ parallel b r2)› ⟨hb_mem, hb_par⟩)
      rw [hfa, hfb] at hfab
      have hona : onLine (lineInter l1 b hnp_b) a := hfab ▸ (lineInter_spec hnp_a).2.1
      have honb : onLine (lineInter l1 b hnp_b) b := (lineInter_spec hnp_b).2.1
      have hsab := sameLine_of_parallel_of_onLine (parallel_trans ha_par (parallel_symm hb_par)) hona honb
      obtain ⟨ia, hia⟩ := exists_fin_of_mem ha_mem
      obtain ⟨ib, hib⟩ := exists_fin_of_mem hb_mem
      have hij : ia ≠ ib := fun h => hab (hia.symm.trans (h ▸ hib))
      exact lines_getElem_not_sameLine A hij (hia.symm ▸ hib.symm ▸ hsab)
  have hf_sub : ∀ p ∈ C2.map f, p ∈ Pl1 := by
    intro p hp
    obtain ⟨l2, hl2, rfl⟩ := List.mem_map.mp hp
    have hl2_mem := (List.mem_filter.mp hl2).1
    have hl2_par := of_decide_eq_true (List.mem_filter.mp hl2).2
    have hnp_2 : ¬ parallel l1 l2 := fun hp => hnp (parallel_trans (parallel_symm h1r) (parallel_trans hp hl2_par))
    have hfl : f l2 = lineInter l1 l2 hnp_2 := by
      dsimp only [f]
      split
      · rfl
      · exact False.elim (‹¬ (l2 ∈ A.lines ∧ parallel l2 r2)› ⟨hl2_mem, hl2_par⟩)
    rw [hfl]
    exact List.mem_filter.mpr ⟨lineInter_in_arrangement A hl1 hl2_mem hnp_2,
      decide_eq_true ⟨(lineInter_spec hnp_2).1, l2, hl2_mem, hl2_par, (lineInter_spec hnp_2).2.1⟩⟩
  have hle := nodup_sublist_length_le hf_nd hf_sub
  rwa [List.length_map] at hle

theorem grid_points_card_ge_aux (A : Arrangement K) (r1 r2 : Line K) (hnp : ¬ parallel r1 r2)
    (L1 : List (Line K)) (hnd1 : L1.Nodup) (hsub1 : ∀ l1 ∈ L1, l1 ∈ A.lines ∧ parallel l1 r1) :
    L1.length * (A.lines.filter (fun l => decide (parallel l r2))).length ≤
      (A.points.filter (fun p => decide (∃ l1 ∈ L1, onLine p l1 ∧ ∃ l2 ∈ A.lines, parallel l2 r2 ∧ onLine p l2))).length := by
  induction L1 with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx_nmem, hxs_nd⟩ := List.nodup_cons.mp hnd1
    have hih := ih hxs_nd (fun l hl => hsub1 l (List.mem_cons_of_mem _ hl))
    have hx_spec := hsub1 x List.mem_cons_self
    have hx_strip := grid_line_strip_card_ge A r1 r2 hnp x hx_spec.1 hx_spec.2
    let pH := fun p : Point K => decide (onLine p x ∧ ∃ l2 ∈ A.lines, parallel l2 r2 ∧ onLine p l2)
    let pT := fun p : Point K => decide (∃ l1 ∈ xs, onLine p l1 ∧ ∃ l2 ∈ A.lines, parallel l2 r2 ∧ onLine p l2)
    let pU := fun p : Point K => decide (∃ l1 ∈ x :: xs, onLine p l1 ∧ ∃ l2 ∈ A.lines, parallel l2 r2 ∧ onLine p l2)
    have hdisj : ∀ p ∈ A.points, ¬ (pH p = true ∧ pT p = true) := by
      intro p _ ⟨h1, h2⟩
      obtain ⟨hx_on, _⟩ := of_decide_eq_true h1
      obtain ⟨l1, hl1_xs, hl1_on, _⟩ := of_decide_eq_true h2
      have hl1_spec := hsub1 l1 (List.mem_cons_of_mem _ hl1_xs)
      have hne_xl : x ≠ l1 := fun heq => hx_nmem (heq ▸ hl1_xs)
      obtain ⟨ix, hix⟩ := exists_fin_of_mem hx_spec.1
      obtain ⟨il, hil⟩ := exists_fin_of_mem hl1_spec.1
      have hns : ¬ sameLine x l1 := by
        rw [← hix, ← hil]
        exact lines_getElem_not_sameLine A (fun h => hne_xl (hix.symm.trans (h ▸ hil)))
      have hpar := parallel_trans hx_spec.2 (parallel_symm hl1_spec.2)
      exact parallel_disjoint hns hpar p hx_on hl1_on
    have hunion := filter_disj_union_length A.points pH pT hdisj
    have hpeq : ∀ p ∈ A.points, (pH p || pT p) = pU p := by
      intro p _
      by_cases hu : ∃ l1 ∈ x :: xs, onLine p l1 ∧ ∃ l2 ∈ A.lines, parallel l2 r2 ∧ onLine p l2
      · rw [show pU p = true from decide_eq_true hu]
        rcases hu with ⟨l1, hl1_mem, hl1_on, hl2⟩
        rcases List.mem_cons.mp hl1_mem with rfl | hl1_xs
        · have : pH p = true := decide_eq_true ⟨hl1_on, hl2⟩
          rw [this, Bool.true_or]
        · have : pT p = true := decide_eq_true ⟨l1, hl1_xs, hl1_on, hl2⟩
          rw [this, Bool.or_true]
      · rw [show pU p = false from decide_eq_false hu]
        have h1f : pH p = false := decide_eq_false fun h => hu ⟨x, List.mem_cons_self, h.1, h.2⟩
        have h2f : pT p = false := decide_eq_false fun ⟨l1, hl1_xs, hl1_on, hl2⟩ =>
          hu ⟨l1, List.mem_cons_of_mem _ hl1_xs, hl1_on, hl2⟩
        rw [h1f, h2f]; rfl
    rw [filter_eq_of_pred_eq A.points (fun p => pH p || pT p) pU hpeq] at hunion
    dsimp only [pH, pT, pU] at hunion
    dsimp only [List.length]
    rw [Nat.succ_mul, Nat.add_comm]
    omega

theorem grid_points_card_ge (A : Arrangement K) {r1 r2 : Line K} (hnp : ¬ parallel r1 r2)
    {d : Nat} (hlen1 : (A.lines.filter (fun l => decide (parallel l r1))).length = d)
    (hlen2 : (A.lines.filter (fun l => decide (parallel l r2))).length = d) :
    d * d ≤ A.points.length := by
  have hlines_nd : A.lines.Nodup :=
    nodup_of_pairwise_irrefl (fun l hl => hl (sameLine_refl l)) A.lines_distinct
  let C1 := A.lines.filter (fun l => decide (parallel l r1))
  have haux := grid_points_card_ge_aux A r1 r2 hnp C1 (filter_nodup_of_mem A.lines hlines_nd _)
    (fun l hl => ⟨(List.mem_filter.mp hl).1, of_decide_eq_true (List.mem_filter.mp hl).2⟩)
  rw [hlen1, hlen2] at haux
  have hsub := filter_le_of_imp A.points
    (fun p => decide (∃ l1 ∈ C1, onLine p l1 ∧ ∃ l2 ∈ A.lines, parallel l2 r2 ∧ onLine p l2))
    (fun _ => true) (fun _ _ _ => rfl)
  have hall : A.points.filter (fun _ => true) = A.points := by
    induction A.points with
    | nil => rfl
    | cons x xs ih => dsimp only [List.filter]; rw [ih]
  rw [hall] at hsub
  exact Nat.le_trans haux hsub

theorem lines_partition_R (A : Arrangement K) {r1 r2 : Line K} (hnp : ¬ parallel r1 r2) :
    (A.lines.filter (fun l => decide (parallel l r1))).length +
    (A.lines.filter (fun l => decide (parallel l r2))).length +
    (A.lines.filter (fun l => decide (¬ parallel l r1 ∧ ¬ parallel l r2))).length =
      A.lines.length := by
  let p1 := fun l : Line K => decide (parallel l r1)
  let p2 := fun l : Line K => decide (parallel l r2)
  let pR := fun l : Line K => decide (¬ parallel l r1 ∧ ¬ parallel l r2)
  have h12 : ∀ l ∈ A.lines, ¬ (p1 l = true ∧ p2 l = true) := by
    intro l _ ⟨h1, h2⟩
    exact hnp (parallel_trans (parallel_symm (of_decide_eq_true h1)) (of_decide_eq_true h2))
  have h12_len := filter_disj_union_length A.lines p1 p2 h12
  let p12 := fun l : Line K => p1 l || p2 l
  have h12R : ∀ l ∈ A.lines, ¬ (p12 l = true ∧ pR l = true) := by
    intro l _ ⟨h12v, hRv⟩
    have ⟨hn1, hn2⟩ := of_decide_eq_true hRv
    dsimp only [p12] at h12v
    cases hp1 : p1 l
    · cases hp2 : p2 l
      · simp [hp1, hp2] at h12v
      · exact hn2 (of_decide_eq_true hp2)
    · exact hn1 (of_decide_eq_true hp1)
  have hall_len := filter_disj_union_length A.lines p12 pR h12R
  have htrue : ∀ l ∈ A.lines, (p12 l || pR l) = true := by
    intro l _
    dsimp only [p12, p1, p2, pR]
    by_cases hp1 : parallel l r1
    · rw [decide_eq_true hp1, Bool.true_or, Bool.true_or]
    · by_cases hp2 : parallel l r2
      · rw [decide_eq_false hp1, decide_eq_true hp2, Bool.false_or, Bool.true_or]
      · rw [decide_eq_false hp1, decide_eq_false hp2, decide_eq_true ⟨hp1, hp2⟩, Bool.false_or, Bool.false_or]
  rw [filter_eq_of_pred_eq A.lines _ (fun _ => true) htrue] at hall_len
  have hflt_all : A.lines.filter (fun _ => true) = A.lines := by
    induction A.lines with
    | nil => rfl
    | cons x xs ih => dsimp only [List.filter]; rw [ih]
  rw [hflt_all] at hall_len
  dsimp only [p12, p1, p2, pR] at h12_len hall_len
  omega

theorem filter_union_length_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    dsimp only [List.filter]
    cases hpx : p x <;> cases hqx : q x <;> dsimp only [List.length] <;> simp <;> omega

theorem two_le_length_min_lt_max (l : List K) (hnd : l.Nodup) (hle : 2 ≤ l.length) :
    ∃ m ∈ l, ∃ M ∈ l, m <ₖ M ∧ (∀ x ∈ l, m ≤ₖ x) ∧ (∀ x ∈ l, x ≤ₖ M) := by
  have hne : l ≠ [] := by intro h; rw [h] at hle; cases hle
  obtain ⟨m, hm_mem, hm_le⟩ := listMin_exists l hne
  obtain ⟨M, hM_mem, hM_ge⟩ := listMax_exists l hne
  refine ⟨m, hm_mem, M, hM_mem, ?_, hm_le, hM_ge⟩
  have hmM_le : m ≤ₖ M := hm_le M hM_mem
  have hmM_ne : m ≠ M := by
    intro heq
    have hle1 : l.length ≤ 1 := nodup_length_le_one_of_all_eq l hnd (fun a ha b hb => by
      have ha_eq : a = m := le_antisymm (heq ▸ hM_ge a ha) (hm_le a ha)
      have hb_eq : b = m := le_antisymm (heq ▸ hM_ge b hb) (hm_le b hb)
      exact ha_eq.trans hb_eq.symm)
    omega
  exact lt_iff_le_not_le.mpr ⟨hmM_le, fun hge => hmM_ne (le_antisymm hmM_le hge)⟩

theorem line_in_uv_coords (r1 r2 l : Line K) (hnp : ¬ parallel r1 r2)
    (hn1 : ¬ parallel l r1) (hn2 : ¬ parallel l r2) :
    ∃ m b : K, m ≠ 𝟘 ∧ ∀ p : Point K,
      onLine p l ↔ (r2.a *ₖ p.1 +ₖ r2.b *ₖ p.2) = m *ₖ (r1.a *ₖ p.1 +ₖ r1.b *ₖ p.2) +ₖ b := by
  let det : K := r1.a *ₖ r2.b -ₖ r2.a *ₖ r1.b
  let alpha : K := (l.a *ₖ r2.b -ₖ r2.a *ₖ l.b) /ₖ det
  let beta : K := (r1.a *ₖ l.b -ₖ l.a *ₖ r1.b) /ₖ det
  obtain ⟨hdet_ne, hbas_a, hbas_b⟩ := basis_coeff_decomp r1 r2 l hnp
  have hba : alpha *ₖ r1.a +ₖ beta *ₖ r2.a = l.a := hbas_a
  have hbb : alpha *ₖ r1.b +ₖ beta *ₖ r2.b = l.b := hbas_b
  have halpha_ne : alpha ≠ 𝟘 := by
    dsimp only [alpha]
    apply div_ne_zero _ hdet_ne
    intro hz
    apply hn2
    dsimp only [parallel]
    exact sub_eq_zero_iff.mp hz
  have hbeta_ne : beta ≠ 𝟘 := by
    dsimp only [beta]
    apply div_ne_zero _ hdet_ne
    intro hz
    exact hn1 (sub_eq_zero_iff.mp hz).symm
  refine ⟨negₖ (alpha /ₖ beta), l.c /ₖ beta, ?_, fun p => ?_⟩
  · intro hz
    have hneg := congrArg CommField.neg hz
    rw [neg_neg, neg_zero] at hneg
    exact div_ne_zero halpha_ne hbeta_ne hneg
  · have hlin : l.a *ₖ p.1 +ₖ l.b *ₖ p.2 =
        alpha *ₖ (r1.a *ₖ p.1 +ₖ r1.b *ₖ p.2) +ₖ beta *ₖ (r2.a *ₖ p.1 +ₖ r2.b *ₖ p.2) := by
      rw [← hba, ← hbb, CommField.left_distrib, CommField.left_distrib, right_distrib, right_distrib]
      rw [show alpha *ₖ (r1.a *ₖ p.1) = (alpha *ₖ r1.a) *ₖ p.1 by ac_rfl,
          show alpha *ₖ (r1.b *ₖ p.2) = (alpha *ₖ r1.b) *ₖ p.2 by ac_rfl,
          show beta *ₖ (r2.a *ₖ p.1) = (beta *ₖ r2.a) *ₖ p.1 by ac_rfl,
          show beta *ₖ (r2.b *ₖ p.2) = (beta *ₖ r2.b) *ₖ p.2 by ac_rfl]
      ac_rfl
    dsimp only [onLine]
    rw [hlin]
    let u := r1.a *ₖ p.1 +ₖ r1.b *ₖ p.2
    let v := r2.a *ₖ p.1 +ₖ r2.b *ₖ p.2
    change alpha *ₖ u +ₖ beta *ₖ v = l.c ↔ v = negₖ (alpha /ₖ beta) *ₖ u +ₖ l.c /ₖ beta
    constructor
    · intro h
      have hbv : beta *ₖ v = negₖ (alpha *ₖ u) +ₖ l.c := by
        have h1 := congrArg (negₖ (alpha *ₖ u) +ₖ ·) h
        rw [← CommField.add_assoc, neg_add_cancel, zero_add] at h1
        exact h1
      have hdiv := congrArg (· /ₖ beta) hbv
      rw [CommField.mul_comm beta v, fdiv, CommField.mul_assoc, mul_inv_cancel hbeta_ne, mul_one, add_div] at hdiv
      rw [hdiv, fdiv, fdiv, fdiv, neg_mul, neg_mul, CommField.mul_assoc,
          CommField.mul_comm u (CommField.inv beta), ← CommField.mul_assoc]
    · intro h
      have hbv : beta *ₖ v = negₖ (alpha *ₖ u) +ₖ l.c := by
        have t1 : beta *ₖ (negₖ (alpha /ₖ beta) *ₖ u) = negₖ (alpha *ₖ u) := by
          rw [neg_mul, mul_neg, CommField.mul_comm (alpha /ₖ beta) u, ← CommField.mul_assoc,
              CommField.mul_comm beta u, CommField.mul_assoc u beta,
              CommField.mul_comm beta (alpha /ₖ beta), div_mul_cancel hbeta_ne]
          ac_rfl
        have t2 : beta *ₖ (l.c /ₖ beta) = l.c := by
          rw [CommField.mul_comm, div_mul_cancel hbeta_ne]
        calc beta *ₖ v
            = beta *ₖ (negₖ (alpha /ₖ beta) *ₖ u +ₖ l.c /ₖ beta) := congrArg (beta *ₖ ·) h
          _ = beta *ₖ (negₖ (alpha /ₖ beta) *ₖ u) +ₖ beta *ₖ (l.c /ₖ beta) := CommField.left_distrib ..
          _ = negₖ (alpha *ₖ u) +ₖ l.c := by rw [t1, t2]
      have h1 := congrArg (alpha *ₖ u +ₖ ·) hbv
      rw [h1, ← CommField.add_assoc, add_neg_cancel, zero_add]

theorem mul_le_mul_of_neg_left {a b c : K} (hc : c <ₖ 𝟘) (hab : a ≤ₖ b) :
    c *ₖ b ≤ₖ c *ₖ a := by
  have hnc : 𝟘 <ₖ negₖ c := neg_pos_of_neg hc
  have h1 : negₖ c *ₖ a ≤ₖ negₖ c *ₖ b := mul_le_mul_of_nonneg_left hab (le_of_lt hnc)
  have h2 : negₖ (negₖ c *ₖ b) ≤ₖ negₖ (negₖ c *ₖ a) := by
    have hs := sub_nonneg.mpr h1
    rw [sub_eq_add_neg] at hs
    have hs' : 𝟘 ≤ₖ negₖ (negₖ c *ₖ a) -ₖ negₖ (negₖ c *ₖ b) := by
      rw [sub_eq_add_neg, neg_neg, CommField.add_comm]; exact hs
    exact sub_nonneg.mp hs'
  rw [neg_mul, neg_neg, neg_mul, neg_neg] at h2
  exact h2

theorem mul_le_mul_of_pos_left' {a b c : K} (hc : 𝟘 <ₖ c) (hab : a ≤ₖ b) :
    c *ₖ a ≤ₖ c *ₖ b :=
  mul_le_mul_of_nonneg_left hab (le_of_lt hc)

theorem transversal_line_endpoints (A : Arrangement K)
    {r1 r2 : Line K} (hnp : ¬ parallel r1 r2)
    (hp_equiv : ∀ p ∈ A.points,
      (∃ l1 ∈ A.lines, parallel l1 r1 ∧ onLine p l1) ↔
      (∃ l2 ∈ A.lines, parallel l2 r2 ∧ onLine p l2))
    {lx_min lx_max ly_min ly_max : Line K}
    (hlxmin : lx_min ∈ A.lines) (h1min : parallel lx_min r1)
    (hlxmax : lx_max ∈ A.lines) (h1max : parallel lx_max r1)
    (hlymin : ly_min ∈ A.lines) (h2min : parallel ly_min r2)
    (hlymax : ly_max ∈ A.lines) (h2max : parallel ly_max r2)
    (hxmin_le : ∀ l1 ∈ A.lines, parallel l1 r1 → cNorm lx_min r1 ≤ₖ cNorm l1 r1)
    (hxmax_ge : ∀ l1 ∈ A.lines, parallel l1 r1 → cNorm l1 r1 ≤ₖ cNorm lx_max r1)
    (hymin_le : ∀ l2 ∈ A.lines, parallel l2 r2 → cNorm ly_min r2 ≤ₖ cNorm l2 r2)
    (hymax_ge : ∀ l2 ∈ A.lines, parallel l2 r2 → cNorm l2 r2 ≤ₖ cNorm ly_max r2)
    {p00 p01 p10 p11 : Point K}
    (hp00 : onLine p00 lx_min ∧ onLine p00 ly_min)
    (hp01 : onLine p01 lx_min ∧ onLine p01 ly_max)
    (hp10 : onLine p10 lx_max ∧ onLine p10 ly_min)
    (hp11 : onLine p11 lx_max ∧ onLine p11 ly_max)
    {l : Line K} (hl : l ∈ A.lines) (hn1 : ¬ parallel l r1) (hn2 : ¬ parallel l r2) :
    (onLine p00 l ∧ onLine p11 l) ∨ (onLine p01 l ∧ onLine p10 l) := by
  obtain ⟨m, b, hm_ne, hl_eq⟩ := line_in_uv_coords r1 r2 l hnp hn1 hn2
  let u : Point K → K := fun p => r1.a *ₖ p.1 +ₖ r1.b *ₖ p.2
  let v : Point K → K := fun p => r2.a *ₖ p.1 +ₖ r2.b *ₖ p.2
  have hmap_bd : ∀ l1 ∈ A.lines, parallel l1 r1 →
      cNorm ly_min r2 ≤ₖ m *ₖ cNorm l1 r1 +ₖ b ∧ m *ₖ cNorm l1 r1 +ₖ b ≤ₖ cNorm ly_max r2 := by
    intro l1 hl1 h1r
    have hnp1 : ¬ parallel l l1 := fun hp => hn1 (parallel_trans hp h1r)
    obtain ⟨p, hp_mem, hpl, hpl1⟩ := A.rule2 l hl l1 hl1 hnp1
    obtain ⟨l2, hl2, h2r, hpl2⟩ := (hp_equiv p hp_mem).mp ⟨l1, hl1, h1r, hpl1⟩
    have hu : u p = cNorm l1 r1 := (cNorm_onLine_iff h1r p).mp hpl1
    have hv : v p = cNorm l2 r2 := (cNorm_onLine_iff h2r p).mp hpl2
    have hmv : v p = m *ₖ u p +ₖ b := (hl_eq p).mp hpl
    rw [hu, hv] at hmv
    rw [← hmv]
    exact ⟨hymin_le l2 hl2 h2r, hymax_ge l2 hl2 h2r⟩
  have hpre : ∀ l2 ∈ A.lines, parallel l2 r2 →
      ∃ l1 ∈ A.lines, parallel l1 r1 ∧ m *ₖ cNorm l1 r1 +ₖ b = cNorm l2 r2 := by
    intro l2 hl2 h2r
    have hnp2 : ¬ parallel l l2 := fun hp => hn2 (parallel_trans hp h2r)
    obtain ⟨p, hp_mem, hpl, hpl2⟩ := A.rule2 l hl l2 hl2 hnp2
    obtain ⟨l1, hl1, h1r, hpl1⟩ := (hp_equiv p hp_mem).mpr ⟨l2, hl2, h2r, hpl2⟩
    refine ⟨l1, hl1, h1r, ?_⟩
    have hu : u p = cNorm l1 r1 := (cNorm_onLine_iff h1r p).mp hpl1
    have hv : v p = cNorm l2 r2 := (cNorm_onLine_iff h2r p).mp hpl2
    have hmv : v p = m *ₖ u p +ₖ b := (hl_eq p).mp hpl
    rw [hu, hv] at hmv
    exact hmv.symm
  obtain ⟨la, hla, ha_par, ha_eq⟩ := hpre ly_min hlymin h2min
  obtain ⟨lb, hlb, hb_par, hb_eq⟩ := hpre ly_max hlymax h2max
  have h_xmin_bd := hmap_bd lx_min hlxmin h1min
  have h_xmax_bd := hmap_bd lx_max hlxmax h1max
  rcases lt_or_ge 𝟘 m with hm_pos | hm_nonpos
  · left
    have hmin_eq : m *ₖ cNorm lx_min r1 +ₖ b = cNorm ly_min r2 := by
      apply le_antisymm _ h_xmin_bd.1
      rw [← ha_eq]
      exact add_le_add_right (mul_le_mul_of_pos_left' hm_pos (hxmin_le la hla ha_par)) b
    have hmax_eq : m *ₖ cNorm lx_max r1 +ₖ b = cNorm ly_max r2 := by
      apply le_antisymm h_xmax_bd.2
      rw [← hb_eq]
      exact add_le_add_right (mul_le_mul_of_pos_left' hm_pos (hxmax_ge lb hlb hb_par)) b
    constructor
    · apply (hl_eq p00).mpr
      rw [(cNorm_onLine_iff h1min p00).mp hp00.1, (cNorm_onLine_iff h2min p00).mp hp00.2, hmin_eq]
    · apply (hl_eq p11).mpr
      rw [(cNorm_onLine_iff h1max p11).mp hp11.1, (cNorm_onLine_iff h2max p11).mp hp11.2, hmax_eq]
  · right
    have hm_neg : m <ₖ 𝟘 := lt_iff_le_not_le.mpr ⟨hm_nonpos, fun hge => hm_ne (le_antisymm hm_nonpos hge)⟩
    have hmin_eq : m *ₖ cNorm lx_min r1 +ₖ b = cNorm ly_max r2 := by
      apply le_antisymm h_xmin_bd.2
      rw [← hb_eq]
      exact add_le_add_right (mul_le_mul_of_neg_left hm_neg (hxmin_le lb hlb hb_par)) b
    have hmax_eq : m *ₖ cNorm lx_max r1 +ₖ b = cNorm ly_min r2 := by
      apply le_antisymm _ h_xmax_bd.1
      rw [← ha_eq]
      exact add_le_add_right (mul_le_mul_of_neg_left hm_neg (hxmax_ge la hla ha_par)) b
    constructor
    · apply (hl_eq p01).mpr
      rw [(cNorm_onLine_iff h1min p01).mp hp01.1, (cNorm_onLine_iff h2max p01).mp hp01.2, hmin_eq]
    · apply (hl_eq p10).mpr
      rw [(cNorm_onLine_iff h1max p10).mp hp10.1, (cNorm_onLine_iff h2min p10).mp hp10.2, hmax_eq]

/-- **Haridis Equality Case (`|T| = 2`, `|L| = |P| + 1`)**:
    Over any `LinearOrderedField`, any arrangement with `|P| ≥ 3`, `|T| = 2`, and `|L| = |P| + 1`
    has `(|P|, |L|) ∈ {(4, 5), (5, 6)}`. -/
theorem haridis_equality_case_T2_classification (A : Arrangement K) (hk : 3 ≤ A.points.length)
    (hT_len : (T_list A).length = 2) (heq : A.lines.length = A.points.length + 1) :
    (A.points.length = 4 ∧ A.lines.length = 5) ∨ (A.points.length = 5 ∧ A.lines.length = 6) := by
  have hnd_reps : (slopeReps A.lines).Nodup :=
    nodup_of_pairwise_irrefl (fun x hx => hx (parallel_refl x)) (slopeReps_pairwise A.lines)
  have hnd_T : (T_list A).Nodup := filter_nodup_of_mem _ hnd_reps _
  obtain ⟨r1, r2, hr1_T, hr2_T, h12⟩ : ∃ r1 r2, r1 ∈ T_list A ∧ r2 ∈ T_list A ∧ r1 ≠ r2 := by
    cases hT : T_list A with
    | nil => rw [hT] at hT_len; cases hT_len
    | cons a ls =>
      cases ls with
      | nil => rw [hT] at hT_len; dsimp only [List.length] at hT_len; cases hT_len
      | cons b ls' =>
        cases ls' with
        | cons _ _ => rw [hT] at hT_len; dsimp only [List.length] at hT_len; omega
        | nil =>
          rw [hT] at hnd_T
          obtain ⟨ha, _⟩ := List.nodup_cons.mp hnd_T
          refine ⟨a, b, List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self, ?_⟩
          intro hab; exact ha (hab ▸ List.mem_cons_self)
  have hr1 : r1 ∈ slopeReps A.lines := (List.mem_filter.mp hr1_T).1
  have hmu1 : mu A r1 = 𝟙 := of_decide_eq_true (List.mem_filter.mp hr1_T).2
  have hr2 : r2 ∈ slopeReps A.lines := (List.mem_filter.mp hr2_T).1
  have hmu2 : mu A r2 = 𝟙 := of_decide_eq_true (List.mem_filter.mp hr2_T).2
  have hnp : ¬ parallel r1 r2 := by
    obtain ⟨ix, hix⟩ := exists_fin_of_mem hr1
    obtain ⟨iy, hiy⟩ := exists_fin_of_mem hr2
    have hij : ix ≠ iy := fun heq' => h12 (hix.symm.trans (heq' ▸ hiy))
    rcases pairwise_getElem (slopeReps_pairwise A.lines) hij with h | h
    · exact hix ▸ hiy ▸ h
    · exact fun hp => h (hix ▸ hiy ▸ parallel_symm hp)
  obtain ⟨d, hd_ge2, hlen1, hlen2, _, _, hp_equiv⟩ :=
    T_pair_grid_structure A hk hr1 hr2 hnp hmu1 hmu2
  have hdd_le : d * d ≤ A.points.length := grid_points_card_ge A hnp hlen1 hlen2
  have hpart := lines_partition_R A hnp
  let C1 := A.lines.filter (fun l => decide (parallel l r1))
  let C2 := A.lines.filter (fun l => decide (parallel l r2))
  let R := A.lines.filter (fun l => decide (¬ parallel l r1 ∧ ¬ parallel l r2))
  have hlines_nd : A.lines.Nodup :=
    nodup_of_pairwise_irrefl (fun l hl => hl (sameLine_refl l)) A.lines_distinct
  let X := C1.map (fun l => cNorm l r1)
  let Y := C2.map (fun l => cNorm l r2)
  have hX_nd : X.Nodup := by
    apply map_nodup_of_inj (filter_nodup_of_mem A.lines hlines_nd _)
    intro l1 hl1 l2 hl2 hce
    by_cases hll : l1 = l2
    · exact hll
    · exfalso
      obtain ⟨i1, hi1⟩ := exists_fin_of_mem (List.mem_filter.mp hl1).1
      obtain ⟨i2, hi2⟩ := exists_fin_of_mem (List.mem_filter.mp hl2).1
      have hij : i1 ≠ i2 := fun h => hll (hi1.symm.trans (h ▸ hi2))
      exact cNorm_inj_of_distinct (of_decide_eq_true (List.mem_filter.mp hl1).2)
        (of_decide_eq_true (List.mem_filter.mp hl2).2) (hi1 ▸ hi2 ▸ lines_getElem_not_sameLine A hij) hce
  have hY_nd : Y.Nodup := by
    apply map_nodup_of_inj (filter_nodup_of_mem A.lines hlines_nd _)
    intro l1 hl1 l2 hl2 hce
    by_cases hll : l1 = l2
    · exact hll
    · exfalso
      obtain ⟨i1, hi1⟩ := exists_fin_of_mem (List.mem_filter.mp hl1).1
      obtain ⟨i2, hi2⟩ := exists_fin_of_mem (List.mem_filter.mp hl2).1
      have hij : i1 ≠ i2 := fun h => hll (hi1.symm.trans (h ▸ hi2))
      exact cNorm_inj_of_distinct (of_decide_eq_true (List.mem_filter.mp hl1).2)
        (of_decide_eq_true (List.mem_filter.mp hl2).2) (hi1 ▸ hi2 ▸ lines_getElem_not_sameLine A hij) hce
  have hC1 : C1.length = d := hlen1
  have hC2 : C2.length = d := hlen2
  have hX_ge2 : 2 ≤ X.length := by dsimp only [X]; rw [List.length_map]; omega
  have hY_ge2 : 2 ≤ Y.length := by dsimp only [Y]; rw [List.length_map]; omega
  obtain ⟨xmin, hxmin_X, xmax, hxmax_X, hxmin_lt, hxmin_le, hxmax_ge⟩ := two_le_length_min_lt_max X hX_nd hX_ge2
  obtain ⟨ymin, hymin_Y, ymax, hymax_Y, hymin_lt, hymin_le, hymax_ge⟩ := two_le_length_min_lt_max Y hY_nd hY_ge2
  obtain ⟨lx_min, hlxmin_C1, hxmin_eq⟩ := List.mem_map.mp hxmin_X
  obtain ⟨lx_max, hlxmax_C1, hxmax_eq⟩ := List.mem_map.mp hxmax_X
  obtain ⟨ly_min, hlymin_C2, hymin_eq⟩ := List.mem_map.mp hymin_Y
  obtain ⟨ly_max, hlymax_C2, hymax_eq⟩ := List.mem_map.mp hymax_Y
  have hlxmin := (List.mem_filter.mp hlxmin_C1).1
  have h1min := of_decide_eq_true (List.mem_filter.mp hlxmin_C1).2
  have hlxmax := (List.mem_filter.mp hlxmax_C1).1
  have h1max := of_decide_eq_true (List.mem_filter.mp hlxmax_C1).2
  have hlymin := (List.mem_filter.mp hlymin_C2).1
  have h2min := of_decide_eq_true (List.mem_filter.mp hlymin_C2).2
  have hlymax := (List.mem_filter.mp hlymax_C2).1
  have h2max := of_decide_eq_true (List.mem_filter.mp hlymax_C2).2
  have hnp_l : ∀ {a b}, parallel a r1 → parallel b r2 → ¬ parallel a b := fun ha hb hab =>
    hnp (parallel_trans (parallel_symm ha) (parallel_trans hab hb))
  let p00 := lineInter lx_min ly_min (hnp_l h1min h2min)
  let p01 := lineInter lx_min ly_max (hnp_l h1min h2max)
  let p10 := lineInter lx_max ly_min (hnp_l h1max h2min)
  let p11 := lineInter lx_max ly_max (hnp_l h1max h2max)
  have hp00_ne_p11 : p00 ≠ p11 := by
    intro hpeq
    have h1 := (cNorm_onLine_iff h1min p00).mp (lineInter_spec (hnp_l h1min h2min)).1
    have h2 := (cNorm_onLine_iff h1max p11).mp (lineInter_spec (hnp_l h1max h2max)).1
    rw [← hpeq, h1, hxmin_eq, hxmax_eq] at h2
    exact ne_of_lt hxmin_lt h2
  have hp01_ne_p10 : p01 ≠ p10 := by
    intro hpeq
    have h1 := (cNorm_onLine_iff h1min p01).mp (lineInter_spec (hnp_l h1min h2max)).1
    have h2 := (cNorm_onLine_iff h1max p10).mp (lineInter_spec (hnp_l h1max h2min)).1
    rw [← hpeq, h1, hxmin_eq, hxmax_eq] at h2
    exact ne_of_lt hxmin_lt h2
  let pA : Line K → Bool := fun l => decide (onLine p00 l ∧ onLine p11 l)
  let pB : Line K → Bool := fun l => decide (onLine p01 l ∧ onLine p10 l)
  have hR_cov : ∀ l ∈ R, (pA l || pB l) = true := by
    intro l hlR
    have hl_mem := (List.mem_filter.mp hlR).1
    have ⟨hn1, hn2⟩ := of_decide_eq_true (List.mem_filter.mp hlR).2
    have hcov := transversal_line_endpoints A hnp hp_equiv hlxmin h1min hlxmax h1max hlymin h2min hlymax h2max
      (fun l1 hl1 h1r => hxmin_eq ▸ hxmin_le (cNorm l1 r1) (List.mem_map.mpr ⟨l1, List.mem_filter.mpr ⟨hl1, decide_eq_true h1r⟩, rfl⟩))
      (fun l1 hl1 h1r => hxmax_eq ▸ hxmax_ge (cNorm l1 r1) (List.mem_map.mpr ⟨l1, List.mem_filter.mpr ⟨hl1, decide_eq_true h1r⟩, rfl⟩))
      (fun l2 hl2 h2r => hymin_eq ▸ hymin_le (cNorm l2 r2) (List.mem_map.mpr ⟨l2, List.mem_filter.mpr ⟨hl2, decide_eq_true h2r⟩, rfl⟩))
      (fun l2 hl2 h2r => hymax_eq ▸ hymax_ge (cNorm l2 r2) (List.mem_map.mpr ⟨l2, List.mem_filter.mpr ⟨hl2, decide_eq_true h2r⟩, rfl⟩))
      ⟨(lineInter_spec (hnp_l h1min h2min)).1, (lineInter_spec (hnp_l h1min h2min)).2.1⟩
      ⟨(lineInter_spec (hnp_l h1min h2max)).1, (lineInter_spec (hnp_l h1min h2max)).2.1⟩
      ⟨(lineInter_spec (hnp_l h1max h2min)).1, (lineInter_spec (hnp_l h1max h2min)).2.1⟩
      ⟨(lineInter_spec (hnp_l h1max h2max)).1, (lineInter_spec (hnp_l h1max h2max)).2.1⟩
      hl_mem hn1 hn2
    rcases hcov with ha | hb
    · rw [show pA l = true from decide_eq_true ha, Bool.true_or]
    · rw [show pB l = true from decide_eq_true hb, Bool.or_true]
  have hR_nd : R.Nodup := filter_nodup_of_mem A.lines hlines_nd _
  have hRA_le1 : (R.filter pA).length ≤ 1 := by
    apply nodup_length_le_one_of_all_eq _ (filter_nodup_of_mem R hR_nd _)
    intro a ha b hb
    by_cases hab : a = b
    · exact hab
    · exfalso
      have ha_mem := (List.mem_filter.mp (List.mem_filter.mp ha).1).1
      have hb_mem := (List.mem_filter.mp (List.mem_filter.mp hb).1).1
      have ha_on := of_decide_eq_true (List.mem_filter.mp ha).2
      have hb_on := of_decide_eq_true (List.mem_filter.mp hb).2
      obtain ⟨ia, hia⟩ := exists_fin_of_mem ha_mem
      obtain ⟨ib, hib⟩ := exists_fin_of_mem hb_mem
      have hij : ia ≠ ib := fun h => hab (hia.symm.trans (h ▸ hib))
      exact lines_getElem_not_sameLine A hij (hia.symm ▸ hib.symm ▸ sameLine_of_two_points hp00_ne_p11 ha_on.1 ha_on.2 hb_on.1 hb_on.2)
  have hRB_le1 : (R.filter pB).length ≤ 1 := by
    apply nodup_length_le_one_of_all_eq _ (filter_nodup_of_mem R hR_nd _)
    intro a ha b hb
    by_cases hab : a = b
    · exact hab
    · exfalso
      have ha_mem := (List.mem_filter.mp (List.mem_filter.mp ha).1).1
      have hb_mem := (List.mem_filter.mp (List.mem_filter.mp hb).1).1
      have ha_on := of_decide_eq_true (List.mem_filter.mp ha).2
      have hb_on := of_decide_eq_true (List.mem_filter.mp hb).2
      obtain ⟨ia, hia⟩ := exists_fin_of_mem ha_mem
      obtain ⟨ib, hib⟩ := exists_fin_of_mem hb_mem
      have hij : ia ≠ ib := fun h => hab (hia.symm.trans (h ▸ hib))
      exact lines_getElem_not_sameLine A hij (hia.symm ▸ hib.symm ▸ sameLine_of_two_points hp01_ne_p10 ha_on.1 ha_on.2 hb_on.1 hb_on.2)
  have hR_le_or := filter_le_of_imp R (fun _ => true) (fun l => pA l || pB l) (fun l hl _ => hR_cov l hl)
  have hall_R : R.filter (fun _ => true) = R := by
    induction R with
    | nil => rfl
    | cons x xs ih => dsimp only [List.filter]; rw [ih]
  rw [hall_R] at hR_le_or
  have hR_le2 : R.length ≤ 2 := Nat.le_trans hR_le_or (Nat.le_trans (filter_union_length_le R pA pB) (by omega))
  have hC1 : C1.length = d := hlen1
  have hC2 : C2.length = d := hlen2
  have hpart' : C1.length + C2.length + R.length = A.lines.length := hpart
  have hd_eq2 : d = 2 := by
    by_cases h2 : d = 2
    · exact h2
    · exfalso
      have hd3 : 3 ≤ d := by omega
      have hmul : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd3
      omega
  subst hd_eq2
  have hk_range : A.points.length = 4 ∨ A.points.length = 5 := by omega
  rcases hk_range with hk4 | hk5
  · left; exact ⟨hk4, by omega⟩
  · right; exact ⟨hk5, by omega⟩

end EqualityT2

/-! ## Section 7: Sylvester–Gallai, de Bruijn–Erdős & Haridis Linear-Space Classification -/

section LinearSpaces

open Classical

variable {K : Type} [LinearOrderedField K]

/-- Line passing through two distinct points `p ≠ q`. -/
def lineThrough (p q : Point K) (hne : p ≠ q) : Line K :=
  ⟨q.2 -ₖ p.2, p.1 -ₖ q.1, (q.2 -ₖ p.2) *ₖ p.1 +ₖ (p.1 -ₖ q.1) *ₖ p.2, by
    by_cases h1 : q.2 -ₖ p.2 = 𝟘
    · right
      intro h2
      apply hne
      have hy : p.2 = q.2 := (sub_eq_zero_iff.mp h1).symm
      have hx : p.1 = q.1 := sub_eq_zero_iff.mp h2
      cases p; cases q; exact Prod.ext hx hy
    · exact Or.inl h1⟩

theorem onLine_lineThrough_left (p q : Point K) (hne : p ≠ q) :
    onLine p (lineThrough p q hne) := by
  rfl

theorem onLine_lineThrough_right (p q : Point K) (hne : p ≠ q) :
    onLine q (lineThrough p q hne) := by
  dsimp only [onLine, lineThrough, fsub]
  rw [right_distrib, right_distrib, right_distrib, right_distrib, neg_mul, neg_mul, neg_mul, neg_mul]
  have hL : (q.2 *ₖ q.1 +ₖ negₖ (p.2 *ₖ q.1)) +ₖ (p.1 *ₖ q.2 +ₖ negₖ (q.1 *ₖ q.2)) =
      p.1 *ₖ q.2 +ₖ negₖ (p.2 *ₖ q.1) := by
    calc (q.2 *ₖ q.1 +ₖ negₖ (p.2 *ₖ q.1)) +ₖ (p.1 *ₖ q.2 +ₖ negₖ (q.1 *ₖ q.2))
        = (q.2 *ₖ q.1 +ₖ negₖ (q.1 *ₖ q.2)) +ₖ (p.1 *ₖ q.2 +ₖ negₖ (p.2 *ₖ q.1)) := by ac_rfl
      _ = (q.1 *ₖ q.2 +ₖ negₖ (q.1 *ₖ q.2)) +ₖ (p.1 *ₖ q.2 +ₖ negₖ (p.2 *ₖ q.1)) := by
            rw [CommField.mul_comm q.2 q.1]
      _ = p.1 *ₖ q.2 +ₖ negₖ (p.2 *ₖ q.1) := by rw [add_neg_cancel, zero_add]
  have hR : (q.2 *ₖ p.1 +ₖ negₖ (p.2 *ₖ p.1)) +ₖ (p.1 *ₖ p.2 +ₖ negₖ (q.1 *ₖ p.2)) =
      p.1 *ₖ q.2 +ₖ negₖ (p.2 *ₖ q.1) := by
    calc (q.2 *ₖ p.1 +ₖ negₖ (p.2 *ₖ p.1)) +ₖ (p.1 *ₖ p.2 +ₖ negₖ (q.1 *ₖ p.2))
        = (p.1 *ₖ p.2 +ₖ negₖ (p.2 *ₖ p.1)) +ₖ (q.2 *ₖ p.1 +ₖ negₖ (q.1 *ₖ p.2)) := by ac_rfl
      _ = (p.1 *ₖ p.2 +ₖ negₖ (p.1 *ₖ p.2)) +ₖ (p.1 *ₖ q.2 +ₖ negₖ (p.2 *ₖ q.1)) := by
            rw [CommField.mul_comm p.2 p.1, CommField.mul_comm q.2 p.1, CommField.mul_comm q.1 p.2]
      _ = p.1 *ₖ q.2 +ₖ negₖ (p.2 *ₖ q.1) := by rw [add_neg_cancel, zero_add]
  exact hL.trans hR.symm

def lineDenom (l : Line K) : K :=
  l.a *ₖ l.a +ₖ l.b *ₖ l.b

theorem sq_pos_of_ne_zero {a : K} (ha : a ≠ 𝟘) : 𝟘 <ₖ a *ₖ a :=
  lt_iff_le_not_le.mpr ⟨sq_nonneg a, fun h => ha (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg a)))⟩

theorem lineDenom_pos (l : Line K) : 𝟘 <ₖ lineDenom l := by
  dsimp only [lineDenom]
  rcases l.nonzero with ha | hb
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg l.b)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg l.a) (sq_pos_of_ne_zero hb)

def distSq (p : Point K) (l : Line K) : K :=
  let d := l.a *ₖ p.1 +ₖ l.b *ₖ p.2 -ₖ l.c
  (d *ₖ d) /ₖ lineDenom l

theorem distSq_nonneg (p : Point K) (l : Line K) : 𝟘 ≤ₖ distSq p l := by
  by_cases hz : l.a *ₖ p.1 +ₖ l.b *ₖ p.2 -ₖ l.c = 𝟘
  · dsimp only [distSq]; rw [hz, zero_mul, fdiv, zero_mul]; exact le_refl 𝟘
  · dsimp only [distSq]; exact le_of_lt (div_pos (sq_pos_of_ne_zero hz) (lineDenom_pos l))

theorem distSq_pos_of_not_onLine {p : Point K} {l : Line K} (h : ¬ onLine p l) : 𝟘 <ₖ distSq p l := by
  dsimp only [distSq]
  have hd : l.a *ₖ p.1 +ₖ l.b *ₖ p.2 -ₖ l.c ≠ 𝟘 := fun hz => h (sub_eq_zero_iff.mp hz)
  exact div_pos (sq_pos_of_ne_zero hd) (lineDenom_pos l)

theorem square_orthog_id (a b x y : K) :
    (a *ₖ y -ₖ b *ₖ x) *ₖ (a *ₖ y -ₖ b *ₖ x) +ₖ (a *ₖ x +ₖ b *ₖ y) *ₖ (a *ₖ x +ₖ b *ₖ y) =
      (a *ₖ a +ₖ b *ₖ b) *ₖ (x *ₖ x +ₖ y *ₖ y) := by
  dsimp only [fsub]
  rw [right_distrib, CommField.left_distrib, CommField.left_distrib, neg_mul, mul_neg, neg_mul_neg,
      right_distrib, CommField.left_distrib, CommField.left_distrib]
  have h1 : (a *ₖ y) *ₖ (a *ₖ y) = (a *ₖ a) *ₖ (y *ₖ y) := by ac_rfl
  have h2 : (b *ₖ x) *ₖ (b *ₖ x) = (b *ₖ b) *ₖ (x *ₖ x) := by ac_rfl
  have h3 : (a *ₖ x) *ₖ (a *ₖ x) = (a *ₖ a) *ₖ (x *ₖ x) := by ac_rfl
  have h4 : (b *ₖ y) *ₖ (b *ₖ y) = (b *ₖ b) *ₖ (y *ₖ y) := by ac_rfl
  have h5 : (a *ₖ y) *ₖ (b *ₖ x) = a *ₖ b *ₖ x *ₖ y := by ac_rfl
  have h6 : (b *ₖ x) *ₖ (a *ₖ y) = a *ₖ b *ₖ x *ₖ y := by ac_rfl
  have h7 : (a *ₖ x) *ₖ (b *ₖ y) = a *ₖ b *ₖ x *ₖ y := by ac_rfl
  have h8 : (b *ₖ y) *ₖ (a *ₖ x) = a *ₖ b *ₖ x *ₖ y := by ac_rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  let C := a *ₖ b *ₖ x *ₖ y
  calc (((a *ₖ a) *ₖ (y *ₖ y) +ₖ negₖ C) +ₖ (negₖ C +ₖ (b *ₖ b) *ₖ (x *ₖ x))) +ₖ
        (((a *ₖ a) *ₖ (x *ₖ x) +ₖ C) +ₖ (C +ₖ (b *ₖ b) *ₖ (y *ₖ y)))
      = ((a *ₖ a) *ₖ (x *ₖ x) +ₖ (a *ₖ a) *ₖ (y *ₖ y)) +ₖ
        ((b *ₖ b) *ₖ (x *ₖ x) +ₖ (b *ₖ b) *ₖ (y *ₖ y)) +ₖ
        ((C +ₖ negₖ C) +ₖ (C +ₖ negₖ C)) := by ac_rfl
    _ = ((a *ₖ a) *ₖ (x *ₖ x) +ₖ (a *ₖ a) *ₖ (y *ₖ y)) +ₖ
        ((b *ₖ b) *ₖ (x *ₖ x) +ₖ (b *ₖ b) *ₖ (y *ₖ y)) := by
          rw [add_neg_cancel, add_zero, add_zero]
    _ = (a *ₖ a +ₖ b *ₖ b) *ₖ (x *ₖ x +ₖ y *ₖ y) := by
          rw [← CommField.left_distrib, ← CommField.left_distrib, ← right_distrib]

theorem cross_orthog_id (a b x y z : K) :
    (a *ₖ y -ₖ b *ₖ z) *ₖ (negₖ b *ₖ x -ₖ a *ₖ z) +ₖ (a *ₖ z +ₖ b *ₖ y) *ₖ (a *ₖ x -ₖ b *ₖ z) =
      (a *ₖ a +ₖ b *ₖ b) *ₖ (z *ₖ (x -ₖ y)) := by
  dsimp only [fsub]
  rw [right_distrib, CommField.left_distrib, CommField.left_distrib,
      neg_mul, neg_mul, mul_neg, mul_neg, neg_mul_neg,
      right_distrib, CommField.left_distrib, CommField.left_distrib, mul_neg, mul_neg,
      neg_neg, mul_neg]
  have e3 : (b *ₖ z) *ₖ (b *ₖ x) = (b *ₖ b) *ₖ (z *ₖ x) := by ac_rfl
  have e1 : (a *ₖ y) *ₖ (b *ₖ x) = a *ₖ b *ₖ x *ₖ y := by ac_rfl
  have e2 : (a *ₖ y) *ₖ (a *ₖ z) = (a *ₖ a) *ₖ (z *ₖ y) := by ac_rfl
  have e4 : (b *ₖ z) *ₖ (a *ₖ z) = a *ₖ b *ₖ (z *ₖ z) := by ac_rfl
  have e5 : (a *ₖ z) *ₖ (a *ₖ x) = (a *ₖ a) *ₖ (z *ₖ x) := by ac_rfl
  have e6 : (a *ₖ z) *ₖ (b *ₖ z) = a *ₖ b *ₖ (z *ₖ z) := by ac_rfl
  have e7 : (b *ₖ y) *ₖ (a *ₖ x) = a *ₖ b *ₖ x *ₖ y := by ac_rfl
  have e8 : (b *ₖ y) *ₖ (b *ₖ z) = (b *ₖ b) *ₖ (z *ₖ y) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  let Axy := a *ₖ b *ₖ x *ₖ y
  let Azz := a *ₖ b *ₖ (z *ₖ z)
  calc ((negₖ Axy +ₖ negₖ ((a *ₖ a) *ₖ (z *ₖ y))) +ₖ ((b *ₖ b) *ₖ (z *ₖ x) +ₖ Azz)) +ₖ
        (((a *ₖ a) *ₖ (z *ₖ x) +ₖ negₖ Azz) +ₖ (Axy +ₖ negₖ ((b *ₖ b) *ₖ (z *ₖ y))))
      = ((a *ₖ a) *ₖ (z *ₖ x) +ₖ negₖ ((a *ₖ a) *ₖ (z *ₖ y))) +ₖ
        ((b *ₖ b) *ₖ (z *ₖ x) +ₖ negₖ ((b *ₖ b) *ₖ (z *ₖ y))) +ₖ
        ((Axy +ₖ negₖ Axy) +ₖ (Azz +ₖ negₖ Azz)) := by ac_rfl
    _ = ((a *ₖ a) *ₖ (z *ₖ x) +ₖ negₖ ((a *ₖ a) *ₖ (z *ₖ y))) +ₖ
        ((b *ₖ b) *ₖ (z *ₖ x) +ₖ negₖ ((b *ₖ b) *ₖ (z *ₖ y))) := by
          rw [add_neg_cancel, zero_add, add_neg_cancel, add_zero]
    _ = (a *ₖ a +ₖ b *ₖ b) *ₖ (z *ₖ (x +ₖ negₖ y)) := by
          rw [← mul_neg ((a *ₖ a)), ← mul_neg ((b *ₖ b)), ← CommField.left_distrib, ← CommField.left_distrib,
              ← right_distrib]
          congr 1
          rw [CommField.left_distrib, mul_neg]

theorem point_foot_param (l : Line K) (p q : Point K) (hq : onLine q l) :
    let den := lineDenom l
    let dlt := l.a *ₖ p.1 +ₖ l.b *ₖ p.2 -ₖ l.c
    let hx := p.1 -ₖ (l.a *ₖ dlt) /ₖ den
    let hy := p.2 -ₖ (l.b *ₖ dlt) /ₖ den
    let t := negₖ l.b *ₖ (q.1 -ₖ hx) +ₖ l.a *ₖ (q.2 -ₖ hy)
    den *ₖ (q.1 -ₖ p.1) = negₖ l.b *ₖ t -ₖ l.a *ₖ dlt ∧
    den *ₖ (q.2 -ₖ p.2) = l.a *ₖ t -ₖ l.b *ₖ dlt := by
  intro den dlt hx hy t
  have hden_ne : den ≠ 𝟘 := (ne_of_lt (lineDenom_pos l)).symm
  have h_on : l.a *ₖ (q.1 -ₖ hx) +ₖ l.b *ₖ (q.2 -ₖ hy) = 𝟘 := by
    have h1 : l.a *ₖ hx +ₖ l.b *ₖ hy = l.c := by
      dsimp only [hx, hy, fsub]
      rw [CommField.left_distrib, CommField.left_distrib, mul_neg, mul_neg,
          show (l.a *ₖ p.1 +ₖ negₖ (l.a *ₖ ((l.a *ₖ dlt) /ₖ den))) +ₖ
                (l.b *ₖ p.2 +ₖ negₖ (l.b *ₖ ((l.b *ₖ dlt) /ₖ den))) =
              (l.a *ₖ p.1 +ₖ l.b *ₖ p.2) +ₖ
                negₖ (l.a *ₖ ((l.a *ₖ dlt) /ₖ den) +ₖ l.b *ₖ ((l.b *ₖ dlt) /ₖ den)) by
            rw [neg_add]; ac_rfl]
      have hsum : l.a *ₖ ((l.a *ₖ dlt) /ₖ den) +ₖ l.b *ₖ ((l.b *ₖ dlt) /ₖ den) = dlt := by
        rw [← mul_div_assoc, ← mul_div_assoc, div_add_div_same,
            ← CommField.mul_assoc, ← CommField.mul_assoc, ← right_distrib]
        change (den *ₖ dlt) /ₖ den = dlt
        rw [CommField.mul_comm den dlt, fdiv, CommField.mul_assoc, mul_inv_cancel hden_ne, mul_one]
      rw [hsum]
      dsimp only [dlt, fsub]
      rw [neg_add, neg_neg]
      calc (l.a *ₖ p.1 +ₖ l.b *ₖ p.2) +ₖ (negₖ (l.a *ₖ p.1 +ₖ l.b *ₖ p.2) +ₖ l.c)
          = ((l.a *ₖ p.1 +ₖ l.b *ₖ p.2) +ₖ negₖ (l.a *ₖ p.1 +ₖ l.b *ₖ p.2)) +ₖ l.c := by ac_rfl
        _ = l.c := by rw [add_neg_cancel, zero_add]
    dsimp only [fsub]
    rw [CommField.left_distrib, CommField.left_distrib, mul_neg, mul_neg]
    calc (l.a *ₖ q.1 +ₖ negₖ (l.a *ₖ hx)) +ₖ (l.b *ₖ q.2 +ₖ negₖ (l.b *ₖ hy))
        = (l.a *ₖ q.1 +ₖ l.b *ₖ q.2) +ₖ negₖ (l.a *ₖ hx +ₖ l.b *ₖ hy) := by rw [neg_add]; ac_rfl
      _ = l.c +ₖ negₖ l.c := by rw [hq, h1]
      _ = 𝟘 := add_neg_cancel _
  have hdx : den *ₖ (q.1 -ₖ hx) = negₖ l.b *ₖ t := by
    have h0 := congrArg (l.a *ₖ ·) h_on
    rw [CommField.left_distrib, mul_zero] at h0
    have hl : l.a *ₖ (l.a *ₖ (q.1 -ₖ hx)) = negₖ (l.a *ₖ (l.b *ₖ (q.2 -ₖ hy))) :=
      (neg_eq_of_add_eq_zero ((CommField.add_comm ..).trans h0)).symm
    dsimp only [t]
    calc den *ₖ (q.1 -ₖ hx)
        = (l.a *ₖ l.a +ₖ l.b *ₖ l.b) *ₖ (q.1 -ₖ hx) := rfl
      _ = l.a *ₖ (l.a *ₖ (q.1 -ₖ hx)) +ₖ l.b *ₖ (l.b *ₖ (q.1 -ₖ hx)) := by
            rw [right_distrib, CommField.mul_assoc, CommField.mul_assoc]
      _ = negₖ (l.a *ₖ (l.b *ₖ (q.2 -ₖ hy))) +ₖ (l.b *ₖ l.b) *ₖ (q.1 -ₖ hx) := by
            rw [hl]; ac_rfl
      _ = negₖ (l.b *ₖ (negₖ l.b *ₖ (q.1 -ₖ hx) +ₖ l.a *ₖ (q.2 -ₖ hy))) := by
            rw [CommField.left_distrib, neg_mul, mul_neg, neg_add, neg_neg]
            calc negₖ (l.a *ₖ (l.b *ₖ (q.2 -ₖ hy))) +ₖ (l.b *ₖ l.b) *ₖ (q.1 -ₖ hx)
                = (l.b *ₖ l.b) *ₖ (q.1 -ₖ hx) +ₖ negₖ (l.b *ₖ (l.a *ₖ (q.2 -ₖ hy))) := by
                    rw [show l.a *ₖ (l.b *ₖ (q.2 -ₖ hy)) = l.b *ₖ (l.a *ₖ (q.2 -ₖ hy)) by ac_rfl]; ac_rfl
              _ = l.b *ₖ (l.b *ₖ (q.1 -ₖ hx)) +ₖ negₖ (l.b *ₖ (l.a *ₖ (q.2 -ₖ hy))) := by
                    rw [CommField.mul_assoc]
      _ = negₖ l.b *ₖ (negₖ l.b *ₖ (q.1 -ₖ hx) +ₖ l.a *ₖ (q.2 -ₖ hy)) := (neg_mul ..).symm
  have hdy : den *ₖ (q.2 -ₖ hy) = l.a *ₖ t := by
    have h0 := congrArg (l.b *ₖ ·) h_on
    rw [CommField.left_distrib, mul_zero] at h0
    have hl : l.b *ₖ (l.b *ₖ (q.2 -ₖ hy)) = negₖ (l.b *ₖ (l.a *ₖ (q.1 -ₖ hx))) :=
      (neg_eq_of_add_eq_zero h0).symm
    dsimp only [t]
    calc den *ₖ (q.2 -ₖ hy)
        = (l.a *ₖ l.a +ₖ l.b *ₖ l.b) *ₖ (q.2 -ₖ hy) := rfl
      _ = l.a *ₖ (l.a *ₖ (q.2 -ₖ hy)) +ₖ l.b *ₖ (l.b *ₖ (q.2 -ₖ hy)) := by
            rw [right_distrib, CommField.mul_assoc, CommField.mul_assoc]
      _ = (l.a *ₖ l.a) *ₖ (q.2 -ₖ hy) +ₖ negₖ (l.b *ₖ (l.a *ₖ (q.1 -ₖ hx))) := by
            rw [hl, CommField.mul_assoc]
      _ = l.a *ₖ (negₖ l.b *ₖ (q.1 -ₖ hx) +ₖ l.a *ₖ (q.2 -ₖ hy)) := by
            rw [CommField.left_distrib, neg_mul, mul_neg,
                show l.b *ₖ (l.a *ₖ (q.1 -ₖ hx)) = l.a *ₖ (l.b *ₖ (q.1 -ₖ hx)) by ac_rfl,
                CommField.mul_assoc]
            ac_rfl
  have hhx : den *ₖ (hx -ₖ p.1) = negₖ (l.a *ₖ dlt) := by
    dsimp only [hx, fsub]
    rw [show (p.1 +ₖ negₖ ((l.a *ₖ dlt) /ₖ den)) +ₖ negₖ p.1 = negₖ ((l.a *ₖ dlt) /ₖ den) by
          calc (p.1 +ₖ negₖ ((l.a *ₖ dlt) /ₖ den)) +ₖ negₖ p.1
              = (p.1 +ₖ negₖ p.1) +ₖ negₖ ((l.a *ₖ dlt) /ₖ den) := by ac_rfl
            _ = negₖ ((l.a *ₖ dlt) /ₖ den) := by rw [add_neg_cancel, zero_add]]
    rw [mul_neg, CommField.mul_comm den, div_mul_cancel hden_ne]
  have hhy : den *ₖ (hy -ₖ p.2) = negₖ (l.b *ₖ dlt) := by
    dsimp only [hy, fsub]
    rw [show (p.2 +ₖ negₖ ((l.b *ₖ dlt) /ₖ den)) +ₖ negₖ p.2 = negₖ ((l.b *ₖ dlt) /ₖ den) by
          calc (p.2 +ₖ negₖ ((l.b *ₖ dlt) /ₖ den)) +ₖ negₖ p.2
              = (p.2 +ₖ negₖ p.2) +ₖ negₖ ((l.b *ₖ dlt) /ₖ den) := by ac_rfl
            _ = negₖ ((l.b *ₖ dlt) /ₖ den) := by rw [add_neg_cancel, zero_add]]
    rw [mul_neg, CommField.mul_comm den, div_mul_cancel hden_ne]
  have hsub1 : q.1 -ₖ p.1 = (q.1 -ₖ hx) +ₖ (hx -ₖ p.1) := by
    dsimp only [fsub]
    calc q.1 +ₖ negₖ p.1 = (q.1 +ₖ (negₖ hx +ₖ hx)) +ₖ negₖ p.1 := by rw [neg_add_cancel, add_zero]
      _ = (q.1 +ₖ negₖ hx) +ₖ (hx +ₖ negₖ p.1) := by ac_rfl
  have hsub2 : q.2 -ₖ p.2 = (q.2 -ₖ hy) +ₖ (hy -ₖ p.2) := by
    dsimp only [fsub]
    calc q.2 +ₖ negₖ p.2 = (q.2 +ₖ (negₖ hy +ₖ hy)) +ₖ negₖ p.2 := by rw [neg_add_cancel, add_zero]
      _ = (q.2 +ₖ negₖ hy) +ₖ (hy +ₖ negₖ p.2) := by ac_rfl
  constructor
  · rw [hsub1, CommField.left_distrib, hdx, hhx]; rfl
  · rw [hsub2, CommField.left_distrib, hdy, hhy]; rfl

theorem kelly_decrease_lemma {p q_a q_b : Point K} {l : Line K}
    (hp_not : ¬ onLine p l) (hqa : onLine q_a l) (hqb : onLine q_b l)
    (hle : let den := lineDenom l
           let dlt := l.a *ₖ p.1 +ₖ l.b *ₖ p.2 -ₖ l.c
           let hx := p.1 -ₖ (l.a *ₖ dlt) /ₖ den
           let hy := p.2 -ₖ (l.b *ₖ dlt) /ₖ den
           let ta := negₖ l.b *ₖ (q_a.1 -ₖ hx) +ₖ l.a *ₖ (q_a.2 -ₖ hy)
           let tb := negₖ l.b *ₖ (q_b.1 -ₖ hx) +ₖ l.a *ₖ (q_b.2 -ₖ hy)
           (ta -ₖ tb) *ₖ (ta -ₖ tb) ≤ₖ tb *ₖ tb) :
    have hpb : p ≠ q_b := fun heq => hp_not (heq ▸ hqb)
    distSq q_a (lineThrough p q_b hpb) <ₖ distSq p l := by
  intro hpb
  let den := lineDenom l
  let dlt := l.a *ₖ p.1 +ₖ l.b *ₖ p.2 -ₖ l.c
  let hx := p.1 -ₖ (l.a *ₖ dlt) /ₖ den
  let hy := p.2 -ₖ (l.b *ₖ dlt) /ₖ den
  let ta := negₖ l.b *ₖ (q_a.1 -ₖ hx) +ₖ l.a *ₖ (q_a.2 -ₖ hy)
  let tb := negₖ l.b *ₖ (q_b.1 -ₖ hx) +ₖ l.a *ₖ (q_b.2 -ₖ hy)
  have hden_pos : 𝟘 <ₖ den := lineDenom_pos l
  have hden_ne : den ≠ 𝟘 := (ne_of_lt hden_pos).symm
  have hdlt_ne : dlt ≠ 𝟘 := fun hz => hp_not (sub_eq_zero_iff.mp hz)
  have hdlt_sq_pos : 𝟘 <ₖ dlt *ₖ dlt := sq_pos_of_ne_zero hdlt_ne
  obtain ⟨ha1, ha2⟩ := point_foot_param l p q_a hqa
  obtain ⟨hb1, hb2⟩ := point_foot_param l p q_b hqb
  let l' := lineThrough p q_b hpb
  have h_l'a : den *ₖ l'.a = l.a *ₖ tb -ₖ l.b *ₖ dlt := hb2
  have hb1' : den *ₖ (q_b.1 -ₖ p.1) = negₖ l.b *ₖ tb -ₖ l.a *ₖ dlt := hb1
  have h_l'b : den *ₖ l'.b = l.a *ₖ dlt +ₖ l.b *ₖ tb := by
    dsimp only [l', lineThrough]
    rw [show p.1 -ₖ q_b.1 = negₖ (q_b.1 -ₖ p.1) from (neg_sub _ _).symm, mul_neg, hb1', neg_sub]
    dsimp only [fsub]
    rw [neg_mul, neg_neg]
  have hden_l' : den *ₖ (den *ₖ lineDenom l') = den *ₖ (dlt *ₖ dlt +ₖ tb *ₖ tb) := by
    dsimp only [lineDenom]
    calc den *ₖ (den *ₖ (l'.a *ₖ l'.a +ₖ l'.b *ₖ l'.b))
        = (den *ₖ l'.a) *ₖ (den *ₖ l'.a) +ₖ (den *ₖ l'.b) *ₖ (den *ₖ l'.b) := by
            rw [CommField.left_distrib, CommField.left_distrib]; congr 1 <;> ac_rfl
      _ = (l.a *ₖ tb -ₖ l.b *ₖ dlt) *ₖ (l.a *ₖ tb -ₖ l.b *ₖ dlt) +ₖ
            (l.a *ₖ dlt +ₖ l.b *ₖ tb) *ₖ (l.a *ₖ dlt +ₖ l.b *ₖ tb) := by rw [h_l'a, h_l'b]
      _ = den *ₖ (dlt *ₖ dlt +ₖ tb *ₖ tb) := square_orthog_id l.a l.b dlt tb
  have hline_den : den *ₖ lineDenom l' = dlt *ₖ dlt +ₖ tb *ₖ tb := by
    have hinv := congrArg (CommField.inv den *ₖ ·) hden_l'
    rw [← CommField.mul_assoc, inv_mul_cancel hden_ne, one_mul,
        ← CommField.mul_assoc, inv_mul_cancel hden_ne, one_mul] at hinv
    exact hinv
  have hnum_eq : den *ₖ (den *ₖ (l'.a *ₖ q_a.1 +ₖ l'.b *ₖ q_a.2 -ₖ l'.c)) =
      den *ₖ (dlt *ₖ (ta -ₖ tb)) := by
    have hl'c : l'.a *ₖ q_a.1 +ₖ l'.b *ₖ q_a.2 -ₖ l'.c = l'.a *ₖ (q_a.1 -ₖ p.1) +ₖ l'.b *ₖ (q_a.2 -ₖ p.2) := by
      dsimp only [l', lineThrough, fsub]
      rw [CommField.left_distrib, CommField.left_distrib, mul_neg, mul_neg, neg_add]
      ac_rfl
    rw [hl'c]
    calc den *ₖ (den *ₖ (l'.a *ₖ (q_a.1 -ₖ p.1) +ₖ l'.b *ₖ (q_a.2 -ₖ p.2)))
        = (den *ₖ l'.a) *ₖ (den *ₖ (q_a.1 -ₖ p.1)) +ₖ (den *ₖ l'.b) *ₖ (den *ₖ (q_a.2 -ₖ p.2)) := by
            rw [CommField.left_distrib, CommField.left_distrib]; congr 1 <;> ac_rfl
      _ = (l.a *ₖ tb -ₖ l.b *ₖ dlt) *ₖ (negₖ l.b *ₖ ta -ₖ l.a *ₖ dlt) +ₖ
            (l.a *ₖ dlt +ₖ l.b *ₖ tb) *ₖ (l.a *ₖ ta -ₖ l.b *ₖ dlt) := by rw [h_l'a, h_l'b, ha1, ha2]
      _ = den *ₖ (dlt *ₖ (ta -ₖ tb)) := cross_orthog_id l.a l.b ta tb dlt
  have hnum : den *ₖ (l'.a *ₖ q_a.1 +ₖ l'.b *ₖ q_a.2 -ₖ l'.c) = dlt *ₖ (ta -ₖ tb) := by
    have hinv := congrArg (CommField.inv den *ₖ ·) hnum_eq
    rw [← CommField.mul_assoc, inv_mul_cancel hden_ne, one_mul,
        ← CommField.mul_assoc, inv_mul_cancel hden_ne, one_mul] at hinv
    exact hinv
  let num' := l'.a *ₖ q_a.1 +ₖ l'.b *ₖ q_a.2 -ₖ l'.c
  have hdist_eq : distSq q_a l' = ((dlt *ₖ dlt) /ₖ den) *ₖ (((ta -ₖ tb) *ₖ (ta -ₖ tb)) /ₖ (dlt *ₖ dlt +ₖ tb *ₖ tb)) := by
    dsimp only [distSq]
    change (num' *ₖ num') /ₖ lineDenom l' = ((dlt *ₖ dlt) /ₖ den) *ₖ (((ta -ₖ tb) *ₖ (ta -ₖ tb)) /ₖ (dlt *ₖ dlt +ₖ tb *ₖ tb))
    have hsq : (den *ₖ num') *ₖ (den *ₖ num') = (dlt *ₖ (ta -ₖ tb)) *ₖ (dlt *ₖ (ta -ₖ tb)) :=
      congrArg (fun x => x *ₖ x) hnum
    have hdenl'_ne : lineDenom l' ≠ 𝟘 := (ne_of_lt (lineDenom_pos l')).symm
    have hsum_pos : 𝟘 <ₖ dlt *ₖ dlt +ₖ tb *ₖ tb := add_pos_of_pos_of_nonneg hdlt_sq_pos (sq_nonneg tb)
    have hsum_ne : dlt *ₖ dlt +ₖ tb *ₖ tb ≠ 𝟘 := (ne_of_lt hsum_pos).symm
    apply (div_eq_iff hdenl'_ne).mpr
    apply Eq.symm
    have hinv_den : den *ₖ CommField.inv den = 𝟙 := mul_inv_cancel hden_ne
    have hinv_l' : lineDenom l' *ₖ CommField.inv (lineDenom l') = 𝟙 := mul_inv_cancel hdenl'_ne
    calc ((dlt *ₖ dlt) /ₖ den) *ₖ (((ta -ₖ tb) *ₖ (ta -ₖ tb)) /ₖ (dlt *ₖ dlt +ₖ tb *ₖ tb)) *ₖ lineDenom l'
        = ((dlt *ₖ dlt) /ₖ den) *ₖ (((ta -ₖ tb) *ₖ (ta -ₖ tb)) /ₖ (den *ₖ lineDenom l')) *ₖ lineDenom l' := by
            rw [hline_den]
      _ = ((dlt *ₖ (ta -ₖ tb)) *ₖ (dlt *ₖ (ta -ₖ tb))) *ₖ (CommField.inv den *ₖ CommField.inv den) *ₖ
            (lineDenom l' *ₖ CommField.inv (lineDenom l')) := by
            rw [fdiv, fdiv, inv_mul_rev]; ac_rfl
      _ = (den *ₖ num') *ₖ (den *ₖ num') *ₖ (CommField.inv den *ₖ CommField.inv den) := by
            rw [hinv_l', mul_one, ← hsq]
      _ = (num' *ₖ num') *ₖ ((den *ₖ CommField.inv den) *ₖ (den *ₖ CommField.inv den)) := by ac_rfl
      _ = num' *ₖ num' := by rw [hinv_den, mul_one, mul_one]
  rw [hdist_eq]
  have hsum_pos : 𝟘 <ₖ dlt *ₖ dlt +ₖ tb *ₖ tb := add_pos_of_pos_of_nonneg hdlt_sq_pos (sq_nonneg tb)
  have hfrac_lt : ((ta -ₖ tb) *ₖ (ta -ₖ tb)) /ₖ (dlt *ₖ dlt +ₖ tb *ₖ tb) <ₖ 𝟙 := by
    have hlt_num : (ta -ₖ tb) *ₖ (ta -ₖ tb) <ₖ dlt *ₖ dlt +ₖ tb *ₖ tb := by
      have htb_lt : tb *ₖ tb <ₖ dlt *ₖ dlt +ₖ tb *ₖ tb := by
        have := add_lt_add_right hdlt_sq_pos (tb *ₖ tb)
        rwa [zero_add] at this
      exact lt_of_le_of_lt hle htb_lt
    have hdiv := div_lt_div_of_pos_right hlt_num hsum_pos
    rwa [div_self (ne_of_lt hsum_pos).symm] at hdiv
  have hdist_p_pos : 𝟘 <ₖ distSq p l := distSq_pos_of_not_onLine hp_not
  change distSq p l *ₖ (((ta -ₖ tb) *ₖ (ta -ₖ tb)) /ₖ (dlt *ₖ dlt +ₖ tb *ₖ tb)) <ₖ distSq p l
  calc distSq p l *ₖ (((ta -ₖ tb) *ₖ (ta -ₖ tb)) /ₖ (dlt *ₖ dlt +ₖ tb *ₖ tb))
      <ₖ distSq p l *ₖ 𝟙 := mul_lt_mul_of_pos_left hfrac_lt hdist_p_pos
    _ = distSq p l := mul_one _

theorem sq_sub_le_of_same_sign_le {a b : K}
    (h : (𝟘 ≤ₖ a ∧ a ≤ₖ b) ∨ (b ≤ₖ a ∧ a ≤ₖ 𝟘)) :
    (a -ₖ b) *ₖ (a -ₖ b) ≤ₖ b *ₖ b := by
  rcases h with ⟨ha0, hab⟩ | ⟨hba, ha0⟩
  · have h1 : 𝟘 ≤ₖ b -ₖ a := sub_nonneg.mpr hab
    have h2 : b -ₖ a ≤ₖ b := by
      have hna : negₖ a ≤ₖ 𝟘 := nonpos_of_neg_nonneg (by rwa [neg_neg])
      have hba' := add_le_add_left hna b
      rwa [add_zero] at hba'
    have hsq : (b -ₖ a) *ₖ (b -ₖ a) ≤ₖ b *ₖ b :=
      le_trans (mul_le_mul_of_nonneg_left h2 h1) (mul_le_mul_of_nonneg_right h2 (le_trans h1 h2))
    have hflip : (a -ₖ b) *ₖ (a -ₖ b) = (b -ₖ a) *ₖ (b -ₖ a) := by
      rw [← neg_sub a b, neg_mul_neg]
    rwa [hflip]
  · have h1 : 𝟘 ≤ₖ a -ₖ b := sub_nonneg.mpr hba
    have h2 : a -ₖ b ≤ₖ negₖ b := by
      dsimp only [fsub]
      have := add_le_add_right ha0 (negₖ b)
      rwa [zero_add] at this
    have hnb_nn : 𝟘 ≤ₖ negₖ b := le_trans h1 h2
    have hle' := le_trans (mul_le_mul_of_nonneg_left h2 h1) (mul_le_mul_of_nonneg_right h2 hnb_nn)
    rwa [neg_mul_neg] at hle'

theorem three_params_pair_same_sign {t1 t2 t3 : K} :
    ((t1 -ₖ t2) *ₖ (t1 -ₖ t2) ≤ₖ t2 *ₖ t2) ∨
    ((t2 -ₖ t1) *ₖ (t2 -ₖ t1) ≤ₖ t1 *ₖ t1) ∨
    ((t1 -ₖ t3) *ₖ (t1 -ₖ t3) ≤ₖ t3 *ₖ t3) ∨
    ((t3 -ₖ t1) *ₖ (t3 -ₖ t1) ≤ₖ t1 *ₖ t1) ∨
    ((t2 -ₖ t3) *ₖ (t2 -ₖ t3) ≤ₖ t3 *ₖ t3) ∨
    ((t3 -ₖ t2) *ₖ (t3 -ₖ t2) ≤ₖ t2 *ₖ t2) := by
  rcases le_total 𝟘 t1 with h1p | h1n <;>
  rcases le_total 𝟘 t2 with h2p | h2n <;>
  rcases le_total 𝟘 t3 with h3p | h3n
  · rcases le_total t1 t2 with h12 | h21
    · exact Or.inl (sq_sub_le_of_same_sign_le (Or.inl ⟨h1p, h12⟩))
    · exact Or.inr (Or.inl (sq_sub_le_of_same_sign_le (Or.inl ⟨h2p, h21⟩)))
  · rcases le_total t1 t2 with h12 | h21
    · exact Or.inl (sq_sub_le_of_same_sign_le (Or.inl ⟨h1p, h12⟩))
    · exact Or.inr (Or.inl (sq_sub_le_of_same_sign_le (Or.inl ⟨h2p, h21⟩)))
  · rcases le_total t1 t3 with h13 | h31
    · exact Or.inr (Or.inr (Or.inl (sq_sub_le_of_same_sign_le (Or.inl ⟨h1p, h13⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sq_sub_le_of_same_sign_le (Or.inl ⟨h3p, h31⟩)))))
  · rcases le_total t2 t3 with h23 | h32
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (sq_sub_le_of_same_sign_le (Or.inr ⟨h23, h3n⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sq_sub_le_of_same_sign_le (Or.inr ⟨h32, h2n⟩))))))
  · rcases le_total t2 t3 with h23 | h32
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (sq_sub_le_of_same_sign_le (Or.inl ⟨h2p, h23⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (sq_sub_le_of_same_sign_le (Or.inl ⟨h3p, h32⟩))))))
  · rcases le_total t1 t3 with h13 | h31
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sq_sub_le_of_same_sign_le (Or.inr ⟨h13, h3n⟩)))))
    · exact Or.inr (Or.inr (Or.inl (sq_sub_le_of_same_sign_le (Or.inr ⟨h31, h1n⟩))))
  · rcases le_total t1 t2 with h12 | h21
    · exact Or.inr (Or.inl (sq_sub_le_of_same_sign_le (Or.inr ⟨h12, h2n⟩)))
    · exact Or.inl (sq_sub_le_of_same_sign_le (Or.inr ⟨h21, h1n⟩))
  · rcases le_total t1 t2 with h12 | h21
    · exact Or.inr (Or.inl (sq_sub_le_of_same_sign_le (Or.inr ⟨h12, h2n⟩)))
    · exact Or.inl (sq_sub_le_of_same_sign_le (Or.inr ⟨h21, h1n⟩))

/-- **Sylvester–Gallai Theorem over any LinearOrderedField**:
    Given a list `P` of distinct points not all collinear, there exists a line passing
    through exactly two points of `P` (an ordinary line). -/
theorem sylvester_gallai_ordered_field (P : List (Point K)) (hnd : P.Nodup)
    (hnoncol : ¬ ∃ l : Line K, ∀ p ∈ P, onLine p l) :
    ∃ p1 ∈ P, ∃ p2 ∈ P, ∃ hne : p1 ≠ p2,
      ∀ q ∈ P, onLine q (lineThrough p1 p2 hne) → q = p1 ∨ q = p2 := by
  by_cases hex : ∃ p1 ∈ P, ∃ p2 ∈ P, ∃ hne : p1 ≠ p2,
      ∀ q ∈ P, onLine q (lineThrough p1 p2 hne) → q = p1 ∨ q = p2
  · exact hex
  · exfalso
    have h3pts : ∃ p ∈ P, ∃ q1 ∈ P, ∃ q2 ∈ P, ∃ hne : q1 ≠ q2, ¬ onLine p (lineThrough q1 q2 hne) := by
      cases P with
      | nil => exact absurd ⟨⟨𝟙, 𝟘, 𝟘, Or.inl one_ne_zero⟩, fun _ h => by cases h⟩ hnoncol
      | cons a as =>
        cases as with
        | nil =>
          exact absurd ⟨⟨𝟙, 𝟘, a.1, Or.inl one_ne_zero⟩, fun p hp => by
            rcases List.mem_singleton.mp hp with rfl
            dsimp only [onLine]; rw [one_mul, zero_mul, add_zero]⟩ hnoncol
        | cons b bs =>
          have hab : a ≠ b := by
            intro heq
            obtain ⟨ha, _⟩ := List.nodup_cons.mp hnd
            exact ha (heq ▸ List.mem_cons_self)
          by_cases hcol : ∀ p ∈ a :: b :: bs, onLine p (lineThrough a b hab)
          · exact absurd ⟨lineThrough a b hab, hcol⟩ hnoncol
          · have hnot : ∃ p ∈ a :: b :: bs, ¬ onLine p (lineThrough a b hab) := by
              by_cases h : ∃ p ∈ a :: b :: bs, ¬ onLine p (lineThrough a b hab)
              · exact h
              · exfalso; apply hcol; intro p hp
                by_cases hon : onLine p (lineThrough a b hab)
                · exact hon
                · exact absurd ⟨p, hp, hon⟩ h
            obtain ⟨p, hp, hpon⟩ := hnot
            exact ⟨p, hp, a, List.mem_cons_self, b, List.mem_cons_of_mem _ List.mem_cons_self, hab, hpon⟩
    let optD := fun (p q1 q2 : Point K) =>
      if hq : q1 ≠ q2 then
        if ¬ onLine p (lineThrough q1 q2 hq) then some (distSq p (lineThrough q1 q2 hq)) else none
      else none
    let allDists : List K :=
      P.flatMap (fun p => P.flatMap (fun q1 => P.filterMap (fun q2 => optD p q1 q2)))
    have hmem_all : ∀ {p q1 q2 : Point K}, p ∈ P → q1 ∈ P → q2 ∈ P →
        ∀ (hq : q1 ≠ q2), ¬ onLine p (lineThrough q1 q2 hq) →
          distSq p (lineThrough q1 q2 hq) ∈ allDists := by
      intro p q1 q2 hp hq1 hq2 hq hn
      dsimp only [allDists]
      refine List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨q1, hq1, List.mem_filterMap.mpr ⟨q2, hq2, ?_⟩⟩⟩
      dsimp only [optD]
      split
      · first
        | rfl
        | (split
           · rfl
           · exact absurd hn ‹_›)
      · exact absurd hq ‹_›
    obtain ⟨pw, hpw, qw1, hqw1, qw2, hqw2, hqw, hnw⟩ := h3pts
    have hne_all : allDists ≠ [] := by
      intro heq
      have hm := hmem_all hpw hqw1 hqw2 hqw hnw
      rw [heq] at hm; cases hm
    obtain ⟨dmin, hdmin_mem, hdmin_le⟩ := listMin_exists allDists hne_all
    dsimp only [allDists] at hdmin_mem
    obtain ⟨p0, hp0, hp0_in⟩ := List.mem_flatMap.mp hdmin_mem
    obtain ⟨q1, hq1, hq1_in⟩ := List.mem_flatMap.mp hp0_in
    obtain ⟨q2, hq2, hq2_opt⟩ := List.mem_filterMap.mp hq1_in
    have hspec : ∃ (hne : q1 ≠ q2), ¬ onLine p0 (lineThrough q1 q2 hne) ∧
        dmin = distSq p0 (lineThrough q1 q2 hne) := by
      dsimp only [optD] at hq2_opt
      split at hq2_opt
      · split at hq2_opt
        · cases hq2_opt; exact ⟨‹_›, ‹_›, rfl⟩
        · cases hq2_opt
      · cases hq2_opt
    obtain ⟨hne12, hp0_not, hdmin_eq⟩ := hspec
    let l := lineThrough q1 q2 hne12
    have hq3_ex : ∃ q3 ∈ P, onLine q3 l ∧ q3 ≠ q1 ∧ q3 ≠ q2 := by
      by_cases h : ∀ q ∈ P, onLine q l → q = q1 ∨ q = q2
      · exact absurd ⟨q1, hq1, q2, hq2, hne12, h⟩ hex
      · by_cases h3 : ∃ q ∈ P, onLine q l ∧ q ≠ q1 ∧ q ≠ q2
        · exact h3
        · exfalso; apply h; intro q hq hon
          by_cases h1 : q = q1
          · exact Or.inl h1
          · by_cases h2 : q = q2
            · exact Or.inr h2
            · exact absurd ⟨q, hq, hon, h1, h2⟩ h3
    obtain ⟨q3, hq3, h3on, h31, h32⟩ := hq3_ex
    let den := lineDenom l
    let dlt := l.a *ₖ p0.1 +ₖ l.b *ₖ p0.2 -ₖ l.c
    let hx := p0.1 -ₖ (l.a *ₖ dlt) /ₖ den
    let hy := p0.2 -ₖ (l.b *ₖ dlt) /ₖ den
    let param := fun q : Point K => negₖ l.b *ₖ (q.1 -ₖ hx) +ₖ l.a *ₖ (q.2 -ₖ hy)
    have h1on : onLine q1 l := onLine_lineThrough_left q1 q2 hne12
    have h2on : onLine q2 l := onLine_lineThrough_right q1 q2 hne12
    have hstep : ∀ {qa qb : Point K}, qa ∈ P → qb ∈ P → onLine qa l → onLine qb l → qa ≠ qb →
        (param qa -ₖ param qb) *ₖ (param qa -ₖ param qb) ≤ₖ param qb *ₖ param qb → False := by
      intro qa qb hqa hqb hoa hob hne_ab hsq
      have hpb : p0 ≠ qb := fun heq => hp0_not (heq ▸ hob)
      have hdec := kelly_decrease_lemma hp0_not hoa hob hsq
      have hqa_not : ¬ onLine qa (lineThrough p0 qb hpb) := by
        intro hon
        have hs := sameLine_of_two_points hne_ab hoa hob hon (onLine_lineThrough_right p0 qb hpb)
        exact hp0_not ((onLine_congr hs p0).mpr (onLine_lineThrough_left p0 qb hpb))
      have hmem' := hmem_all hqa hp0 hqb hpb hqa_not
      have hle' := hdmin_le _ hmem'
      rw [hdmin_eq] at hle'
      exact not_le_of_lt hdec hle'
    rcases three_params_pair_same_sign (t1 := param q1) (t2 := param q2) (t3 := param q3) with
      h | h | h | h | h | h
    · exact hstep hq1 hq2 h1on h2on hne12 h
    · exact hstep hq2 hq1 h2on h1on hne12.symm h
    · exact hstep hq1 hq3 h1on h3on h31.symm h
    · exact hstep hq3 hq1 h3on h1on h31 h
    · exact hstep hq2 hq3 h2on h3on h32.symm h
    · exact hstep hq3 hq2 h3on h2on h32 h

/-! ### Subsection 7b: de Bruijn–Erdős Theorem & Near-Pencil Equality Case -/

def IsLinearSpaceList (P : List (Point K)) (L : List (Line K)) : Prop :=
  P.Nodup ∧ L.Pairwise (fun l1 l2 => ¬ sameLine l1 l2) ∧
  (∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 → ∃ l ∈ L, onLine p1 l ∧ onLine p2 l) ∧
  (∀ l ∈ L, 2 ≤ (P.filter (fun p => decide (onLine p l))).length) ∧
  (¬ ∃ l : Line K, ∀ p ∈ P, onLine p l)

def IsNearPencilList (P : List (Point K)) (L : List (Line K)) : Prop :=
  ∃ l0 ∈ L, ∃ p0 ∈ P, ¬ onLine p0 l0 ∧
    (∀ p ∈ P, p ≠ p0 → onLine p l0) ∧
    (∀ l ∈ L, ¬ sameLine l l0 →
      onLine p0 l ∧ ∃ p1 ∈ P, p1 ≠ p0 ∧ onLine p1 l0 ∧ onLine p1 l ∧
        ∀ q ∈ P, onLine q l → q = p0 ∨ q = p1)

theorem nodup_erase_of_nodup {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup) (x : α) :
    (l.erase x).Nodup := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
    dsimp only [List.erase]
    by_cases hyx : y = x
    · subst hyx
      rw [beq_self_eq_true]
      exact hys
    · have hbf : (y == x) = false := by cases h : y == x; rfl; exact absurd (beq_iff_eq.mp h) hyx
      rw [hbf]
      exact List.nodup_cons.mpr ⟨fun hm => hy (List.mem_of_mem_erase hm), ih hys⟩

theorem mem_erase_of_ne_mem {α : Type} [DecidableEq α] {l : List α} {x y : α}
    (hy : y ∈ l) (hne : y ≠ x) : y ∈ l.erase x :=
  (List.mem_erase_of_ne hne).mpr hy

theorem pair_unique_line_in_list {L : List (Line K)}
    (hpw : L.Pairwise (fun l1 l2 => ¬ sameLine l1 l2))
    {l1 l2 : Line K} (hl1 : l1 ∈ L) (hl2 : l2 ∈ L)
    {p q : Point K} (hpq : p ≠ q)
    (h1p : onLine p l1) (h1q : onLine q l1) (h2p : onLine p l2) (h2q : onLine q l2) :
    l1 = l2 := by
  by_cases heq : l1 = l2
  · exact heq
  · exfalso
    obtain ⟨i1, hi1⟩ := exists_fin_of_mem hl1
    obtain ⟨i2, hi2⟩ := exists_fin_of_mem hl2
    have hij : i1 ≠ i2 := fun h => heq (hi1.symm.trans (h ▸ hi2))
    have hs := sameLine_of_two_points hpq h1p h1q h2p h2q
    rcases pairwise_getElem hpw hij with h | h
    · exact h (hi1.symm ▸ hi2.symm ▸ hs)
    · exact h (hi1.symm ▸ hi2.symm ▸ sameLine_symm hs)

theorem three_noncol_points_of_linear_space {P : List (Point K)} {L : List (Line K)}
    (hls : IsLinearSpaceList P L) : 3 ≤ P.length := by
  obtain ⟨hnd, _, _, _, hnc⟩ := hls
  by_cases h3 : 3 ≤ P.length
  · exact h3
  · exfalso
    cases P with
    | nil => exact hnc ⟨⟨𝟙, 𝟘, 𝟘, Or.inl one_ne_zero⟩, fun _ h => by cases h⟩
    | cons a as =>
      cases as with
      | nil =>
        exact hnc ⟨⟨𝟙, 𝟘, a.1, Or.inl one_ne_zero⟩, fun p hp => by
          rcases List.mem_singleton.mp hp with rfl
          dsimp only [onLine]; rw [one_mul, zero_mul, add_zero]⟩
      | cons b bs =>
        cases bs with
        | nil =>
          have hab : a ≠ b := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
          have h1 := onLine_lineThrough_left a b hab
          have h2 := onLine_lineThrough_right a b hab
          exact hnc ⟨lineThrough a b hab, fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hb
            · exact h1
            · rcases List.mem_singleton.mp hb with rfl
              exact h2⟩
        | cons c cs => dsimp only [List.length] at h3; omega

theorem two_pts_of_filter_ge2 {P : List (Point K)} {l : Line K}
    (hnd : P.Nodup) (h2 : 2 ≤ (P.filter (fun p => decide (onLine p l))).length) :
    ∃ p1 ∈ P, ∃ p2 ∈ P, p1 ≠ p2 ∧ onLine p1 l ∧ onLine p2 l := by
  have hFnd : (P.filter (fun p => decide (onLine p l))).Nodup := filter_nodup_of_mem P hnd _
  cases hF : P.filter (fun p => decide (onLine p l)) with
  | nil => rw [hF] at h2; cases h2
  | cons a as =>
    cases as with
    | nil => rw [hF] at h2; dsimp only [List.length] at h2; omega
    | cons b bs =>
      have ha : a ∈ P.filter (fun p => decide (onLine p l)) := by rw [hF]; exact List.mem_cons_self
      have hb : b ∈ P.filter (fun p => decide (onLine p l)) := by rw [hF]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hne : a ≠ b := by
        intro heq
        rw [hF] at hFnd
        exact (List.nodup_cons.mp hFnd).1 (heq ▸ List.mem_cons_self)
      exact ⟨a, (List.mem_filter.mp ha).1, b, (List.mem_filter.mp hb).1, hne,
        of_decide_eq_true (List.mem_filter.mp ha).2, of_decide_eq_true (List.mem_filter.mp hb).2⟩

theorem erase_eq_self_of_not_mem {α : Type} [DecidableEq α] (l : List α) {x : α} (hx : ¬ x ∈ l) :
    l.erase x = l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have hyx : y ≠ x := fun heq => hx (heq ▸ List.mem_cons_self)
    have hxs : ¬ x ∈ ys := fun hm => hx (List.mem_cons_of_mem _ hm)
    dsimp only [List.erase]
    have hbf : (y == x) = false := by cases h : y == x; rfl; exact absurd (beq_iff_eq.mp h) hyx
    rw [hbf, ih hxs]

theorem filter_erase_comm {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (p : α → Bool) (x : α) : (l.erase x).filter p = (l.filter p).erase x := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
    dsimp only [List.erase, List.filter]
    by_cases hyx : y = x
    · subst hyx
      rw [beq_self_eq_true]
      dsimp only
      cases hpy : p y
      · dsimp only [List.filter]
        exact (erase_eq_self_of_not_mem (ys.filter p) (fun hm => hy (List.mem_filter.mp hm).1)).symm
      · dsimp only [List.filter, List.erase]
        rw [beq_self_eq_true]
    · have hbf : (y == x) = false := by cases h : y == x; rfl; exact absurd (beq_iff_eq.mp h) hyx
      rw [hbf]
      dsimp only [List.filter]
      cases hpy : p y
      · exact ih hys
      · dsimp only [List.erase]
        rw [hbf, ih hys]

theorem filter_erase_len_onLine {P : List (Point K)} (hnd : P.Nodup) {p1 : Point K}
    (hp1 : p1 ∈ P) (l : Line K) :
    (onLine p1 l → ((P.erase p1).filter (fun p => decide (onLine p l))).length + 1 =
      (P.filter (fun p => decide (onLine p l))).length) ∧
    (¬ onLine p1 l → ((P.erase p1).filter (fun p => decide (onLine p l))).length =
      (P.filter (fun p => decide (onLine p l))).length) := by
  rw [filter_erase_comm P hnd (fun p => decide (onLine p l)) p1]
  constructor
  · intro hon
    have hmem : p1 ∈ P.filter (fun p => decide (onLine p l)) :=
      List.mem_filter.mpr ⟨hp1, decide_eq_true hon⟩
    have hpos : 0 < (P.filter (fun p => decide (onLine p l))).length := by
      cases hf : P.filter (fun p => decide (onLine p l)) with
      | nil => rw [hf] at hmem; cases hmem
      | cons _ _ => exact Nat.zero_lt_succ _
    rw [List.length_erase_of_mem hmem]
    omega
  · intro hnot
    have hnm : ¬ p1 ∈ P.filter (fun p => decide (onLine p l)) := fun hm =>
      hnot (of_decide_eq_true (List.mem_filter.mp hm).2)
    rw [erase_eq_self_of_not_mem _ hnm]

theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup) (x : α) :
    ¬ x ∈ l.erase x := by
  induction l with
  | nil => intro h; cases h
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
    dsimp only [List.erase]
    by_cases hyx : y = x
    · subst hyx
      rw [beq_self_eq_true]
      exact hy
    · have hbf : (y == x) = false := by cases h : y == x; rfl; exact absurd (beq_iff_eq.mp h) hyx
      rw [hbf]
      intro hm
      rcases List.mem_cons.mp hm with hxy | hmem
      · exact hyx hxy.symm
      · exact ih hys hmem

theorem ne_of_mem_erase {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) {x a : α}
    (hx : x ∈ l.erase a) : x ≠ a :=
  fun h => by
    rw [h] at hx
    exact not_mem_erase_of_nodup l hnd a hx

theorem length_erase_of_mem_nodup {α : Type} [DecidableEq α] {l : List α} {x : α} (hx : x ∈ l) :
    (l.erase x).length + 1 = l.length := by
  have hpos : 0 < l.length := by cases l with | nil => cases hx | cons _ _ => exact Nat.zero_lt_succ _
  rw [List.length_erase_of_mem hx]
  omega

theorem line_through_ordinary_mem {P : List (Point K)} {L : List (Line K)}
    (hls : IsLinearSpaceList P L) {p1 p2 : Point K} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P)
    (hne : p1 ≠ p2) (hord : ∀ q ∈ P, onLine q (lineThrough p1 p2 hne) → q = p1 ∨ q = p2) :
    ∃ l0 ∈ L, onLine p1 l0 ∧ onLine p2 l0 ∧
      (∀ q ∈ P, onLine q l0 → q = p1 ∨ q = p2) ∧
      (P.filter (fun q => decide (onLine q l0))).length = 2 := by
  obtain ⟨hnd, _, hcov, hdeg2, _⟩ := hls
  obtain ⟨l0, hl0, h01, h02⟩ := hcov p1 hp1 p2 hp2 hne
  have hs := sameLine_of_two_points hne h01 h02
    (onLine_lineThrough_left p1 p2 hne) (onLine_lineThrough_right p1 p2 hne)
  have huniq : ∀ q ∈ P, onLine q l0 → q = p1 ∨ q = p2 := fun q hq hon =>
    hord q hq ((onLine_congr hs q).mp hon)
  have hle2 : (P.filter (fun q => decide (onLine q l0))).length ≤ 2 := by
    have hsub : ∀ q ∈ P.filter (fun q => decide (onLine q l0)), q ∈ [p1, p2] := by
      intro q hq
      rcases huniq q (List.mem_filter.mp hq).1 (of_decide_eq_true (List.mem_filter.mp hq).2) with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    have hnd_flt := filter_nodup_of_mem P hnd (fun q => decide (onLine q l0))
    have h := nodup_sublist_length_le hnd_flt hsub
    dsimp only [List.length] at h
    exact h
  have hge2 := hdeg2 l0 hl0
  exact ⟨l0, hl0, h01, h02, huniq, by omega⟩

theorem choose_line_through {P : List (Point K)} {L : List (Line K)}
    (hls : IsLinearSpaceList P L) {p1 p2 : Point K} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hne : p1 ≠ p2) :
    ∃ l ∈ L, onLine p1 l ∧ onLine p2 l :=
  hls.2.2.1 p1 hp1 p2 hp2 hne

theorem collinear_erase_is_nearPencil {P : List (Point K)} {L : List (Line K)}
    (hls : IsLinearSpaceList P L) {p1 : Point K} (hp1 : p1 ∈ P)
    {l_all : Line K} (hcol : ∀ q ∈ P.erase p1, onLine q l_all) :
    P.length = L.length ∧ IsNearPencilList P L := by
  have hk := three_noncol_points_of_linear_space hls
  obtain ⟨hnd, hpw, hcov, hdeg2, hnc⟩ := id hls
  let P' := P.erase p1
  have hP'_nd : P'.Nodup := nodup_erase_of_nodup P hnd p1
  have hP'_len : P'.length + 1 = P.length := length_erase_of_mem_nodup hp1
  have hP'_ge2 : 2 ≤ P'.length := by omega
  obtain ⟨q1, hq1, q2, hq2, hq12⟩ : ∃ q1 ∈ P', ∃ q2 ∈ P', q1 ≠ q2 := by
    cases hP' : P' with
    | nil => rw [hP'] at hP'_ge2; cases hP'_ge2
    | cons a as =>
      cases as with
      | nil => rw [hP'] at hP'_ge2; dsimp only [List.length] at hP'_ge2; omega
      | cons b _ =>
        have hnd' := hP' ▸ hP'_nd
        exact ⟨a, List.mem_cons_self,
          b, List.mem_cons_of_mem _ List.mem_cons_self,
          fun heq => (List.nodup_cons.mp hnd').1 (heq ▸ List.mem_cons_self)⟩
  have hq1_P : q1 ∈ P := List.mem_of_mem_erase hq1
  have hq2_P : q2 ∈ P := List.mem_of_mem_erase hq2
  obtain ⟨l_base, hl_base, hbq1, hbq2⟩ := hcov q1 hq1_P q2 hq2_P hq12
  have hs_all : sameLine l_base l_all :=
    sameLine_of_two_points hq12 hbq1 hbq2 (hcol q1 hq1) (hcol q2 hq2)
  have hbase_cov : ∀ q ∈ P', onLine q l_base := fun q hq => (onLine_congr hs_all q).mpr (hcol q hq)
  have hp1_not : ¬ onLine p1 l_base := by
    intro hon
    apply hnc
    refine ⟨l_base, fun q hq => ?_⟩
    by_cases hqp : q = p1
    · rw [hqp]; exact hon
    · exact hbase_cov q (mem_erase_of_ne_mem hq hqp)
  have hnp : IsNearPencilList P L := by
    refine ⟨l_base, hl_base, p1, hp1, hp1_not, ?_, ?_⟩
    · intro p hp hne
      exact hbase_cov p (mem_erase_of_ne_mem hp hne)
    · intro l hl hns
      obtain ⟨a, ha, b, hb, hab, hoa, hob⟩ := two_pts_of_filter_ge2 hnd (hdeg2 l hl)
      have hon_p1 : onLine p1 l := by
        by_cases hap : a = p1
        · rw [← hap]; exact hoa
        · by_cases hbp : b = p1
          · rw [← hbp]; exact hob
          · exact absurd (sameLine_of_two_points hab hoa hob
              (hbase_cov a (mem_erase_of_ne_mem ha hap))
              (hbase_cov b (mem_erase_of_ne_mem hb hbp))) hns
      have hex_z : ∃ z ∈ P', onLine z l ∧ z ≠ p1 := by
        by_cases hap : a = p1
        · have hbp : b ≠ p1 := fun h => hab (hap.trans h.symm)
          exact ⟨b, mem_erase_of_ne_mem hb hbp, hob, hbp⟩
        · exact ⟨a, mem_erase_of_ne_mem ha hap, hoa, hap⟩
      obtain ⟨z, hz_P', hzl, hzp1⟩ := hex_z
      refine ⟨hon_p1, z, List.mem_of_mem_erase hz_P', hzp1, hbase_cov z hz_P', hzl, ?_⟩
      intro q hq hql
      by_cases hqp : q = p1
      · exact Or.inl hqp
      · by_cases hqz : q = z
        · exact Or.inr hqz
        · exfalso
          have hqb := hbase_cov q (mem_erase_of_ne_mem hq hqp)
          exact hns (sameLine_of_two_points hqz hql hzl hqb (hbase_cov z hz_P'))
  let L_oth := L.filter (fun l => decide (¬ sameLine l l_base))
  let L_eq := L.filter (fun l => decide (sameLine l l_base))
  have hpart_L := filter_split_length L (fun l => decide (sameLine l l_base))
  have hLeq_1 : L_eq.length = 1 := by
    have hLnd : L.Nodup := nodup_of_pairwise_irrefl (fun x hx => hx (sameLine_refl x)) hpw
    have hLeq_le1 : L_eq.length ≤ 1 := by
      apply nodup_length_le_one_of_all_eq _ (filter_nodup_of_mem L hLnd _)
      intro a ha b hb
      by_cases hab : a = b
      · exact hab
      · exfalso
        have hsa := of_decide_eq_true (List.mem_filter.mp ha).2
        have hsb := of_decide_eq_true (List.mem_filter.mp hb).2
        have hsab := sameLine_trans hsa (sameLine_symm hsb)
        obtain ⟨ia, hia⟩ := exists_fin_of_mem (List.mem_filter.mp ha).1
        obtain ⟨ib, hib⟩ := exists_fin_of_mem (List.mem_filter.mp hb).1
        have hij : ia ≠ ib := fun h => hab (hia.symm.trans (h ▸ hib))
        rcases pairwise_getElem hpw hij with h | h
        · exact h (hia.symm ▸ hib.symm ▸ hsab)
        · exact h (hia.symm ▸ hib.symm ▸ sameLine_symm hsab)
    have hmem : l_base ∈ L_eq := List.mem_filter.mpr ⟨hl_base, decide_eq_true (sameLine_refl l_base)⟩
    have hpos : 0 < L_eq.length := by
      cases hf : L_eq with | nil => rw [hf] at hmem; cases hmem | cons _ _ => exact Nat.zero_lt_succ _
    omega
  have hLoth_add : L_oth.length + 1 = L.length := by
    have hpeq : ∀ l ∈ L, (!decide (sameLine l l_base)) = decide (¬ sameLine l l_base) := by
      intro l _; by_cases h : sameLine l l_base
      · simp [h]
      · simp [h]
    dsimp only [L_oth]
    rw [← filter_eq_of_pred_eq L _ _ hpeq]
    change L_eq.length + (L.filter (fun x => !decide (sameLine x l_base))).length = L.length at hpart_L
    omega
  let fPQ : Point K → Line K := fun q =>
    if h : q ∈ P' then
      Classical.choose (choose_line_through hls hp1 (List.mem_of_mem_erase h)
        (ne_of_mem_erase hnd h).symm)
    else l_base
  have hfPQ_mem : ∀ q ∈ P', fPQ q ∈ L_oth := by
    intro q hq
    have hne : p1 ≠ q := (ne_of_mem_erase hnd hq).symm
    have hch := Classical.choose_spec (choose_line_through hls hp1 (List.mem_of_mem_erase hq) hne)
    have hf_eq : fPQ q = Classical.choose (choose_line_through hls hp1 (List.mem_of_mem_erase hq) hne) := by
      dsimp only [fPQ]; split
      · rfl
      · exact False.elim (‹¬ q ∈ P'› hq)
    rw [hf_eq]
    refine List.mem_filter.mpr ⟨hch.1, decide_eq_true (fun hs => hp1_not ((onLine_congr hs p1).mp hch.2.1))⟩
  have hfPQ_inj : ∀ a ∈ P', ∀ b ∈ P', fPQ a = fPQ b → a = b := by
    intro a ha b hb heq
    by_cases hab : a = b
    · exact hab
    · exfalso
      have hnea : p1 ≠ a := (ne_of_mem_erase hnd ha).symm
      have hneb : p1 ≠ b := (ne_of_mem_erase hnd hb).symm
      have ha_spec := Classical.choose_spec (choose_line_through hls hp1 (List.mem_of_mem_erase ha) hnea)
      have hb_spec := Classical.choose_spec (choose_line_through hls hp1 (List.mem_of_mem_erase hb) hneb)
      have hfa : fPQ a = Classical.choose (choose_line_through hls hp1 (List.mem_of_mem_erase ha) hnea) := by
        dsimp only [fPQ]; split
        · rfl
        · exact False.elim (‹¬ a ∈ P'› ha)
      have hfb : fPQ b = Classical.choose (choose_line_through hls hp1 (List.mem_of_mem_erase hb) hneb) := by
        dsimp only [fPQ]; split
        · rfl
        · exact False.elim (‹¬ b ∈ P'› hb)
      rw [hfa, hfb] at heq
      have hoa : onLine a (Classical.choose (choose_line_through hls hp1 (List.mem_of_mem_erase hb) hneb)) :=
        heq ▸ ha_spec.2.2
      have hns : ¬ sameLine (Classical.choose (choose_line_through hls hp1 (List.mem_of_mem_erase hb) hneb)) l_base :=
        fun hs => hp1_not ((onLine_congr hs p1).mp hb_spec.2.1)
      exact hns (sameLine_of_two_points hab hoa hb_spec.2.2 (hbase_cov a ha) (hbase_cov b hb))
  have hP'_le_Loth : P'.length ≤ L_oth.length := by
    have h := nodup_sublist_length_le (map_nodup_of_inj hP'_nd hfPQ_inj)
      (fun l hl => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl; exact hfPQ_mem q hq)
    rwa [List.length_map] at h
  have hLoth_le_P' : L_oth.length ≤ P'.length := by
    have hLnd : L.Nodup := nodup_of_pairwise_irrefl (fun x hx => hx (sameLine_refl x)) hpw
    have hLoth_nd : L_oth.Nodup := filter_nodup_of_mem L hLnd _
    have hex_pt : ∀ l ∈ L_oth, ∃ q ∈ P', onLine q l := by
      intro l hl
      have hl_L := (List.mem_filter.mp hl).1
      obtain ⟨a, ha, b, hb, hab, hoa, hob⟩ := two_pts_of_filter_ge2 hnd (hdeg2 l hl_L)
      by_cases hap : a = p1
      · have hbp : b ≠ p1 := fun h => hab (hap.trans h.symm)
        exact ⟨b, mem_erase_of_ne_mem hb hbp, hob⟩
      · exact ⟨a, mem_erase_of_ne_mem ha hap, hoa⟩
    let gLP : Line K → Point K := fun l =>
      if h : l ∈ L_oth then Classical.choose (hex_pt l h) else p1
    have hg_mem : ∀ l ∈ L_oth, gLP l ∈ P' := by
      intro l hl
      have hspec := Classical.choose_spec (hex_pt l hl)
      have hg_eq : gLP l = Classical.choose (hex_pt l hl) := by
        dsimp only [gLP]; split
        · rfl
        · exact False.elim (‹¬ l ∈ L_oth› hl)
      rw [hg_eq]; exact hspec.1
    have hg_inj : ∀ a ∈ L_oth, ∀ b ∈ L_oth, gLP a = gLP b → a = b := by
      intro a ha b hb heq
      by_cases hab : a = b
      · exact hab
      · exfalso
        have ha_spec := Classical.choose_spec (hex_pt a ha)
        have hb_spec := Classical.choose_spec (hex_pt b hb)
        have hga : gLP a = Classical.choose (hex_pt a ha) := by
          dsimp only [gLP]; split
          · rfl
          · exact False.elim (‹¬ a ∈ L_oth› ha)
        have hgb : gLP b = Classical.choose (hex_pt b hb) := by
          dsimp only [gLP]; split
          · rfl
          · exact False.elim (‹¬ b ∈ L_oth› hb)
        rw [hga, hgb] at heq
        have ha_L := (List.mem_filter.mp ha).1
        have ha_ns := of_decide_eq_true (List.mem_filter.mp ha).2
        have hb_L := (List.mem_filter.mp hb).1
        have hb_ns := of_decide_eq_true (List.mem_filter.mp hb).2
        have hp1_a : onLine p1 a := by
          obtain ⟨u, hu, v, hv, huv, hua, hva⟩ := two_pts_of_filter_ge2 hnd (hdeg2 a ha_L)
          by_cases hup : u = p1
          · exact hup ▸ hua
          · by_cases hvp : v = p1
            · exact hvp ▸ hva
            · exact absurd (sameLine_of_two_points huv hua hva (hbase_cov u (mem_erase_of_ne_mem hu hup))
                (hbase_cov v (mem_erase_of_ne_mem hv hvp))) ha_ns
        have hp1_b : onLine p1 b := by
          obtain ⟨u, hu, v, hv, huv, hub, hvb⟩ := two_pts_of_filter_ge2 hnd (hdeg2 b hb_L)
          by_cases hup : u = p1
          · exact hup ▸ hub
          · by_cases hvp : v = p1
            · exact hvp ▸ hvb
            · exact absurd (sameLine_of_two_points huv hub hvb (hbase_cov u (mem_erase_of_ne_mem hu hup))
                (hbase_cov v (mem_erase_of_ne_mem hv hvp))) hb_ns
        have hne_pz : p1 ≠ Classical.choose (hex_pt b hb) := (ne_of_mem_erase hnd hb_spec.1).symm
        have hoa_z : onLine (Classical.choose (hex_pt b hb)) a := heq ▸ ha_spec.2
        exact hab (pair_unique_line_in_list hpw ha_L hb_L hne_pz hp1_a hoa_z hp1_b hb_spec.2)
    have h := nodup_sublist_length_le (map_nodup_of_inj hLoth_nd hg_inj)
      (fun q hq => by obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq; exact hg_mem l hl)
    rwa [List.length_map] at h
  exact ⟨by omega, hnp⟩

theorem erase_pt_linear_space {P : List (Point K)} {L : List (Line K)}
    (hls : IsLinearSpaceList P L) {l0 : Line K} (hl0 : l0 ∈ L)
    (hdeg0 : (P.filter (fun q => decide (onLine q l0))).length = 2)
    {p1 : Point K} (hp1 : p1 ∈ P) (h01 : onLine p1 l0)
    (hnc' : ¬ ∃ l : Line K, ∀ q ∈ P.erase p1, onLine q l) :
    let P' := P.erase p1
    let L' := L.filter (fun l => decide (2 ≤ (P'.filter (fun q => decide (onLine q l))).length))
    IsLinearSpaceList P' L' ∧ ¬ l0 ∈ L' ∧ L'.length + 1 ≤ L.length := by
  intro P' L'
  obtain ⟨hnd, hpw, hcov, hdeg2, _⟩ := hls
  have hP'_nd : P'.Nodup := nodup_erase_of_nodup P hnd p1
  have hL'_pw : L'.Pairwise (fun l1 l2 => ¬ sameLine l1 l2) := by
    clear hnc' hl0 hdeg0 h01 hnd hcov hdeg2
    induction L with
    | nil => simp [L']
    | cons x xs ih =>
      dsimp only [L', List.filter]
      by_cases hx : 2 ≤ (P'.filter (fun q => decide (onLine q x))).length
      · rw [decide_eq_true hx]
        obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hpw
        exact List.pairwise_cons.mpr ⟨fun y hy => h1 y (List.mem_filter.mp hy).1, ih h2⟩
      · rw [decide_eq_false hx]
        exact ih (List.pairwise_cons.mp hpw).2
  have hL'_cov : ∀ q1 ∈ P', ∀ q2 ∈ P', q1 ≠ q2 → ∃ l ∈ L', onLine q1 l ∧ onLine q2 l := by
    intro q1 hq1 q2 hq2 hne
    obtain ⟨l, hl, h1, h2⟩ := hcov q1 (List.mem_of_mem_erase hq1) q2 (List.mem_of_mem_erase hq2) hne
    refine ⟨l, List.mem_filter.mpr ⟨hl, decide_eq_true ?_⟩, h1, h2⟩
    have hnd2 : [q1, q2].Nodup :=
      List.nodup_cons.mpr ⟨fun hm => hne (List.mem_singleton.mp hm),
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    have hsub : ∀ x ∈ [q1, q2], x ∈ P'.filter (fun q => decide (onLine q l)) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact List.mem_filter.mpr ⟨hq1, decide_eq_true h1⟩
      · rcases List.mem_singleton.mp hx2 with rfl
        exact List.mem_filter.mpr ⟨hq2, decide_eq_true h2⟩
    have hle := nodup_sublist_length_le hnd2 hsub
    dsimp only [List.length] at hle; exact hle
  have hL'_deg : ∀ l ∈ L', 2 ≤ (P'.filter (fun q => decide (onLine q l))).length := fun l hl =>
    of_decide_eq_true (List.mem_filter.mp hl).2
  have hl0_not : ¬ l0 ∈ L' := by
    intro hm
    have h2 := hL'_deg l0 hm
    have hflt := (filter_erase_len_onLine hnd hp1 l0).1 h01
    change (P'.filter (fun p => decide (onLine p l0))).length + 1 =
      (P.filter (fun p => decide (onLine p l0))).length at hflt
    omega
  have hL'_le : L'.length + 1 ≤ L.length := by
    have hsp := filter_split_length L (fun l => decide (2 ≤ (P'.filter (fun q => decide (onLine q l))).length))
    let B := L.filter (fun l => !decide (2 ≤ (P'.filter (fun q => decide (onLine q l))).length))
    have hl0_B : l0 ∈ B := by
      refine List.mem_filter.mpr ⟨hl0, ?_⟩
      have hflt := (filter_erase_len_onLine hnd hp1 l0).1 h01
      have hlt : ¬ 2 ≤ (P'.filter (fun q => decide (onLine q l0))).length := by
        change (P'.filter (fun p => decide (onLine p l0))).length + 1 =
          (P.filter (fun p => decide (onLine p l0))).length at hflt
        omega
      rw [decide_eq_false hlt]; rfl
    have hB_pos : 0 < B.length := by
      cases hB : B with | nil => rw [hB] at hl0_B; cases hl0_B | cons _ _ => exact Nat.zero_lt_succ _
    change L'.length + B.length = L.length at hsp
    omega
  exact ⟨⟨hP'_nd, hL'_pw, hL'_cov, hL'_deg, hnc'⟩, hl0_not, hL'_le⟩

theorem two_distinct_in_list_ge2 {α : Type} (l : List α) (hnd : l.Nodup) (hle : 2 ≤ l.length) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b := by
  cases l with
  | nil => simp at hle
  | cons x xs =>
    cases xs with
    | nil => simp at hle
    | cons y ys =>
      refine ⟨x, List.mem_cons_self, y, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      exact fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)

theorem three_distinct_in_list_ge3 {α : Type} (l : List α) (hnd : l.Nodup) (hle : 3 ≤ l.length) :
    ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  pairwise_distinct_of_sublist_nodup hnd hle

theorem nearPencil_lift_equality {P : List (Point K)} {L : List (Line K)}
    (hls : IsLinearSpaceList P L) {l0 : Line K} (hl0 : l0 ∈ L)
    {p1 p2 : Point K} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2)
    (h01 : onLine p1 l0) (h02 : onLine p2 l0) (huniq0 : ∀ q ∈ P, onLine q l0 → q = p1 ∨ q = p2)
    (hP'_ge3 : 3 ≤ (P.erase p1).length)
    (hnp' : IsNearPencilList (P.erase p1)
      (L.filter (fun l => decide (2 ≤ ((P.erase p1).filter (fun q => decide (onLine q l))).length))))
    (hL'_eq : (L.filter (fun l => decide (2 ≤ ((P.erase p1).filter (fun q => decide (onLine q l))).length))).length + 1 =
      L.length) :
    IsNearPencilList P L := by
  obtain ⟨hnd, hpw, hcov, hdeg2, _⟩ := hls
  let P' := P.erase p1
  let L' := L.filter (fun l => decide (2 ≤ (P'.filter (fun q => decide (onLine q l))).length))
  have hP'_nd : P'.Nodup := nodup_erase_of_nodup P hnd p1
  have hp2_P' : p2 ∈ P' := mem_erase_of_ne_mem hp2 hp12.symm
  have hp1_not_P' : ¬ p1 ∈ P' := not_mem_erase_of_nodup P hnd p1
  have h_in_L' : ∀ l ∈ L, l ≠ l0 → l ∈ L' := by
    intro l hl hnel
    by_cases hin : l ∈ L'
    · exact hin
    · exfalso
      have hLnd : L.Nodup := nodup_of_pairwise_irrefl (fun x hx => hx (sameLine_refl x)) hpw
      let B := L.filter (fun x => !decide (2 ≤ (P'.filter (fun q => decide (onLine q x))).length))
      have hsp := filter_split_length L (fun x => decide (2 ≤ (P'.filter (fun q => decide (onLine q x))).length))
      have hB_le1 : B.length ≤ 1 := by
        change L'.length + B.length = L.length at hsp
        change L'.length + 1 = L.length at hL'_eq
        omega
      have hl0_B : l0 ∈ B := by
        refine List.mem_filter.mpr ⟨hl0, ?_⟩
        have hflt := (filter_erase_len_onLine hnd hp1 l0).1 h01
        have hle2 : (P.filter (fun q => decide (onLine q l0))).length ≤ 2 := by
          have hsub : ∀ q ∈ P.filter (fun q => decide (onLine q l0)), q ∈ [p1, p2] := by
            intro q hq
            rcases huniq0 q (List.mem_filter.mp hq).1 (of_decide_eq_true (List.mem_filter.mp hq).2) with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self
          have h := nodup_sublist_length_le (filter_nodup_of_mem P hnd _) hsub
          dsimp only [List.length] at h; exact h
        have hlt2 : ¬ 2 ≤ (P'.filter (fun q => decide (onLine q l0))).length := by
          change (P'.filter (fun q => decide (onLine q l0))).length + 1 =
            (P.filter (fun q => decide (onLine q l0))).length at hflt
          omega
        rw [decide_eq_false hlt2]; rfl
      have hl_B : l ∈ B := by
        refine List.mem_filter.mpr ⟨hl, ?_⟩
        by_cases h2 : 2 ≤ (P'.filter (fun q => decide (onLine q l))).length
        · exact absurd (List.mem_filter.mpr ⟨hl, decide_eq_true h2⟩) hin
        · rw [decide_eq_false h2]; rfl
      have hBnd : B.Nodup := filter_nodup_of_mem L hLnd _
      have heq_ll0 : l = l0 := by
        cases hBf : B with
        | nil => rw [hBf] at hl_B; cases hl_B
        | cons b bs =>
          cases bs with
          | nil =>
            rw [hBf] at hl_B hl0_B
            exact (List.mem_singleton.mp hl_B).trans (List.mem_singleton.mp hl0_B).symm
          | cons _ _ => rw [hBf] at hB_le1; dsimp only [List.length] at hB_le1; omega
      exact hnel heq_ll0
  obtain ⟨l_big, hl_big_L', q0, hq0_P', hq0_not, hbig_cov, hbig_oth⟩ := hnp'
  have hl_big_L : l_big ∈ L := (List.mem_filter.mp hl_big_L').1
  have hq0_P : q0 ∈ P := List.mem_of_mem_erase hq0_P'
  have hp1q0 : p1 ≠ q0 := fun heq => hp1_not_P' (heq ▸ hq0_P')
  by_cases hp1_big : onLine p1 l_big
  · have hp2_eq : p2 = q0 := by
      by_cases hne : p2 = q0
      · exact hne
      · exfalso
        have hp2_big := hbig_cov p2 hp2_P' hne
        have heq_l : l0 = l_big := pair_unique_line_in_list hpw hl0 hl_big_L hp12 h01 h02 hp1_big hp2_big
        have hflt := (filter_erase_len_onLine hnd hp1 l0).1 h01
        have hbig2 := of_decide_eq_true (List.mem_filter.mp hl_big_L').2
        have hle2 : (P.filter (fun q => decide (onLine q l0))).length ≤ 2 := by
          have hsub : ∀ q ∈ P.filter (fun q => decide (onLine q l0)), q ∈ [p1, p2] := by
            intro q hq
            rcases huniq0 q (List.mem_filter.mp hq).1 (of_decide_eq_true (List.mem_filter.mp hq).2) with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self
          have h := nodup_sublist_length_le (filter_nodup_of_mem P hnd _) hsub
          dsimp only [List.length] at h; exact h
        rw [← heq_l] at hbig2
        omega
    refine ⟨l_big, hl_big_L, q0, hq0_P, hq0_not, ?_, ?_⟩
    · intro p hp hne
      by_cases hp1_eq : p = p1
      · rw [hp1_eq]; exact hp1_big
      · exact hbig_cov p (mem_erase_of_ne_mem hp hp1_eq) hne
    · intro l hl hns
      by_cases hll0 : l = l0
      · subst hll0
        refine ⟨hp2_eq ▸ h02, p1, hp1, hp1q0, hp1_big, h01, fun q hq hon => ?_⟩
        rcases huniq0 q hq hon with h | h
        · exact Or.inr h
        · exact Or.inl (h.trans hp2_eq)
      · have hl_L' := h_in_L' l hl hll0
        obtain ⟨hq0_l, z, hz_P', hzq0, hzbig, hzl, hzuniq⟩ := hbig_oth l hl_L' hns
        refine ⟨hq0_l, z, List.mem_of_mem_erase hz_P', hzq0, hzbig, hzl, fun q hq hql => ?_⟩
        by_cases hqp1 : q = p1
        · exfalso
          have hp1z : p1 ≠ z := fun h => hp1_not_P' (h ▸ hz_P')
          exact hns (sameLine_of_two_points hp1z (hqp1 ▸ hql) hzl hp1_big hzbig)
        · exact hzuniq q (mem_erase_of_ne_mem hq hqp1) hql
  · -- Case 2: ¬ onLine p1 l_big
    let R := P'.erase q0
    have hR_nd : R.Nodup := nodup_erase_of_nodup P' hP'_nd q0
    have hR_len : R.length + 1 = P'.length := length_erase_of_mem_nodup hq0_P'
    have hP'_ge3' : 3 ≤ P'.length := hP'_ge3
    have hR_ge2 : 2 ≤ R.length := by omega
    have hp2_ne_q0 : p2 ≠ q0 := by
      intro hp2q0
      obtain ⟨y1, hy1_R, y2, hy2_R, hy12⟩ := two_distinct_in_list_ge2 R hR_nd hR_ge2
      have hy1_P' : y1 ∈ P' := List.mem_of_mem_erase hy1_R
      have hy2_P' : y2 ∈ P' := List.mem_of_mem_erase hy2_R
      have hy1_not : ¬ y1 = q0 := ne_of_mem_erase hP'_nd hy1_R
      have hy2_not : ¬ y2 = q0 := ne_of_mem_erase hP'_nd hy2_R
      have hy1_p1 : p1 ≠ y1 := fun h => hp1_not_P' (h ▸ hy1_P')
      have hy2_p1 : p1 ≠ y2 := fun h => hp1_not_P' (h ▸ hy2_P')
      obtain ⟨l1, hl1_L, hl1_p1, hl1_y1⟩ := hcov p1 hp1 y1 (List.mem_of_mem_erase hy1_P') hy1_p1
      obtain ⟨l2, hl2_L, hl2_p1, hl2_y2⟩ := hcov p1 hp1 y2 (List.mem_of_mem_erase hy2_P') hy2_p1
      have hl1_ne0 : l1 ≠ l0 := fun h => by
        rw [h] at hl1_y1
        rcases huniq0 y1 (List.mem_of_mem_erase hy1_P') hl1_y1 with hy1p1 | hy1p2
        · exact hy1_p1 hy1p1.symm
        · exact hy1_not (hy1p2.trans hp2q0)
      have hl2_ne0 : l2 ≠ l0 := fun h => by
        rw [h] at hl2_y2
        rcases huniq0 y2 (List.mem_of_mem_erase hy2_P') hl2_y2 with hy2p1 | hy2p2
        · exact hy2_p1 hy2p1.symm
        · exact hy2_not (hy2p2.trans hp2q0)
      have hl1_L' := h_in_L' l1 hl1_L hl1_ne0
      have hl2_L' := h_in_L' l2 hl2_L hl2_ne0
      have hns1 : ¬ sameLine l1 l_big := fun hs => hp1_big ((onLine_congr hs p1).mp hl1_p1)
      have hns2 : ¬ sameLine l2 l_big := fun hs => hp1_big ((onLine_congr hs p1).mp hl2_p1)
      obtain ⟨hl1_q0, _, _, _, _, _, hz1⟩ := hbig_oth l1 hl1_L' hns1
      obtain ⟨hl2_q0, _⟩ := hbig_oth l2 hl2_L' hns2
      have hl12 : l1 = l2 := pair_unique_line_in_list hpw hl1_L hl2_L hp1q0 hl1_p1 hl1_q0 hl2_p1 hl2_q0
      have hl1_y2 : onLine y2 l1 := hl12 ▸ hl2_y2
      rcases hz1 y1 hy1_P' hl1_y1 with rfl | h1eq
      · exact hy1_not rfl
      · rcases hz1 y2 hy2_P' hl1_y2 with rfl | h2eq
        · exact hy2_not rfl
        · exact hy12 (h1eq.trans h2eq.symm)
    -- Now p2 ≠ q0, so P'.length = 3!
    have hP'_eq3 : P'.length = 3 := by
      by_cases h3 : P'.length = 3
      · exact h3
      · exfalso
        have hR_ge3 : 3 ≤ R.length := by omega
        let S := R.erase p2
        have hp2_R : p2 ∈ R := mem_erase_of_ne_mem hp2_P' hp2_ne_q0
        have hS_nd : S.Nodup := nodup_erase_of_nodup R hR_nd p2
        have hS_len : S.length + 1 = R.length := length_erase_of_mem_nodup hp2_R
        have hS_ge2 : 2 ≤ S.length := by omega
        obtain ⟨y1, hy1_S, y2, hy2_S, hy12⟩ := two_distinct_in_list_ge2 S hS_nd hS_ge2
        have hy1_R : y1 ∈ R := List.mem_of_mem_erase hy1_S
        have hy2_R : y2 ∈ R := List.mem_of_mem_erase hy2_S
        have hy1_P' : y1 ∈ P' := List.mem_of_mem_erase hy1_R
        have hy2_P' : y2 ∈ P' := List.mem_of_mem_erase hy2_R
        have hy1_q0 : y1 ≠ q0 := ne_of_mem_erase hP'_nd hy1_R
        have hy1_p2 : y1 ≠ p2 := ne_of_mem_erase hR_nd hy1_S
        have hy2_p2 : y2 ≠ p2 := ne_of_mem_erase hR_nd hy2_S
        have hy1_p1 : p1 ≠ y1 := fun h => hp1_not_P' (h ▸ hy1_P')
        have hy2_p1 : p1 ≠ y2 := fun h => hp1_not_P' (h ▸ hy2_P')
        obtain ⟨l1, hl1_L, hl1_p1, hl1_y1⟩ := hcov p1 hp1 y1 (List.mem_of_mem_erase hy1_P') hy1_p1
        obtain ⟨l2, hl2_L, hl2_p1, hl2_y2⟩ := hcov p1 hp1 y2 (List.mem_of_mem_erase hy2_P') hy2_p1
        have hl1_ne0 : l1 ≠ l0 := fun h => by
          rw [h] at hl1_y1
          rcases huniq0 y1 (List.mem_of_mem_erase hy1_P') hl1_y1 with hy1p1 | hy1p2
          · exact hy1_p1 hy1p1.symm
          · exact hy1_p2 hy1p2
        have hl2_ne0 : l2 ≠ l0 := fun h => by
          rw [h] at hl2_y2
          rcases huniq0 y2 (List.mem_of_mem_erase hy2_P') hl2_y2 with hy2p1 | hy2p2
          · exact hy2_p1 hy2p1.symm
          · exact hy2_p2 hy2p2
        have hl1_L' := h_in_L' l1 hl1_L hl1_ne0
        have hl2_L' := h_in_L' l2 hl2_L hl2_ne0
        have hns1 : ¬ sameLine l1 l_big := fun hs => hp1_big ((onLine_congr hs p1).mp hl1_p1)
        have hns2 : ¬ sameLine l2 l_big := fun hs => hp1_big ((onLine_congr hs p1).mp hl2_p1)
        obtain ⟨hl1_q0, _, _, _, _, _, hz1⟩ := hbig_oth l1 hl1_L' hns1
        obtain ⟨hl2_q0, _⟩ := hbig_oth l2 hl2_L' hns2
        have hl12 : l1 = l2 := pair_unique_line_in_list hpw hl1_L hl2_L hp1q0 hl1_p1 hl1_q0 hl2_p1 hl2_q0
        have hl1_y2 : onLine y2 l1 := hl12 ▸ hl2_y2
        rcases hz1 y1 hy1_P' hl1_y1 with h1 | h1
        · exact hy1_q0 h1
        · rcases hz1 y2 hy2_P' hl1_y2 with h2 | h2
          · exact absurd h2 (ne_of_mem_erase hP'_nd hy2_R)
          · exact hy12 (h1.trans h2.symm)
    let S := R.erase p2
    have hp2_R : p2 ∈ R := mem_erase_of_ne_mem hp2_P' hp2_ne_q0
    have hS_len : S.length + 1 = R.length := length_erase_of_mem_nodup hp2_R
    have hS_pos : 0 < S.length := by omega
    obtain ⟨y, hy_S⟩ : ∃ y, y ∈ S := by
      cases hSf : S with | nil => rw [hSf] at hS_pos; cases hS_pos | cons y _ => exact ⟨y, List.mem_cons_self⟩
    have hy_R : y ∈ R := List.mem_of_mem_erase hy_S
    have hy_P' : y ∈ P' := List.mem_of_mem_erase hy_R
    have hy_P : y ∈ P := List.mem_of_mem_erase hy_P'
    have hy_q0 : y ≠ q0 := ne_of_mem_erase hP'_nd hy_R
    have hy_p2 : y ≠ p2 := ne_of_mem_erase hR_nd hy_S
    have hy_p1 : p1 ≠ y := fun h => hp1_not_P' (h ▸ hy_P')
    obtain ⟨ly, hly_L, hly_p1, hly_y⟩ := hcov p1 hp1 y hy_P hy_p1
    have hly_ne0 : ly ≠ l0 := fun h => by
      rw [h] at hly_y
      rcases huniq0 y hy_P hly_y with hyp1 | hyp2
      · exact hy_p1 hyp1.symm
      · exact hy_p2 hyp2
    have hly_L' := h_in_L' ly hly_L hly_ne0
    have hns_y : ¬ sameLine ly l_big := fun hs => hp1_big ((onLine_congr hs p1).mp hly_p1)
    obtain ⟨hly_q0, _, _, _, _, _, hy_uniq⟩ := hbig_oth ly hly_L' hns_y
    have hp2_not_ly : ¬ onLine p2 ly := fun hon => by
      rcases hy_uniq p2 hp2_P' hon with h | h
      · exact hp2_ne_q0 h
      · rcases hy_uniq y hy_P' hly_y with hyq | hyz
        · exact hy_q0 hyq
        · exact hy_p2 (hyz.trans h.symm)
    have hcov_ly : ∀ p ∈ P, p ≠ p2 → onLine p ly := by
      intro p hp hne_p2
      by_cases hp_1 : p = p1
      · rw [hp_1]; exact hly_p1
      · have hp_P' : p ∈ P' := mem_erase_of_ne_mem hp hp_1
        have hfour : p = q0 ∨ p = p2 ∨ p = y := by
          by_cases h1 : p = q0
          · exact Or.inl h1
          · by_cases h2 : p = p2
            · exact Or.inr (Or.inl h2)
            · by_cases h3 : p = y
              · exact Or.inr (Or.inr h3)
              · exfalso
                have hnd4 : [q0, p2, y, p].Nodup := by
                  refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
                    List.nodup_cons.mpr ⟨fun hm => h3 (List.mem_singleton.mp hm).symm,
                      List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩⟩
                  · rcases List.mem_cons.mp hm with h | hm'
                    · exact hp2_ne_q0 h.symm
                    · rcases List.mem_cons.mp hm' with h | hm''
                      · exact hy_q0 h.symm
                      · exact h1 (List.mem_singleton.mp hm'').symm
                  · rcases List.mem_cons.mp hm with h | hm'
                    · exact hy_p2 h.symm
                    · exact h2 (List.mem_singleton.mp hm').symm
                have hsub4 : ∀ z ∈ [q0, p2, y, p], z ∈ P' := by
                  intro z hz
                  rcases List.mem_cons.mp hz with rfl | hz1; exact hq0_P'
                  rcases List.mem_cons.mp hz1 with rfl | hz2; exact hp2_P'
                  rcases List.mem_cons.mp hz2 with rfl | hz3; exact hy_P'
                  rcases List.mem_singleton.mp hz3 with rfl; exact hp_P'
                have hle4 := nodup_sublist_length_le hnd4 hsub4
                dsimp only [List.length] at hle4
                omega
        rcases hfour with rfl | h2 | rfl
        · exact hly_q0
        · exact absurd h2 hne_p2
        · exact hly_y
    refine ⟨ly, hly_L, p2, hp2, hp2_not_ly, hcov_ly, ?_⟩
    intro l hl hns_l
    obtain ⟨a, ha, b, hb, hab, hoa, hob⟩ := two_pts_of_filter_ge2 hnd (hdeg2 l hl)
    have hon_p2 : onLine p2 l := by
      by_cases hap : a = p2
      · rw [← hap]; exact hoa
      · by_cases hbp : b = p2
        · rw [← hbp]; exact hob
        · exact absurd (sameLine_of_two_points hab hoa hob (hcov_ly a ha hap) (hcov_ly b hb hbp)) hns_l
    have hex_z : ∃ z ∈ P, z ≠ p2 ∧ onLine z ly ∧ onLine z l := by
      by_cases hap : a = p2
      · have hbp : b ≠ p2 := fun h => hab (hap.trans h.symm)
        exact ⟨b, hb, hbp, hcov_ly b hb hbp, hob⟩
      · exact ⟨a, ha, hap, hcov_ly a ha hap, hoa⟩
    obtain ⟨z, hz_P, hzp2, hzly, hzl⟩ := hex_z
    refine ⟨hon_p2, z, hz_P, hzp2, hzly, hzl, ?_⟩
    intro q hq hql
    by_cases hqp2 : q = p2
    · exact Or.inl hqp2
    · by_cases hqz : q = z
      · exact Or.inr hqz
      · exact absurd (sameLine_of_two_points hqz hql hzl (hcov_ly q hq hqp2) hzly) hns_l

/-- Strong-induction de Bruijn–Erdős Theorem & near-pencil equality characterization on lists. -/
theorem debruijn_erdos_list :
    ∀ k : Nat, ∀ P : List (Point K), ∀ L : List (Line K),
      P.length = k → IsLinearSpaceList P L →
      P.length ≤ L.length ∧ (L.length = P.length → IsNearPencilList P L) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro P L hlen hls
    have hk := three_noncol_points_of_linear_space hls
    obtain ⟨hnd, hpw, hcov, hdeg2, hnc⟩ := id hls
    obtain ⟨p1, hp1, p2, hp2, hp12, hord⟩ := sylvester_gallai_ordered_field P hnd hnc
    obtain ⟨l0, hl0, h01, h02, huniq0, hdeg0⟩ := line_through_ordinary_mem hls hp1 hp2 hp12 hord
    by_cases hcol' : ∃ l_all : Line K, ∀ q ∈ P.erase p1, onLine q l_all
    · obtain ⟨l_all, hcol⟩ := hcol'
      have ⟨heq, hnp⟩ := collinear_erase_is_nearPencil hls hp1 hcol
      exact ⟨by omega, fun _ => hnp⟩
    · obtain ⟨hls', _, hL'_le⟩ := erase_pt_linear_space hls hl0 hdeg0 hp1 h01 hcol'
      let P' := P.erase p1
      let L' := L.filter (fun l => decide (2 ≤ (P'.filter (fun q => decide (onLine q l))).length))
      have hP'_len : P'.length + 1 = P.length := length_erase_of_mem_nodup hp1
      have hL'_le' : L'.length + 1 ≤ L.length := hL'_le
      have hlt_k : P'.length < k := by omega
      have hih := ih P'.length hlt_k P' L' rfl hls'
      refine ⟨by omega, fun heq => ?_⟩
      have hL'_eq : L'.length + 1 = L.length := by omega
      have hL'_eq_P' : L'.length = P'.length := by omega
      have hP'_ge3 : 3 ≤ P'.length := three_noncol_points_of_linear_space hls'
      exact nearPencil_lift_equality hls hl0 hp1 hp2 hp12 h01 h02 huniq0 hP'_ge3 (hih.2 hL'_eq_P') hL'_eq

theorem arrangement_isLinearSpaceList (A : Arrangement K) (hk : 3 ≤ A.points.length)
    (hls : IsLinearSpace A) : IsLinearSpaceList A.points A.lines := by
  refine ⟨A.points_nodup, A.lines_distinct, hls.1, ?_, ?_⟩
  · intro l hl
    obtain ⟨p1, hp1, p2, hp2, hp12, h1, h2⟩ := hls.2 l hl
    have hnd2 : [p1, p2].Nodup :=
      List.nodup_cons.mpr ⟨fun hm => hp12 (List.mem_singleton.mp hm),
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    have hsub : ∀ q ∈ [p1, p2], q ∈ A.points.filter (fun p => decide (onLine p l)) := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq2
      · exact List.mem_filter.mpr ⟨hp1, decide_eq_true h1⟩
      · rcases List.mem_singleton.mp hq2 with rfl
        exact List.mem_filter.mpr ⟨hp2, decide_eq_true h2⟩
    have h := nodup_sublist_length_le hnd2 hsub
    dsimp only [List.length] at h; exact h
  · intro ⟨l_all, hcov_all⟩
    have hp0 : A.points ≠ [] := by
      intro heq; rw [heq] at hk; cases hk
    obtain ⟨p0, hp0_mem⟩ := List.exists_mem_of_ne_nil _ hp0
    obtain ⟨l1, hl1, l2, hl2, hns12, _, _⟩ := A.rule1 p0 hp0_mem
    obtain ⟨a1, ha1, b1, hb1, hab1, h1a, h1b⟩ := hls.2 l1 hl1
    obtain ⟨a2, ha2, b2, hb2, hab2, h2a, h2b⟩ := hls.2 l2 hl2
    have hs1 := sameLine_of_two_points hab1 h1a h1b (hcov_all a1 ha1) (hcov_all b1 hb1)
    have hs2 := sameLine_of_two_points hab2 h2a h2b (hcov_all a2 ha2) (hcov_all b2 hb2)
    exact hns12 (sameLine_trans hs1 (sameLine_symm hs2))

/-- **de Bruijn–Erdős Theorem (1948) over any LinearOrderedField**:
    Any arrangement `(P, L)` that forms a linear space with `|P| ≥ 3` satisfies `|P| ≤ |L|`. -/
theorem debruijn_erdos_ordered_field (A : Arrangement K) (hk : 3 ≤ A.points.length)
    (hls : IsLinearSpace A) : A.points.length ≤ A.lines.length :=
  (debruijn_erdos_list A.points.length A.points A.lines rfl (arrangement_isLinearSpaceList A hk hls)).1

/-- **de Bruijn–Erdős Equality Case**:
    If `|P| ≥ 3`, `IsLinearSpace A`, and `|L| = |P|`, then `A` is a near-pencil. -/
theorem debruijn_erdos_equality_ordered_field (A : Arrangement K) (hk : 3 ≤ A.points.length)
    (hls : IsLinearSpace A) (heq : A.lines.length = A.points.length) : IsNearPencil A :=
  (debruijn_erdos_list A.points.length A.points A.lines rfl (arrangement_isLinearSpaceList A hk hls)).2 heq

/-! ### Section 7c: Complete Quadrilateral Non-Parallel Diagonals & Haridis Classification -/

theorem mem_of_sublist_nodup_eq_len {α : Type} {s l : List α} (hnd : s.Nodup)
    (hsub : ∀ x ∈ s, x ∈ l) (hlen : s.length = l.length) : ∀ x ∈ l, x ∈ s := by
  intro x hx
  classical
  by_cases hsx : x ∈ s
  · exact hsx
  · exfalso
    have hnd' : (x :: s).Nodup := List.nodup_cons.mpr ⟨hsx, hnd⟩
    have hsub' : ∀ y ∈ x :: s, y ∈ l := fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hys
      · exact hx
      · exact hsub y hys
    have hle := nodup_sublist_length_le hnd' hsub'
    dsimp only [List.length] at hle
    omega

theorem parallel_exists_scalar {K : Type} [CommField K] {l1 l2 : Line K}
    (hp : parallel l1 l2) : ∃ t : K, t ≠ 𝟘 ∧ l2.a = t *ₖ l1.a ∧ l2.b = t *ₖ l1.b := by
  dsimp [parallel] at hp
  rcases l1.nonzero with ha1 | hb1
  · have ha2 : l2.a ≠ 𝟘 := by
      intro haz
      rw [haz, zero_mul] at hp
      rcases mul_eq_zero.mp hp with ha1z | hb2z
      · exact ha1 ha1z
      · exact l2.nonzero.elim (· haz) (· hb2z)
    refine ⟨l2.a /ₖ l1.a, div_ne_zero ha2 ha1, (div_mul_cancel ha1).symm, ?_⟩
    calc l2.b
        = (l1.a *ₖ l2.b) /ₖ l1.a := by rw [CommField.mul_comm, fdiv, CommField.mul_assoc, mul_inv_cancel ha1, mul_one]
      _ = (l2.a *ₖ l1.b) /ₖ l1.a := by rw [hp]
      _ = (l2.a /ₖ l1.a) *ₖ l1.b := by rw [fdiv, fdiv]; ac_rfl
  · have hb2 : l2.b ≠ 𝟘 := by
      intro hbz
      rw [hbz, mul_zero] at hp
      rcases mul_eq_zero.mp hp.symm with ha2z | hb1z
      · exact l2.nonzero.elim (· ha2z) (· hbz)
      · exact hb1 hb1z
    refine ⟨l2.b /ₖ l1.b, div_ne_zero hb2 hb1, ?_, (div_mul_cancel hb1).symm⟩
    calc l2.a
        = (l2.a *ₖ l1.b) /ₖ l1.b := by rw [fdiv, CommField.mul_assoc, mul_inv_cancel hb1, mul_one]
      _ = (l1.a *ₖ l2.b) /ₖ l1.b := by rw [hp]
      _ = (l2.b /ₖ l1.b) *ₖ l1.a := by rw [fdiv, fdiv]; ac_rfl

theorem fg_basis_identity (d1 l : Line K) (p : Point K) :
    (l.a *ₖ d1.a +ₖ l.b *ₖ d1.b) *ₖ (d1.a *ₖ p.1 +ₖ d1.b *ₖ p.2) -ₖ
      (l.a *ₖ d1.b -ₖ l.b *ₖ d1.a) *ₖ ((negₖ d1.b) *ₖ p.1 +ₖ d1.a *ₖ p.2) =
    lineDenom d1 *ₖ (l.a *ₖ p.1 +ₖ l.b *ₖ p.2) := by
  dsimp only [lineDenom]
  simp only [fsub, right_distrib, CommField.left_distrib, neg_mul, mul_neg, neg_add, neg_neg]
  have t1 : (l.a *ₖ d1.a) *ₖ (d1.a *ₖ p.1) = (d1.a *ₖ d1.a) *ₖ (l.a *ₖ p.1) := by ac_rfl
  have t2 : (l.b *ₖ d1.b) *ₖ (d1.b *ₖ p.2) = (d1.b *ₖ d1.b) *ₖ (l.b *ₖ p.2) := by ac_rfl
  have t3 : (l.a *ₖ d1.b) *ₖ (d1.b *ₖ p.1) = (d1.b *ₖ d1.b) *ₖ (l.a *ₖ p.1) := by ac_rfl
  have t4 : (l.b *ₖ d1.a) *ₖ (d1.a *ₖ p.2) = (d1.a *ₖ d1.a) *ₖ (l.b *ₖ p.2) := by ac_rfl
  have c1 : (l.b *ₖ d1.b) *ₖ (d1.a *ₖ p.1) = l.b *ₖ d1.a *ₖ d1.b *ₖ p.1 := by ac_rfl
  have c1' : (l.b *ₖ d1.a) *ₖ (d1.b *ₖ p.1) = l.b *ₖ d1.a *ₖ d1.b *ₖ p.1 := by ac_rfl
  have c2 : (l.a *ₖ d1.a) *ₖ (d1.b *ₖ p.2) = l.a *ₖ d1.a *ₖ d1.b *ₖ p.2 := by ac_rfl
  have c2' : (l.a *ₖ d1.b) *ₖ (d1.a *ₖ p.2) = l.a *ₖ d1.a *ₖ d1.b *ₖ p.2 := by ac_rfl
  rw [t1, t2, t3, t4, c1, c1', c2, c2']
  let U1 := (d1.a *ₖ d1.a) *ₖ (l.a *ₖ p.1)
  let U2 := (d1.b *ₖ d1.b) *ₖ (l.a *ₖ p.1)
  let V1 := (d1.a *ₖ d1.a) *ₖ (l.b *ₖ p.2)
  let V2 := (d1.b *ₖ d1.b) *ₖ (l.b *ₖ p.2)
  let W1 := l.a *ₖ d1.a *ₖ d1.b *ₖ p.2
  let W2 := l.b *ₖ d1.a *ₖ d1.b *ₖ p.1
  calc ((U1 +ₖ W2) +ₖ (W1 +ₖ V2)) +ₖ ((U2 +ₖ negₖ W2) +ₖ (negₖ W1 +ₖ V1))
      = ((U1 +ₖ U2) +ₖ (V1 +ₖ V2)) +ₖ ((W1 +ₖ negₖ W1) +ₖ (W2 +ₖ negₖ W2)) := by ac_rfl
    _ = ((U1 +ₖ U2) +ₖ (V1 +ₖ V2)) +ₖ (𝟘 +ₖ 𝟘) := by rw [add_neg_cancel, add_neg_cancel]
    _ = U1 +ₖ U2 +ₖ (V1 +ₖ V2) := by rw [add_zero, add_zero]

theorem fg_inv_y (d1 : Line K) (r : Point K) :
    d1.b *ₖ (d1.a *ₖ r.1 +ₖ d1.b *ₖ r.2) +ₖ d1.a *ₖ ((negₖ d1.b) *ₖ r.1 +ₖ d1.a *ₖ r.2) =
    lineDenom d1 *ₖ r.2 := by
  have h := fg_basis_identity d1 ⟨𝟘, 𝟙, 𝟘, Or.inr one_ne_zero⟩ r
  dsimp only at h
  rw [zero_mul, one_mul, zero_add, zero_mul, one_mul, zero_sub,
      fsub, neg_mul, neg_neg, zero_mul, zero_add, one_mul] at h
  exact h

theorem fg_inv_x (d1 : Line K) (r : Point K) :
    d1.a *ₖ (d1.a *ₖ r.1 +ₖ d1.b *ₖ r.2) -ₖ d1.b *ₖ ((negₖ d1.b) *ₖ r.1 +ₖ d1.a *ₖ r.2) =
    lineDenom d1 *ₖ r.1 := by
  have h := fg_basis_identity d1 ⟨𝟙, 𝟘, 𝟘, Or.inl one_ne_zero⟩ r
  dsimp only at h
  rw [one_mul, zero_mul, add_zero, one_mul, zero_mul, sub_zero, one_mul, zero_mul, add_zero] at h
  exact h

theorem fg_point_eq_of_eq (d1 : Line K) {p q : Point K}
    (hf : d1.a *ₖ p.1 +ₖ d1.b *ₖ p.2 = d1.a *ₖ q.1 +ₖ d1.b *ₖ q.2)
    (hg : (negₖ d1.b) *ₖ p.1 +ₖ d1.a *ₖ p.2 = (negₖ d1.b) *ₖ q.1 +ₖ d1.a *ₖ q.2) :
    p = q := by
  have hD : lineDenom d1 ≠ 𝟘 := (ne_of_lt (lineDenom_pos d1)).symm
  have hx : lineDenom d1 *ₖ p.1 = lineDenom d1 *ₖ q.1 := by
    rw [← fg_inv_x d1 p, ← fg_inv_x d1 q, hf, hg]
  have hy : lineDenom d1 *ₖ p.2 = lineDenom d1 *ₖ q.2 := by
    rw [← fg_inv_y d1 p, ← fg_inv_y d1 q, hf, hg]
  have hp1 : p.1 = q.1 := by
    have h := congrArg (CommField.inv (lineDenom d1) *ₖ ·) hx
    rwa [← CommField.mul_assoc, inv_mul_cancel hD, one_mul,
        ← CommField.mul_assoc, inv_mul_cancel hD, one_mul] at h
  have hp2 : p.2 = q.2 := by
    have h := congrArg (CommField.inv (lineDenom d1) *ₖ ·) hy
    rwa [← CommField.mul_assoc, inv_mul_cancel hD, one_mul,
        ← CommField.mul_assoc, inv_mul_cancel hD, one_mul] at h
  cases p; cases q
  dsimp only at hp1 hp2
  rw [hp1, hp2]

theorem fg_collinear_det (d1 l : Line K) {p q r : Point K}
    (hp : onLine p l) (hq : onLine q l) (hr : onLine r l) :
    let f : Point K → K := fun x => d1.a *ₖ x.1 +ₖ d1.b *ₖ x.2
    let g : Point K → K := fun x => (negₖ d1.b) *ₖ x.1 +ₖ d1.a *ₖ x.2
    (f r -ₖ f p) *ₖ (g q -ₖ g p) = (g r -ₖ g p) *ₖ (f q -ₖ f p) := by
  intro f g
  let Al := l.a *ₖ d1.a +ₖ l.b *ₖ d1.b
  let Bl := l.a *ₖ d1.b -ₖ l.b *ₖ d1.a
  have h_id : ∀ x : Point K, onLine x l → Al *ₖ f x -ₖ Bl *ₖ g x = lineDenom d1 *ₖ l.c := by
    intro x hx
    dsimp [onLine] at hx
    rw [← hx]
    exact fg_basis_identity d1 l x
  have hq_diff : Al *ₖ (f q -ₖ f p) -ₖ Bl *ₖ (g q -ₖ g p) = 𝟘 := by
    have h1 := h_id q hq
    have h2 := h_id p hp
    calc Al *ₖ (f q -ₖ f p) -ₖ Bl *ₖ (g q -ₖ g p)
        = (Al *ₖ f q -ₖ Bl *ₖ g q) -ₖ (Al *ₖ f p -ₖ Bl *ₖ g p) := by
            rw [mul_sub, mul_sub]
            dsimp only [fsub]
            rw [neg_add, neg_add, neg_neg]
            ac_rfl
      _ = lineDenom d1 *ₖ l.c -ₖ lineDenom d1 *ₖ l.c := by rw [h1, h2]
      _ = 𝟘 := sub_self _
  have hr_diff : Al *ₖ (f r -ₖ f p) -ₖ Bl *ₖ (g r -ₖ g p) = 𝟘 := by
    have h1 := h_id r hr
    have h2 := h_id p hp
    calc Al *ₖ (f r -ₖ f p) -ₖ Bl *ₖ (g r -ₖ g p)
        = (Al *ₖ f r -ₖ Bl *ₖ g r) -ₖ (Al *ₖ f p -ₖ Bl *ₖ g p) := by
            rw [mul_sub, mul_sub]
            dsimp only [fsub]
            rw [neg_add, neg_add, neg_neg]
            ac_rfl
      _ = lineDenom d1 *ₖ l.c -ₖ lineDenom d1 *ₖ l.c := by rw [h1, h2]
      _ = 𝟘 := sub_self _
  have hsum_pos : 𝟘 <ₖ (Bl *ₖ Bl +ₖ Al *ₖ Al) := by
    rw [square_orthog_id l.a l.b d1.a d1.b]
    exact mul_pos (lineDenom_pos l) (lineDenom_pos d1)
  have hnz : Al ≠ 𝟘 ∨ Bl ≠ 𝟘 := by
    by_cases hA : Al = 𝟘
    · by_cases hB : Bl = 𝟘
      · rw [hA, hB, mul_zero, add_zero] at hsum_pos
        exact absurd rfl (ne_of_lt hsum_pos)
      · exact Or.inr hB
    · exact Or.inl hA
  rcases hnz with hA | hB
  · have hqA : Al *ₖ (f q -ₖ f p) = Bl *ₖ (g q -ₖ g p) := (sub_eq_zero_iff).mp hq_diff
    have hrA : Al *ₖ (f r -ₖ f p) = Bl *ₖ (g r -ₖ g p) := (sub_eq_zero_iff).mp hr_diff
    have hmul : Al *ₖ ((f r -ₖ f p) *ₖ (g q -ₖ g p)) = Al *ₖ ((g r -ₖ g p) *ₖ (f q -ₖ f p)) := by
      calc Al *ₖ ((f r -ₖ f p) *ₖ (g q -ₖ g p))
          = (Al *ₖ (f r -ₖ f p)) *ₖ (g q -ₖ g p) := by ac_rfl
        _ = (Bl *ₖ (g r -ₖ g p)) *ₖ (g q -ₖ g p) := by rw [hrA]
        _ = (g r -ₖ g p) *ₖ (Bl *ₖ (g q -ₖ g p)) := by ac_rfl
        _ = (g r -ₖ g p) *ₖ (Al *ₖ (f q -ₖ f p)) := by rw [hqA]
        _ = Al *ₖ ((g r -ₖ g p) *ₖ (f q -ₖ f p)) := by ac_rfl
    have hinv := congrArg (CommField.inv Al *ₖ ·) hmul
    rwa [← CommField.mul_assoc, inv_mul_cancel hA, one_mul,
        ← CommField.mul_assoc, inv_mul_cancel hA, one_mul] at hinv
  · have hqB : Bl *ₖ (g q -ₖ g p) = Al *ₖ (f q -ₖ f p) := ((sub_eq_zero_iff).mp hq_diff).symm
    have hrB : Bl *ₖ (g r -ₖ g p) = Al *ₖ (f r -ₖ f p) := ((sub_eq_zero_iff).mp hr_diff).symm
    have hmul : Bl *ₖ ((f r -ₖ f p) *ₖ (g q -ₖ g p)) = Bl *ₖ ((g r -ₖ g p) *ₖ (f q -ₖ f p)) := by
      calc Bl *ₖ ((f r -ₖ f p) *ₖ (g q -ₖ g p))
          = (f r -ₖ f p) *ₖ (Bl *ₖ (g q -ₖ g p)) := by ac_rfl
        _ = (f r -ₖ f p) *ₖ (Al *ₖ (f q -ₖ f p)) := by rw [hqB]
        _ = (Al *ₖ (f r -ₖ f p)) *ₖ (f q -ₖ f p) := by ac_rfl
        _ = (Bl *ₖ (g r -ₖ g p)) *ₖ (f q -ₖ f p) := by rw [hrB]
        _ = Bl *ₖ ((g r -ₖ g p) *ₖ (f q -ₖ f p)) := by ac_rfl
    have hinv := congrArg (CommField.inv Bl *ₖ ·) hmul
    rwa [← CommField.mul_assoc, inv_mul_cancel hB, one_mul,
        ← CommField.mul_assoc, inv_mul_cancel hB, one_mul] at hinv

/-- **Complete Quadrilateral Diagonals Theorem (ordered fields, `char ≠ 2`)**:
    In a complete quadrilateral with opposite-vertex diagonal pairs `(p1, p2) ∈ d1`,
    `(p3, p4) ∈ d2`, `(p5, p6) ∈ d3` and side lines `m1 = {p1, p3, p5}`, `m2 = {p1, p4, p6}`,
    `m3 = {p2, p3, p6}`, `m4 = {p2, p4, p5}`, if `p3 ≠ p4` and `¬ onLine p5 d1`, then the three
    diagonals `d1, d2, d3` cannot all be parallel. -/
theorem quadrilateral_diagonals_not_all_parallel
    {p1 p2 p3 p4 p5 p6 : Point K} {d1 d2 d3 m1 m2 m3 m4 : Line K}
    (hp34 : p3 ≠ p4)
    (hd1_1 : onLine p1 d1) (hd1_2 : onLine p2 d1)
    (hd2_3 : onLine p3 d2) (hd2_4 : onLine p4 d2)
    (hd3_5 : onLine p5 d3) (hd3_6 : onLine p6 d3)
    (hnp5 : ¬ onLine p5 d1)
    (hm1 : onLine p1 m1 ∧ onLine p3 m1 ∧ onLine p5 m1)
    (hm2 : onLine p1 m2 ∧ onLine p4 m2 ∧ onLine p6 m2)
    (hm3 : onLine p2 m3 ∧ onLine p3 m3 ∧ onLine p6 m3)
    (hm4 : onLine p2 m4 ∧ onLine p4 m4 ∧ onLine p5 m4)
    (hp12 : parallel d1 d2) (hp13 : parallel d1 d3) : False := by
  let f : Point K → K := fun x => d1.a *ₖ x.1 +ₖ d1.b *ₖ x.2
  let g : Point K → K := fun x => (negₖ d1.b) *ₖ x.1 +ₖ d1.a *ₖ x.2
  have hf1 : f p1 = d1.c := hd1_1
  have hf2 : f p2 = d1.c := hd1_2
  obtain ⟨t2, ht2, ha2, hb2⟩ := parallel_exists_scalar hp12
  obtain ⟨t3, ht3, ha3, hb3⟩ := parallel_exists_scalar hp13
  let c1 : K := d1.c
  let c2 : K := d2.c /ₖ t2
  let c3 : K := d3.c /ₖ t3
  have hf_scaled : ∀ (t : K) (l : Line K) (p : Point K),
      t ≠ 𝟘 → l.a = t *ₖ d1.a → l.b = t *ₖ d1.b → onLine p l → f p = l.c /ₖ t := by
    intro t l p ht ha hb hon
    dsimp [onLine] at hon
    rw [ha, hb, CommField.mul_assoc, CommField.mul_assoc, ← CommField.left_distrib] at hon
    have hmul : f p *ₖ t = l.c := by rw [CommField.mul_comm]; exact hon
    exact eq_div_of_mul_eq ht hmul
  have hf3 : f p3 = c2 := hf_scaled t2 d2 p3 ht2 ha2 hb2 hd2_3
  have hf4 : f p4 = c2 := hf_scaled t2 d2 p4 ht2 ha2 hb2 hd2_4
  have hf5 : f p5 = c3 := hf_scaled t3 d3 p5 ht3 ha3 hb3 hd3_5
  have hf6 : f p6 = c3 := hf_scaled t3 d3 p6 ht3 ha3 hb3 hd3_6
  have hc31 : c3 -ₖ c1 ≠ 𝟘 := by
    intro hzero
    have heq := (sub_eq_zero_iff).mp hzero
    apply hnp5
    change f p5 = c1
    rw [hf5, heq]
  have h_eq1 := fg_collinear_det d1 m1 hm1.1 hm1.2.1 hm1.2.2
  have h_eq2 := fg_collinear_det d1 m4 hm4.1 hm4.2.1 hm4.2.2
  have h_eq3 := fg_collinear_det d1 m2 hm2.1 hm2.2.1 hm2.2.2
  have h_eq4 := fg_collinear_det d1 m3 hm3.1 hm3.2.1 hm3.2.2
  change (f p5 -ₖ f p1) *ₖ (g p3 -ₖ g p1) = (g p5 -ₖ g p1) *ₖ (f p3 -ₖ f p1) at h_eq1
  change (f p5 -ₖ f p2) *ₖ (g p4 -ₖ g p2) = (g p5 -ₖ g p2) *ₖ (f p4 -ₖ f p2) at h_eq2
  change (f p6 -ₖ f p1) *ₖ (g p4 -ₖ g p1) = (g p6 -ₖ g p1) *ₖ (f p4 -ₖ f p1) at h_eq3
  change (f p6 -ₖ f p2) *ₖ (g p3 -ₖ g p2) = (g p6 -ₖ g p2) *ₖ (f p3 -ₖ f p2) at h_eq4
  rw [hf5, hf1, hf3] at h_eq1
  rw [hf5, hf2, hf4] at h_eq2
  rw [hf6, hf1, hf4] at h_eq3
  rw [hf6, hf2, hf3] at h_eq4
  have h_sub_rhs : ∀ w u1 u2 : K, (w -ₖ u1) -ₖ (w -ₖ u2) = u2 -ₖ u1 := by
    intro w u1 u2
    dsimp only [fsub]
    rw [neg_add, neg_neg]
    calc (w +ₖ negₖ u1) +ₖ (negₖ w +ₖ u2)
        = (u2 +ₖ negₖ u1) +ₖ (w +ₖ negₖ w) := by ac_rfl
      _ = u2 +ₖ negₖ u1 := by rw [add_neg_cancel, add_zero]
  have h12 : (c3 -ₖ c1) *ₖ ((g p3 -ₖ g p1) -ₖ (g p4 -ₖ g p2)) = (g p2 -ₖ g p1) *ₖ (c2 -ₖ c1) := by
    rw [mul_sub, h_eq1, h_eq2, ← sub_mul, h_sub_rhs (g p5) (g p1) (g p2)]
  have h34 : (c3 -ₖ c1) *ₖ ((g p4 -ₖ g p1) -ₖ (g p3 -ₖ g p2)) = (g p2 -ₖ g p1) *ₖ (c2 -ₖ c1) := by
    rw [mul_sub, h_eq3, h_eq4, ← sub_mul, h_sub_rhs (g p6) (g p1) (g p2)]
  have h_cancel_c : (c3 -ₖ c1) *ₖ ((g p3 -ₖ g p1) -ₖ (g p4 -ₖ g p2)) =
      (c3 -ₖ c1) *ₖ ((g p4 -ₖ g p1) -ₖ (g p3 -ₖ g p2)) := h12.trans h34.symm
  have h_diff_eq : (g p3 -ₖ g p1) -ₖ (g p4 -ₖ g p2) = (g p4 -ₖ g p1) -ₖ (g p3 -ₖ g p2) := by
    have hinv := congrArg (CommField.inv (c3 -ₖ c1) *ₖ ·) h_cancel_c
    rwa [← CommField.mul_assoc, inv_mul_cancel hc31, one_mul,
        ← CommField.mul_assoc, inv_mul_cancel hc31, one_mul] at hinv
  have h_simp_lhs : ∀ a b u1 u2 : K, (a -ₖ u1) -ₖ (b -ₖ u2) = (a -ₖ b) +ₖ (u2 -ₖ u1) := by
    intro a b u1 u2
    dsimp only [fsub]
    rw [neg_add, neg_neg]
    ac_rfl
  rw [h_simp_lhs (g p3) (g p4) (g p1) (g p2), h_simp_lhs (g p4) (g p3) (g p1) (g p2)] at h_diff_eq
  have h_g_anti : g p3 -ₖ g p4 = g p4 -ₖ g p3 := add_right_cancel h_diff_eq
  have h_two_mul : ofNatK 2 *ₖ (g p3 -ₖ g p4) = 𝟘 := by
    calc ofNatK 2 *ₖ (g p3 -ₖ g p4)
        = (𝟙 +ₖ 𝟙) *ₖ (g p3 -ₖ g p4) := by dsimp only [ofNatK]; rw [zero_add]
      _ = (g p3 -ₖ g p4) +ₖ (g p3 -ₖ g p4) := by rw [right_distrib, one_mul]
      _ = (g p3 -ₖ g p4) +ₖ (g p4 -ₖ g p3) := by rw [h_g_anti]
      _ = (g p3 +ₖ negₖ g p3) +ₖ (g p4 +ₖ negₖ g p4) := by dsimp only [fsub]; ac_rfl
      _ = 𝟘 := by rw [add_neg_cancel, add_neg_cancel, add_zero]
  have h2nz : (ofNatK 2 : K) ≠ 𝟘 := ofNatK_ne_zero 2 (by decide)
  have h_g_eq : g p3 = g p4 := by
    apply (sub_eq_zero_iff).mp
    have hinv := congrArg (CommField.inv (ofNatK 2) *ₖ ·) h_two_mul
    rwa [← CommField.mul_assoc, inv_mul_cancel h2nz, one_mul, mul_zero] at hinv
  exact hp34 (fg_point_eq_of_eq d1 (hf3.trans hf4.symm) h_g_eq)

/-- Unique `(k, n) = (5, 6)` linear-space incidence configuration: two intersecting 3-lines
    `m1 = {a, b, c}`, `m2 = {a, d, e}` and four 2-lines `{b, d}, {b, e}, {c, d}, {c, e}`. -/
def IsFiveSixConfigList (P : List (Point K)) (L : List (Line K)) : Prop :=
  P.length = 5 ∧ L.length = 6 ∧
  ∃ a b c d e : Point K, ∃ m1 m2 ebd ebe ecd ece : Line K,
    a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ d ∈ P ∧ e ∈ P ∧
    [a, b, c, d, e].Nodup ∧
    m1 ∈ L ∧ m2 ∈ L ∧ ebd ∈ L ∧ ebe ∈ L ∧ ecd ∈ L ∧ ece ∈ L ∧
    [m1, m2, ebd, ebe, ecd, ece].Nodup ∧
    (onLine a m1 ∧ onLine b m1 ∧ onLine c m1) ∧
    (onLine a m2 ∧ onLine d m2 ∧ onLine e m2) ∧
    (onLine b ebd ∧ onLine d ebd) ∧
    (onLine b ebe ∧ onLine e ebe) ∧
    (onLine c ecd ∧ onLine d ecd) ∧
    (onLine c ece ∧ onLine e ece)

/-- Complete quadrilateral `(k, n) = (6, 7)` linear-space incidence configuration: four 3-lines
    and three pairwise disjoint 2-line diagonals `(p1, p2) ∈ d1`, `(p3, p4) ∈ d2`, `(p5, p6) ∈ d3`. -/
def IsQuadConfigList (P : List (Point K)) (L : List (Line K)) : Prop :=
  P.length = 6 ∧ L.length = 7 ∧
  ∃ p1 p2 p3 p4 p5 p6 : Point K, ∃ m1 m2 m3 m4 d1 d2 d3 : Line K,
    p1 ∈ P ∧ p2 ∈ P ∧ p3 ∈ P ∧ p4 ∈ P ∧ p5 ∈ P ∧ p6 ∈ P ∧
    [p1, p2, p3, p4, p5, p6].Nodup ∧
    m1 ∈ L ∧ m2 ∈ L ∧ m3 ∈ L ∧ m4 ∈ L ∧ d1 ∈ L ∧ d2 ∈ L ∧ d3 ∈ L ∧
    [m1, m2, m3, m4, d1, d2, d3].Nodup ∧
    (onLine p1 m1 ∧ onLine p3 m1 ∧ onLine p5 m1) ∧
    (onLine p1 m2 ∧ onLine p4 m2 ∧ onLine p6 m2) ∧
    (onLine p2 m3 ∧ onLine p3 m3 ∧ onLine p6 m3) ∧
    (onLine p2 m4 ∧ onLine p4 m4 ∧ onLine p5 m4) ∧
    (onLine p1 d1 ∧ onLine p2 d1) ∧
    (onLine p3 d2 ∧ onLine p4 d2) ∧
    (onLine p5 d3 ∧ onLine p6 d3)

theorem nodup_pairwise_ne {α : Type} {l : List α} (h : l.Nodup) : l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    exact List.pairwise_cons.mpr ⟨fun y hy heq => hx (heq ▸ hy), ih hxs⟩

theorem nearPencil_lift_add_one {P : List (Point K)} {L : List (Line K)}
    (hls : IsLinearSpaceList P L) (hadd : L.length = P.length + 1)
    {l0 : Line K} (hl0 : l0 ∈ L) {p1 p2 : Point K} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2)
    (h01 : onLine p1 l0) (h02 : onLine p2 l0) (huniq0 : ∀ q ∈ P, onLine q l0 → q = p1 ∨ q = p2)
    (hls' : IsLinearSpaceList (P.erase p1)
      (L.filter (fun l => decide (2 ≤ ((P.erase p1).filter (fun q => decide (onLine q l))).length))))
    (hnp' : IsNearPencilList (P.erase p1)
      (L.filter (fun l => decide (2 ≤ ((P.erase p1).filter (fun q => decide (onLine q l))).length))))
    (heq' : (L.filter (fun l => decide (2 ≤ ((P.erase p1).filter (fun q => decide (onLine q l))).length))).length =
      (P.erase p1).length) :
    P.length = 5 ∧ L.length = 6 ∧ IsFiveSixConfigList P L := by
  obtain ⟨hnd, hpw, hcov, hdeg2, _⟩ := id hls
  let P' := P.erase p1
  let L' := L.filter (fun l => decide (2 ≤ (P'.filter (fun q => decide (onLine q l))).length))
  have hP'_nd : P'.Nodup := nodup_erase_of_nodup P hnd p1
  have hP'_len : P'.length + 1 = P.length := length_erase_of_mem_nodup hp1
  have hp2_P' : p2 ∈ P' := mem_erase_of_ne_mem hp2 hp12.symm
  have hp1_not_P' : ¬ p1 ∈ P' := not_mem_erase_of_nodup P hnd p1
  have hl0_not_L' : ¬ l0 ∈ L' := by
    intro hmem
    have hflt := (filter_erase_len_onLine hnd hp1 l0).1 h01
    have hbig2 := of_decide_eq_true (List.mem_filter.mp hmem).2
    have hle2 : (P.filter (fun q => decide (onLine q l0))).length ≤ 2 := by
      have hsub : ∀ q ∈ P.filter (fun q => decide (onLine q l0)), q ∈ [p1, p2] := by
        intro q hq
        rcases huniq0 q (List.mem_filter.mp hq).1 (of_decide_eq_true (List.mem_filter.mp hq).2) with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
      have h := nodup_sublist_length_le (filter_nodup_of_mem P hnd _) hsub
      dsimp only [List.length] at h; exact h
    change (P'.filter (fun q => decide (onLine q l0))).length + 1 =
      (P.filter (fun q => decide (onLine q l0))).length at hflt
    omega
  obtain ⟨l_big, hl_big_L', q0, hq0_P', hq0_not, hbig_cov, hbig_oth⟩ := hnp'
  have hl_big_L : l_big ∈ L := (List.mem_filter.mp hl_big_L').1
  have hq0_P : q0 ∈ P := List.mem_of_mem_erase hq0_P'
  have hp1q0 : p1 ≠ q0 := (ne_of_mem_erase hnd hq0_P').symm
  let B := P'.erase q0
  have hB_nd : B.Nodup := nodup_erase_of_nodup P' hP'_nd q0
  have hB_len : B.length + 1 = P'.length := length_erase_of_mem_nodup hq0_P'
  have hP'_ge3 : 3 ≤ P'.length := three_noncol_points_of_linear_space hls'
  have hB_ge2 : 2 ≤ B.length := by omega
  have hp1_not_big : ¬ onLine p1 l_big := by
    intro hp1_big
    by_cases hp2q0 : p2 = q0
    · have hL_sub : ∀ l ∈ L, l ∈ l0 :: L' := by
        intro l hl
        obtain ⟨u, hu, v, hv, huv, hul, hvl⟩ := two_pts_of_filter_ge2 hnd (hdeg2 l hl)
        by_cases hu1 : u = p1
        · subst hu1
          by_cases hv2 : v = p2
          · subst hv2
            have heq := pair_unique_line_in_list hpw hl hl0 huv hul hvl h01 h02
            rw [heq]; exact List.mem_cons_self
          · have hv_P' : v ∈ P' := mem_erase_of_ne_mem hv (fun h => huv h.symm)
            have hv_not_q0 : v ≠ q0 := fun h => hv2 (h.trans hp2q0.symm)
            have hv_big := hbig_cov v hv_P' hv_not_q0
            have heq := pair_unique_line_in_list hpw hl hl_big_L huv hul hvl hp1_big hv_big
            rw [heq]; exact List.mem_cons_of_mem _ hl_big_L'
        · by_cases hv1 : v = p1
          · subst hv1
            by_cases hu2 : u = p2
            · subst hu2
              have heq := pair_unique_line_in_list hpw hl hl0 huv hul hvl h02 h01
              rw [heq]; exact List.mem_cons_self
            · have hu_P' : u ∈ P' := mem_erase_of_ne_mem hu (fun h => huv h)
              have hu_not_q0 : u ≠ q0 := fun h => hu2 (h.trans hp2q0.symm)
              have hu_big := hbig_cov u hu_P' hu_not_q0
              have heq := pair_unique_line_in_list hpw hl hl_big_L huv hul hvl hu_big hp1_big
              rw [heq]; exact List.mem_cons_of_mem _ hl_big_L'
          · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hl, decide_eq_true ?_⟩)
            have hnd2 : [u, v].Nodup :=
              List.nodup_cons.mpr ⟨fun hm => huv (List.mem_singleton.mp hm),
                List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
            have hsub2 : ∀ x ∈ [u, v], x ∈ P'.filter (fun q => decide (onLine q l)) := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx2
              · exact List.mem_filter.mpr ⟨mem_erase_of_ne_mem hu hu1, decide_eq_true hul⟩
              · rcases List.mem_singleton.mp hx2 with rfl
                exact List.mem_filter.mpr ⟨mem_erase_of_ne_mem hv hv1, decide_eq_true hvl⟩
            have h := nodup_sublist_length_le hnd2 hsub2
            dsimp only [List.length] at h; exact h
      have hLnd : L.Nodup := nodup_of_pairwise_irrefl (fun x hx => hx (sameLine_refl x)) hpw
      have hle := nodup_sublist_length_le hLnd hL_sub
      dsimp only [List.length] at hle
      change L'.length = P'.length at heq'
      omega
    · have hp2_big := hbig_cov p2 hp2_P' hp2q0
      have heq := pair_unique_line_in_list hpw hl0 hl_big_L hp12 h01 h02 hp1_big hp2_big
      exact hl0_not_L' (heq ▸ hl_big_L')
  -- Now ¬ onLine p1 l_big. Map z ∈ B to the line through p1 and z.
  let mapB : Point K → Line K := fun z =>
    if h : z ∈ B then
      have hz_P' : z ∈ P' := List.mem_of_mem_erase h
      Classical.choose (choose_line_through hls hp1 (List.mem_of_mem_erase hz_P') (ne_of_mem_erase hnd hz_P').symm)
    else l_big
  have hmapB_spec : ∀ z (hz : z ∈ B),
      mapB z ∈ L ∧ onLine p1 (mapB z) ∧ onLine z (mapB z) := by
    intro z hz
    have hz_P' : z ∈ P' := List.mem_of_mem_erase hz
    have hspec := Classical.choose_spec (choose_line_through hls hp1 (List.mem_of_mem_erase hz_P') (ne_of_mem_erase hnd hz_P').symm)
    have hmeq : mapB z = Classical.choose (choose_line_through hls hp1 (List.mem_of_mem_erase hz_P') (ne_of_mem_erase hnd hz_P').symm) := by
      dsimp only [mapB]; split
      · rfl
      · exact False.elim (‹¬ z ∈ B› hz)
    rw [hmeq]; exact hspec
  have hmapB_inj : ∀ a ∈ B, ∀ b ∈ B, mapB a = mapB b → a = b := by
    intro a ha b hb heq
    by_cases hab : a = b
    · exact hab
    · exfalso
      have ha_sp := hmapB_spec a ha
      have hb_sp := hmapB_spec b hb
      have hba : onLine b (mapB a) := heq ▸ hb_sp.2.2
      have ha_big := hbig_cov a (List.mem_of_mem_erase ha) (ne_of_mem_erase hP'_nd ha)
      have hb_big := hbig_cov b (List.mem_of_mem_erase hb) (ne_of_mem_erase hP'_nd hb)
      exact hp1_not_big ((onLine_congr (sameLine_of_two_points hab ha_sp.2.2 hba ha_big hb_big) p1).mp ha_sp.2.1)
  have hLnd : L.Nodup := nodup_of_pairwise_irrefl (fun x hx => hx (sameLine_refl x)) hpw
  let L_out := L.filter (fun l => !decide (2 ≤ (P'.filter (fun q => decide (onLine q l))).length))
  have hpart_L := filter_split_length L (fun l => decide (2 ≤ (P'.filter (fun q => decide (onLine q l))).length))
  have hLout_len : L_out.length = 2 := by
    change L'.length + L_out.length = L.length at hpart_L
    change L'.length = P'.length at heq'
    omega
  classical
  let B_in := B.filter (fun z => decide (mapB z ∈ L'))
  let B_out := B.filter (fun z => !decide (mapB z ∈ L'))
  have hpart_B := filter_split_length B (fun z => decide (mapB z ∈ L'))
  have hBin_le1 : B_in.length ≤ 1 := by
    apply nodup_length_le_one_of_all_eq _ (filter_nodup_of_mem B hB_nd _)
    intro x hx y hy
    have hx_B := (List.mem_filter.mp hx).1
    have hy_B := (List.mem_filter.mp hy).1
    have hx_L' := of_decide_eq_true (List.mem_filter.mp hx).2
    have hy_L' := of_decide_eq_true (List.mem_filter.mp hy).2
    have hx_sp := hmapB_spec x hx_B
    have hy_sp := hmapB_spec y hy_B
    have hns_x : ¬ sameLine (mapB x) l_big := fun hs => hp1_not_big ((onLine_congr hs p1).mp hx_sp.2.1)
    have hns_y : ¬ sameLine (mapB y) l_big := fun hs => hp1_not_big ((onLine_congr hs p1).mp hy_sp.2.1)
    have hxq0 := (hbig_oth (mapB x) hx_L' hns_x).1
    have hyq0 := (hbig_oth (mapB y) hy_L' hns_y).1
    exact hmapB_inj x hx_B y hy_B (pair_unique_line_in_list hpw hx_sp.1 hy_sp.1 hp1q0 hx_sp.2.1 hxq0 hy_sp.2.1 hyq0)
  have hBout_le2 : B_out.length ≤ 2 := by
    have hsub : ∀ l ∈ B_out.map mapB, l ∈ L_out := by
      intro l hl
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
      have hz_B := (List.mem_filter.mp hz).1
      have hz_not : ¬ mapB z ∈ L' := by
        have hb := (List.mem_filter.mp hz).2
        intro hm; simp [hm] at hb
      refine List.mem_filter.mpr ⟨(hmapB_spec z hz_B).1, ?_⟩
      by_cases h2 : 2 ≤ (P'.filter (fun q => decide (onLine q (mapB z)))).length
      · exact absurd (List.mem_filter.mpr ⟨(hmapB_spec z hz_B).1, decide_eq_true h2⟩) hz_not
      · rw [decide_eq_false h2]; rfl
    have hnd_map : (B_out.map mapB).Nodup :=
      map_nodup_of_inj (filter_nodup_of_mem B hB_nd _) (fun x hx y hy => hmapB_inj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
    have hle := nodup_sublist_length_le hnd_map hsub
    rw [List.length_map] at hle
    omega
  have hB_le3 : B.length ≤ 3 := by
    change B_in.length + B_out.length = B.length at hpart_B
    omega
  have hB_ne2 : B.length ≠ 2 := by
    intro hB2
    have hP'3 : P'.length = 3 := by omega
    have hl0_out : l0 ∈ L_out := by
      refine List.mem_filter.mpr ⟨hl0, ?_⟩
      by_cases h2 : 2 ≤ (P'.filter (fun q => decide (onLine q l0))).length
      · exact absurd (List.mem_filter.mpr ⟨hl0, decide_eq_true h2⟩) hl0_not_L'
      · rw [decide_eq_false h2]; rfl
    have hLout_nd : L_out.Nodup := filter_nodup_of_mem L hLnd _
    obtain ⟨m1, hm1_out, hm1_ne⟩ : ∃ m1 ∈ L_out, m1 ≠ l0 := by
      cases hLo : L_out with
      | nil => rw [hLo] at hLout_len; cases hLout_len
      | cons l1 ls =>
        cases ls with
        | nil => rw [hLo] at hLout_len; simp at hLout_len
        | cons l2 ls2 =>
          have hnd_lo := hLo ▸ hLout_nd
          have hl12 : l1 ≠ l2 := fun heq => (List.nodup_cons.mp hnd_lo).1 (heq ▸ List.mem_cons_self)
          by_cases hl10 : l1 = l0
          · exact ⟨l2, List.mem_cons_of_mem _ List.mem_cons_self, fun heq => hl12 (hl10.trans heq.symm)⟩
          · exact ⟨l1, List.mem_cons_self, hl10⟩
    have hm1_L : m1 ∈ L := (List.mem_filter.mp hm1_out).1
    have hm1_not_L' : ¬ m1 ∈ L' := by
      intro hmem
      have hb := (List.mem_filter.mp hm1_out).2
      have h2 := of_decide_eq_true (List.mem_filter.mp hmem).2
      rw [decide_eq_true h2] at hb
      cases hb
    have hm1_lt2 : (P'.filter (fun q => decide (onLine q m1))).length < 2 := by
      by_cases h2 : 2 ≤ (P'.filter (fun q => decide (onLine q m1))).length
      · exact absurd (List.mem_filter.mpr ⟨hm1_L, decide_eq_true h2⟩) hm1_not_L'
      · omega
    obtain ⟨u, hu, v, hv, huv, hum1, hvm1⟩ := two_pts_of_filter_ge2 hnd (hdeg2 m1 hm1_L)
    have h_ex_p1 : onLine p1 m1 ∧ ∃ r ∈ P', onLine r m1 ∧ ∀ q ∈ P', onLine q m1 → q = r := by
      have hp1m1 : onLine p1 m1 := by
        by_cases hu1 : u = p1
        · exact hu1 ▸ hum1
        · by_cases hv1 : v = p1
          · exact hv1 ▸ hvm1
          · exfalso
            have hnd2 : [u, v].Nodup :=
              List.nodup_cons.mpr ⟨fun hm => huv (List.mem_singleton.mp hm),
                List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
            have hsub : ∀ x ∈ [u, v], x ∈ P'.filter (fun q => decide (onLine q m1)) := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx2
              · exact List.mem_filter.mpr ⟨mem_erase_of_ne_mem hu hu1, decide_eq_true hum1⟩
              · rcases List.mem_singleton.mp hx2 with rfl
                exact List.mem_filter.mpr ⟨mem_erase_of_ne_mem hv hv1, decide_eq_true hvm1⟩
            have hle := nodup_sublist_length_le hnd2 hsub
            dsimp only [List.length] at hle; omega
      have hex_r : ∃ r ∈ P', onLine r m1 := by
        by_cases hu1 : u = p1
        · have hv1 : v ≠ p1 := fun h => huv (hu1.trans h.symm)
          exact ⟨v, mem_erase_of_ne_mem hv hv1, hvm1⟩
        · exact ⟨u, mem_erase_of_ne_mem hu hu1, hum1⟩
      obtain ⟨r, hr_P', hrm1⟩ := hex_r
      refine ⟨hp1m1, r, hr_P', hrm1, fun q hq hqm1 => ?_⟩
      by_cases hqr : q = r
      · exact hqr
      · exfalso
        have hnd2 : [r, q].Nodup :=
          List.nodup_cons.mpr ⟨fun hm => hqr (List.mem_singleton.mp hm).symm,
            List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
        have hsub : ∀ x ∈ [r, q], x ∈ P'.filter (fun y => decide (onLine y m1)) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx2
          · exact List.mem_filter.mpr ⟨hr_P', decide_eq_true hrm1⟩
          · rcases List.mem_singleton.mp hx2 with rfl
            exact List.mem_filter.mpr ⟨hq, decide_eq_true hqm1⟩
        have hle := nodup_sublist_length_le hnd2 hsub
        dsimp only [List.length] at hle; omega
    obtain ⟨hp1_m1, r, hr_P', hrm1, huniq_m1⟩ := h_ex_p1
    have hr_ne_p2 : r ≠ p2 := fun h => hm1_ne (pair_unique_line_in_list hpw hm1_L hl0 hp12 hp1_m1 (h ▸ hrm1) h01 h02)
    let R := (P'.erase p2).erase r
    have hr_er : r ∈ P'.erase p2 := mem_erase_of_ne_mem hr_P' hr_ne_p2
    have hR_len : R.length + 1 = (P'.erase p2).length := length_erase_of_mem_nodup hr_er
    have hp2_er_len : (P'.erase p2).length + 1 = P'.length := length_erase_of_mem_nodup hp2_P'
    have hR_pos : 0 < R.length := by omega
    obtain ⟨z, hz_R⟩ : ∃ z, z ∈ R := by
      cases hRf : R with | nil => rw [hRf] at hR_pos; cases hR_pos | cons z _ => exact ⟨z, List.mem_cons_self⟩
    have hz_er : z ∈ P'.erase p2 := List.mem_of_mem_erase hz_R
    have hz_P' : z ∈ P' := List.mem_of_mem_erase hz_er
    have hz_P : z ∈ P := List.mem_of_mem_erase hz_P'
    have hz_p2 : z ≠ p2 := ne_of_mem_erase hP'_nd hz_er
    have hz_r : z ≠ r := ne_of_mem_erase (nodup_erase_of_nodup P' hP'_nd p2) hz_R
    have hz_p1 : p1 ≠ z := (ne_of_mem_erase hnd hz_P').symm
    obtain ⟨lz, hlz_L, hlz_p1, hlz_z⟩ := hcov p1 hp1 z hz_P hz_p1
    have hlz_ne0 : lz ≠ l0 := fun h => by
      rcases huniq0 z hz_P (h ▸ hlz_z) with hzp1 | hzp2
      · exact hz_p1 hzp1.symm
      · exact hz_p2 hzp2
    have hlz_nem1 : lz ≠ m1 := fun h => hz_r (huniq_m1 z hz_P' (h ▸ hlz_z))
    have hlz_L' : lz ∈ L' := by
      by_cases hmem : lz ∈ L'
      · exact hmem
      · exfalso
        have hlz_out : lz ∈ L_out := by
          refine List.mem_filter.mpr ⟨hlz_L, ?_⟩
          by_cases h2 : 2 ≤ (P'.filter (fun q => decide (onLine q lz))).length
          · exact absurd (List.mem_filter.mpr ⟨hlz_L, decide_eq_true h2⟩) hmem
          · rw [decide_eq_false h2]; rfl
        have hnd3 : [l0, m1, lz].Nodup :=
          List.nodup_cons.mpr ⟨fun hm => by
            rcases List.mem_cons.mp hm with h | h2
            · exact hm1_ne h.symm
            · exact hlz_ne0 (List.mem_singleton.mp h2).symm,
            List.nodup_cons.mpr ⟨fun hm => hlz_nem1 (List.mem_singleton.mp hm).symm,
              List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩
        have hsub3 : ∀ l ∈ [l0, m1, lz], l ∈ L_out := by
          intro l hl
          rcases List.mem_cons.mp hl with rfl | h1; exact hl0_out
          rcases List.mem_cons.mp h1 with rfl | h2; exact hm1_out
          rcases List.mem_singleton.mp h2 with rfl; exact hlz_out
        have hle := nodup_sublist_length_le hnd3 hsub3
        dsimp only [List.length] at hle; omega
    obtain ⟨w, hw_P', hwz, hwlz⟩ : ∃ w ∈ P', w ≠ z ∧ onLine w lz := by
      have hflt2 := of_decide_eq_true (List.mem_filter.mp hlz_L').2
      obtain ⟨a, ha, b, hb, hab, hoa, hob⟩ := two_pts_of_filter_ge2 hP'_nd hflt2
      by_cases haz : a = z
      · exact ⟨b, hb, fun h => hab (haz.trans h.symm), hob⟩
      · exact ⟨a, ha, haz, hoa⟩
    have hw_eq : w = p2 ∨ w = r := by
      by_cases hwp2 : w = p2
      · exact Or.inl hwp2
      · by_cases hwr : w = r
        · exact Or.inr hwr
        · exfalso
          have hnd4 : [p2, r, z, w].Nodup := by
            refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
              List.nodup_cons.mpr ⟨fun hm => hwz (List.mem_singleton.mp hm).symm,
                List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩⟩
            · rcases List.mem_cons.mp hm with h | h1
              · exact hr_ne_p2 h.symm
              · rcases List.mem_cons.mp h1 with h | h2
                · exact hz_p2 h.symm
                · exact hwp2 (List.mem_singleton.mp h2).symm
            · rcases List.mem_cons.mp hm with h | h1
              · exact hz_r h.symm
              · exact hwr (List.mem_singleton.mp h1).symm
          have hsub4 : ∀ x ∈ [p2, r, z, w], x ∈ P' := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | h1; exact hp2_P'
            rcases List.mem_cons.mp h1 with rfl | h2; exact hr_P'
            rcases List.mem_cons.mp h2 with rfl | h3; exact hz_P'
            rcases List.mem_singleton.mp h3 with rfl; exact hw_P'
          have hle := nodup_sublist_length_le hnd4 hsub4
          dsimp only [List.length] at hle; omega
    rcases hw_eq with rfl | rfl
    · exact hlz_ne0 (pair_unique_line_in_list hpw hlz_L hl0 hp12 hlz_p1 hwlz h01 h02)
    · have hp1w : p1 ≠ w := (ne_of_mem_erase hnd hw_P').symm
      exact hlz_nem1 (pair_unique_line_in_list hpw hlz_L hm1_L hp1w hlz_p1 hwlz hp1_m1 hrm1)
  have hB3 : B.length = 3 := by omega
  have hBin_1 : B_in.length = 1 := by
    change B_in.length + B_out.length = B.length at hpart_B
    omega
  have hBout_2 : B_out.length = 2 := by
    change B_in.length + B_out.length = B.length at hpart_B
    omega
  obtain ⟨a, ha_in⟩ : ∃ a, a ∈ B_in := by
    cases hBi : B_in with | nil => rw [hBi] at hBin_1; cases hBin_1 | cons a _ => exact ⟨a, List.mem_cons_self⟩
  have hBout_nd : B_out.Nodup := filter_nodup_of_mem B hB_nd _
  obtain ⟨b, c, hbc, hb_out, hc_out⟩ : ∃ b c, b ≠ c ∧ b ∈ B_out ∧ c ∈ B_out := by
    cases hBo : B_out with
    | nil => rw [hBo] at hBout_2; cases hBout_2
    | cons x xs =>
      cases xs with
      | nil => rw [hBo] at hBout_2; dsimp only [List.length] at hBout_2; omega
      | cons y _ =>
        have hnd_o := hBo ▸ hBout_nd
        exact ⟨x, y, fun heq => (List.nodup_cons.mp hnd_o).1 (heq ▸ List.mem_cons_self),
          List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have ha_B := (List.mem_filter.mp ha_in).1
  have hb_B := (List.mem_filter.mp hb_out).1
  have hc_B := (List.mem_filter.mp hc_out).1
  have ha_L' := of_decide_eq_true (List.mem_filter.mp ha_in).2
  have hb_not_L' : ¬ mapB b ∈ L' := by
    have hv := (List.mem_filter.mp hb_out).2
    intro hm; simp [hm] at hv
  have hc_not_L' : ¬ mapB c ∈ L' := by
    have hv := (List.mem_filter.mp hc_out).2
    intro hm; simp [hm] at hv
  have hab : a ≠ b := fun h => by
    rw [h] at ha_L'; exact hb_not_L' ha_L'
  have hac : a ≠ c := fun h => by
    rw [h] at ha_L'; exact hc_not_L' ha_L'
  have ha_sp := hmapB_spec a ha_B
  have hb_sp := hmapB_spec b hb_B
  have hc_sp := hmapB_spec c hc_B
  have hns_a : ¬ sameLine (mapB a) l_big := fun hs => hp1_not_big ((onLine_congr hs p1).mp ha_sp.2.1)
  have hma_q0 := (hbig_oth (mapB a) ha_L' hns_a).1
  have ha_P' := List.mem_of_mem_erase ha_B
  have hb_P' := List.mem_of_mem_erase hb_B
  have hc_P' := List.mem_of_mem_erase hc_B
  have ha_P := List.mem_of_mem_erase ha_P'
  have hb_P := List.mem_of_mem_erase hb_P'
  have hc_P := List.mem_of_mem_erase hc_P'
  have hq0_b : q0 ≠ b := (ne_of_mem_erase hP'_nd hb_B).symm
  have hq0_c : q0 ≠ c := (ne_of_mem_erase hP'_nd hc_B).symm
  obtain ⟨ebe, hebe_L, hebe_q0, hebe_b⟩ := hcov q0 hq0_P b hb_P hq0_b
  obtain ⟨ece, hece_L, hece_q0, hece_c⟩ := hcov q0 hq0_P c hc_P hq0_c
  have hP5 : P.length = 5 := by omega
  have hL6 : L.length = 6 := by omega
  refine ⟨hP5, hL6, hP5, hL6, a, b, c, p1, q0, l_big, mapB a, mapB b, ebe, mapB c, ece,
    ha_P, hb_P, hc_P, hp1, hq0_P, ?_,
    hl_big_L, ha_sp.1, hb_sp.1, hebe_L, hc_sp.1, hece_L, ?_,
    ⟨hbig_cov a ha_P' (ne_of_mem_erase hP'_nd ha_B),
     hbig_cov b hb_P' (ne_of_mem_erase hP'_nd hb_B),
     hbig_cov c hc_P' (ne_of_mem_erase hP'_nd hc_B)⟩,
    ⟨ha_sp.2.2, ha_sp.2.1, hma_q0⟩,
    ⟨hb_sp.2.2, hb_sp.2.1⟩,
    ⟨hebe_b, hebe_q0⟩,
    ⟨hc_sp.2.2, hc_sp.2.1⟩,
    ⟨hece_c, hece_q0⟩⟩
  · have ha_p1 : a ≠ p1 := ne_of_mem_erase hnd ha_P'
    have hb_p1 : b ≠ p1 := ne_of_mem_erase hnd hb_P'
    have hc_p1 : c ≠ p1 := ne_of_mem_erase hnd hc_P'
    have ha_q0 : a ≠ q0 := ne_of_mem_erase hP'_nd ha_B
    have hb_q0 : b ≠ q0 := ne_of_mem_erase hP'_nd hb_B
    have hc_q0 : c ≠ q0 := ne_of_mem_erase hP'_nd hc_B
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
      List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => hp1q0 (List.mem_singleton.mp hm),
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩⟩⟩
    · rcases List.mem_cons.mp hm with h | hm1; exact hab h
      rcases List.mem_cons.mp hm1 with h | hm2; exact hac h
      rcases List.mem_cons.mp hm2 with h | hm3; exact ha_p1 h
      exact ha_q0 (List.mem_singleton.mp hm3)
    · rcases List.mem_cons.mp hm with h | hm1; exact hbc h
      rcases List.mem_cons.mp hm1 with h | hm2; exact hb_p1 h
      exact hb_q0 (List.mem_singleton.mp hm2)
    · rcases List.mem_cons.mp hm with h | hm1; exact hc_p1 h
      exact hc_q0 (List.mem_singleton.mp hm1)
  · have hbig_a : onLine a l_big := hbig_cov a ha_P' (ne_of_mem_erase hP'_nd ha_B)
    have hbig_b : onLine b l_big := hbig_cov b hb_P' (ne_of_mem_erase hP'_nd hb_B)
    have hbig_c : onLine c l_big := hbig_cov c hc_P' (ne_of_mem_erase hP'_nd hc_B)
    have h_m1_ma : l_big ≠ mapB a := fun h => hp1_not_big (h ▸ ha_sp.2.1)
    have h_m1_mb : l_big ≠ mapB b := fun h => hp1_not_big (h ▸ hb_sp.2.1)
    have h_m1_ebe : l_big ≠ ebe := fun h => hq0_not (h ▸ hebe_q0)
    have h_m1_mc : l_big ≠ mapB c := fun h => hp1_not_big (h ▸ hc_sp.2.1)
    have h_m1_ece : l_big ≠ ece := fun h => hq0_not (h ▸ hece_q0)
    have h_ma_mb : mapB a ≠ mapB b := fun h => hab (hmapB_inj a ha_B b hb_B h)
    have h_ma_ebe : mapB a ≠ ebe := fun h => by
      have ha_ebe : onLine a ebe := h ▸ ha_sp.2.2
      exact hq0_not ((pair_unique_line_in_list hpw hebe_L hl_big_L hab ha_ebe hebe_b hbig_a hbig_b) ▸ hebe_q0)
    have h_ma_mc : mapB a ≠ mapB c := fun h => hac (hmapB_inj a ha_B c hc_B h)
    have h_ma_ece : mapB a ≠ ece := fun h => by
      have ha_ece : onLine a ece := h ▸ ha_sp.2.2
      exact hq0_not ((pair_unique_line_in_list hpw hece_L hl_big_L hac ha_ece hece_c hbig_a hbig_c) ▸ hece_q0)
    have h_mb_ebe : mapB b ≠ ebe := fun h => by
      have hb2_ebe : 2 ≤ (P'.filter (fun q => decide (onLine q ebe))).length := by
        have hnd2 : [q0, b].Nodup := List.nodup_cons.mpr ⟨fun hm => hq0_b (List.mem_singleton.mp hm),
          List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
        have hsub : ∀ q ∈ [q0, b], q ∈ P'.filter (fun q => decide (onLine q ebe)) := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq2
          · exact List.mem_filter.mpr ⟨hq0_P', decide_eq_true hebe_q0⟩
          · rcases List.mem_singleton.mp hq2 with rfl
            exact List.mem_filter.mpr ⟨hb_P', decide_eq_true hebe_b⟩
        have hle := nodup_sublist_length_le hnd2 hsub
        dsimp only [List.length] at hle; exact hle
      exact hb_not_L' (h ▸ List.mem_filter.mpr ⟨hebe_L, decide_eq_true hb2_ebe⟩)
    have h_mb_ece : mapB b ≠ ece := fun h => by
      have hb2_ece : 2 ≤ (P'.filter (fun q => decide (onLine q ece))).length := by
        have hnd2 : [q0, c].Nodup := List.nodup_cons.mpr ⟨fun hm => hq0_c (List.mem_singleton.mp hm),
          List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
        have hsub : ∀ q ∈ [q0, c], q ∈ P'.filter (fun q => decide (onLine q ece)) := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq2
          · exact List.mem_filter.mpr ⟨hq0_P', decide_eq_true hece_q0⟩
          · rcases List.mem_singleton.mp hq2 with rfl
            exact List.mem_filter.mpr ⟨hc_P', decide_eq_true hece_c⟩
        have hle := nodup_sublist_length_le hnd2 hsub
        dsimp only [List.length] at hle; exact hle
      exact hb_not_L' (h ▸ List.mem_filter.mpr ⟨hece_L, decide_eq_true hb2_ece⟩)
    have h_mc_ebe : mapB c ≠ ebe := fun h => by
      have hc2_ebe : 2 ≤ (P'.filter (fun q => decide (onLine q ebe))).length := by
        have hnd2 : [q0, b].Nodup := List.nodup_cons.mpr ⟨fun hm => hq0_b (List.mem_singleton.mp hm),
          List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
        have hsub : ∀ q ∈ [q0, b], q ∈ P'.filter (fun q => decide (onLine q ebe)) := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq2
          · exact List.mem_filter.mpr ⟨hq0_P', decide_eq_true hebe_q0⟩
          · rcases List.mem_singleton.mp hq2 with rfl
            exact List.mem_filter.mpr ⟨hb_P', decide_eq_true hebe_b⟩
        have hle := nodup_sublist_length_le hnd2 hsub
        dsimp only [List.length] at hle; exact hle
      exact hc_not_L' (h ▸ List.mem_filter.mpr ⟨hebe_L, decide_eq_true hc2_ebe⟩)
    have h_mc_ece : mapB c ≠ ece := fun h => by
      have hc2_ece : 2 ≤ (P'.filter (fun q => decide (onLine q ece))).length := by
        have hnd2 : [q0, c].Nodup := List.nodup_cons.mpr ⟨fun hm => hq0_c (List.mem_singleton.mp hm),
          List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
        have hsub : ∀ q ∈ [q0, c], q ∈ P'.filter (fun q => decide (onLine q ece)) := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq2
          · exact List.mem_filter.mpr ⟨hq0_P', decide_eq_true hece_q0⟩
          · rcases List.mem_singleton.mp hq2 with rfl
            exact List.mem_filter.mpr ⟨hc_P', decide_eq_true hece_c⟩
        have hle := nodup_sublist_length_le hnd2 hsub
        dsimp only [List.length] at hle; exact hle
      exact hc_not_L' (h ▸ List.mem_filter.mpr ⟨hece_L, decide_eq_true hc2_ece⟩)
    have h_mb_mc : mapB b ≠ mapB c := fun h => hbc (hmapB_inj b hb_B c hc_B h)
    have h_ebe_ece : ebe ≠ ece := fun h => by
      have hc_ebe : onLine c ebe := h ▸ hece_c
      exact hq0_not ((pair_unique_line_in_list hpw hebe_L hl_big_L hbc hebe_b hc_ebe hbig_b hbig_c) ▸ hebe_q0)
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
      List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
        List.nodup_cons.mpr ⟨fun hm => h_mc_ece (List.mem_singleton.mp hm),
          List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩⟩⟩⟩
    · rcases List.mem_cons.mp hm with h | hm1; exact h_m1_ma h
      rcases List.mem_cons.mp hm1 with h | hm2; exact h_m1_mb h
      rcases List.mem_cons.mp hm2 with h | hm3; exact h_m1_ebe h
      rcases List.mem_cons.mp hm3 with h | hm4; exact h_m1_mc h
      exact h_m1_ece (List.mem_singleton.mp hm4)
    · rcases List.mem_cons.mp hm with h | hm1; exact h_ma_mb h
      rcases List.mem_cons.mp hm1 with h | hm2; exact h_ma_ebe h
      rcases List.mem_cons.mp hm2 with h | hm3; exact h_ma_mc h
      exact h_ma_ece (List.mem_singleton.mp hm3)
    · rcases List.mem_cons.mp hm with h | hm1; exact h_mb_ebe h
      rcases List.mem_cons.mp hm1 with h | hm2; exact h_mb_mc h
      exact h_mb_ece (List.mem_singleton.mp hm2)
    · rcases List.mem_cons.mp hm with h | hm1; exact h_mc_ebe.symm h
      exact h_ebe_ece (List.mem_singleton.mp hm1)

theorem five_six_lift_add_one {P : List (Point K)} {L : List (Line K)}
    (hls : IsLinearSpaceList P L) (hadd : L.length = P.length + 1)
    {l0 : Line K} (hl0 : l0 ∈ L) {p1 p2 : Point K} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2)
    (h01 : onLine p1 l0) (h02 : onLine p2 l0) (huniq0 : ∀ q ∈ P, onLine q l0 → q = p1 ∨ q = p2)
    (hfs' : IsFiveSixConfigList (P.erase p1)
      (L.filter (fun l => decide (2 ≤ ((P.erase p1).filter (fun q => decide (onLine q l))).length)))) :
    P.length = 6 ∧ L.length = 7 ∧ IsQuadConfigList P L := by
  obtain ⟨hnd, hpw, hcov, _, _⟩ := id hls
  let P' := P.erase p1
  let L' := L.filter (fun l => decide (2 ≤ (P'.filter (fun q => decide (onLine q l))).length))
  have hP'_nd : P'.Nodup := nodup_erase_of_nodup P hnd p1
  have hP'_len : P'.length + 1 = P.length := length_erase_of_mem_nodup hp1
  have hp1_not_P' : ¬ p1 ∈ P' := not_mem_erase_of_nodup P hnd p1
  have hl0_not_L' : ¬ l0 ∈ L' := by
    intro hmem
    have hflt := (filter_erase_len_onLine hnd hp1 l0).1 h01
    have hbig2 := of_decide_eq_true (List.mem_filter.mp hmem).2
    have hle2 : (P.filter (fun q => decide (onLine q l0))).length ≤ 2 := by
      have hsub : ∀ q ∈ P.filter (fun q => decide (onLine q l0)), q ∈ [p1, p2] := by
        intro q hq
        rcases huniq0 q (List.mem_filter.mp hq).1 (of_decide_eq_true (List.mem_filter.mp hq).2) with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
      have h := nodup_sublist_length_le (filter_nodup_of_mem P hnd _) hsub
      dsimp only [List.length] at h; exact h
    change (P'.filter (fun q => decide (onLine q l0))).length + 1 =
      (P.filter (fun q => decide (onLine q l0))).length at hflt
    omega
  obtain ⟨hP5, hL6, a, b, c, d, e, m1, m2, ebd, ebe, ecd, ece,
    ha_P', hb_P', hc_P', hd_P', he_P', hP_nod,
    hm1_L', hm2_L', hebd_L', hebe_L', hecd_L', hece_L', hL_nod,
    ⟨ha_m1, hb_m1, hc_m1⟩, ⟨ha_m2, hd_m2, he_m2⟩,
    ⟨hb_bd, hd_bd⟩, ⟨hb_be, he_be⟩, ⟨hc_cd, hd_cd⟩, ⟨hc_ce, he_ce⟩⟩ := hfs'
  change P'.length = 5 at hP5
  change L'.length = 6 at hL6
  have hP6 : P.length = 6 := by omega
  have hL7 : L.length = 7 := by omega
  have h_in_L' : ∀ l ∈ L, l ≠ l0 → l ∈ L' := by
    intro l hl hnel
    by_cases hin : l ∈ L'
    · exact hin
    · exfalso
      have hLnd : L.Nodup := nodup_of_pairwise_irrefl (fun x hx => hx (sameLine_refl x)) hpw
      let B := L.filter (fun x => !decide (2 ≤ (P'.filter (fun q => decide (onLine q x))).length))
      have hsp := filter_split_length L (fun x => decide (2 ≤ (P'.filter (fun q => decide (onLine q x))).length))
      have hB_le1 : B.length ≤ 1 := by
        change L'.length + B.length = L.length at hsp
        omega
      have hl0_B : l0 ∈ B := by
        refine List.mem_filter.mpr ⟨hl0, ?_⟩
        by_cases h2 : 2 ≤ (P'.filter (fun q => decide (onLine q l0))).length
        · exact absurd (List.mem_filter.mpr ⟨hl0, decide_eq_true h2⟩) hl0_not_L'
        · rw [decide_eq_false h2]; rfl
      have hl_B : l ∈ B := by
        refine List.mem_filter.mpr ⟨hl, ?_⟩
        by_cases h2 : 2 ≤ (P'.filter (fun q => decide (onLine q l))).length
        · exact absurd (List.mem_filter.mpr ⟨hl, decide_eq_true h2⟩) hin
        · rw [decide_eq_false h2]; rfl
      cases hBf : B with
      | nil => rw [hBf] at hl_B; cases hl_B
      | cons x xs =>
        cases xs with
        | nil =>
          rw [hBf] at hl_B hl0_B
          exact hnel ((List.mem_singleton.mp hl_B).trans (List.mem_singleton.mp hl0_B).symm)
        | cons _ _ => rw [hBf] at hB_le1; dsimp only [List.length] at hB_le1; omega
  have hm1_L := (List.mem_filter.mp hm1_L').1
  have hm2_L := (List.mem_filter.mp hm2_L').1
  have hebd_L := (List.mem_filter.mp hebd_L').1
  have hebe_L := (List.mem_filter.mp hebe_L').1
  have hecd_L := (List.mem_filter.mp hecd_L').1
  have hece_L := (List.mem_filter.mp hece_L').1
  have ha_P := List.mem_of_mem_erase ha_P'
  have hb_P := List.mem_of_mem_erase hb_P'
  have hc_P := List.mem_of_mem_erase hc_P'
  have hd_P := List.mem_of_mem_erase hd_P'
  have he_P := List.mem_of_mem_erase he_P'
  have hP'_all : ∀ q ∈ P', q ∈ [a, b, c, d, e] := by
    apply mem_of_sublist_nodup_eq_len hP_nod _ (by dsimp only [List.length]; omega)
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1; exact ha_P'
    rcases List.mem_cons.mp h1 with rfl | h2; exact hb_P'
    rcases List.mem_cons.mp h2 with rfl | h3; exact hc_P'
    rcases List.mem_cons.mp h3 with rfl | h4; exact hd_P'
    rcases List.mem_singleton.mp h4 with rfl; exact he_P'
  have hL'_all : ∀ l ∈ L', l ∈ [m1, m2, ebd, ebe, ecd, ece] := by
    apply mem_of_sublist_nodup_eq_len hL_nod _ (by dsimp only [List.length]; omega)
    intro l hl
    rcases List.mem_cons.mp hl with rfl | h1; exact hm1_L'
    rcases List.mem_cons.mp h1 with rfl | h2; exact hm2_L'
    rcases List.mem_cons.mp h2 with rfl | h3; exact hebd_L'
    rcases List.mem_cons.mp h3 with rfl | h4; exact hebe_L'
    rcases List.mem_cons.mp h4 with rfl | h5; exact hecd_L'
    rcases List.mem_singleton.mp h5 with rfl; exact hece_L'
  have h_pt_nd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
    obtain ⟨ha1, hnod2⟩ := List.nodup_cons.mp hP_nod
    obtain ⟨hb1, hnod3⟩ := List.nodup_cons.mp hnod2
    obtain ⟨hc1, hnod4⟩ := List.nodup_cons.mp hnod3
    obtain ⟨hd1, _⟩ := List.nodup_cons.mp hnod4
    refine ⟨fun h => ha1 (h ▸ List.mem_cons_self),
      fun h => ha1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self),
      fun h => ha1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      fun h => ha1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
      fun h => hb1 (h ▸ List.mem_cons_self),
      fun h => hb1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self),
      fun h => hb1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      fun h => hc1 (h ▸ List.mem_cons_self),
      fun h => hc1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self),
      fun h => hd1 (h ▸ List.mem_cons_self)⟩
  obtain ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩ := h_pt_nd
  have h_ln_nd : m1 ≠ m2 ∧ m1 ≠ ebd ∧ m1 ≠ ebe ∧ m1 ≠ ecd ∧ m1 ≠ ece ∧
      m2 ≠ ebd ∧ m2 ≠ ebe ∧ m2 ≠ ecd ∧ m2 ≠ ece ∧
      ebd ≠ ebe ∧ ebd ≠ ecd ∧ ebd ≠ ece ∧ ebe ≠ ecd ∧ ebe ≠ ece ∧ ecd ≠ ece := by
    obtain ⟨hm1_1, hn2⟩ := List.nodup_cons.mp hL_nod
    obtain ⟨hm2_1, hn3⟩ := List.nodup_cons.mp hn2
    obtain ⟨hbd_1, hn4⟩ := List.nodup_cons.mp hn3
    obtain ⟨hbe_1, hn5⟩ := List.nodup_cons.mp hn4
    obtain ⟨hcd_1, _⟩ := List.nodup_cons.mp hn5
    refine ⟨fun h => hm1_1 (h ▸ List.mem_cons_self),
      fun h => hm1_1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self),
      fun h => hm1_1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      fun h => hm1_1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
      fun h => hm1_1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))),
      fun h => hm2_1 (h ▸ List.mem_cons_self),
      fun h => hm2_1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self),
      fun h => hm2_1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      fun h => hm2_1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
      fun h => hbd_1 (h ▸ List.mem_cons_self),
      fun h => hbd_1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self),
      fun h => hbd_1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      fun h => hbe_1 (h ▸ List.mem_cons_self),
      fun h => hbe_1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self),
      fun h => hcd_1 (h ▸ List.mem_cons_self)⟩
  obtain ⟨hm12, hm1bd, hm1be, hm1cd, hm1ce, hm2bd, hm2be, hm2cd, hm2ce, hbdbe, hbdcd, hbdce, hbecd, hbece, hcdce⟩ := h_ln_nd
  have hp1_not_m1 : ¬ onLine p1 m1 := by
    intro hp1_m1
    have hex_w : ∃ w ∈ P, w ≠ p2 ∧ (w = d ∨ w = e) := by
      by_cases hdp2 : d = p2
      · exact ⟨e, he_P, fun h => hde (hdp2.trans h.symm), Or.inr rfl⟩
      · exact ⟨d, hd_P, hdp2, Or.inl rfl⟩
    obtain ⟨w, hw_P, hw_p2, hw_de⟩ := hex_w
    have hp1w : p1 ≠ w := fun h => hp1_not_P' (by
      rcases hw_de with rfl | rfl
      · exact h ▸ hd_P'
      · exact h ▸ he_P')
    obtain ⟨lw, hlw_L, hlw_p1, hlw_w⟩ := hcov p1 hp1 w hw_P hp1w
    have hlw_ne0 : lw ≠ l0 := fun h => hw_p2 (by
      rcases huniq0 w hw_P (h ▸ hlw_w) with h1 | h2
      · exact absurd h1.symm hp1w
      · exact h2)
    have hlw_in := hL'_all lw (h_in_L' lw hlw_L hlw_ne0)
    have hw_m2 : onLine w m2 := by
      rcases hw_de with rfl | rfl
      · exact hd_m2
      · exact he_m2
    rcases List.mem_cons.mp hlw_in with rfl | h1
    · have ha_w : a ≠ w := fun h => by
        rcases hw_de with rfl | rfl
        · exact had h
        · exact hae h
      exact hm12 (pair_unique_line_in_list hpw hm1_L hm2_L ha_w ha_m1 hlw_w ha_m2 hw_m2)
    rcases List.mem_cons.mp h1 with rfl | h2
    · have hp1_a : p1 ≠ a := (ne_of_mem_erase hnd ha_P').symm
      exact hm12 (pair_unique_line_in_list hpw hm1_L hm2_L hp1_a hp1_m1 ha_m1 hlw_p1 ha_m2)
    rcases List.mem_cons.mp h2 with rfl | h3
    · have hp1_b : p1 ≠ b := (ne_of_mem_erase hnd hb_P').symm
      exact hm1bd (pair_unique_line_in_list hpw hm1_L hebd_L hp1_b hp1_m1 hb_m1 hlw_p1 hb_bd)
    rcases List.mem_cons.mp h3 with rfl | h4
    · have hp1_b : p1 ≠ b := (ne_of_mem_erase hnd hb_P').symm
      exact hm1be (pair_unique_line_in_list hpw hm1_L hebe_L hp1_b hp1_m1 hb_m1 hlw_p1 hb_be)
    rcases List.mem_cons.mp h4 with rfl | h5
    · have hp1_c : p1 ≠ c := (ne_of_mem_erase hnd hc_P').symm
      exact hm1cd (pair_unique_line_in_list hpw hm1_L hecd_L hp1_c hp1_m1 hc_m1 hlw_p1 hc_cd)
    rcases List.mem_singleton.mp h5 with rfl
    have hp1_c : p1 ≠ c := (ne_of_mem_erase hnd hc_P').symm
    exact hm1ce (pair_unique_line_in_list hpw hm1_L hece_L hp1_c hp1_m1 hc_m1 hlw_p1 hc_ce)
  have hp1_not_m2 : ¬ onLine p1 m2 := by
    intro hp1_m2
    have hex_w : ∃ w ∈ P, w ≠ p2 ∧ (w = b ∨ w = c) := by
      by_cases hbp2 : b = p2
      · exact ⟨c, hc_P, fun h => hbc (hbp2.trans h.symm), Or.inr rfl⟩
      · exact ⟨b, hb_P, hbp2, Or.inl rfl⟩
    obtain ⟨w, hw_P, hw_p2, hw_bc⟩ := hex_w
    have hp1w : p1 ≠ w := fun h => hp1_not_P' (by
      rcases hw_bc with rfl | rfl
      · exact h ▸ hb_P'
      · exact h ▸ hc_P')
    obtain ⟨lw, hlw_L, hlw_p1, hlw_w⟩ := hcov p1 hp1 w hw_P hp1w
    have hlw_ne0 : lw ≠ l0 := fun h => hw_p2 (by
      rcases huniq0 w hw_P (h ▸ hlw_w) with h1 | h2
      · exact absurd h1.symm hp1w
      · exact h2)
    have hlw_in := hL'_all lw (h_in_L' lw hlw_L hlw_ne0)
    have hw_m1 : onLine w m1 := by
      rcases hw_bc with rfl | rfl
      · exact hb_m1
      · exact hc_m1
    rcases List.mem_cons.mp hlw_in with rfl | h1
    · have hp1_a : p1 ≠ a := (ne_of_mem_erase hnd ha_P').symm
      exact hm12 (pair_unique_line_in_list hpw hm1_L hm2_L hp1_a hlw_p1 ha_m1 hp1_m2 ha_m2)
    rcases List.mem_cons.mp h1 with rfl | h2
    · have ha_w : a ≠ w := fun h => by
        rcases hw_bc with rfl | rfl
        · exact hab h
        · exact hac h
      exact hm12 (pair_unique_line_in_list hpw hm1_L hm2_L ha_w ha_m1 hw_m1 ha_m2 hlw_w)
    rcases List.mem_cons.mp h2 with rfl | h3
    · have hp1_d : p1 ≠ d := (ne_of_mem_erase hnd hd_P').symm
      exact hm2bd (pair_unique_line_in_list hpw hm2_L hebd_L hp1_d hp1_m2 hd_m2 hlw_p1 hd_bd)
    rcases List.mem_cons.mp h3 with rfl | h4
    · have hp1_e : p1 ≠ e := (ne_of_mem_erase hnd he_P').symm
      exact hm2be (pair_unique_line_in_list hpw hm2_L hebe_L hp1_e hp1_m2 he_m2 hlw_p1 he_be)
    rcases List.mem_cons.mp h4 with rfl | h5
    · have hp1_d : p1 ≠ d := (ne_of_mem_erase hnd hd_P').symm
      exact hm2cd (pair_unique_line_in_list hpw hm2_L hecd_L hp1_d hp1_m2 hd_m2 hlw_p1 hd_cd)
    rcases List.mem_singleton.mp h5 with rfl
    have hp1_e : p1 ≠ e := (ne_of_mem_erase hnd he_P').symm
    exact hm2ce (pair_unique_line_in_list hpw hm2_L hece_L hp1_e hp1_m2 he_m2 hlw_p1 he_ce)
  have hp2_eq_a : p2 = a := by
    by_cases hap2 : a = p2
    · exact hap2.symm
    · exfalso
      have hp1a : p1 ≠ a := (ne_of_mem_erase hnd ha_P').symm
      obtain ⟨la, hla_L, hla_p1, hla_a⟩ := hcov p1 hp1 a ha_P hp1a
      have hla_ne0 : la ≠ l0 := fun h => hap2 (by
        rcases huniq0 a ha_P (h ▸ hla_a) with h1 | h2
        · exact absurd h1.symm hp1a
        · exact h2)
      have hla_in := hL'_all la (h_in_L' la hla_L hla_ne0)
      rcases List.mem_cons.mp hla_in with rfl | h1; exact hp1_not_m1 hla_p1
      rcases List.mem_cons.mp h1 with rfl | h2; exact hp1_not_m2 hla_p1
      rcases List.mem_cons.mp h2 with rfl | h3
      · exact hm1bd (pair_unique_line_in_list hpw hm1_L hebd_L hab ha_m1 hb_m1 hla_a hb_bd)
      rcases List.mem_cons.mp h3 with rfl | h4
      · exact hm1be (pair_unique_line_in_list hpw hm1_L hebe_L hab ha_m1 hb_m1 hla_a hb_be)
      rcases List.mem_cons.mp h4 with rfl | h5
      · exact hm1cd (pair_unique_line_in_list hpw hm1_L hecd_L hac ha_m1 hc_m1 hla_a hc_cd)
      rcases List.mem_singleton.mp h5 with rfl
      exact hm1ce (pair_unique_line_in_list hpw hm1_L hece_L hac ha_m1 hc_m1 hla_a hc_ce)
  have hline_p1_edge : ∀ q ∈ P, (q = b ∨ q = c ∨ q = d ∨ q = e) →
      ∃ l ∈ [ebd, ebe, ecd, ece], onLine p1 l ∧ onLine q l := by
    intro q hq hqbcde
    have hq_ne_a : q ≠ a := by
      rcases hqbcde with rfl | rfl | rfl | rfl
      · exact hab.symm
      · exact hac.symm
      · exact had.symm
      · exact hae.symm
    have hp1q : p1 ≠ q := fun h => hp1_not_P' (by
      rcases hqbcde with rfl | rfl | rfl | rfl
      · exact h ▸ hb_P'
      · exact h ▸ hc_P'
      · exact h ▸ hd_P'
      · exact h ▸ he_P')
    obtain ⟨lq, hlq_L, hlq_p1, hlq_q⟩ := hcov p1 hp1 q hq hp1q
    have hlq_ne0 : lq ≠ l0 := fun h => hq_ne_a (by
      rcases huniq0 q hq (h ▸ hlq_q) with h1 | h2
      · exact absurd h1.symm hp1q
      · exact h2.trans hp2_eq_a)
    have hlq_in := hL'_all lq (h_in_L' lq hlq_L hlq_ne0)
    rcases List.mem_cons.mp hlq_in with rfl | h1; exact False.elim (hp1_not_m1 hlq_p1)
    rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hp1_not_m2 hlq_p1)
    exact ⟨lq, h2, hlq_p1, hlq_q⟩
  obtain ⟨lb, hlb_in, hlb_p1, hlb_b⟩ := hline_p1_edge b hb_P (Or.inl rfl)
  obtain ⟨le, hle_in, hle_p1, hle_e⟩ := hline_p1_edge e he_P (Or.inr (Or.inr (Or.inr rfl)))
  have h_l0_diff : ∀ l ∈ L', l ≠ l0 := fun l hl h => hl0_not_L' (h ▸ hl)
  have hp1_ne_pts : a ≠ p1 ∧ b ≠ p1 ∧ c ≠ p1 ∧ d ≠ p1 ∧ e ≠ p1 :=
    ⟨ne_of_mem_erase hnd ha_P', ne_of_mem_erase hnd hb_P', ne_of_mem_erase hnd hc_P',
     ne_of_mem_erase hnd hd_P', ne_of_mem_erase hnd he_P'⟩
  have h_nod6_pts : ∀ u1 u2 u3 u4 u5 : Point K,
      [u1, u2, u3, u4, u5].Nodup → u1 ≠ p1 → u2 ≠ p1 → u3 ≠ p1 → u4 ≠ p1 → u5 ≠ p1 →
      [u1, p1, u2, u3, u4, u5].Nodup := by
    intro u1 u2 u3 u4 u5 hnd5 h1 h2 h3 h4 h5
    obtain ⟨hu1, hnd4⟩ := List.nodup_cons.mp hnd5
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hnd4⟩⟩
    · rcases List.mem_cons.mp hm with h | hm'
      · exact h1 h
      · exact hu1 hm'
    · rcases List.mem_cons.mp hm with h | hm1; exact h2 h.symm
      rcases List.mem_cons.mp hm1 with h | hm2; exact h3 h.symm
      rcases List.mem_cons.mp hm2 with h | hm3; exact h4 h.symm
      exact h5 (List.mem_singleton.mp hm3).symm
  have h_nod7_lines : ∀ l3 l4 d2 d3 : Line K,
      [m1, m2, l3, l4, d2, d3].Nodup →
      l3 ≠ l0 → l4 ≠ l0 → d2 ≠ l0 → d3 ≠ l0 → m1 ≠ l0 → m2 ≠ l0 →
      [m1, m2, l3, l4, l0, d2, d3].Nodup := by
    intro l3 l4 d2 d3 hnd6 hl3 hl4 hd2 hd3 hm1 hm2
    obtain ⟨hm1_h, hn5⟩ := List.nodup_cons.mp hnd6
    obtain ⟨hm2_h, hn4⟩ := List.nodup_cons.mp hn5
    obtain ⟨hl3_h, hn3⟩ := List.nodup_cons.mp hn4
    obtain ⟨hl4_h, hn2⟩ := List.nodup_cons.mp hn3
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
      List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
        List.nodup_cons.mpr ⟨fun hm => ?_, hn2⟩⟩⟩⟩⟩
    · rcases List.mem_cons.mp hm with h | hm'; exact hm1_h (List.mem_cons.mpr (Or.inl h))
      rcases List.mem_cons.mp hm' with h | hm''; exact hm1_h (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))
      rcases List.mem_cons.mp hm'' with h | hm'''; exact hm1_h (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))))
      rcases List.mem_cons.mp hm''' with h | hm''''; exact hm1 h
      exact hm1_h (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hm''''))))))
    · rcases List.mem_cons.mp hm with h | hm'; exact hm2_h (List.mem_cons.mpr (Or.inl h))
      rcases List.mem_cons.mp hm' with h | hm''; exact hm2_h (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h))))
      rcases List.mem_cons.mp hm'' with h | hm'''; exact hm2 h
      exact hm2_h (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hm'''))))
    · rcases List.mem_cons.mp hm with h | hm'; exact hl3_h (List.mem_cons.mpr (Or.inl h))
      rcases List.mem_cons.mp hm' with h | hm''; exact hl3 h
      exact hl3_h (List.mem_cons.mpr (Or.inr hm''))
    · rcases List.mem_cons.mp hm with h | hm'; exact hl4 h
      exact hl4_h hm'
    · rcases List.mem_cons.mp hm with h | hm'; exact hd2 h.symm
      exact hd3 (List.mem_singleton.mp hm').symm
  have hp1_not_be_of_bd : onLine p1 ebd → ¬ onLine p1 ebe := fun hbd hbe =>
    hbdbe (pair_unique_line_in_list hpw hebd_L hebe_L hp1_ne_pts.2.1.symm hbd hb_bd hbe hb_be)
  rcases List.mem_cons.mp hlb_in with rfl | hlb1
  · -- Case lb = ebd: then p1 ∈ ebd, so p1 ∉ ebe, forcing le = ece.
    have hp1_not_be : ¬ onLine p1 ebe := hp1_not_be_of_bd hlb_p1
    have hle_eq_ce : le = ece := by
      rcases List.mem_cons.mp hle_in with rfl | h1
      · exact False.elim (hm2bd.symm (pair_unique_line_in_list hpw hebd_L hm2_L hde hd_bd hle_e hd_m2 he_m2))
      rcases List.mem_cons.mp h1 with rfl | h2
      · exact False.elim (hp1_not_be hle_p1)
      rcases List.mem_cons.mp h2 with rfl | h3
      · exact False.elim (hm2cd.symm (pair_unique_line_in_list hpw hecd_L hm2_L hde hd_cd hle_e hd_m2 he_m2))
      exact List.mem_singleton.mp h3
    subst hle_eq_ce
    have hpts6 : [a, p1, b, e, c, d].Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
        List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
          List.nodup_cons.mpr ⟨fun hm => hcd (List.mem_singleton.mp hm),
            List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩⟩⟩⟩
      · rcases List.mem_cons.mp hm with h | h1; exact hp1_ne_pts.1 h
        rcases List.mem_cons.mp h1 with h | h2; exact hab h
        rcases List.mem_cons.mp h2 with h | h3; exact hae h
        rcases List.mem_cons.mp h3 with h | h4; exact hac h
        exact had (List.mem_singleton.mp h4)
      · rcases List.mem_cons.mp hm with h | h1; exact hp1_ne_pts.2.1.symm h
        rcases List.mem_cons.mp h1 with h | h2; exact hp1_ne_pts.2.2.2.2.symm h
        rcases List.mem_cons.mp h2 with h | h3; exact hp1_ne_pts.2.2.1.symm h
        exact hp1_ne_pts.2.2.2.1.symm (List.mem_singleton.mp h3)
      · rcases List.mem_cons.mp hm with h | h1; exact hbe h
        rcases List.mem_cons.mp h1 with h | h2; exact hbc h
        exact hbd (List.mem_singleton.mp h2)
      · rcases List.mem_cons.mp hm with h | h1; exact hce.symm h
        exact hde.symm (List.mem_singleton.mp h1)
    have hlines7 : [m1, m2, lb, le, l0, ebe, ecd].Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
        List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
          List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => hbecd (List.mem_singleton.mp hm),
            List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩⟩⟩⟩⟩
      · rcases List.mem_cons.mp hm with h | h1; exact hm12 h
        rcases List.mem_cons.mp h1 with h | h2; exact hm1bd h
        rcases List.mem_cons.mp h2 with h | h3; exact hm1ce h
        rcases List.mem_cons.mp h3 with h | h4; exact h_l0_diff m1 hm1_L' h
        rcases List.mem_cons.mp h4 with h | h5; exact hm1be h
        exact hm1cd (List.mem_singleton.mp h5)
      · rcases List.mem_cons.mp hm with h | h1; exact hm2bd h
        rcases List.mem_cons.mp h1 with h | h2; exact hm2ce h
        rcases List.mem_cons.mp h2 with h | h3; exact h_l0_diff m2 hm2_L' h
        rcases List.mem_cons.mp h3 with h | h4; exact hm2be h
        exact hm2cd (List.mem_singleton.mp h4)
      · rcases List.mem_cons.mp hm with h | h1; exact hbdce h
        rcases List.mem_cons.mp h1 with h | h2; exact h_l0_diff lb hebd_L' h
        rcases List.mem_cons.mp h2 with h | h3; exact hbdbe h
        exact hbdcd (List.mem_singleton.mp h3)
      · rcases List.mem_cons.mp hm with h | h1; exact h_l0_diff le hece_L' h
        rcases List.mem_cons.mp h1 with h | h2; exact hbece.symm h
        exact hcdce.symm (List.mem_singleton.mp h2)
      · rcases List.mem_cons.mp hm with h | h1; exact (h_l0_diff ebe hebe_L' h.symm)
        exact (h_l0_diff ecd hecd_L' (List.mem_singleton.mp h1).symm)
    exact ⟨hP6, hL7, hP6, hL7, a, p1, b, e, c, d, m1, m2, lb, le, l0, ebe, ecd,
      ha_P, hp1, hb_P, he_P, hc_P, hd_P, hpts6,
      hm1_L, hm2_L, hebd_L, hece_L, hl0, hebe_L, hecd_L, hlines7,
      ⟨ha_m1, hb_m1, hc_m1⟩, ⟨ha_m2, he_m2, hd_m2⟩,
      ⟨hlb_p1, hlb_b, hd_bd⟩, ⟨hle_p1, he_ce, hc_ce⟩,
      ⟨hp2_eq_a ▸ h02, h01⟩, ⟨hb_be, he_be⟩, ⟨hc_cd, hd_cd⟩⟩
  · rcases List.mem_cons.mp hlb1 with rfl | hlb2
    · -- Case lb = ebe: then p1 ∈ ebe, so p1 ∉ ebd; consider d's line ld ∈ {ebd, ecd}!
      have hp1_not_bd : ¬ onLine p1 ebd := fun hbd => hp1_not_be_of_bd hbd hlb_p1
      obtain ⟨ld, hld_in, hld_p1, hld_d⟩ := hline_p1_edge d hd_P (Or.inr (Or.inr (Or.inl rfl)))
      have hld_eq_cd : ld = ecd := by
        rcases List.mem_cons.mp hld_in with rfl | h1
        · exact False.elim (hp1_not_bd hld_p1)
        rcases List.mem_cons.mp h1 with rfl | h2
        · exact False.elim (hm2be.symm (pair_unique_line_in_list hpw hebe_L hm2_L hde hld_d he_be hd_m2 he_m2))
        rcases List.mem_cons.mp h2 with rfl | h3
        · rfl
        · rw [List.mem_singleton.mp h3] at hld_d
          exact False.elim (hm2ce.symm (pair_unique_line_in_list hpw hece_L hm2_L hde hld_d he_ce hd_m2 he_m2))
      subst hld_eq_cd
      have hpts6 : [a, p1, b, d, c, e].Nodup := by
        refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
          List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
            List.nodup_cons.mpr ⟨fun hm => hce (List.mem_singleton.mp hm),
              List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩⟩⟩⟩
        · rcases List.mem_cons.mp hm with h | h1; exact hp1_ne_pts.1 h
          rcases List.mem_cons.mp h1 with h | h2; exact hab h
          rcases List.mem_cons.mp h2 with h | h3; exact had h
          rcases List.mem_cons.mp h3 with h | h4; exact hac h
          exact hae (List.mem_singleton.mp h4)
        · rcases List.mem_cons.mp hm with h | h1; exact hp1_ne_pts.2.1.symm h
          rcases List.mem_cons.mp h1 with h | h2; exact hp1_ne_pts.2.2.2.1.symm h
          rcases List.mem_cons.mp h2 with h | h3; exact hp1_ne_pts.2.2.1.symm h
          exact hp1_ne_pts.2.2.2.2.symm (List.mem_singleton.mp h3)
        · rcases List.mem_cons.mp hm with h | h1; exact hbd h
          rcases List.mem_cons.mp h1 with h | h2; exact hbc h
          exact hbe (List.mem_singleton.mp h2)
        · rcases List.mem_cons.mp hm with h | h1; exact hcd.symm h
          exact hde (List.mem_singleton.mp h1)
      have hlines7 : [m1, m2, lb, ld, l0, ebd, ece].Nodup := by
        refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
          List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_,
            List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => hbdce (List.mem_singleton.mp hm),
              List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩⟩⟩⟩⟩
        · rcases List.mem_cons.mp hm with h | h1; exact hm12 h
          rcases List.mem_cons.mp h1 with h | h2; exact hm1be h
          rcases List.mem_cons.mp h2 with h | h3; exact hm1cd h
          rcases List.mem_cons.mp h3 with h | h4; exact h_l0_diff m1 hm1_L' h
          rcases List.mem_cons.mp h4 with h | h5; exact hm1bd h
          exact hm1ce (List.mem_singleton.mp h5)
        · rcases List.mem_cons.mp hm with h | h1; exact hm2be h
          rcases List.mem_cons.mp h1 with h | h2; exact hm2cd h
          rcases List.mem_cons.mp h2 with h | h3; exact h_l0_diff m2 hm2_L' h
          rcases List.mem_cons.mp h3 with h | h4; exact hm2bd h
          exact hm2ce (List.mem_singleton.mp h4)
        · rcases List.mem_cons.mp hm with h | h1; exact hbecd h
          rcases List.mem_cons.mp h1 with h | h2; exact h_l0_diff lb hebe_L' h
          rcases List.mem_cons.mp h2 with h | h3; exact hbdbe.symm h
          exact hbece (List.mem_singleton.mp h3)
        · rcases List.mem_cons.mp hm with h | h1; exact h_l0_diff ld hecd_L' h
          rcases List.mem_cons.mp h1 with h | h2; exact hbdcd.symm h
          exact hcdce (List.mem_singleton.mp h2)
        · rcases List.mem_cons.mp hm with h | h1; exact (h_l0_diff ebd hebd_L' h.symm)
          exact (h_l0_diff ece hece_L' (List.mem_singleton.mp h1).symm)
      exact ⟨hP6, hL7, hP6, hL7, a, p1, b, d, c, e, m1, m2, lb, ld, l0, ebd, ece,
        ha_P, hp1, hb_P, hd_P, hc_P, he_P, hpts6,
        hm1_L, hm2_L, hebe_L, hecd_L, hl0, hebd_L, hece_L, hlines7,
        ⟨ha_m1, hb_m1, hc_m1⟩, ⟨ha_m2, hd_m2, he_m2⟩,
        ⟨hlb_p1, hlb_b, he_be⟩, ⟨hld_p1, hld_d, hc_cd⟩,
        ⟨hp2_eq_a ▸ h02, h01⟩, ⟨hb_bd, hd_bd⟩, ⟨hc_ce, he_ce⟩⟩
    · rcases List.mem_cons.mp hlb2 with rfl | hlb3
      · exact False.elim (hm1cd.symm (pair_unique_line_in_list hpw hecd_L hm1_L hbc hlb_b hc_cd hb_m1 hc_m1))
      · rw [List.mem_singleton.mp hlb3] at hlb_b
        exact False.elim (hm1ce.symm (pair_unique_line_in_list hpw hece_L hm1_L hbc hlb_b hc_ce hb_m1 hc_m1))

theorem quad_disjoint_diagonals {P : List (Point K)} {L : List (Line K)}
    (_hnd : P.Nodup) (hpw : L.Pairwise (fun l1 l2 => ¬ sameLine l1 l2))
    (hq : IsQuadConfigList P L) :
    ∃ p1 p2 p3 p4 p5 p6 : Point K, ∃ m1 m2 m3 m4 d1 d2 d3 : Line K,
      p1 ∈ P ∧ p2 ∈ P ∧ p3 ∈ P ∧ p4 ∈ P ∧ p5 ∈ P ∧ p6 ∈ P ∧
      [p1, p2, p3, p4, p5, p6].Nodup ∧
      m1 ∈ L ∧ m2 ∈ L ∧ m3 ∈ L ∧ m4 ∈ L ∧ d1 ∈ L ∧ d2 ∈ L ∧ d3 ∈ L ∧
      [m1, m2, m3, m4, d1, d2, d3].Nodup ∧
      (onLine p1 m1 ∧ onLine p3 m1 ∧ onLine p5 m1) ∧
      (onLine p1 m2 ∧ onLine p4 m2 ∧ onLine p6 m2) ∧
      (onLine p2 m3 ∧ onLine p3 m3 ∧ onLine p6 m3) ∧
      (onLine p2 m4 ∧ onLine p4 m4 ∧ onLine p5 m4) ∧
      (onLine p1 d1 ∧ onLine p2 d1) ∧
      (onLine p3 d2 ∧ onLine p4 d2) ∧
      (onLine p5 d3 ∧ onLine p6 d3) ∧
      (∀ q ∈ P, ¬ (onLine q d1 ∧ onLine q d2)) ∧
      (∀ q ∈ P, ¬ (onLine q d1 ∧ onLine q d3)) ∧
      (∀ q ∈ P, ¬ (onLine q d2 ∧ onLine q d3)) := by
  obtain ⟨hP6, hL7, p1, p2, p3, p4, p5, p6, m1, m2, m3, m4, d1, d2, d3,
    hp1, hp2, hp3, hp4, hp5, hp6, hP_nod,
    hm1_L, hm2_L, hm3_L, hm4_L, hd1_L, hd2_L, hd3_L, hL_nod,
    hm1, hm2, hm3, hm4, hd1, hd2, hd3⟩ := hq
  have hP_all : ∀ q ∈ P, q ∈ [p1, p2, p3, p4, p5, p6] := by
    apply mem_of_sublist_nodup_eq_len hP_nod _ (by dsimp only [List.length]; omega)
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1; exact hp1
    rcases List.mem_cons.mp h1 with rfl | h2; exact hp2
    rcases List.mem_cons.mp h2 with rfl | h3; exact hp3
    rcases List.mem_cons.mp h3 with rfl | h4; exact hp4
    rcases List.mem_cons.mp h4 with rfl | h5; exact hp5
    rcases List.mem_singleton.mp h5 with rfl; exact hp6
  have hPpw := nodup_pairwise_ne hP_nod
  have hLpw := nodup_pairwise_ne hL_nod
  have h13 : p1 ≠ p3 := List.pairwise_cons.mp hPpw |>.1 p3 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h14 : p1 ≠ p4 := List.pairwise_cons.mp hPpw |>.1 p4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h15 : p1 ≠ p5 := List.pairwise_cons.mp hPpw |>.1 p5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h16 : p1 ≠ p6 := List.pairwise_cons.mp hPpw |>.1 p6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have h23 : p2 ≠ p3 := List.pairwise_cons.mp (List.pairwise_cons.mp hPpw).2 |>.1 p3 List.mem_cons_self
  have h25 : p2 ≠ p5 := List.pairwise_cons.mp (List.pairwise_cons.mp hPpw).2 |>.1 p5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h35 : p3 ≠ p5 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hPpw).2).2 |>.1 p5 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h45 : p4 ≠ p5 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hPpw).2).2).2 |>.1 p5 List.mem_cons_self
  have h46 : p4 ≠ p6 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hPpw).2).2).2 |>.1 p6 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hm1_d1 : m1 ≠ d1 := List.pairwise_cons.mp hLpw |>.1 d1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hm1_d2 : m1 ≠ d2 := List.pairwise_cons.mp hLpw |>.1 d2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hm1_d3 : m1 ≠ d3 := List.pairwise_cons.mp hLpw |>.1 d3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hm2_d1 : m2 ≠ d1 := List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2 |>.1 d1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hm2_d2 : m2 ≠ d2 := List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2 |>.1 d2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hm3_d2 : m3 ≠ d2 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).2 |>.1 d2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hm4_d3 : m4 ≠ d3 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).2).2 |>.1 d3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨p1, p2, p3, p4, p5, p6, m1, m2, m3, m4, d1, d2, d3,
    hp1, hp2, hp3, hp4, hp5, hp6, hP_nod,
    hm1_L, hm2_L, hm3_L, hm4_L, hd1_L, hd2_L, hd3_L, hL_nod,
    hm1, hm2, hm3, hm4, hd1, hd2, hd3, ?_, ?_, ?_⟩
  · intro q hq ⟨h1, h2⟩
    have hq_in := hP_all q hq
    rcases List.mem_cons.mp hq_in with rfl | hq1
    · exact hm1_d2 (pair_unique_line_in_list hpw hm1_L hd2_L h13 hm1.1 hm1.2.1 h2 hd2.1)
    rcases List.mem_cons.mp hq1 with rfl | hq2
    · exact hm3_d2 (pair_unique_line_in_list hpw hm3_L hd2_L h23 hm3.1 hm3.2.1 h2 hd2.1)
    rcases List.mem_cons.mp hq2 with rfl | hq3
    · exact hm1_d1 (pair_unique_line_in_list hpw hm1_L hd1_L h13 hm1.1 hm1.2.1 hd1.1 h1)
    rcases List.mem_cons.mp hq3 with rfl | hq4
    · exact hm2_d1 (pair_unique_line_in_list hpw hm2_L hd1_L h14 hm2.1 hm2.2.1 hd1.1 h1)
    rcases List.mem_cons.mp hq4 with rfl | hq5
    · exact hm1_d1 (pair_unique_line_in_list hpw hm1_L hd1_L h15 hm1.1 hm1.2.2 hd1.1 h1)
    rcases List.mem_singleton.mp hq5 with rfl
    exact hm2_d1 (pair_unique_line_in_list hpw hm2_L hd1_L h16 hm2.1 hm2.2.2 hd1.1 h1)
  · intro q hq ⟨h1, h3⟩
    have hq_in := hP_all q hq
    rcases List.mem_cons.mp hq_in with rfl | hq1
    · exact hm1_d3 (pair_unique_line_in_list hpw hm1_L hd3_L h15 hm1.1 hm1.2.2 h3 hd3.1)
    rcases List.mem_cons.mp hq1 with rfl | hq2
    · exact hm4_d3 (pair_unique_line_in_list hpw hm4_L hd3_L h25 hm4.1 hm4.2.2 h3 hd3.1)
    rcases List.mem_cons.mp hq2 with rfl | hq3
    · exact hm1_d1 (pair_unique_line_in_list hpw hm1_L hd1_L h13 hm1.1 hm1.2.1 hd1.1 h1)
    rcases List.mem_cons.mp hq3 with rfl | hq4
    · exact hm2_d1 (pair_unique_line_in_list hpw hm2_L hd1_L h14 hm2.1 hm2.2.1 hd1.1 h1)
    rcases List.mem_cons.mp hq4 with rfl | hq5
    · exact hm1_d1 (pair_unique_line_in_list hpw hm1_L hd1_L h15 hm1.1 hm1.2.2 hd1.1 h1)
    rcases List.mem_singleton.mp hq5 with rfl
    exact hm2_d1 (pair_unique_line_in_list hpw hm2_L hd1_L h16 hm2.1 hm2.2.2 hd1.1 h1)
  · intro q hq ⟨h2, h3⟩
    have hq_in := hP_all q hq
    rcases List.mem_cons.mp hq_in with rfl | hq1
    · exact hm1_d2 (pair_unique_line_in_list hpw hm1_L hd2_L h13 hm1.1 hm1.2.1 h2 hd2.1)
    rcases List.mem_cons.mp hq1 with rfl | hq2
    · exact hm3_d2 (pair_unique_line_in_list hpw hm3_L hd2_L h23 hm3.1 hm3.2.1 h2 hd2.1)
    rcases List.mem_cons.mp hq2 with rfl | hq3
    · exact hm1_d3 (pair_unique_line_in_list hpw hm1_L hd3_L h35 hm1.2.1 hm1.2.2 h3 hd3.1)
    rcases List.mem_cons.mp hq3 with rfl | hq4
    · exact hm4_d3 (pair_unique_line_in_list hpw hm4_L hd3_L h45 hm4.2.1 hm4.2.2 h3 hd3.1)
    rcases List.mem_cons.mp hq4 with rfl | hq5
    · exact hm1_d2 (pair_unique_line_in_list hpw hm1_L hd2_L h35 hm1.2.1 hm1.2.2 hd2.1 h2)
    rcases List.mem_singleton.mp hq5 with rfl
    exact hm2_d2 (pair_unique_line_in_list hpw hm2_L hd2_L h46 hm2.2.1 hm2.2.2 hd2.2 h2)

theorem quad_lift_impossible {P : List (Point K)} {L : List (Line K)}
    (hls : IsLinearSpaceList P L) (hadd : L.length = P.length + 1)
    {l0 : Line K} (hl0 : l0 ∈ L) {p1 p2 : Point K} (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) (hp12 : p1 ≠ p2)
    (h01 : onLine p1 l0) (h02 : onLine p2 l0) (huniq0 : ∀ q ∈ P, onLine q l0 → q = p1 ∨ q = p2)
    (hls' : IsLinearSpaceList (P.erase p1)
      (L.filter (fun l => decide (2 ≤ ((P.erase p1).filter (fun q => decide (onLine q l))).length))))
    (hq' : IsQuadConfigList (P.erase p1)
      (L.filter (fun l => decide (2 ≤ ((P.erase p1).filter (fun q => decide (onLine q l))).length)))) :
    False := by
  obtain ⟨hnd, hpw, hcov, _, _⟩ := id hls
  let P' := P.erase p1
  let L' := L.filter (fun l => decide (2 ≤ (P'.filter (fun q => decide (onLine q l))).length))
  have hp1_not_P' : ¬ p1 ∈ P' := not_mem_erase_of_nodup P hnd p1
  have hl0_not_L' : ¬ l0 ∈ L' := by
    intro hmem
    have hflt := (filter_erase_len_onLine hnd hp1 l0).1 h01
    have hbig2 := of_decide_eq_true (List.mem_filter.mp hmem).2
    have hle2 : (P.filter (fun q => decide (onLine q l0))).length ≤ 2 := by
      have hsub : ∀ q ∈ P.filter (fun q => decide (onLine q l0)), q ∈ [p1, p2] := by
        intro q hq
        rcases huniq0 q (List.mem_filter.mp hq).1 (of_decide_eq_true (List.mem_filter.mp hq).2) with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
      have h := nodup_sublist_length_le (filter_nodup_of_mem P hnd _) hsub
      dsimp only [List.length] at h; exact h
    change (P'.filter (fun q => decide (onLine q l0))).length + 1 =
      (P.filter (fun q => decide (onLine q l0))).length at hflt
    omega
  obtain ⟨hnd', hpw', _, _, _⟩ := hls'
  obtain ⟨q1, q2, q3, q4, q5, q6, m1, m2, m3, m4, d1, d2, d3,
    hq1_P', hq2_P', hq3_P', hq4_P', hq5_P', hq6_P', hQ_nod,
    hm1_L', hm2_L', hm3_L', hm4_L', hd1_L', hd2_L', hd3_L', hL_nod,
    hm1, hm2, hm3, hm4, hd1, hd2, hd3, hdisj12, hdisj13, hdisj23⟩ :=
    quad_disjoint_diagonals hnd' hpw' hq'
  have hP'6 : P'.length = 6 := hq'.1
  have hL'7 : L'.length = 7 := hq'.2.1
  have hP'_len : P'.length + 1 = P.length := length_erase_of_mem_nodup hp1
  have h_in_L' : ∀ l ∈ L, l ≠ l0 → l ∈ L' := by
    intro l hl hnel
    by_cases hin : l ∈ L'
    · exact hin
    · exfalso
      let B := L.filter (fun x => !decide (2 ≤ (P'.filter (fun q => decide (onLine q x))).length))
      have hsp := filter_split_length L (fun x => decide (2 ≤ (P'.filter (fun q => decide (onLine q x))).length))
      have hB_le1 : B.length ≤ 1 := by
        change L'.length + B.length = L.length at hsp
        omega
      have hl0_B : l0 ∈ B := by
        refine List.mem_filter.mpr ⟨hl0, ?_⟩
        by_cases h2 : 2 ≤ (P'.filter (fun q => decide (onLine q l0))).length
        · exact absurd (List.mem_filter.mpr ⟨hl0, decide_eq_true h2⟩) hl0_not_L'
        · rw [decide_eq_false h2]; rfl
      have hl_B : l ∈ B := by
        refine List.mem_filter.mpr ⟨hl, ?_⟩
        by_cases h2 : 2 ≤ (P'.filter (fun q => decide (onLine q l))).length
        · exact absurd (List.mem_filter.mpr ⟨hl, decide_eq_true h2⟩) hin
        · rw [decide_eq_false h2]; rfl
      cases hBf : B with
      | nil => rw [hBf] at hl_B; cases hl_B
      | cons x xs =>
        cases xs with
        | nil =>
          rw [hBf] at hl_B hl0_B
          exact hnel ((List.mem_singleton.mp hl_B).trans (List.mem_singleton.mp hl0_B).symm)
        | cons _ _ => rw [hBf] at hB_le1; dsimp only [List.length] at hB_le1; omega
  have hP'_all : ∀ q ∈ P', q ∈ [q1, q2, q3, q4, q5, q6] := by
    apply mem_of_sublist_nodup_eq_len hQ_nod _ (by dsimp only [List.length]; omega)
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h1; exact hq1_P'
    rcases List.mem_cons.mp h1 with rfl | h2; exact hq2_P'
    rcases List.mem_cons.mp h2 with rfl | h3; exact hq3_P'
    rcases List.mem_cons.mp h3 with rfl | h4; exact hq4_P'
    rcases List.mem_cons.mp h4 with rfl | h5; exact hq5_P'
    rcases List.mem_singleton.mp h5 with rfl; exact hq6_P'
  have hL'_all : ∀ l ∈ L', l ∈ [m1, m2, m3, m4, d1, d2, d3] := by
    apply mem_of_sublist_nodup_eq_len hL_nod _ (by dsimp only [List.length]; omega)
    intro l hl
    rcases List.mem_cons.mp hl with rfl | h1; exact hm1_L'
    rcases List.mem_cons.mp h1 with rfl | h2; exact hm2_L'
    rcases List.mem_cons.mp h2 with rfl | h3; exact hm3_L'
    rcases List.mem_cons.mp h3 with rfl | h4; exact hm4_L'
    rcases List.mem_cons.mp h4 with rfl | h5; exact hd1_L'
    rcases List.mem_cons.mp h5 with rfl | h6; exact hd2_L'
    rcases List.mem_singleton.mp h6 with rfl; exact hd3_L'
  have hline_p1 : ∀ x ∈ P', x ≠ p2 → ∃ l ∈ L', onLine p1 l ∧ onLine x l := by
    intro x hx hx2
    have hp1x : p1 ≠ x := (ne_of_mem_erase hnd hx).symm
    obtain ⟨l, hl_L, hl_p1, hl_x⟩ := hcov p1 hp1 x (List.mem_of_mem_erase hx) hp1x
    have hl_ne0 : l ≠ l0 := fun h => hx2 (by
      rcases huniq0 x (List.mem_of_mem_erase hx) (h ▸ hl_x) with h1 | h2
      · exact absurd h1.symm hp1x
      · exact h2)
    exact ⟨l, h_in_L' l hl_L hl_ne0, hl_p1, hl_x⟩
  have hQpw := nodup_pairwise_ne hQ_nod
  have h12 : q1 ≠ q2 := List.pairwise_cons.mp hQpw |>.1 q2 List.mem_cons_self
  have h13 : q1 ≠ q3 := List.pairwise_cons.mp hQpw |>.1 q3 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h14 : q1 ≠ q4 := List.pairwise_cons.mp hQpw |>.1 q4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h15 : q1 ≠ q5 := List.pairwise_cons.mp hQpw |>.1 q5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h16 : q1 ≠ q6 := List.pairwise_cons.mp hQpw |>.1 q6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have h23 : q2 ≠ q3 := List.pairwise_cons.mp (List.pairwise_cons.mp hQpw).2 |>.1 q3 List.mem_cons_self
  have h24 : q2 ≠ q4 := List.pairwise_cons.mp (List.pairwise_cons.mp hQpw).2 |>.1 q4 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h25 : q2 ≠ q5 := List.pairwise_cons.mp (List.pairwise_cons.mp hQpw).2 |>.1 q5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h26 : q2 ≠ q6 := List.pairwise_cons.mp (List.pairwise_cons.mp hQpw).2 |>.1 q6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h34 : q3 ≠ q4 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hQpw).2).2 |>.1 q4 List.mem_cons_self
  have h35 : q3 ≠ q5 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hQpw).2).2 |>.1 q5 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h36 : q3 ≠ q6 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hQpw).2).2 |>.1 q6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h45 : q4 ≠ q5 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hQpw).2).2).2 |>.1 q5 List.mem_cons_self
  have h46 : q4 ≠ q6 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hQpw).2).2).2 |>.1 q6 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h56 : q5 ≠ q6 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hQpw).2).2).2).2 |>.1 q6 List.mem_cons_self
  have hLpw := nodup_pairwise_ne hL_nod
  have hm1_L := (List.mem_filter.mp hm1_L').1
  have hm2_L := (List.mem_filter.mp hm2_L').1
  have hm3_L := (List.mem_filter.mp hm3_L').1
  have hm4_L := (List.mem_filter.mp hm4_L').1
  have hd1_L := (List.mem_filter.mp hd1_L').1
  have hd2_L := (List.mem_filter.mp hd2_L').1
  have hd3_L := (List.mem_filter.mp hd3_L').1
  have h_not_three : ∀ m ∈ L', ∀ x ∈ P', ∀ y ∈ P', ∀ z ∈ P',
      onLine x m → onLine y m → onLine z m →
      (∃ u ∈ P', ∃ v ∈ P', u ≠ v ∧ ¬ onLine u m ∧ ¬ onLine v m ∧
        (∀ l ∈ L', l ≠ m → ∃ s ∈ P', s ≠ p1 ∧ (onLine s m ∧ onLine s l))) →
      ¬ onLine p1 m := by
    intro m hm_L' x _ y _ z _ _ _ _ ⟨u, hu, v, hv, huv, hum, hvm, hinter⟩ hp1m
    have hneq_p2 : ∃ w ∈ P', w ≠ p2 ∧ ¬ onLine w m := by
      by_cases hup2 : u = p2
      · exact ⟨v, hv, fun h => huv (hup2.trans h.symm), hvm⟩
      · exact ⟨u, hu, hup2, hum⟩
    obtain ⟨w, hw_P', hwp2, hwm⟩ := hneq_p2
    obtain ⟨lw, hlw_L', hlw_p1, hlw_w⟩ := hline_p1 w hw_P' hwp2
    have hlw_ne : lw ≠ m := fun h => hwm (h ▸ hlw_w)
    obtain ⟨s, hs_P', _, hsm, hslw⟩ := hinter lw hlw_L' hlw_ne
    have hp1s : p1 ≠ s := (ne_of_mem_erase hnd hs_P').symm
    exact hlw_ne (pair_unique_line_in_list hpw (List.mem_filter.mp hlw_L').1 (List.mem_filter.mp hm_L').1 hp1s hlw_p1 hslw hp1m hsm)
  -- Wait: for each 3-line m ∈ {m1, m2, m3, m4}, any l ∈ L' with l ≠ m shares one of m's 3 points!
  have hm1_inter : ∀ l ∈ L', l ≠ m1 → ∃ s ∈ P', s ≠ p1 ∧ onLine s m1 ∧ onLine s l := by
    intro l hl hne
    rcases List.mem_cons.mp (hL'_all l hl) with rfl | h1; exact absurd rfl hne
    rcases List.mem_cons.mp h1 with rfl | h2; exact ⟨q1, hq1_P', ne_of_mem_erase hnd hq1_P', hm1.1, hm2.1⟩
    rcases List.mem_cons.mp h2 with rfl | h3; exact ⟨q3, hq3_P', ne_of_mem_erase hnd hq3_P', hm1.2.1, hm3.2.1⟩
    rcases List.mem_cons.mp h3 with rfl | h4; exact ⟨q5, hq5_P', ne_of_mem_erase hnd hq5_P', hm1.2.2, hm4.2.2⟩
    rcases List.mem_cons.mp h4 with rfl | h5; exact ⟨q1, hq1_P', ne_of_mem_erase hnd hq1_P', hm1.1, hd1.1⟩
    rcases List.mem_cons.mp h5 with rfl | h6; exact ⟨q3, hq3_P', ne_of_mem_erase hnd hq3_P', hm1.2.1, hd2.1⟩
    rcases List.mem_singleton.mp h6 with rfl; exact ⟨q5, hq5_P', ne_of_mem_erase hnd hq5_P', hm1.2.2, hd3.1⟩
  have hm2_inter : ∀ l ∈ L', l ≠ m2 → ∃ s ∈ P', s ≠ p1 ∧ onLine s m2 ∧ onLine s l := by
    intro l hl hne
    rcases List.mem_cons.mp (hL'_all l hl) with rfl | h1; exact ⟨q1, hq1_P', ne_of_mem_erase hnd hq1_P', hm2.1, hm1.1⟩
    rcases List.mem_cons.mp h1 with rfl | h2; exact absurd rfl hne
    rcases List.mem_cons.mp h2 with rfl | h3; exact ⟨q6, hq6_P', ne_of_mem_erase hnd hq6_P', hm2.2.2, hm3.2.2⟩
    rcases List.mem_cons.mp h3 with rfl | h4; exact ⟨q4, hq4_P', ne_of_mem_erase hnd hq4_P', hm2.2.1, hm4.2.1⟩
    rcases List.mem_cons.mp h4 with rfl | h5; exact ⟨q1, hq1_P', ne_of_mem_erase hnd hq1_P', hm2.1, hd1.1⟩
    rcases List.mem_cons.mp h5 with rfl | h6; exact ⟨q4, hq4_P', ne_of_mem_erase hnd hq4_P', hm2.2.1, hd2.2⟩
    rcases List.mem_singleton.mp h6 with rfl; exact ⟨q6, hq6_P', ne_of_mem_erase hnd hq6_P', hm2.2.2, hd3.2⟩
  have hm3_inter : ∀ l ∈ L', l ≠ m3 → ∃ s ∈ P', s ≠ p1 ∧ onLine s m3 ∧ onLine s l := by
    intro l hl hne
    rcases List.mem_cons.mp (hL'_all l hl) with rfl | h1; exact ⟨q3, hq3_P', ne_of_mem_erase hnd hq3_P', hm3.2.1, hm1.2.1⟩
    rcases List.mem_cons.mp h1 with rfl | h2; exact ⟨q6, hq6_P', ne_of_mem_erase hnd hq6_P', hm3.2.2, hm2.2.2⟩
    rcases List.mem_cons.mp h2 with rfl | h3; exact absurd rfl hne
    rcases List.mem_cons.mp h3 with rfl | h4; exact ⟨q2, hq2_P', ne_of_mem_erase hnd hq2_P', hm3.1, hm4.1⟩
    rcases List.mem_cons.mp h4 with rfl | h5; exact ⟨q2, hq2_P', ne_of_mem_erase hnd hq2_P', hm3.1, hd1.2⟩
    rcases List.mem_cons.mp h5 with rfl | h6; exact ⟨q3, hq3_P', ne_of_mem_erase hnd hq3_P', hm3.2.1, hd2.1⟩
    rcases List.mem_singleton.mp h6 with rfl; exact ⟨q6, hq6_P', ne_of_mem_erase hnd hq6_P', hm3.2.2, hd3.2⟩
  have hm4_inter : ∀ l ∈ L', l ≠ m4 → ∃ s ∈ P', s ≠ p1 ∧ onLine s m4 ∧ onLine s l := by
    intro l hl hne
    rcases List.mem_cons.mp (hL'_all l hl) with rfl | h1; exact ⟨q5, hq5_P', ne_of_mem_erase hnd hq5_P', hm4.2.2, hm1.2.2⟩
    rcases List.mem_cons.mp h1 with rfl | h2; exact ⟨q4, hq4_P', ne_of_mem_erase hnd hq4_P', hm4.2.1, hm2.2.1⟩
    rcases List.mem_cons.mp h2 with rfl | h3; exact ⟨q2, hq2_P', ne_of_mem_erase hnd hq2_P', hm4.1, hm3.1⟩
    rcases List.mem_cons.mp h3 with rfl | h4; exact absurd rfl hne
    rcases List.mem_cons.mp h4 with rfl | h5; exact ⟨q2, hq2_P', ne_of_mem_erase hnd hq2_P', hm4.1, hd1.2⟩
    rcases List.mem_cons.mp h5 with rfl | h6; exact ⟨q4, hq4_P', ne_of_mem_erase hnd hq4_P', hm4.2.1, hd2.2⟩
    rcases List.mem_singleton.mp h6 with rfl; exact ⟨q5, hq5_P', ne_of_mem_erase hnd hq5_P', hm4.2.2, hd3.1⟩
  have h_not_m1 : ¬ onLine p1 m1 := by
    refine h_not_three m1 hm1_L' q1 hq1_P' q3 hq3_P' q5 hq5_P' hm1.1 hm1.2.1 hm1.2.2
      ⟨q2, hq2_P', q4, hq4_P', h24, fun hon => ?_, fun hon => ?_, hm1_inter⟩
    · exact List.pairwise_cons.mp hLpw |>.1 d1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (pair_unique_line_in_list hpw hm1_L hd1_L h12 hm1.1 hon hd1.1 hd1.2)
    · exact List.pairwise_cons.mp hLpw |>.1 d2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (pair_unique_line_in_list hpw hm1_L hd2_L h34 hm1.2.1 hon hd2.1 hd2.2)
  have h_not_m2 : ¬ onLine p1 m2 := by
    refine h_not_three m2 hm2_L' q1 hq1_P' q4 hq4_P' q6 hq6_P' hm2.1 hm2.2.1 hm2.2.2
      ⟨q2, hq2_P', q3, hq3_P', h23, fun hon => ?_, fun hon => ?_, hm2_inter⟩
    · exact List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2 |>.1 d1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (pair_unique_line_in_list hpw hm2_L hd1_L h12 hm2.1 hon hd1.1 hd1.2)
    · exact List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2 |>.1 d2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (pair_unique_line_in_list hpw hm2_L hd2_L h34.symm hm2.2.1 hon hd2.2 hd2.1)
  have h_not_m3 : ¬ onLine p1 m3 := by
    refine h_not_three m3 hm3_L' q2 hq2_P' q3 hq3_P' q6 hq6_P' hm3.1 hm3.2.1 hm3.2.2
      ⟨q1, hq1_P', q4, hq4_P', h14, fun hon => ?_, fun hon => ?_, hm3_inter⟩
    · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).2 |> List.pairwise_cons.mp |>.1 d1 (List.mem_cons_of_mem _ List.mem_cons_self)
        (pair_unique_line_in_list hpw hm3_L hd1_L h12.symm hm3.1 hon hd1.2 hd1.1)
    · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).2 |> List.pairwise_cons.mp |>.1 d2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (pair_unique_line_in_list hpw hm3_L hd2_L h34 hm3.2.1 hon hd2.1 hd2.2)
  have h_not_m4 : ¬ onLine p1 m4 := by
    refine h_not_three m4 hm4_L' q2 hq2_P' q4 hq4_P' q5 hq5_P' hm4.1 hm4.2.1 hm4.2.2
      ⟨q1, hq1_P', q3, hq3_P', h13, fun hon => ?_, fun hon => ?_, hm4_inter⟩
    · exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).2).2 |> List.pairwise_cons.mp |>.1 d1 List.mem_cons_self
        (pair_unique_line_in_list hpw hm4_L hd1_L h12.symm hm4.1 hon hd1.2 hd1.1)
    · exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).2).2 |> List.pairwise_cons.mp |>.1 d2 (List.mem_cons_of_mem _ List.mem_cons_self)
        (pair_unique_line_in_list hpw hm4_L hd2_L h34.symm hm4.2.1 hon hd2.2 hd2.1)
  have hp2_P' : p2 ∈ P' := mem_erase_of_ne_mem hp2 hp12.symm
  have hp2_in := hP'_all p2 hp2_P'
  have hpartner : ∀ p2' ∈ P', ∀ dp : Line K, dp ∈ [d1, d2, d3] → dp ∈ L' →
      p2' ≠ p2 → onLine p2 dp → onLine p2' dp → False := by
    intro p2' hp2'_P' dp hdp_in hdp_L' hne hon2 hon2'
    obtain ⟨lp, hlp_L', hlp_p1, hlp_p2'⟩ := hline_p1 p2' hp2'_P' hne
    rcases List.mem_cons.mp (hL'_all lp hlp_L') with rfl | h1; exact h_not_m1 hlp_p1
    rcases List.mem_cons.mp h1 with rfl | h2; exact h_not_m2 hlp_p1
    rcases List.mem_cons.mp h2 with rfl | h3; exact h_not_m3 hlp_p1
    rcases List.mem_cons.mp h3 with rfl | h4; exact h_not_m4 hlp_p1
    have hdisj : lp = dp := by
      rcases List.mem_cons.mp h4 with rfl | h5
      · rcases List.mem_cons.mp hdp_in with rfl | hdp1
        · rfl
        · rcases List.mem_cons.mp hdp1 with rfl | hdp2
          · exact False.elim (hdisj12 p2' hp2'_P' ⟨hlp_p2', hon2'⟩)
          · rw [List.mem_singleton.mp hdp2] at hon2'
            exact False.elim (hdisj13 p2' hp2'_P' ⟨hlp_p2', hon2'⟩)
      · rcases List.mem_cons.mp h5 with rfl | h6
        · rcases List.mem_cons.mp hdp_in with rfl | hdp1
          · exact False.elim (hdisj12 p2' hp2'_P' ⟨hon2', hlp_p2'⟩)
          · rcases List.mem_cons.mp hdp1 with rfl | hdp2
            · rfl
            · rw [List.mem_singleton.mp hdp2] at hon2'
              exact False.elim (hdisj23 p2' hp2'_P' ⟨hlp_p2', hon2'⟩)
        · rcases List.mem_singleton.mp h6 with rfl
          rcases List.mem_cons.mp hdp_in with rfl | hdp1
          · exact False.elim (hdisj13 p2' hp2'_P' ⟨hon2', hlp_p2'⟩)
          · rcases List.mem_cons.mp hdp1 with rfl | hdp2
            · exact False.elim (hdisj23 p2' hp2'_P' ⟨hon2', hlp_p2'⟩)
            · exact (List.mem_singleton.mp hdp2).symm
    subst hdisj
    exact hl0_not_L' ((pair_unique_line_in_list hpw (List.mem_filter.mp hdp_L').1 hl0 hp12 hlp_p1 hon2 h01 h02) ▸ hdp_L')
  rcases List.mem_cons.mp hp2_in with rfl | h1
  · exact hpartner q2 hq2_P' d1 List.mem_cons_self hd1_L' h12.symm hd1.1 hd1.2
  rcases List.mem_cons.mp h1 with rfl | h2
  · exact hpartner q1 hq1_P' d1 List.mem_cons_self hd1_L' h12 hd1.2 hd1.1
  rcases List.mem_cons.mp h2 with rfl | h3
  · exact hpartner q4 hq4_P' d2 (List.mem_cons_of_mem _ List.mem_cons_self) hd2_L' h34.symm hd2.1 hd2.2
  rcases List.mem_cons.mp h3 with rfl | h4
  · exact hpartner q3 hq3_P' d2 (List.mem_cons_of_mem _ List.mem_cons_self) hd2_L' h34 hd2.2 hd2.1
  rcases List.mem_cons.mp h4 with rfl | h5
  · exact hpartner q6 hq6_P' d3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hd3_L' h56.symm hd3.1 hd3.2
  · rcases List.mem_singleton.mp h5 with rfl
    exact hpartner q5 hq5_P' d3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hd3_L' h56 hd3.2 hd3.1

/-- Classification of `IsLinearSpaceList P L` with `|L| = |P| + 1`:
    either `(5, 6)` with two intersecting 3-lines, or `(6, 7)` complete quadrilateral. -/
theorem linear_space_n_eq_k_add_one_classification :
    ∀ k : Nat, ∀ P : List (Point K), ∀ L : List (Line K),
      P.length = k → IsLinearSpaceList P L → L.length = P.length + 1 →
      (P.length = 5 ∧ L.length = 6 ∧ IsFiveSixConfigList P L) ∨
      (P.length = 6 ∧ L.length = 7 ∧ IsQuadConfigList P L) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro P L hlen hls hadd
    obtain ⟨hnd, _, _, _, hnc⟩ := id hls
    obtain ⟨p1, hp1, p2, hp2, hp12, hord⟩ := sylvester_gallai_ordered_field P hnd hnc
    obtain ⟨l0, hl0, h01, h02, huniq0, hdeg0⟩ := line_through_ordinary_mem hls hp1 hp2 hp12 hord
    by_cases hcol' : ∃ l_all : Line K, ∀ q ∈ P.erase p1, onLine q l_all
    · obtain ⟨l_all, hcol⟩ := hcol'
      have ⟨heq, _⟩ := collinear_erase_is_nearPencil hls hp1 hcol
      omega
    · obtain ⟨hls', _, hL'_le⟩ := erase_pt_linear_space hls hl0 hdeg0 hp1 h01 hcol'
      let P' := P.erase p1
      let L' := L.filter (fun l => decide (2 ≤ (P'.filter (fun q => decide (onLine q l))).length))
      have hP'_len : P'.length + 1 = P.length := length_erase_of_mem_nodup hp1
      have hL'_le' : L'.length + 1 ≤ L.length := hL'_le
      have hde := debruijn_erdos_list P'.length P' L' rfl hls'
      have hcases : L'.length = P'.length ∨ L'.length = P'.length + 1 := by omega
      rcases hcases with heq' | hadd'
      · exact Or.inl (nearPencil_lift_add_one hls hadd hl0 hp1 hp2 hp12 h01 h02 huniq0 hls' (hde.2 heq') heq')
      · have hlt_k : P'.length < k := by omega
        rcases ih P'.length hlt_k P' L' rfl hls' hadd' with ⟨_, _, hfs'⟩ | ⟨_, _, hq'⟩
        · exact Or.inr (five_six_lift_add_one hls hadd hl0 hp1 hp2 hp12 h01 h02 huniq0 hfs')
        · exact False.elim (quad_lift_impossible hls hadd hl0 hp1 hp2 hp12 h01 h02 huniq0 hls' hq')

/-- **Haridis Conjecture / Linear-Space Classification over any LinearOrderedField**:
    Any arrangement `(P, L)` (`|P| ≥ 3`) that is a linear space is either a near-pencil
    (with `|L| = |P|`) or the isolated `(k, n) = (5, 6)` two-triple-line arrangement. -/
theorem haridis_linear_space_classification (A : Arrangement K) (hk : 3 ≤ A.points.length)
    (hls : IsLinearSpace A) :
    IsNearPencil A ∨ (A.points.length = 5 ∧ A.lines.length = 6) := by
  have hle_c1 := haridis_conjecture_1 A hk
  have hle_de := debruijn_erdos_ordered_field A hk hls
  have hcases : A.lines.length = A.points.length ∨ A.lines.length = A.points.length + 1 := by omega
  rcases hcases with heq | hadd
  · exact Or.inl (debruijn_erdos_equality_ordered_field A hk hls heq)
  · have hls_list := arrangement_isLinearSpaceList A hk hls
    rcases linear_space_n_eq_k_add_one_classification A.points.length A.points A.lines rfl hls_list hadd with
      ⟨h5, h6, _⟩ | ⟨_, _, hq⟩
    · exact Or.inr ⟨h5, h6⟩
    · exfalso
      obtain ⟨p1, p2, p3, p4, p5, p6, m1, m2, m3, m4, d1, d2, d3,
        hp1, hp2, hp3, hp4, hp5, hp6, hP_nod,
        hm1_L, hm2_L, hm3_L, hm4_L, hd1_L, hd2_L, hd3_L, _,
        hm1, hm2, hm3, hm4, hd1, hd2, hd3, hdisj12, hdisj13, _⟩ :=
        quad_disjoint_diagonals A.points_nodup A.lines_distinct hq
      have hPpw := nodup_pairwise_ne hP_nod
      have h34 : p3 ≠ p4 :=
        List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hPpw).2).2 |>.1 p4 List.mem_cons_self
      have hnp5 : ¬ onLine p5 d1 := fun hon => hdisj13 p5 hp5 ⟨hon, hd3.1⟩
      have hp12 : parallel d1 d2 := by
        by_cases hp : parallel d1 d2
        · exact hp
        · exfalso
          obtain ⟨q, hq_P, hq1, hq2⟩ := A.rule2 d1 hd1_L d2 hd2_L hp
          exact hdisj12 q hq_P ⟨hq1, hq2⟩
      have hp13 : parallel d1 d3 := by
        by_cases hp : parallel d1 d3
        · exact hp
        · exfalso
          obtain ⟨q, hq_P, hq1, hq3⟩ := A.rule2 d1 hd1_L d3 hd3_L hp
          exact hdisj13 q hq_P ⟨hq1, hq3⟩
      exact quadrilateral_diagonals_not_all_parallel h34 hd1.1 hd1.2 hd2.1 hd2.2 hd3.1 hd3.2 hnp5 hm1 hm2 hm3 hm4 hp12 hp13

/-- **Exact Haridis Characterization for `k > 5`**:
    Every arrangement `(P, L)` with `|P| > 5` over any `LinearOrderedField` is a linear space
    if and only if it is a near-pencil. -/
theorem haridis_linear_space_gt_five_iff_near_pencil (A : Arrangement K) (hk : 5 < A.points.length) :
    IsLinearSpace A ↔ IsNearPencil A := by
  constructor
  · intro hls
    rcases haridis_linear_space_classification A (by omega) hls with hnp | ⟨h5, _⟩
    · exact hnp
    · omega
  · intro hnp
    obtain ⟨l0, hl0, p0, hp0, hp0_not, hcov_l0, hoth⟩ := hnp
    constructor
    · intro u hu v hv huv
      by_cases hu0 : u = p0
      · subst hu0
        obtain ⟨l1, hl1, l2, hl2, hns12, hl1_v, hl2_v⟩ := A.rule1 v hv
        by_cases h1 : sameLine l1 l0
        · have h2 : ¬ sameLine l2 l0 := fun hs => hns12 (sameLine_trans h1 (sameLine_symm hs))
          exact ⟨l2, hl2, (hoth l2 hl2 h2).1, hl2_v⟩
        · exact ⟨l1, hl1, (hoth l1 hl1 h1).1, hl1_v⟩
      · by_cases hv0 : v = p0
        · subst hv0
          obtain ⟨l1, hl1, l2, hl2, hns12, hl1_u, hl2_u⟩ := A.rule1 u hu
          by_cases h1 : sameLine l1 l0
          · have h2 : ¬ sameLine l2 l0 := fun hs => hns12 (sameLine_trans h1 (sameLine_symm hs))
            exact ⟨l2, hl2, hl2_u, (hoth l2 hl2 h2).1⟩
          · exact ⟨l1, hl1, hl1_u, (hoth l1 hl1 h1).1⟩
        · exact ⟨l0, hl0, hcov_l0 u hu hu0, hcov_l0 v hv hv0⟩
    · intro l hl
      by_cases hs : sameLine l l0
      · let B := A.points.erase p0
        have hB_nd : B.Nodup := nodup_erase_of_nodup A.points A.points_nodup p0
        have hB_len : B.length + 1 = A.points.length := length_erase_of_mem_nodup hp0
        have hB_ge2 : 2 ≤ B.length := by omega
        obtain ⟨u, hu_B, v, hv_B, huv⟩ := two_distinct_in_list_ge2 B hB_nd hB_ge2
        have hu_P := List.mem_of_mem_erase hu_B
        have hv_P := List.mem_of_mem_erase hv_B
        have hu0 : u ≠ p0 := ne_of_mem_erase A.points_nodup hu_B
        have hv0 : v ≠ p0 := ne_of_mem_erase A.points_nodup hv_B
        exact ⟨u, hu_P, v, hv_P, huv, (onLine_congr hs u).mpr (hcov_l0 u hu_P hu0),
          (onLine_congr hs v).mpr (hcov_l0 v hv_P hv0)⟩
      · obtain ⟨hp0_l, p1, hp1_P, hp1_p0, _, hp1_l, _⟩ := hoth l hl hs
        exact ⟨p0, hp0, p1, hp1_P, hp1_p0.symm, hp0_l, hp1_l⟩

end LinearSpaces

/-! ### Section 8: Concrete Sharpness Families (`MyRat`) and `𝔽₂` Counterexamples (`F2`) -/

section ConcreteFamilies

def ratOfInt (z : Int) : MyRat := MyRat.mk z 1 (by decide)

def intPt (x y : Int) : Point MyRat := (ratOfInt x, ratOfInt y)

theorem ratOfInt_eq_iff {a b : Int} : ratOfInt a = ratOfInt b ↔ a = b := by
  constructor
  · intro h
    have he : ratEquiv ⟨a, 1, by decide⟩ ⟨b, 1, by decide⟩ := Quotient.exact h
    dsimp only [ratEquiv] at he
    change a * ((1 : Nat) : Int) = b * ((1 : Nat) : Int) at he
    omega
  · intro h
    rw [h]

theorem ratOfInt_zero : ratOfInt 0 = (𝟘 : MyRat) := rfl
theorem ratOfInt_one : ratOfInt 1 = (𝟙 : MyRat) := rfl

theorem ratOfInt_add (a b : Int) : ratOfInt a +ₖ ratOfInt b = ratOfInt (a + b) := by
  change MyRat.addR (ratOfInt a) (ratOfInt b) = ratOfInt (a + b)
  apply Quotient.sound
  change (a * ((1 : Nat) : Int) + b * ((1 : Nat) : Int)) * ((1 : Nat) : Int) =
    (a + b) * ((1 * 1 : Nat) : Int)
  omega

theorem ratOfInt_mul (a b : Int) : ratOfInt a *ₖ ratOfInt b = ratOfInt (a * b) := by
  change MyRat.mulR (ratOfInt a) (ratOfInt b) = ratOfInt (a * b)
  apply Quotient.sound
  change (a * b) * ((1 : Nat) : Int) = (a * b) * ((1 * 1 : Nat) : Int)
  omega

theorem intPt_inj {x1 y1 x2 y2 : Int} (h : intPt x1 y1 = intPt x2 y2) : x1 = x2 ∧ y1 = y2 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact ⟨ratOfInt_eq_iff.mp h1, ratOfInt_eq_iff.mp h2⟩

def mkIntLine (a b c : Int) (h : a ≠ 0 ∨ b ≠ 0) : Line MyRat :=
  ⟨ratOfInt a, ratOfInt b, ratOfInt c, by
    rcases h with ha | hb
    · exact Or.inl (fun hm => ha (ratOfInt_eq_iff.mp hm))
    · exact Or.inr (fun hm => hb (ratOfInt_eq_iff.mp hm))⟩

theorem onLine_mkIntLine_iff {x y a b c : Int} (h : a ≠ 0 ∨ b ≠ 0) :
    onLine (intPt x y) (mkIntLine a b c h) ↔ a * x + b * y = c := by
  dsimp only [onLine, intPt, mkIntLine]
  rw [ratOfInt_mul, ratOfInt_mul, ratOfInt_add, ratOfInt_eq_iff]

theorem parallel_mkIntLine_iff {a1 b1 c1 a2 b2 c2 : Int}
    (h1 : a1 ≠ 0 ∨ b1 ≠ 0) (h2 : a2 ≠ 0 ∨ b2 ≠ 0) :
    parallel (mkIntLine a1 b1 c1 h1) (mkIntLine a2 b2 c2 h2) ↔ a1 * b2 = a2 * b1 := by
  dsimp only [parallel, mkIntLine]
  rw [ratOfInt_mul, ratOfInt_mul, ratOfInt_eq_iff]

theorem not_sameLine_mkIntLine_of_det {a1 b1 c1 a2 b2 c2 : Int}
    (h1 : a1 ≠ 0 ∨ b1 ≠ 0) (h2 : a2 ≠ 0 ∨ b2 ≠ 0)
    (hdet : a1 * b2 ≠ a2 * b1 ∨ a1 * c2 ≠ a2 * c1 ∨ b1 * c2 ≠ b2 * c1) :
    ¬ sameLine (mkIntLine a1 b1 c1 h1) (mkIntLine a2 b2 c2 h2) := by
  intro ⟨t, _, ha, hb, hc⟩
  have e1 : (mkIntLine a1 b1 c1 h1).a *ₖ (mkIntLine a2 b2 c2 h2).b =
      (mkIntLine a2 b2 c2 h2).a *ₖ (mkIntLine a1 b1 c1 h1).b := by
    rw [ha, hb]; ac_rfl
  have e2 : (mkIntLine a1 b1 c1 h1).a *ₖ (mkIntLine a2 b2 c2 h2).c =
      (mkIntLine a2 b2 c2 h2).a *ₖ (mkIntLine a1 b1 c1 h1).c := by
    rw [ha, hc]; ac_rfl
  have e3 : (mkIntLine a1 b1 c1 h1).b *ₖ (mkIntLine a2 b2 c2 h2).c =
      (mkIntLine a2 b2 c2 h2).b *ₖ (mkIntLine a1 b1 c1 h1).c := by
    rw [hb, hc]; ac_rfl
  dsimp only [mkIntLine] at e1 e2 e3
  rw [ratOfInt_mul, ratOfInt_mul, ratOfInt_eq_iff] at e1 e2 e3
  rcases hdet with d1 | d2 | d3
  · exact d1 e1
  · exact d2 e2
  · exact d3 e3

theorem pairwise_map_of {α β : Type} {l : List α} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → β} (hl : l.Pairwise R) (h : ∀ a b, R a b → S (f a) (f b)) :
    (l.map f).Pairwise S := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hl
    exact List.pairwise_cons.mpr ⟨fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact h x z (h1 z hz), ih h2⟩

theorem pairwise_append_of {α : Type} {l1 l2 : List α} {R : α → α → Prop}
    (h1 : l1.Pairwise R) (h2 : l2.Pairwise R) (hcross : ∀ a ∈ l1, ∀ b ∈ l2, R a b) :
    (l1 ++ l2).Pairwise R := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp h1
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hxs (fun a ha b hb => hcross a (List.mem_cons_of_mem _ ha) b hb)⟩
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact hx y hy1
    · exact hcross x List.mem_cons_self y hy2

theorem range_pairwise_lt (m : Nat) : (List.range m).Pairwise (· < ·) := by
  induction m with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [List.range_succ]
    refine pairwise_append_of ih (List.pairwise_cons.mpr ⟨by simp, List.Pairwise.nil⟩) ?_
    intro a ha b hb
    rw [List.mem_singleton.mp hb]
    exact List.mem_range.mp ha

theorem slopeReps_of_pairwise_not_parallel {K : Type} [CommField K] (L : List (Line K))
    (hpw : L.Pairwise (fun l1 l2 => ¬ parallel l1 l2)) : slopeReps L = L := by
  classical
  induction L with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hpw
    dsimp [slopeReps]
    have hnone : ¬ ∃ l' ∈ xs, parallel x l' := fun ⟨y, hy, hpar⟩ => h1 y hy hpar
    rw [ite_neg hnone, ih h2]

theorem slopeReps_all_parallel_nonempty {K : Type} [CommField K] (L : List (Line K))
    (hne : L ≠ []) (hall : ∀ a ∈ L, ∀ b ∈ L, parallel a b) :
    ∃ r ∈ L, slopeReps L = [r] := by
  classical
  induction L with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      dsimp [slopeReps]
    | cons y ys =>
      have hall' : ∀ a ∈ y :: ys, ∀ b ∈ y :: ys, parallel a b :=
        fun a ha b hb => hall a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      obtain ⟨r, hr_mem, hr_eq⟩ := ih (by simp) hall'
      refine ⟨r, List.mem_cons_of_mem _ hr_mem, ?_⟩
      dsimp [slopeReps]
      have hex : ∃ l' ∈ y :: ys, parallel x l' :=
        ⟨y, List.mem_cons_self, hall x List.mem_cons_self y (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      rw [ite_pos hex]
      exact hr_eq

theorem filter_len_eq_of_all {α : Type} (l : List α) (p : α → Bool) (h : ∀ x ∈ l, p x = true) :
    (l.filter p).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp [List.filter]
    rw [h x List.mem_cons_self]
    dsimp only [List.length]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-! #### 1. Parametric Near-Pencil & Augmented Near-Pencil (`MyRat`) -/

def nearPencilPts (m : Nat) : List (Point MyRat) :=
  intPt 0 1 :: (List.range m).map (fun (i : Nat) => intPt (i : Int) 0)

def nearPencilLines (m : Nat) : List (Line MyRat) :=
  mkIntLine 0 1 0 (Or.inr (by decide)) ::
    (List.range m).map (fun (i : Nat) => mkIntLine 1 (i : Int) (i : Int) (Or.inl (by decide)))

theorem nearPencilPts_nodup (m : Nat) : (nearPencilPts m).Nodup := by
  refine List.nodup_cons.mpr ⟨fun hm => ?_, ?_⟩
  · obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
    have ⟨_, h0⟩ := intPt_inj hi
    omega
  · refine nodup_of_pairwise_irrefl (R := fun (u v : Point MyRat) => u ≠ v) (fun _ hx => hx rfl) ?_
    exact pairwise_map_of (S := fun (u v : Point MyRat) => u ≠ v) (range_pairwise_lt m) (fun a b hab heq => by
      have ⟨h1, _⟩ := intPt_inj heq
      omega)

theorem nearPencilLines_pairwise_not_parallel (m : Nat) :
    (nearPencilLines m).Pairwise (fun l1 l2 => ¬ parallel l1 l2) := by
  refine List.pairwise_cons.mpr ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    rw [parallel_mkIntLine_iff]
    omega
  · exact pairwise_map_of (S := fun l1 l2 => ¬ parallel l1 l2) (range_pairwise_lt m) (fun a b hab => by
      rw [parallel_mkIntLine_iff]
      omega)

theorem nearPencilLines_distinct (m : Nat) :
    (nearPencilLines m).Pairwise (fun l1 l2 => ¬ sameLine l1 l2) := by
  refine List.pairwise_cons.mpr ⟨fun l hl hs => ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact not_sameLine_mkIntLine_of_det _ _ (Or.inl (by omega)) hs
  · exact pairwise_map_of (S := fun l1 l2 => ¬ sameLine l1 l2) (range_pairwise_lt m) (fun a b hab =>
      not_sameLine_mkIntLine_of_det _ _ (Or.inl (by omega)))

def nearPencilArr (m : Nat) (hm : 2 ≤ m) : Arrangement MyRat where
  lines := nearPencilLines m
  points := nearPencilPts m
  lines_distinct := nearPencilLines_distinct m
  points_nodup := nearPencilPts_nodup m
  rule1 p hp := by
    rcases List.mem_cons.mp hp with rfl | hmem
    · refine ⟨mkIntLine 1 0 0 (Or.inl (by decide)),
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(0 : Nat), List.mem_range.mpr (by omega), rfl⟩),
        mkIntLine 1 1 1 (Or.inl (by decide)),
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(1 : Nat), List.mem_range.mpr (by omega), rfl⟩),
        not_sameLine_mkIntLine_of_det _ _ (Or.inl (by omega)), ?_, ?_⟩
      · rw [onLine_mkIntLine_iff]; omega
      · rw [onLine_mkIntLine_iff]; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
      refine ⟨mkIntLine 0 1 0 (Or.inr (by decide)), List.mem_cons_self,
        mkIntLine 1 (i : Int) (i : Int) (Or.inl (by decide)),
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩),
        not_sameLine_mkIntLine_of_det _ _ (Or.inl (by omega)), ?_, ?_⟩
      · rw [onLine_mkIntLine_iff]; omega
      · rw [onLine_mkIntLine_iff]; omega
  rule2 l1 hl1 l2 hl2 hnp := by
    have hp_0i : ∀ i : Nat, i ∈ List.range m →
        onLine (intPt (i : Int) 0) (mkIntLine 0 1 0 (Or.inr (by decide))) ∧
        onLine (intPt (i : Int) 0) (mkIntLine 1 (i : Int) (i : Int) (Or.inl (by decide))) := by
      intro i _
      constructor
      · rw [onLine_mkIntLine_iff]; omega
      · rw [onLine_mkIntLine_iff]; omega
    have hp_top : ∀ i : Nat,
        onLine (intPt 0 1) (mkIntLine 1 (i : Int) (i : Int) (Or.inl (by decide))) := by
      intro i; rw [onLine_mkIntLine_iff]; omega
    rcases List.mem_cons.mp hl1 with rfl | hm1
    · rcases List.mem_cons.mp hl2 with rfl | hm2
      · exact False.elim (hnp (parallel_refl _))
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm2
        exact ⟨intPt (i : Int) 0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩), hp_0i i hi⟩
    · rcases List.mem_cons.mp hl2 with rfl | hm2
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm1
        exact ⟨intPt (i : Int) 0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩),
          (hp_0i i hi).2, (hp_0i i hi).1⟩
      · exact ⟨intPt 0 1, List.mem_cons_self,
          by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm1; exact hp_top i,
          by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm2; exact hp_top j⟩

theorem nearPencil_valid (m : Nat) (hm : 2 ≤ m) :
    (nearPencilArr m hm).points.length = m + 1 ∧
    (nearPencilArr m hm).lines.length = m + 1 ∧
    IsLinearSpace (nearPencilArr m hm) ∧
    IsNearPencil (nearPencilArr m hm) ∧
    numSlopes (nearPencilArr m hm).lines = m + 1 := by
  have hplen : (nearPencilArr m hm).points.length = m + 1 := by
    dsimp [nearPencilArr, nearPencilPts]
    rw [List.length_map, List.length_range]
  have hllen : (nearPencilArr m hm).lines.length = m + 1 := by
    dsimp [nearPencilArr, nearPencilLines]
    rw [List.length_map, List.length_range]
  have hsl : numSlopes (nearPencilArr m hm).lines = m + 1 := by
    dsimp [numSlopes, nearPencilArr]
    rw [slopeReps_of_pairwise_not_parallel _ (nearPencilLines_pairwise_not_parallel m)]
    dsimp [nearPencilLines]
    rw [List.length_map, List.length_range]
  have hnp : IsNearPencil (nearPencilArr m hm) := by
    refine ⟨mkIntLine 0 1 0 (Or.inr (by decide)), List.mem_cons_self,
      intPt 0 1, List.mem_cons_self, ?_, ?_, ?_⟩
    · rw [onLine_mkIntLine_iff]; omega
    · intro p hp hne
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact absurd rfl hne
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
        rw [onLine_mkIntLine_iff]; omega
    · intro l hl hns
      rcases List.mem_cons.mp hl with rfl | hmem
      · exact absurd (sameLine_refl _) hns
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
        refine ⟨by rw [onLine_mkIntLine_iff]; omega,
          intPt (i : Int) 0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩),
          fun h => by have := (intPt_inj h).2; omega,
          by rw [onLine_mkIntLine_iff]; omega,
          by rw [onLine_mkIntLine_iff]; omega, ?_⟩
        intro q hq hql
        rcases List.mem_cons.mp hq with rfl | hqmem
        · exact Or.inl rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hqmem
          rw [onLine_mkIntLine_iff] at hql
          have hij : j = i := by omega
          exact Or.inr (by rw [hij])
  have hls : IsLinearSpace (nearPencilArr m hm) := by
    refine ⟨fun u hu v hv huv => ?_, fun l hl => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hum
      · rcases List.mem_cons.mp hv with rfl | hvm
        · exact absurd rfl huv
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hvm
          exact ⟨mkIntLine 1 (i : Int) (i : Int) (Or.inl (by decide)),
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩),
            by rw [onLine_mkIntLine_iff]; omega, by rw [onLine_mkIntLine_iff]; omega⟩
      · rcases List.mem_cons.mp hv with rfl | hvm
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hum
          exact ⟨mkIntLine 1 (i : Int) (i : Int) (Or.inl (by decide)),
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩),
            by rw [onLine_mkIntLine_iff]; omega, by rw [onLine_mkIntLine_iff]; omega⟩
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hum
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hvm
          exact ⟨mkIntLine 0 1 0 (Or.inr (by decide)), List.mem_cons_self,
            by rw [onLine_mkIntLine_iff]; omega, by rw [onLine_mkIntLine_iff]; omega⟩
    · rcases List.mem_cons.mp hl with rfl | hmem
      · exact ⟨intPt ((0 : Nat) : Int) 0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(0 : Nat), List.mem_range.mpr (by omega), rfl⟩),
          intPt ((1 : Nat) : Int) 0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(1 : Nat), List.mem_range.mpr (by omega), rfl⟩),
          fun h => by have := (intPt_inj h).1; omega,
          by rw [onLine_mkIntLine_iff]; omega, by rw [onLine_mkIntLine_iff]; omega⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
        exact ⟨intPt 0 1, List.mem_cons_self,
          intPt (i : Int) 0, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩),
          fun h => by have := (intPt_inj h).2; omega,
          by rw [onLine_mkIntLine_iff]; omega, by rw [onLine_mkIntLine_iff]; omega⟩
  exact ⟨hplen, hllen, hls, hnp, hsl⟩

def augmentedNearPencilArr (m : Nat) (hm : 2 ≤ m) : Arrangement MyRat where
  lines := mkIntLine 0 1 1 (Or.inr (by decide)) :: nearPencilLines m
  points := nearPencilPts m
  lines_distinct := by
    refine List.pairwise_cons.mpr ⟨fun l hl hs => ?_, nearPencilLines_distinct m⟩
    rcases List.mem_cons.mp hl with rfl | hm'
    · exact not_sameLine_mkIntLine_of_det _ _ (Or.inr (Or.inr (by omega))) hs
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm'
      exact not_sameLine_mkIntLine_of_det _ _ (Or.inl (by omega)) hs
  points_nodup := nearPencilPts_nodup m
  rule1 p hp := by
    obtain ⟨l1, hl1, l2, hl2, hns, h1, h2⟩ := (nearPencilArr m hm).rule1 p hp
    exact ⟨l1, List.mem_cons_of_mem _ hl1, l2, List.mem_cons_of_mem _ hl2, hns, h1, h2⟩
  rule2 l1 hl1 l2 hl2 hnp := by
    rcases List.mem_cons.mp hl1 with rfl | hm1
    · rcases List.mem_cons.mp hl2 with rfl | hm2
      · exact False.elim (hnp (parallel_refl _))
      · rcases List.mem_cons.mp hm2 with rfl | hm2'
        · exact False.elim (hnp (by rw [parallel_mkIntLine_iff]))
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm2'
          exact ⟨intPt 0 1, List.mem_cons_self,
            by rw [onLine_mkIntLine_iff]; omega, by rw [onLine_mkIntLine_iff]; omega⟩
    · rcases List.mem_cons.mp hl2 with rfl | hm2
      · rcases List.mem_cons.mp hm1 with rfl | hm1'
        · exact False.elim (hnp (by rw [parallel_mkIntLine_iff]))
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm1'
          exact ⟨intPt 0 1, List.mem_cons_self,
            by rw [onLine_mkIntLine_iff]; omega, by rw [onLine_mkIntLine_iff]; omega⟩
      · exact (nearPencilArr m hm).rule2 l1 hm1 l2 hm2 hnp

theorem augmentedNearPencil_valid (m : Nat) (hm : 2 ≤ m) :
    (augmentedNearPencilArr m hm).points.length = m + 1 ∧
    (augmentedNearPencilArr m hm).lines.length = (m + 1) + 1 ∧
    numSlopes (augmentedNearPencilArr m hm).lines = m + 1 := by
  have hplen : (augmentedNearPencilArr m hm).points.length = m + 1 := by
    dsimp [augmentedNearPencilArr, nearPencilPts]
    rw [List.length_map, List.length_range]
  have hllen : (augmentedNearPencilArr m hm).lines.length = (m + 1) + 1 := by
    dsimp [augmentedNearPencilArr, nearPencilLines]
    rw [List.length_map, List.length_range]
  have hsl : numSlopes (augmentedNearPencilArr m hm).lines = m + 1 := by
    classical
    dsimp [numSlopes, augmentedNearPencilArr, slopeReps]
    have hpar : ∃ l' ∈ nearPencilLines m,
        parallel (mkIntLine 0 1 1 (Or.inr (by decide))) l' :=
      ⟨mkIntLine 0 1 0 (Or.inr (by decide)), List.mem_cons_self,
        by rw [parallel_mkIntLine_iff]⟩
    rw [ite_pos hpar]
    rw [slopeReps_of_pairwise_not_parallel _ (nearPencilLines_pairwise_not_parallel m)]
    dsimp [nearPencilLines]
    rw [List.length_map, List.length_range]
  exact ⟨hplen, hllen, hsl⟩

/-! #### 2. Parametric Railtrack Arrangement (`MyRat`, sharp `numSlopes = 2`) -/

def railtrackPts (m : Nat) : List (Point MyRat) :=
  (List.range m).map (fun (i : Nat) => intPt (i : Int) 0) ++
  (List.range m).map (fun (i : Nat) => intPt (i : Int) 1)

def railtrackLines (m : Nat) : List (Line MyRat) :=
  mkIntLine 0 1 0 (Or.inr (by decide)) ::
  mkIntLine 0 1 1 (Or.inr (by decide)) ::
  (List.range m).map (fun (i : Nat) => mkIntLine 1 0 (i : Int) (Or.inl (by decide)))

theorem railtrackPts_nodup (m : Nat) : (railtrackPts m).Nodup := by
  refine nodup_of_pairwise_irrefl (R := fun (u v : Point MyRat) => u ≠ v) (fun _ hx => hx rfl) ?_
  refine pairwise_append_of ?_ ?_ ?_
  · exact pairwise_map_of (S := fun (u v : Point MyRat) => u ≠ v) (range_pairwise_lt m) (fun a b hab heq => by
      have := (intPt_inj heq).1; omega)
  · exact pairwise_map_of (S := fun (u v : Point MyRat) => u ≠ v) (range_pairwise_lt m) (fun a b hab heq => by
      have := (intPt_inj heq).1; omega)
  · intro x hx y hy heq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    have := (intPt_inj heq).2; omega

theorem railtrackLines_distinct (m : Nat) :
    (railtrackLines m).Pairwise (fun l1 l2 => ¬ sameLine l1 l2) := by
  refine List.pairwise_cons.mpr ⟨fun l hl hs => ?_, List.pairwise_cons.mpr ⟨fun l hl hs => ?_, ?_⟩⟩
  · rcases List.mem_cons.mp hl with rfl | hm'
    · exact not_sameLine_mkIntLine_of_det _ _ (Or.inr (Or.inr (by omega))) hs
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm'
      exact not_sameLine_mkIntLine_of_det _ _ (Or.inl (by omega)) hs
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact not_sameLine_mkIntLine_of_det _ _ (Or.inl (by omega)) hs
  · exact pairwise_map_of (S := fun l1 l2 => ¬ sameLine l1 l2) (range_pairwise_lt m) (fun a b hab =>
      not_sameLine_mkIntLine_of_det _ _ (Or.inr (Or.inl (by omega))))

def railtrackArr (m : Nat) (_hm : 2 ≤ m) : Arrangement MyRat where
  lines := railtrackLines m
  points := railtrackPts m
  lines_distinct := railtrackLines_distinct m
  points_nodup := railtrackPts_nodup m
  rule1 p hp := by
    rcases List.mem_append.mp hp with h0 | h1
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h0
      refine ⟨mkIntLine 0 1 0 (Or.inr (by decide)), List.mem_cons_self,
        mkIntLine 1 0 (i : Int) (Or.inl (by decide)),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩)),
        not_sameLine_mkIntLine_of_det _ _ (Or.inl (by omega)),
        by rw [onLine_mkIntLine_iff]; omega, by rw [onLine_mkIntLine_iff]; omega⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
      refine ⟨mkIntLine 0 1 1 (Or.inr (by decide)), List.mem_cons_of_mem _ List.mem_cons_self,
        mkIntLine 1 0 (i : Int) (Or.inl (by decide)),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩)),
        not_sameLine_mkIntLine_of_det _ _ (Or.inl (by omega)),
        by rw [onLine_mkIntLine_iff]; omega, by rw [onLine_mkIntLine_iff]; omega⟩
  rule2 l1 hl1 l2 hl2 hnp := by
    have hmeet0 : ∀ i ∈ List.range m,
        onLine (intPt (i : Int) 0) (mkIntLine 0 1 0 (Or.inr (by decide))) ∧
        onLine (intPt (i : Int) 0) (mkIntLine 1 0 (i : Int) (Or.inl (by decide))) := fun i _ =>
      ⟨by rw [onLine_mkIntLine_iff]; omega, by rw [onLine_mkIntLine_iff]; omega⟩
    have hmeet1 : ∀ i ∈ List.range m,
        onLine (intPt (i : Int) 1) (mkIntLine 0 1 1 (Or.inr (by decide))) ∧
        onLine (intPt (i : Int) 1) (mkIntLine 1 0 (i : Int) (Or.inl (by decide))) := fun i _ =>
      ⟨by rw [onLine_mkIntLine_iff]; omega, by rw [onLine_mkIntLine_iff]; omega⟩
    rcases List.mem_cons.mp hl1 with rfl | h1a
    · rcases List.mem_cons.mp hl2 with rfl | h2a
      · exact False.elim (hnp (parallel_refl _))
      · rcases List.mem_cons.mp h2a with rfl | h2b
        · exact False.elim (hnp (by rw [parallel_mkIntLine_iff]))
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h2b
          exact ⟨intPt (i : Int) 0, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, hi, rfl⟩)), hmeet0 i hi⟩
    · rcases List.mem_cons.mp hl2 with rfl | h2a
      · rcases List.mem_cons.mp h1a with rfl | h1b
        · exact False.elim (hnp (by rw [parallel_mkIntLine_iff]))
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1b
          exact ⟨intPt (i : Int) 0, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, hi, rfl⟩)),
            (hmeet0 i hi).2, (hmeet0 i hi).1⟩
      · rcases List.mem_cons.mp h1a with rfl | h1b
        · rcases List.mem_cons.mp h2a with rfl | h2b
          · exact False.elim (hnp (parallel_refl _))
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h2b
            exact ⟨intPt (i : Int) 1, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, hi, rfl⟩)), hmeet1 i hi⟩
        · rcases List.mem_cons.mp h2a with rfl | h2b
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1b
            exact ⟨intPt (i : Int) 1, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, hi, rfl⟩)),
              (hmeet1 i hi).2, (hmeet1 i hi).1⟩
          · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1b
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2b
            exact False.elim (hnp (by rw [parallel_mkIntLine_iff]))

theorem railtrack_valid (m : Nat) (hm : 2 ≤ m) :
    (railtrackArr m hm).points.length = 2 * m ∧
    (railtrackArr m hm).lines.length = m + 2 ∧
    numSlopes (railtrackArr m hm).lines = 2 := by
  have hplen : (railtrackArr m hm).points.length = 2 * m := by
    dsimp [railtrackArr, railtrackPts]
    rw [List.length_append, List.length_map, List.length_map, List.length_range]; omega
  have hllen : (railtrackArr m hm).lines.length = m + 2 := by
    dsimp [railtrackArr, railtrackLines]
    rw [List.length_map, List.length_range]
  let V := (List.range m).map (fun (i : Nat) => mkIntLine 1 0 (i : Int) (Or.inl (by decide)))
  have hV_ne : V ≠ [] := by
    intro heq
    have h0 := congrArg List.length heq
    dsimp [V] at h0
    rw [List.length_map, List.length_range] at h0
    omega
  have hV_all : ∀ a ∈ V, ∀ b ∈ V, parallel a b := by
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    rw [parallel_mkIntLine_iff]
  obtain ⟨_, _, hrv_reps⟩ := slopeReps_all_parallel_nonempty V hV_ne hV_all
  have hsl : numSlopes (railtrackArr m hm).lines = 2 := by
    classical
    dsimp [numSlopes, railtrackArr, railtrackLines, slopeReps]
    have hpar0 : ∃ l' ∈ mkIntLine 0 1 1 (Or.inr (by decide)) :: V,
        parallel (mkIntLine 0 1 0 (Or.inr (by decide))) l' :=
      ⟨mkIntLine 0 1 1 (Or.inr (by decide)), List.mem_cons_self, by rw [parallel_mkIntLine_iff]⟩
    have hnp1 : ¬ ∃ l' ∈ V, parallel (mkIntLine 0 1 1 (Or.inr (by decide))) l' := by
      intro ⟨l', hl', hp⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl'
      rw [parallel_mkIntLine_iff] at hp
      omega
    rw [ite_pos hpar0, ite_neg hnp1, hrv_reps]
    rfl
  exact ⟨hplen, hllen, hsl⟩

/-! #### 3. Isolated `(k, n) = (5, 6)` Linear Space & `(4, 5)` `|T| = 2` Example (`MyRat`) -/

def onRawInt (p : Int × Int) (l : Int × Int × Int) : Bool :=
  l.1 * p.1 + l.2.1 * p.2 == l.2.2

def parRawInt (l1 l2 : Int × Int × Int) : Bool :=
  l1.1 * l2.2.1 == l2.1 * l1.2.1

def sameRawInt (l1 l2 : Int × Int × Int) : Bool :=
  parRawInt l1 l2 && (l1.1 * l2.2.2 == l2.1 * l1.2.2) && (l1.2.1 * l2.2.2 == l2.2.1 * l1.2.2)

structure RawIntLine where
  a : Int
  b : Int
  c : Int
  nz : a ≠ 0 ∨ b ≠ 0

def RawIntLine.toTriple (l : RawIntLine) : Int × Int × Int := (l.a, l.b, l.c)

def RawIntLine.toLine (l : RawIntLine) : Line MyRat := mkIntLine l.a l.b l.c l.nz

theorem onLine_toLine_iff (p : Int × Int) (l : RawIntLine) :
    onLine (intPt p.1 p.2) l.toLine ↔ onRawInt p l.toTriple = true := by
  dsimp [RawIntLine.toLine, RawIntLine.toTriple, onRawInt]
  rw [onLine_mkIntLine_iff, beq_iff_eq]

theorem parallel_toLine_iff (l1 l2 : RawIntLine) :
    parallel l1.toLine l2.toLine ↔ parRawInt l1.toTriple l2.toTriple = true := by
  dsimp [RawIntLine.toLine, RawIntLine.toTriple, parRawInt]
  rw [parallel_mkIntLine_iff, beq_iff_eq]

theorem not_sameLine_toLine_of (l1 l2 : RawIntLine) (h : sameRawInt l1.toTriple l2.toTriple = false) :
    ¬ sameLine l1.toLine l2.toLine := by
  apply not_sameLine_mkIntLine_of_det l1.nz l2.nz
  dsimp [sameRawInt, parRawInt, RawIntLine.toTriple] at h
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
  rcases h with (h1 | h2) | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

def mkRawArrangement (pts : List (Int × Int)) (lines : List RawIntLine)
    (hnd : pts.Nodup)
    (hpw : (lines.map RawIntLine.toTriple).Pairwise (fun l1 l2 => !sameRawInt l1 l2))
    (hr1 : pts.all (fun p => lines.any (fun l1 => lines.any (fun l2 =>
      !sameRawInt l1.toTriple l2.toTriple && onRawInt p l1.toTriple && onRawInt p l2.toTriple))) = true)
    (hr2 : lines.all (fun l1 => lines.all (fun l2 =>
      parRawInt l1.toTriple l2.toTriple || pts.any (fun p => onRawInt p l1.toTriple && onRawInt p l2.toTriple))) = true) :
    Arrangement MyRat where
  lines := lines.map RawIntLine.toLine
  points := pts.map (fun p => intPt p.1 p.2)
  lines_distinct := by
    have h1 : ∀ ls : List RawIntLine,
        (ls.map RawIntLine.toTriple).Pairwise (fun a b => !sameRawInt a b) →
        (ls.map RawIntLine.toLine).Pairwise (fun a b => ¬ sameLine a b) := by
      intro ls hs
      induction ls with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
        dsimp only [List.map] at hs ⊢
        obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hxs⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        have hfalse := hx z.toTriple (List.mem_map.mpr ⟨z, hz, rfl⟩)
        have hsr : sameRawInt x.toTriple z.toTriple = false := by
          cases hf : sameRawInt x.toTriple z.toTriple
          · rfl
          · simp [hf] at hfalse
        exact not_sameLine_toLine_of x z hsr
    exact h1 lines hpw
  points_nodup := by
    refine map_nodup_of_inj hnd (fun a _ b _ heq => ?_)
    have ⟨h1, h2⟩ := intPt_inj heq
    cases a; cases b; dsimp only at h1 h2; rw [h1, h2]
  rule1 p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hq_true := List.all_eq_true.mp hr1 q hq
    obtain ⟨l1, hl1, hl1_ok⟩ := List.any_eq_true.mp hq_true
    obtain ⟨l2, hl2, hl2_ok⟩ := List.any_eq_true.mp hl1_ok
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl2_ok
    exact ⟨l1.toLine, List.mem_map.mpr ⟨l1, hl1, rfl⟩,
      l2.toLine, List.mem_map.mpr ⟨l2, hl2, rfl⟩,
      not_sameLine_toLine_of l1 l2 hl2_ok.1.1,
      (onLine_toLine_iff q l1).mpr hl2_ok.1.2,
      (onLine_toLine_iff q l2).mpr hl2_ok.2⟩
  rule2 l1 hl1 l2 hl2 hnp := by
    obtain ⟨r1, hr1_mem, rfl⟩ := List.mem_map.mp hl1
    obtain ⟨r2, hr2_mem, rfl⟩ := List.mem_map.mp hl2
    have hr2_ok := List.all_eq_true.mp (List.all_eq_true.mp hr2 r1 hr1_mem) r2 hr2_mem
    rcases Bool.or_eq_true_iff.mp hr2_ok with hpar | hex
    · exact absurd ((parallel_toLine_iff r1 r2).mpr hpar) hnp
    · obtain ⟨q, hq, hqs⟩ := List.any_eq_true.mp hex
      rcases Bool.and_eq_true _ _ |>.mp hqs with ⟨h1, h2⟩
      exact ⟨intPt q.1 q.2, List.mem_map.mpr ⟨q, hq, rfl⟩,
        (onLine_toLine_iff q r1).mpr h1, (onLine_toLine_iff q r2).mpr h2⟩

theorem mkRawArrangement_isLinearSpace (pts : List (Int × Int)) (lines : List RawIntLine)
    (hnd : pts.Nodup)
    (hpw : (lines.map RawIntLine.toTriple).Pairwise (fun l1 l2 => !sameRawInt l1 l2))
    (hr1 : pts.all (fun p => lines.any (fun l1 => lines.any (fun l2 =>
      !sameRawInt l1.toTriple l2.toTriple && onRawInt p l1.toTriple && onRawInt p l2.toTriple))) = true)
    (hr2 : lines.all (fun l1 => lines.all (fun l2 =>
      parRawInt l1.toTriple l2.toTriple || pts.any (fun p => onRawInt p l1.toTriple && onRawInt p l2.toTriple))) = true)
    (hcov : pts.all (fun p1 => pts.all (fun p2 =>
      (p1 == p2) || lines.any (fun l => onRawInt p1 l.toTriple && onRawInt p2 l.toTriple))) = true)
    (hdeg : lines.all (fun l => pts.any (fun p1 => pts.any (fun p2 =>
      (p1 != p2) && onRawInt p1 l.toTriple && onRawInt p2 l.toTriple))) = true) :
    IsLinearSpace (mkRawArrangement pts lines hnd hpw hr1 hr2) := by
  constructor
  · intro u hu v hv huv
    obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hu
    obtain ⟨p2, hp2, rfl⟩ := List.mem_map.mp hv
    have hp := List.all_eq_true.mp (List.all_eq_true.mp hcov p1 hp1) p2 hp2
    rcases Bool.or_eq_true_iff.mp hp with heq | hex
    · have hp12 : p1 = p2 := beq_iff_eq.mp heq
      exact absurd (congrArg (fun p => intPt p.1 p.2) hp12) huv
    · obtain ⟨l, hl, hl12⟩ := List.any_eq_true.mp hex
      rcases Bool.and_eq_true _ _ |>.mp hl12 with ⟨h1, h2⟩
      exact ⟨l.toLine, List.mem_map.mpr ⟨l, hl, rfl⟩,
        (onLine_toLine_iff p1 l).mpr h1, (onLine_toLine_iff p2 l).mpr h2⟩
  · intro l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    have hr_ok := List.all_eq_true.mp hdeg r hr
    obtain ⟨p1, hp1, hp1_ok⟩ := List.any_eq_true.mp hr_ok
    obtain ⟨p2, hp2, hp2_ok⟩ := List.any_eq_true.mp hp1_ok
    simp only [Bool.and_eq_true, bne_iff_ne] at hp2_ok
    refine ⟨intPt p1.1 p1.2, List.mem_map.mpr ⟨p1, hp1, rfl⟩,
      intPt p2.1 p2.2, List.mem_map.mpr ⟨p2, hp2, rfl⟩,
      fun heq => hp2_ok.1.1 (by
        have ⟨h1, h2⟩ := intPt_inj heq
        cases p1; cases p2; dsimp only at h1 h2; rw [h1, h2]),
      (onLine_toLine_iff p1 r).mpr hp2_ok.1.2, (onLine_toLine_iff p2 r).mpr hp2_ok.2⟩

def iso5RawPts : List (Int × Int) := [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]

def iso5RawLines : List RawIntLine :=
  [⟨0, 1, 0, Or.inr (by decide)⟩,
   ⟨1, 0, 0, Or.inl (by decide)⟩,
   ⟨1, 1, 1, Or.inl (by decide)⟩,
   ⟨1, 1, -1, Or.inl (by decide)⟩,
   ⟨1, -1, 1, Or.inl (by decide)⟩,
   ⟨1, -1, -1, Or.inl (by decide)⟩]

theorem mkRawArrangement_not_nearPencil (pts : List (Int × Int)) (lines : List RawIntLine)
    (hnd : pts.Nodup)
    (hpw : (lines.map RawIntLine.toTriple).Pairwise (fun l1 l2 => !sameRawInt l1 l2))
    (hr1 : pts.all (fun p => lines.any (fun l1 => lines.any (fun l2 =>
      !sameRawInt l1.toTriple l2.toTriple && onRawInt p l1.toTriple && onRawInt p l2.toTriple))) = true)
    (hr2 : lines.all (fun l1 => lines.all (fun l2 =>
      parRawInt l1.toTriple l2.toTriple || pts.any (fun p => onRawInt p l1.toTriple && onRawInt p l2.toTriple))) = true)
    (hmiss2 : lines.all (fun r => pts.any (fun q1 => pts.any (fun q2 =>
      (q1 != q2) && !onRawInt q1 r.toTriple && !onRawInt q2 r.toTriple))) = true) :
    ¬ IsNearPencil (mkRawArrangement pts lines hnd hpw hr1 hr2) := by
  intro ⟨l0, hl0, p0, hp0, _, hcov_l0, _⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl0
  obtain ⟨q0, _, rfl⟩ := List.mem_map.mp hp0
  have hr_ok := List.all_eq_true.mp hmiss2 r hr
  obtain ⟨q1, hq1, hq1_ok⟩ := List.any_eq_true.mp hr_ok
  obtain ⟨q2, hq2, hq2_ok⟩ := List.any_eq_true.mp hq1_ok
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hq2_ok
  have h1_not : ¬ onLine (intPt q1.1 q1.2) r.toLine := fun hon => by
    have ht := (onLine_toLine_iff q1 r).mp hon
    rw [hq2_ok.1.2] at ht; cases ht
  have h2_not : ¬ onLine (intPt q2.1 q2.2) r.toLine := fun hon => by
    have ht := (onLine_toLine_iff q2 r).mp hon
    rw [hq2_ok.2] at ht; cases ht
  have h1_eq : intPt q1.1 q1.2 = intPt q0.1 q0.2 := by
    by_cases heq : intPt q1.1 q1.2 = intPt q0.1 q0.2
    · exact heq
    · exact absurd (hcov_l0 _ (List.mem_map.mpr ⟨q1, hq1, rfl⟩) heq) h1_not
  have h2_eq : intPt q2.1 q2.2 = intPt q0.1 q0.2 := by
    by_cases heq : intPt q2.1 q2.2 = intPt q0.1 q0.2
    · exact heq
    · exact absurd (hcov_l0 _ (List.mem_map.mpr ⟨q2, hq2, rfl⟩) heq) h2_not
  have h12 := h1_eq.trans h2_eq.symm
  have ⟨hx, hy⟩ := intPt_inj h12
  exact hq2_ok.1.1 (by cases q1; cases q2; dsimp only at hx hy; rw [hx, hy])

def rawSlopeReps : List RawIntLine → List RawIntLine
  | [] => []
  | r :: rs => if rs.any (fun r' => parRawInt r.toTriple r'.toTriple) then rawSlopeReps rs else r :: rawSlopeReps rs

theorem slopeReps_map_toLine (rs : List RawIntLine) :
    slopeReps (rs.map RawIntLine.toLine) = (rawSlopeReps rs).map RawIntLine.toLine := by
  classical
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    dsimp [List.map, slopeReps, rawSlopeReps]
    by_cases hex : xs.any (fun r' => parRawInt x.toTriple r'.toTriple) = true
    · have hp : ∃ l' ∈ xs.map RawIntLine.toLine, parallel x.toLine l' := by
        obtain ⟨y, hy, hyp⟩ := List.any_eq_true.mp hex
        exact ⟨y.toLine, List.mem_map.mpr ⟨y, hy, rfl⟩, (parallel_toLine_iff x y).mpr hyp⟩
      rw [ite_pos hp, ih, ite_pos hex]
    · have hnp : ¬ ∃ l' ∈ xs.map RawIntLine.toLine, parallel x.toLine l' := by
        intro ⟨l', hl', hp⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl'
        exact hex (List.any_eq_true.mpr ⟨y, hy, (parallel_toLine_iff x y).mp hp⟩)
      have hfalse : xs.any (fun r' => parRawInt x.toTriple r'.toTriple) = false := by
        cases h : xs.any (fun r' => parRawInt x.toTriple r'.toTriple)
        · rfl
        · exact absurd h hex
      rw [ite_neg hnp, ite_neg (fun h => by rw [h] at hfalse; cases hfalse)]
      exact congrArg (x.toLine :: ·) ih

open Classical in
theorem filter_map_intPt_len (qs : List (Int × Int)) (r : RawIntLine) :
    ((qs.map (fun p => intPt p.1 p.2)).filter (fun q => decide (onLine q r.toLine))).length =
    (qs.filter (fun p => onRawInt p r.toTriple)).length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    dsimp [List.map, List.filter]
    by_cases hq : onRawInt q r.toTriple = true
    · have hon : onLine (intPt q.1 q.2) r.toLine := (onLine_toLine_iff q r).mpr hq
      rw [hq, decide_eq_true hon]
      dsimp only [List.length]
      exact congrArg Nat.succ ih
    · have hfalse : onRawInt q r.toTriple = false := by
        cases h : onRawInt q r.toTriple
        · rfl
        · exact absurd h hq
      have hno : ¬ onLine (intPt q.1 q.2) r.toLine := fun h => hq ((onLine_toLine_iff q r).mp h)
      rw [hfalse, decide_eq_false hno]
      exact ih

theorem lineDeg_mkRaw (pts : List (Int × Int)) (lines : List RawIntLine)
    (hnd : pts.Nodup)
    (hpw : (lines.map RawIntLine.toTriple).Pairwise (fun l1 l2 => !sameRawInt l1 l2))
    (hr1 : pts.all (fun p => lines.any (fun l1 => lines.any (fun l2 =>
      !sameRawInt l1.toTriple l2.toTriple && onRawInt p l1.toTriple && onRawInt p l2.toTriple))) = true)
    (hr2 : lines.all (fun l1 => lines.all (fun l2 =>
      parRawInt l1.toTriple l2.toTriple || pts.any (fun p => onRawInt p l1.toTriple && onRawInt p l2.toTriple))) = true)
    (r : RawIntLine) :
    lineDeg (mkRawArrangement pts lines hnd hpw hr1 hr2) r.toLine =
    (pts.filter (fun p => onRawInt p r.toTriple)).length :=
  filter_map_intPt_len pts r

theorem mu_raw_singleton_ne_one {pts : List (Int × Int)} {lines : List RawIntLine}
    {hnd hpw hr1 hr2} (j0 : Fin lines.length) (r : RawIntLine)
    (huniq : ∀ j : Fin lines.length, parRawInt lines[j].toTriple r.toTriple = true ↔ j = j0)
    (hdeg : 2 ≤ (pts.filter (fun p => onRawInt p lines[j0].toTriple)).length) :
    mu (mkRawArrangement pts lines hnd hpw hr1 hr2) r.toLine ≠ 𝟙 := by
  classical
  let A := mkRawArrangement pts lines hnd hpw hr1 hr2
  have hlen : A.lines.length = lines.length := List.length_map _
  let j0' : Fin A.lines.length := ⟨j0.val, Nat.lt_of_lt_of_eq j0.isLt hlen.symm⟩
  have hget : ∀ j : Fin A.lines.length, A.lines[j.val] = (lines[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen)).toLine := fun j =>
    List.getElem_map (f := RawIntLine.toLine) ..
  have hfn : ∀ j : Fin A.lines.length,
      (if parallel A.lines[j.val] r.toLine then (𝟙 : MyRat) /ₖ ofNatK (lineDeg A A.lines[j.val]) else 𝟘) =
      if j = j0' then (𝟙 : MyRat) /ₖ ofNatK (lineDeg A A.lines[j0'.val]) else 𝟘 := by
    intro j
    let jj : Fin lines.length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen⟩
    have hpar_eq : parallel A.lines[j.val] r.toLine ↔ j = j0' := by
      rw [hget j, parallel_toLine_iff]
      change parRawInt lines[jj].toTriple r.toTriple = true ↔ j = j0'
      rw [huniq jj]
      constructor
      · intro (h : jj = j0)
        exact Fin.ext (congrArg (@Fin.val lines.length) h)
      · intro (h : j = j0')
        exact Fin.ext (congrArg (@Fin.val A.lines.length) h)
    by_cases hj : j = j0'
    · subst hj; rw [ite_pos (hpar_eq.mpr rfl), ite_pos rfl]
    · rw [ite_neg (fun h => hj (hpar_eq.mp h)), ite_neg hj]
  have hsum : mu A r.toLine = (𝟙 : MyRat) /ₖ ofNatK (lineDeg A A.lines[j0'.val]) := by
    change (sumFin A.lines.length fun j => if parallel A.lines[j.val] r.toLine then (𝟙 : MyRat) /ₖ ofNatK (lineDeg A A.lines[j.val]) else 𝟘) = _
    rw [sumFin_ext hfn, sumFin_ite_eq]
  have hdeg_ge2 : 2 ≤ lineDeg A A.lines[j0'.val] := by
    rw [hget j0', lineDeg_mkRaw]
    exact hdeg
  have hlt1 : (𝟙 : MyRat) <ₖ ofNatK (lineDeg A A.lines[j0'.val]) := by
    have hmono : ∀ a b : Nat, a < b → (ofNatK a : MyRat) <ₖ ofNatK b := by
      intro a b hab
      induction b with
      | zero => cases hab
      | succ k ih =>
        by_cases hak : a = k
        · subst hak
          dsimp [ofNatK]
          have h := add_lt_add_left (a := (𝟘 : MyRat)) (b := 𝟙) (c := ofNatK a) zero_lt_one
          rwa [add_zero] at h
        · exact lt_trans (ih (by omega)) (by
            dsimp [ofNatK]
            have h := add_lt_add_left (a := (𝟘 : MyRat)) (b := 𝟙) (c := ofNatK k) zero_lt_one
            rwa [add_zero] at h)
    have h1 : (ofNatK 1 : MyRat) = 𝟙 := by dsimp [ofNatK]; rw [zero_add]
    rw [← h1]
    exact hmono 1 _ (by omega)
  have hpos : (𝟘 : MyRat) <ₖ ofNatK (lineDeg A A.lines[j0'.val]) :=
    ofNatK_pos _ (by omega)
  have hdiv_lt : mu A r.toLine <ₖ 𝟙 := by
    rw [hsum]
    have h := div_lt_div_of_pos_right hlt1 hpos
    rwa [div_self (ne_of_lt hpos).symm] at h
  exact ne_of_lt hdiv_lt

theorem mu_raw_pair_eq_one {pts : List (Int × Int)} {lines : List RawIntLine}
    {hnd hpw hr1 hr2} (j1 j2 : Fin lines.length) (hj12 : j1 ≠ j2) (r : RawIntLine)
    (hpair : ∀ j : Fin lines.length, parRawInt lines[j].toTriple r.toTriple = true ↔ j = j1 ∨ j = j2)
    (hdeg1 : (pts.filter (fun p => onRawInt p lines[j1].toTriple)).length = 2)
    (hdeg2 : (pts.filter (fun p => onRawInt p lines[j2].toTriple)).length = 2) :
    mu (mkRawArrangement pts lines hnd hpw hr1 hr2) r.toLine = 𝟙 := by
  classical
  let A := mkRawArrangement pts lines hnd hpw hr1 hr2
  have hlen : A.lines.length = lines.length := List.length_map _
  let j1' : Fin A.lines.length := ⟨j1.val, Nat.lt_of_lt_of_eq j1.isLt hlen.symm⟩
  let j2' : Fin A.lines.length := ⟨j2.val, Nat.lt_of_lt_of_eq j2.isLt hlen.symm⟩
  have hj12' : j1' ≠ j2' := fun (h : j1' = j2') =>
    hj12 (Fin.ext (congrArg (@Fin.val A.lines.length) h))
  have hget : ∀ j : Fin A.lines.length, A.lines[j.val] = (lines[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen)).toLine := fun j =>
    List.getElem_map (f := RawIntLine.toLine) ..
  have hd1 : lineDeg A A.lines[j1'.val] = 2 := by
    rw [hget j1', lineDeg_mkRaw]; exact hdeg1
  have hd2 : lineDeg A A.lines[j2'.val] = 2 := by
    rw [hget j2', lineDeg_mkRaw]; exact hdeg2
  have hsum : ∀ j : Fin A.lines.length,
      (if parallel A.lines[j.val] r.toLine then (𝟙 : MyRat) /ₖ ofNatK (lineDeg A A.lines[j.val]) else 𝟘) =
      (if j = j1' then (𝟙 : MyRat) /ₖ ofNatK 2 else 𝟘) +ₖ
      (if j = j2' then (𝟙 : MyRat) /ₖ ofNatK 2 else 𝟘) := by
    intro j
    let jj : Fin lines.length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen⟩
    have hpar_eq : parallel A.lines[j.val] r.toLine ↔ j = j1' ∨ j = j2' := by
      rw [hget j, parallel_toLine_iff]
      change parRawInt lines[jj].toTriple r.toTriple = true ↔ j = j1' ∨ j = j2'
      rw [hpair jj]
      constructor
      · intro h
        rcases h with (h : jj = j1) | (h : jj = j2)
        · exact Or.inl (Fin.ext (congrArg (@Fin.val lines.length) h))
        · exact Or.inr (Fin.ext (congrArg (@Fin.val lines.length) h))
      · intro h
        rcases h with (h : j = j1') | (h : j = j2')
        · exact Or.inl (Fin.ext (congrArg (@Fin.val A.lines.length) h))
        · exact Or.inr (Fin.ext (congrArg (@Fin.val A.lines.length) h))
    by_cases h1 : j = j1'
    · subst h1
      rw [ite_pos (hpar_eq.mpr (Or.inl rfl)), hd1, ite_pos rfl, ite_neg hj12', add_zero]
    · by_cases h2 : j = j2'
      · subst h2
        rw [ite_pos (hpar_eq.mpr (Or.inr rfl)), hd2, ite_neg h1, ite_pos rfl, zero_add]
      · rw [ite_neg (fun h => by
              rcases hpar_eq.mp h with ha | hb
              · exact h1 ha
              · exact h2 hb),
            ite_neg h1, ite_neg h2, add_zero]
  change (sumFin A.lines.length fun j => if parallel A.lines[j.val] r.toLine then (𝟙 : MyRat) /ₖ ofNatK (lineDeg A A.lines[j.val]) else 𝟘) = 𝟙
  rw [sumFin_ext hsum, sumFin_add, sumFin_ite_eq, sumFin_ite_eq]
  rw [div_add_div_same]
  have h2eq : (𝟙 : MyRat) +ₖ 𝟙 = ofNatK 2 := by dsimp [ofNatK]; rw [zero_add]
  rw [h2eq]
  exact div_self (ofNatK_ne_zero 2 (by decide))

theorem filter_len_4_fftt {α : Type} (p : α → Bool) (x0 x1 x2 x3 : α)
    (h0 : p x0 = false) (h1 : p x1 = false) (h2 : p x2 = true) (h3 : p x3 = true) :
    ([x0, x1, x2, x3].filter p).length = 2 := by
  simp [List.filter, h0, h1, h2, h3]

theorem filter_len_3_ttf {α : Type} (p : α → Bool) (x0 x1 x2 : α)
    (h0 : p x0 = true) (h1 : p x1 = true) (h2 : p x2 = false) :
    ([x0, x1, x2].filter p).length = 2 := by
  simp [List.filter, h0, h1, h2]

def isolatedFivePointArr : Arrangement MyRat :=
  mkRawArrangement iso5RawPts iso5RawLines (by decide) (by decide) (by decide) (by decide)

theorem isolatedFivePoint_valid :
    isolatedFivePointArr.points.length = 5 ∧
    isolatedFivePointArr.lines.length = 6 ∧
    IsLinearSpace isolatedFivePointArr ∧
    ¬ IsNearPencil isolatedFivePointArr ∧
    (T_list isolatedFivePointArr).length = 2 := by
  refine ⟨by decide, by decide,
    mkRawArrangement_isLinearSpace iso5RawPts iso5RawLines (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mkRawArrangement_not_nearPencil iso5RawPts iso5RawLines (by decide) (by decide) (by decide) (by decide) (by decide),
    ?_⟩
  have hreps : rawSlopeReps iso5RawLines =
      [⟨0, 1, 0, Or.inr (by decide)⟩, ⟨1, 0, 0, Or.inl (by decide)⟩,
       ⟨1, 1, -1, Or.inl (by decide)⟩, ⟨1, -1, -1, Or.inl (by decide)⟩] := rfl
  have hmu0 : mu isolatedFivePointArr (⟨0, 1, 0, Or.inr (by decide)⟩ : RawIntLine).toLine ≠ 𝟙 :=
    mu_raw_singleton_ne_one ⟨0, by decide⟩ _ (fun j => by revert j; decide) (by decide)
  have hmu1 : mu isolatedFivePointArr (⟨1, 0, 0, Or.inl (by decide)⟩ : RawIntLine).toLine ≠ 𝟙 :=
    mu_raw_singleton_ne_one ⟨1, by decide⟩ _ (fun j => by revert j; decide) (by decide)
  have hmu3 : mu isolatedFivePointArr (⟨1, 1, -1, Or.inl (by decide)⟩ : RawIntLine).toLine = 𝟙 :=
    mu_raw_pair_eq_one ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) _ (fun j => by revert j; decide) (by decide) (by decide)
  have hmu5 : mu isolatedFivePointArr (⟨1, -1, -1, Or.inl (by decide)⟩ : RawIntLine).toLine = 𝟙 :=
    mu_raw_pair_eq_one ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide) _ (fun j => by revert j; decide) (by decide) (by decide)
  classical
  dsimp only [T_list]
  have hsl : slopeReps isolatedFivePointArr.lines =
      (rawSlopeReps iso5RawLines).map RawIntLine.toLine := slopeReps_map_toLine iso5RawLines
  rw [hsl, hreps]
  dsimp only [List.map]
  exact filter_len_4_fftt _ _ _ _ _
    (@decide_eq_false _ (Classical.propDecidable _) hmu0)
    (@decide_eq_false _ (Classical.propDecidable _) hmu1)
    (@decide_eq_true _ (Classical.propDecidable _) hmu3)
    (@decide_eq_true _ (Classical.propDecidable _) hmu5)

def paraRawPts : List (Int × Int) := [(0, 0), (1, 0), (0, 1), (1, 1)]

def paraRawLines : List RawIntLine :=
  [⟨1, 0, 0, Or.inl (by decide)⟩,
   ⟨1, 0, 1, Or.inl (by decide)⟩,
   ⟨0, 1, 0, Or.inr (by decide)⟩,
   ⟨0, 1, 1, Or.inr (by decide)⟩,
   ⟨1, -1, 0, Or.inl (by decide)⟩]

def parallelogramOneDiagArr : Arrangement MyRat :=
  mkRawArrangement paraRawPts paraRawLines (by decide) (by decide) (by decide) (by decide)

theorem parallelogramOneDiag_valid :
    parallelogramOneDiagArr.points.length = 4 ∧
    parallelogramOneDiagArr.lines.length = 5 ∧
    (T_list parallelogramOneDiagArr).length = 2 := by
  refine ⟨by decide, by decide, ?_⟩
  have hreps : rawSlopeReps paraRawLines =
      [⟨1, 0, 1, Or.inl (by decide)⟩, ⟨0, 1, 1, Or.inr (by decide)⟩, ⟨1, -1, 0, Or.inl (by decide)⟩] := rfl
  have hmu1 : mu parallelogramOneDiagArr (⟨1, 0, 1, Or.inl (by decide)⟩ : RawIntLine).toLine = 𝟙 :=
    mu_raw_pair_eq_one ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) _ (fun j => by revert j; decide) (by decide) (by decide)
  have hmu3 : mu parallelogramOneDiagArr (⟨0, 1, 1, Or.inr (by decide)⟩ : RawIntLine).toLine = 𝟙 :=
    mu_raw_pair_eq_one ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) _ (fun j => by revert j; decide) (by decide) (by decide)
  have hmu4 : mu parallelogramOneDiagArr (⟨1, -1, 0, Or.inl (by decide)⟩ : RawIntLine).toLine ≠ 𝟙 :=
    mu_raw_singleton_ne_one ⟨4, by decide⟩ _ (fun j => by revert j; decide) (by decide)
  classical
  dsimp only [T_list]
  have hsl : slopeReps parallelogramOneDiagArr.lines =
      (rawSlopeReps paraRawLines).map RawIntLine.toLine := slopeReps_map_toLine paraRawLines
  rw [hsl, hreps]
  dsimp only [List.map]
  exact filter_len_3_ttf _ _ _ _
    (@decide_eq_true _ (Classical.propDecidable _) hmu1)
    (@decide_eq_true _ (Classical.propDecidable _) hmu3)
    (@decide_eq_false _ (Classical.propDecidable _) hmu4)

/-! #### 4. Finite Field `𝔽₂` Counterexample (`AG(2, 2)`: `k = 4, n = 6 > k + 1`) -/

def ag22RawPts : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

structure RawF2Line where
  a : Bool
  b : Bool
  c : Bool
  nz : a = true ∨ b = true

def RawF2Line.toLine (l : RawF2Line) : Line F2 :=
  ⟨l.a, l.b, l.c, by
    rcases l.nz with ha | hb
    · exact Or.inl (by rw [ha]; decide)
    · exact Or.inr (by rw [hb]; decide)⟩

def onRawF2 (p : Bool × Bool) (l : RawF2Line) : Bool :=
  (xor (l.a && p.1) (l.b && p.2)) == l.c

def parRawF2 (l1 l2 : RawF2Line) : Bool :=
  (l1.a && l2.b) == (l2.a && l1.b)

def sameRawF2 (l1 l2 : RawF2Line) : Bool :=
  (l1.a == l2.a) && (l1.b == l2.b) && (l1.c == l2.c)

theorem onLine_F2_iff (p : Bool × Bool) (l : RawF2Line) :
    onLine (K := F2) p l.toLine ↔ onRawF2 p l = true := by
  dsimp [onLine, RawF2Line.toLine, onRawF2]
  change (xor (l.a && p.1) (l.b && p.2) = l.c) ↔ _
  rw [beq_iff_eq]

theorem sameLine_F2_iff (l1 l2 : RawF2Line) :
    sameLine (K := F2) l1.toLine l2.toLine ↔ sameRawF2 l1 l2 = true := by
  constructor
  · intro ⟨t, ht, ha, hb, hc⟩
    have ht1 : t = true := by
      cases t
      · exact absurd rfl ht
      · rfl
    subst ht1
    dsimp [RawF2Line.toLine] at ha hb hc
    change l2.a = (true && l1.a) at ha
    change l2.b = (true && l1.b) at hb
    change l2.c = (true && l1.c) at hc
    rw [Bool.true_and] at ha hb hc
    dsimp [sameRawF2]
    simp [ha, hb, hc]
  · intro h
    dsimp [sameRawF2] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨true, by decide, ?_, ?_, ?_⟩
    · dsimp [RawF2Line.toLine]; change _ = (true && _); rw [Bool.true_and]; exact h.1.1.symm
    · dsimp [RawF2Line.toLine]; change _ = (true && _); rw [Bool.true_and]; exact h.1.2.symm
    · dsimp [RawF2Line.toLine]; change _ = (true && _); rw [Bool.true_and]; exact h.2.symm

def ag22RawLines : List RawF2Line :=
  [⟨true, false, false, Or.inl rfl⟩,
   ⟨true, false, true, Or.inl rfl⟩,
   ⟨false, true, false, Or.inr rfl⟩,
   ⟨false, true, true, Or.inr rfl⟩,
   ⟨true, true, false, Or.inl rfl⟩,
   ⟨true, true, true, Or.inl rfl⟩]

def ag22Arr : Arrangement F2 where
  lines := ag22RawLines.map RawF2Line.toLine
  points := ag22RawPts
  lines_distinct := by
    have hpw : ag22RawLines.Pairwise (fun l1 l2 => !sameRawF2 l1 l2) := by decide
    have hgen : ∀ ls : List RawF2Line, ls.Pairwise (fun l1 l2 => !sameRawF2 l1 l2) →
        (ls.map RawF2Line.toLine).Pairwise (fun l1 l2 => ¬ sameLine l1 l2) := by
      intro ls hs
      induction ls with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
        obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
        refine List.pairwise_cons.mpr ⟨fun y hy hsame => ?_, ih hxs⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        have hf := hx z hz
        rw [sameLine_F2_iff x z] at hsame
        rw [hsame] at hf
        cases hf
    exact hgen ag22RawLines hpw
  points_nodup := by decide
  rule1 p hp := by
    have hr1 : ag22RawPts.all (fun q => ag22RawLines.any (fun l1 => ag22RawLines.any (fun l2 =>
      !sameRawF2 l1 l2 && onRawF2 q l1 && onRawF2 q l2))) = true := by decide
    obtain ⟨l1, hl1, hl1_ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp hr1 p hp)
    obtain ⟨l2, hl2, hl2_ok⟩ := List.any_eq_true.mp hl1_ok
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl2_ok
    have hns : ¬ sameLine l1.toLine l2.toLine := by
      rw [sameLine_F2_iff, hl2_ok.1.1]; decide
    exact ⟨l1.toLine, List.mem_map.mpr ⟨l1, hl1, rfl⟩,
      l2.toLine, List.mem_map.mpr ⟨l2, hl2, rfl⟩,
      hns, (onLine_F2_iff p l1).mpr hl2_ok.1.2, (onLine_F2_iff p l2).mpr hl2_ok.2⟩
  rule2 l1 hl1 l2 hl2 hnp := by
    obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hl1
    obtain ⟨r2, hr2, rfl⟩ := List.mem_map.mp hl2
    have hpar_all : ag22RawLines.all (fun x1 => ag22RawLines.all (fun x2 =>
      parRawF2 x1 x2 || ag22RawPts.any (fun p => onRawF2 p x1 && onRawF2 p x2))) = true := by decide
    have hok := List.all_eq_true.mp (List.all_eq_true.mp hpar_all r1 hr1) r2 hr2
    rcases Bool.or_eq_true_iff.mp hok with hp | hex
    · exfalso; apply hnp
      dsimp [parallel, RawF2Line.toLine]
      dsimp [parRawF2] at hp
      exact beq_iff_eq.mp hp
    · obtain ⟨q, hq, hqs⟩ := List.any_eq_true.mp hex
      rcases Bool.and_eq_true _ _ |>.mp hqs with ⟨h1, h2⟩
      exact ⟨q, hq, (onLine_F2_iff q r1).mpr h1, (onLine_F2_iff q r2).mpr h2⟩

theorem f2_ag22_violates_conjecture_1 :
    3 ≤ ag22Arr.points.length ∧ ag22Arr.points.length + 1 < ag22Arr.lines.length := by
  decide

theorem f2_ag22_violates_linear_space_classification :
    IsLinearSpace ag22Arr ∧ ¬ IsNearPencil ag22Arr ∧ ag22Arr.points.length ≠ 5 := by
  have hcov_ok : ag22RawPts.all (fun p1 => ag22RawPts.all (fun p2 =>
      (p1 == p2) || ag22RawLines.any (fun l => onRawF2 p1 l && onRawF2 p2 l))) = true := by decide
  have hdeg_ok : ag22RawLines.all (fun l => ag22RawPts.any (fun p1 => ag22RawPts.any (fun p2 =>
      (p1 != p2) && onRawF2 p1 l && onRawF2 p2 l))) = true := by decide
  have hmiss2 : ag22RawLines.all (fun l => ag22RawPts.any (fun q1 => ag22RawPts.any (fun q2 =>
      (q1 != q2) && !onRawF2 q1 l && !onRawF2 q2 l))) = true := by decide
  have hls : IsLinearSpace ag22Arr := by
    constructor
    · intro p1 hp1 p2 hp2 hne
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hcov_ok p1 hp1) p2 hp2) with heq | hex
      · exact absurd (beq_iff_eq.mp heq) hne
      · obtain ⟨l, hl, h12⟩ := List.any_eq_true.mp hex
        rcases Bool.and_eq_true _ _ |>.mp h12 with ⟨h1, h2⟩
        exact ⟨l.toLine, List.mem_map.mpr ⟨l, hl, rfl⟩,
          (onLine_F2_iff p1 l).mpr h1, (onLine_F2_iff p2 l).mpr h2⟩
    · intro l hl
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      obtain ⟨p1, hp1, hp1_ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp hdeg_ok r hr)
      obtain ⟨p2, hp2, hp2_ok⟩ := List.any_eq_true.mp hp1_ok
      simp only [Bool.and_eq_true, bne_iff_ne] at hp2_ok
      exact ⟨p1, hp1, p2, hp2, hp2_ok.1.1,
        (onLine_F2_iff p1 r).mpr hp2_ok.1.2, (onLine_F2_iff p2 r).mpr hp2_ok.2⟩
  have h_not_np : ¬ IsNearPencil ag22Arr := by
    intro ⟨l0, hl0, p0, _, _, hcov_l0, _⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl0
    obtain ⟨q1, hq1, hq1_ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp hmiss2 r hr)
    obtain ⟨q2, hq2, hq2_ok⟩ := List.any_eq_true.mp hq1_ok
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hq2_ok
    have h1_not : ¬ onLine (K := F2) q1 r.toLine := fun hon => by
      have ht := (onLine_F2_iff q1 r).mp hon
      rw [hq2_ok.1.2] at ht; cases ht
    have h2_not : ¬ onLine (K := F2) q2 r.toLine := fun hon => by
      have ht := (onLine_F2_iff q2 r).mp hon
      rw [hq2_ok.2] at ht; cases ht
    have h1_eq : q1 = p0 := by
      by_cases h : q1 = p0
      · exact h
      · exact absurd (hcov_l0 q1 hq1 h) h1_not
    have h2_eq : q2 = p0 := by
      by_cases h : q2 = p0
      · exact h
      · exact absurd (hcov_l0 q2 hq2 h) h2_not
    exact hq2_ok.1.1 (h1_eq.trans h2_eq.symm)
  exact ⟨hls, h_not_np, by decide⟩

end ConcreteFamilies

end FORM20619
