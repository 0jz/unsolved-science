/-
  SklyaninClassification.lean
  Pure Lean 4.36.0 core (zero external imports, zero sorry, zero custom axioms).

  Formalizes the universal algebraic foundations and main classification theorems
  for 3-generator Sklyanin algebras Q_{p,q,r} over:
    Regime (i): fields of characteristic 3
    Regime (ii): fields of characteristic != 3 lacking a nontrivial cubic root of unity.
-/

set_option linter.unusedVariables false

/-! ## 1. Commutative Field Interface & Core Lemmas -/

class CommField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_neg : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  mul_inv : ∀ a : K, a ≠ zero → mul a (inv a) = one
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one

namespace CommField

variable {K : Type} [CommField K]

def sub (a b : K) : K := add a (neg b)
def div (a b : K) : K := mul a (inv b)

def ofNat : Nat → K
  | 0 => zero
  | n + 1 => add (ofNat n) one

def ofInt : Int → K
  | Int.ofNat n => ofNat n
  | Int.negSucc n => neg (ofNat (n + 1))

@[simp] theorem add_zero (a : K) : add a zero = a := by
  rw [add_comm, zero_add]

@[simp] theorem neg_add (a : K) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

@[simp] theorem mul_one (a : K) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

@[simp] theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

@[simp] theorem zero_mul (a : K) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : add a b = zero) : neg a = b := by
  have h1 : add (neg a) (add a b) = add (neg a) zero := congrArg (add (neg a)) h
  rw [← add_assoc, neg_add, zero_add, add_zero] at h1
  exact h1.symm

@[simp] theorem neg_neg (a : K) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (neg_add a)

@[simp] theorem neg_zero : neg (zero : K) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_add_distrib (a b : K) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_comm a b, add_assoc b a (add (neg a) (neg b)), ← add_assoc a (neg a) (neg b),
      add_neg, zero_add, add_neg]

theorem sub_eq_zero_iff {a b : K} : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => add x b) h
    simp only [sub] at h1
    rw [add_assoc, neg_add, add_zero, zero_add] at h1
    exact h1
  · intro h
    subst h
    exact add_neg a

theorem eq_of_sub_eq_zero {a b : K} (h : sub a b = zero) : a = b :=
  sub_eq_of_zero_iff_aux h
where
  sub_eq_of_zero_iff_aux {a b : K} (h : sub a b = zero) : a = b := sub_eq_zero_iff.mp h

theorem inv_mul {a : K} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm]
  exact mul_inv a ha

theorem mul_eq_zero {a b : K} (h : mul a b = zero) : a = zero ∨ b = zero := by
  by_cases ha : a = zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (mul (inv a)) h
    rw [← mul_assoc, inv_mul ha, one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : K} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro h
  cases mul_eq_zero h with
  | inl h0 => exact ha h0
  | inr h0 => exact hb h0

theorem inv_ne_zero {a : K} (ha : a ≠ zero) : inv a ≠ zero := by
  intro h
  have h1 := mul_inv a ha
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

theorem mul_left_cancel {a b c : K} (ha : a ≠ zero) (h : mul a b = mul a c) : b = c := by
  have h1 := congrArg (mul (inv a)) h
  rw [← mul_assoc, ← mul_assoc, inv_mul ha, one_mul, one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : K} (hc : c ≠ zero) (h : mul a c = mul b c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel hc h

instance instAssocAdd {K : Type} [CommField K] : Std.Associative (add (K := K)) := ⟨add_assoc⟩
instance instCommAdd {K : Type} [CommField K] : Std.Commutative (add (K := K)) := ⟨add_comm⟩
instance instAssocMul {K : Type} [CommField K] : Std.Associative (mul (K := K)) := ⟨mul_assoc⟩
instance instCommMul {K : Type} [CommField K] : Std.Commutative (mul (K := K)) := ⟨mul_comm⟩

@[simp] theorem ofNat_zero : (ofNat 0 : K) = zero := rfl
@[simp] theorem ofNat_one : (ofNat 1 : K) = one := zero_add one
@[simp] theorem ofInt_zero : (ofInt 0 : K) = zero := rfl
@[simp] theorem ofInt_one : (ofInt 1 : K) = one := zero_add one

theorem ofNat_add (m n : Nat) : (ofNat (m + n) : K) = add (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat]
  | succ k ih =>
    rw [← Nat.add_assoc, ofNat, ih, ofNat, add_assoc]

theorem ofInt_neg (c : Int) : (ofInt (-c) : K) = neg (ofInt c) := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => simp [ofInt]
    | succ k => rfl
  | negSucc n =>
    have h : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
    rw [h]
    change ofNat (n + 1) = neg (neg (ofNat (n + 1)))
    rw [neg_neg]

theorem ofInt_add_one (c : Int) : (ofInt (c + 1) : K) = add (ofInt c) one := by
  cases c with
  | ofNat n =>
    have h : Int.ofNat n + 1 = Int.ofNat (n + 1) := rfl
    rw [h]; rfl
  | negSucc n =>
    cases n with
    | zero =>
      have h : Int.negSucc 0 + 1 = 0 := rfl
      rw [h, ofInt_zero]
      change zero = add (neg (ofNat 1)) one
      rw [ofNat_one, neg_add]
    | succ k =>
      have h : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
      rw [h]
      change neg (ofNat (k + 1)) = add (neg (add (ofNat (k + 1)) one)) one
      rw [neg_add_distrib, add_assoc, neg_add, add_zero]

theorem ofInt_sub_one (c : Int) : (ofInt (c - 1) : K) = add (ofInt c) (neg one) := by
  have h := ofInt_add_one (K := K) (c - 1)
  have h2 : c - 1 + 1 = c := Int.sub_add_cancel c 1
  rw [h2] at h
  have h3 := congrArg (fun x => add x (neg one)) h
  rw [add_assoc, add_neg, add_zero] at h3
  exact h3.symm

theorem ofInt_add_nat (a : Int) (n : Nat) : (ofInt (a + ↑n) : K) = add (ofInt a) (ofNat n) := by
  induction n with
  | zero => simp [ofNat]
  | succ k ih =>
    have h1 : a + ↑(k + 1) = (a + ↑k) + 1 := by omega
    rw [h1, ofInt_add_one, ih, ofNat, add_assoc]

theorem ofInt_add (a b : Int) : (ofInt (a + b) : K) = add (ofInt a) (ofInt b) := by
  cases b with
  | ofNat n => exact ofInt_add_nat a n
  | negSucc n =>
    have h1 : a + Int.negSucc n = a - ↑(n + 1) := rfl
    have h2 : ∀ k : Nat, (ofInt (a - ↑k) : K) = add (ofInt a) (neg (ofNat k)) := by
      intro k
      induction k with
      | zero => simp [ofNat]
      | succ m ihm =>
        have hm : a - ↑(m + 1) = (a - ↑m) - 1 := by omega
        rw [hm, ofInt_sub_one, ihm, ofNat, neg_add_distrib, add_assoc]
    exact h2 (n + 1)

theorem ofInt_mul (a b : Int) : (ofInt (a * b) : K) = mul (ofInt a) (ofInt b) := by
  have hnat : ∀ k : Nat, (ofInt (a * Int.ofNat k) : K) = mul (ofInt a) (ofNat k) := by
    intro k
    induction k with
    | zero =>
      change (ofInt (a * 0) : K) = mul (ofInt a) zero
      rw [Int.mul_zero, ofInt_zero, mul_zero]
    | succ m ihm =>
      have hm : a * Int.ofNat (m + 1) = a * Int.ofNat m + a := by
        have hsucc : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
        rw [hsucc, Int.mul_add, Int.mul_one]
      rw [hm, ofInt_add, ihm]
      change add (mul (ofInt a) (ofNat m)) (ofInt a) = mul (ofInt a) (add (ofNat m) one)
      rw [left_distrib, mul_one]
  cases b with
  | ofNat n => exact hnat n
  | negSucc n =>
    have h0 : a * Int.negSucc n = -(a * Int.ofNat (n + 1)) := by
      rw [Int.negSucc_eq, Int.mul_neg]
      rfl
    rw [h0, ofInt_neg, hnat (n + 1)]
    change neg (mul (ofInt a) (ofNat (n + 1))) = mul (ofInt a) (neg (ofNat (n + 1)))
    rw [mul_neg]

end CommField

/-! ## 2. Verified Multivariate Polynomial Reflection over `CommField` -/

namespace PolyRefl

inductive Expr where
  | const : Int → Expr
  | var : Nat → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | neg : Expr → Expr
  | mul : Expr → Expr → Expr
  deriving Repr

@[reducible] def eval {K : Type} [CommField K] (env : Nat → K) : Expr → K
  | .const c => CommField.ofInt c
  | .var i => env i
  | .add a b => CommField.add (eval env a) (eval env b)
  | .sub a b => CommField.sub (eval env a) (eval env b)
  | .neg a => CommField.neg (eval env a)
  | .mul a b => CommField.mul (eval env a) (eval env b)

abbrev Mon := List Nat
abbrev NormPoly := List (Mon × Int)

def monCmp : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt
    else if x == y then monCmp xs ys
    else .gt

def insertMon (x : Nat) : Mon → Mon
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertMon x ys

def monMul : Mon → Mon → Mon
  | [], ys => ys
  | x :: xs, ys => insertMon x (monMul xs ys)

def addTerm (m : Mon) (c : Int) : NormPoly → NormPoly
  | [] => if c == 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    match monCmp m m' with
    | .lt => if c == 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
    | .eq =>
      let s := c + c'
      if s == 0 then rest else (m', s) :: rest
    | .gt => (m', c') :: addTerm m c rest

def polyAdd : NormPoly → NormPoly → NormPoly
  | [], p => p
  | (m, c) :: xs, p => polyAdd xs (addTerm m c p)

def polyNeg : NormPoly → NormPoly
  | [] => []
  | (m, c) :: xs => (m, -c) :: polyNeg xs

def polyScale (m : Mon) (c : Int) : NormPoly → NormPoly
  | [] => []
  | (m', c') :: xs => addTerm (monMul m m') (c * c') (polyScale m c xs)

def polyMul : NormPoly → NormPoly → NormPoly
  | [], _ => []
  | (m, c) :: xs, p => polyAdd (polyScale m c p) (polyMul xs p)

def norm : Expr → NormPoly
  | .const c => if c == 0 then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => polyAdd (norm a) (norm b)
  | .sub a b => polyAdd (norm a) (polyNeg (norm b))
  | .neg a => polyNeg (norm a)
  | .mul a b => polyMul (norm a) (norm b)

section Soundness
open CommField

def evalMon {K : Type} [CommField K] (env : Nat → K) : Mon → K
  | [] => one
  | x :: xs => mul (env x) (evalMon env xs)

def evalNorm {K : Type} [CommField K] (env : Nat → K) : NormPoly → K
  | [] => zero
  | (m, c) :: xs => add (mul (ofInt c) (evalMon env m)) (evalNorm env xs)

theorem evalMon_insertMon {K : Type} [CommField K] (env : Nat → K) (x : Nat) (m : Mon) :
    evalMon env (insertMon x m) = mul (env x) (evalMon env m) := by
  induction m with
  | nil => simp [insertMon, evalMon]
  | cons y ys ih =>
    simp only [insertMon]
    split
    · simp [evalMon]
    · simp only [evalMon, ih]
      rw [← mul_assoc (env y) (env x) (evalMon env ys), mul_comm (env y) (env x), mul_assoc]

theorem evalMon_monMul {K : Type} [CommField K] (env : Nat → K) (m1 m2 : Mon) :
    evalMon env (monMul m1 m2) = mul (evalMon env m1) (evalMon env m2) := by
  induction m1 with
  | nil => simp [monMul, evalMon, one_mul]
  | cons x xs ih =>
    simp only [monMul, evalMon, evalMon_insertMon, ih, mul_assoc]

theorem evalNorm_addTerm {K : Type} [CommField K] (env : Nat → K) (m : Mon) (c : Int) (p : NormPoly) :
    evalNorm env (addTerm m c p) = add (mul (ofInt c) (evalMon env m)) (evalNorm env p) := by
  induction p with
  | nil =>
    simp only [addTerm]
    by_cases hc : c == 0
    · have hc' : c = 0 := beq_iff_eq.mp hc
      subst hc'
      simp [evalNorm]
    · simp [hc, evalNorm]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [addTerm]
    cases hcmp : monCmp m m'
    · by_cases hc : c == 0
      · have hc' : c = 0 := beq_iff_eq.mp hc
        subst hc'
        simp [evalNorm, zero_add]
      · simp [hc, evalNorm]
    · have hm : m = m' := by
        clear ih
        induction m generalizing m' with
        | nil => cases m' <;> simp_all [monCmp]
        | cons x xs ihx =>
          cases m' with
          | nil => simp [monCmp] at hcmp
          | cons y ys =>
            simp only [monCmp] at hcmp
            split at hcmp
            · cases hcmp
            · split at hcmp
              · rename_i hxy
                have hxe : x = y := beq_iff_eq.mp hxy
                subst hxe
                rw [ihx ys hcmp]
              · cases hcmp
      subst hm
      by_cases hs : c + c' == 0
      · have hs' : c + c' = 0 := beq_iff_eq.mp hs
        simp only [hs, evalNorm]
        change evalNorm env tl = add (mul (ofInt c) (evalMon env m)) (add (mul (ofInt c') (evalMon env m)) (evalNorm env tl))
        rw [← add_assoc, ← right_distrib, ← ofInt_add, hs', ofInt_zero, zero_mul, zero_add]
      · simp only [hs, evalNorm]
        change add (mul (ofInt (c + c')) (evalMon env m)) (evalNorm env tl) =
          add (mul (ofInt c) (evalMon env m)) (add (mul (ofInt c') (evalMon env m)) (evalNorm env tl))
        rw [← add_assoc, ← right_distrib, ← ofInt_add]
    · simp only [evalNorm, ih]
      rw [← add_assoc, add_comm (mul (ofInt c') (evalMon env m')) (mul (ofInt c) (evalMon env m)), add_assoc]

theorem evalNorm_polyAdd {K : Type} [CommField K] (env : Nat → K) (p1 p2 : NormPoly) :
    evalNorm env (polyAdd p1 p2) = add (evalNorm env p1) (evalNorm env p2) := by
  induction p1 generalizing p2 with
  | nil => simp [polyAdd, evalNorm, zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [polyAdd, evalNorm]
    rw [ih, evalNorm_addTerm]
    rw [← add_assoc, add_comm (evalNorm env tl) (mul (ofInt c) (evalMon env m)), add_assoc]

theorem evalNorm_polyNeg {K : Type} [CommField K] (env : Nat → K) (p : NormPoly) :
    evalNorm env (polyNeg p) = neg (evalNorm env p) := by
  induction p with
  | nil => simp [polyNeg, evalNorm]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [polyNeg, evalNorm]
    rw [ih, ofInt_neg, neg_mul, neg_add_distrib]

theorem evalNorm_polyScale {K : Type} [CommField K] (env : Nat → K) (m : Mon) (c : Int) (p : NormPoly) :
    evalNorm env (polyScale m c p) = mul (mul (ofInt c) (evalMon env m)) (evalNorm env p) := by
  induction p with
  | nil => simp [polyScale, evalNorm]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [polyScale, evalNorm]
    rw [evalNorm_addTerm, ih, left_distrib, evalMon_monMul, ofInt_mul]
    congr 1
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (evalMon env m) (ofInt c') (evalMon env m'),
        mul_comm (evalMon env m) (ofInt c'), mul_assoc]

theorem evalNorm_polyMul {K : Type} [CommField K] (env : Nat → K) (p1 p2 : NormPoly) :
    evalNorm env (polyMul p1 p2) = mul (evalNorm env p1) (evalNorm env p2) := by
  induction p1 with
  | nil => simp [polyMul, evalNorm]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [polyMul, evalNorm]
    rw [evalNorm_polyAdd, evalNorm_polyScale, ih, right_distrib]

theorem evalNorm_norm {K : Type} [CommField K] (env : Nat → K) (e : Expr) :
    evalNorm env (norm e) = eval env e := by
  induction e with
  | const c =>
    simp only [norm, eval]
    by_cases hc : c == 0
    · have hc' : c = 0 := beq_iff_eq.mp hc
      subst hc'
      simp [evalNorm]
    · simp [hc, evalNorm, evalMon]
  | var i =>
    simp [norm, eval, evalNorm, evalMon, one_mul]
  | add a b iha ihb =>
    simp [norm, eval, evalNorm_polyAdd, iha, ihb]
  | sub a b iha ihb =>
    simp [norm, eval, sub, evalNorm_polyAdd, evalNorm_polyNeg, iha, ihb]
  | neg a iha =>
    simp [norm, eval, evalNorm_polyNeg, iha]
  | mul a b iha ihb =>
    simp [norm, eval, evalNorm_polyMul, iha, ihb]

theorem eq_of_norm_eq {K : Type} [CommField K] (env : Nat → K) {e1 e2 : Expr}
    (h : norm e1 = norm e2) : eval env e1 = eval env e2 := by
  rw [← evalNorm_norm env e1, ← evalNorm_norm env e2, h]

end Soundness

end PolyRefl

/-! ## 3. Characteristic 3 Reflection Helper & Cube-Root Lemmas -/

namespace PolyRefl
open CommField

def polyMod3 : NormPoly → NormPoly
  | [] => []
  | (m, c) :: xs =>
    let c3 := c % 3
    if c3 == 0 then polyMod3 xs else (m, c3) :: polyMod3 xs

def norm3 (e : Expr) : NormPoly := polyMod3 (norm e)

theorem ofInt_mod3 {K : Type} [CommField K] (h3 : (ofInt 3 : K) = zero) (c : Int) :
    (ofInt (c % 3) : K) = ofInt c := by
  have hdiv : 3 * (c / 3) + c % 3 = c := Int.mul_ediv_add_emod c 3
  have hsum : (ofInt (3 * (c / 3) + c % 3) : K) = ofInt c := congrArg ofInt hdiv
  rw [ofInt_add, ofInt_mul, h3, zero_mul, zero_add] at hsum
  exact hsum

theorem evalNorm_polyMod3 {K : Type} [CommField K] (h3 : (ofInt 3 : K) = zero) (env : Nat → K) (p : NormPoly) :
    evalNorm env (polyMod3 p) = evalNorm env p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [polyMod3]
    split
    · rename_i hc
      have hc' : c % 3 = 0 := beq_iff_eq.mp hc
      rw [ih]
      have hcz : (ofInt c : K) = zero := by
        rw [← ofInt_mod3 h3 c, hc', ofInt_zero]
      change evalNorm env tl = add (mul (ofInt c) (evalMon env m)) (evalNorm env tl)
      rw [hcz, zero_mul, zero_add]
    · simp only [evalNorm, ih]
      rw [ofInt_mod3 h3 c]

theorem eq_of_norm3_eq {K : Type} [CommField K] (h3 : (ofInt 3 : K) = zero) (env : Nat → K) {e1 e2 : Expr}
    (h : norm3 e1 = norm3 e2) : eval env e1 = eval env e2 := by
  rw [← evalNorm_norm env e1, ← evalNorm_norm env e2,
      ← evalNorm_polyMod3 h3 env (norm e1), ← evalNorm_polyMod3 h3 env (norm e2)]
  exact congrArg (evalNorm env) h

end PolyRefl

namespace Sklyanin
open CommField

def CharNe2 (K : Type) [CommField K] : Prop := (ofInt 2 : K) ≠ zero
def CharNe3 (K : Type) [CommField K] : Prop := (ofInt 3 : K) ≠ zero
def Char3 (K : Type) [CommField K] : Prop := (ofInt 3 : K) = zero

def NoCubeRoot1 (K : Type) [CommField K] : Prop :=
  ∀ θ : K, mul θ (mul θ θ) = one → θ = one

theorem cube_eq_cube_of_noCubeRoot1 {K : Type} [CommField K] (hnc : NoCubeRoot1 K)
    {x y : K} (h : mul x (mul x x) = mul y (mul y y)) : x = y := by
  by_cases hy : y = zero
  · subst hy
    rw [mul_zero, mul_zero] at h
    cases mul_eq_zero h with
    | inl hx => exact hx
    | inr hxx =>
      cases mul_eq_zero hxx with
      | inl hx => exact hx
      | inr hx => exact hx
  · have hy3 : mul y (mul y y) ≠ zero := mul_ne_zero hy (mul_ne_zero hy hy)
    let t := div x y
    have ht : mul t (mul t t) = one := by
      have h1 : mul (div x y) (mul (div x y) (div x y)) =
          mul (mul x (mul x x)) (mul (inv y) (mul (inv y) (inv y))) := by
        dsimp [div]
        let env : Nat → K := fun i => match i with | 0 => x | _ => inv y
        exact PolyRefl.eq_of_norm_eq env (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
          (e2 := .mul (.mul (.var 0) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.mul (.var 1) (.var 1)))) rfl
      rw [h1, h]
      have h2 : mul (mul y (mul y y)) (mul (inv y) (mul (inv y) (inv y))) =
          mul (mul y (inv y)) (mul (mul y (inv y)) (mul y (inv y))) := by
        let env : Nat → K := fun i => match i with | 0 => y | _ => inv y
        exact PolyRefl.eq_of_norm_eq env
          (e1 := .mul (.mul (.var 0) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.mul (.var 1) (.var 1))))
          (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))) rfl
      rw [h2, mul_inv y hy, one_mul, one_mul]
    have ht1 : t = one := hnc t ht
    have hxy : mul t y = x := by
      dsimp [t, div]
      rw [mul_assoc, inv_mul hy, mul_one]
    rw [ht1, one_mul] at hxy
    exact hxy.symm

theorem sum_cubes_zero_of_noCubeRoot1 {K : Type} [CommField K] (hnc : NoCubeRoot1 K)
    {p q r : K} (h : add (mul (add p q) (mul (add p q) (add p q))) (mul r (mul r r)) = zero) :
    add (add p q) r = zero := by
  have h1 : mul (add p q) (mul (add p q) (add p q)) = mul (neg r) (mul (neg r) (neg r)) := by
    have hs : neg (mul r (mul r r)) = mul (add p q) (mul (add p q) (add p q)) :=
      neg_eq_of_add_eq_zero (by rw [add_comm]; exact h)
    have hneg : neg (mul r (mul r r)) = mul (neg r) (mul (neg r) (neg r)) := by
      let env : Nat → K := fun _ => r
      exact PolyRefl.eq_of_norm_eq env
        (e1 := .neg (.mul (.var 0) (.mul (.var 0) (.var 0))))
        (e2 := .mul (.neg (.var 0)) (.mul (.neg (.var 0)) (.neg (.var 0)))) rfl
    rw [← hneg]
    exact hs.symm
  have h2 : add p q = neg r := cube_eq_cube_of_noCubeRoot1 hnc h1
  rw [h2, neg_add]

theorem char3_noCubeRoot1 {K : Type} [CommField K] (h3 : Char3 K) : NoCubeRoot1 K := by
  intro θ hθ
  have hfact : mul (sub θ one) (mul (sub θ one) (sub θ one)) = zero := by
    let env : Nat → K := fun _ => θ
    have hid : mul (sub θ one) (mul (sub θ one) (sub θ one)) = sub (mul θ (mul θ θ)) one := by
      simpa [PolyRefl.eval, ofInt, ofNat, zero_add] using PolyRefl.eq_of_norm3_eq h3 env
        (e1 := .mul (.sub (.var 0) (.const 1)) (.mul (.sub (.var 0) (.const 1)) (.sub (.var 0) (.const 1))))
        (e2 := .sub (.mul (.var 0) (.mul (.var 0) (.var 0))) (.const 1)) rfl
    rw [hid, hθ]
    exact add_neg one
  cases mul_eq_zero hfact with
  | inl h => exact eq_of_sub_eq_zero h
  | inr h =>
    cases mul_eq_zero h with
    | inl h1 => exact eq_of_sub_eq_zero h1
    | inr h2 => exact eq_of_sub_eq_zero h2

theorem quad_irred_of_noCubeRoot1 {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K)
    (t : K) : add (mul t t) (add t one) ≠ zero := by
  intro ht
  have hcube : sub (mul t (mul t t)) one = zero := by
    have hmul : sub (mul t (mul t t)) one = mul (sub t one) (add (mul t t) (add t one)) := by
      let env : Nat → K := fun _ => t
      simpa [PolyRefl.eval, ofInt, ofNat, zero_add] using PolyRefl.eq_of_norm_eq env
        (e1 := .sub (.mul (.var 0) (.mul (.var 0) (.var 0))) (.const 1))
        (e2 := .mul (.sub (.var 0) (.const 1)) (.add (.mul (.var 0) (.var 0)) (.add (.var 0) (.const 1)))) rfl
    rw [hmul, ht, mul_zero]
  have ht1 : t = one := hnc t (eq_of_sub_eq_zero hcube)
  rw [ht1, one_mul] at ht
  have h3 : (ofInt 3 : K) = zero := by
    change add (add (add zero one) one) one = zero
    rw [zero_add, add_assoc]
    exact ht
  exact hne3 h3

/-! ## 4. Quadratic Extension K(θ) for Regime (ii) -/

structure KTheta (K : Type) where
  re : K
  im : K
  deriving DecidableEq

namespace KTheta

def zero {K : Type} [CommField K] : KTheta K := ⟨CommField.zero, CommField.zero⟩
def one {K : Type} [CommField K] : KTheta K := ⟨CommField.one, CommField.zero⟩
def theta {K : Type} [CommField K] : KTheta K := ⟨CommField.zero, CommField.one⟩
def conj {K : Type} [CommField K] (z : KTheta K) : KTheta K :=
  ⟨CommField.sub z.re z.im, CommField.neg z.im⟩

def add {K : Type} [CommField K] (x y : KTheta K) : KTheta K :=
  ⟨CommField.add x.re y.re, CommField.add x.im y.im⟩

def neg {K : Type} [CommField K] (x : KTheta K) : KTheta K :=
  ⟨CommField.neg x.re, CommField.neg x.im⟩

def mul {K : Type} [CommField K] (x y : KTheta K) : KTheta K :=
  -- (a + b θ)(c + d θ) = (ac - bd) + (ad + bc - bd) θ since θ^2 = -θ - 1
  ⟨CommField.sub (CommField.mul x.re y.re) (CommField.mul x.im y.im),
   CommField.sub (CommField.add (CommField.mul x.re y.im) (CommField.mul x.im y.re)) (CommField.mul x.im y.im)⟩

def normSq {K : Type} [CommField K] (x : KTheta K) : K :=
  -- a^2 - a b + b^2
  CommField.add (CommField.sub (CommField.mul x.re x.re) (CommField.mul x.re x.im)) (CommField.mul x.im x.im)

def inv {K : Type} [CommField K] (x : KTheta K) : KTheta K :=
  let d := CommField.inv (normSq x)
  ⟨CommField.mul (CommField.sub x.re x.im) d, CommField.mul (CommField.neg x.im) d⟩

theorem normSq_ne_zero {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K)
    {x : KTheta K} (hx : x ≠ zero) : normSq x ≠ CommField.zero := by
  intro hn
  by_cases him : x.im = CommField.zero
  · have hre : x.re = CommField.zero := by
      dsimp [normSq] at hn
      rw [him, CommField.mul_zero, CommField.mul_zero] at hn
      have hn2 : CommField.mul x.re x.re = CommField.zero := by
        let env : Nat → K := fun _ => x.re
        have hsub : CommField.add (CommField.sub (CommField.mul x.re x.re) CommField.zero) CommField.zero =
            CommField.mul x.re x.re := by
          exact PolyRefl.eq_of_norm_eq env
            (e1 := .add (.sub (.mul (.var 0) (.var 0)) (.const 0)) (.const 0))
            (e2 := .mul (.var 0) (.var 0)) rfl
        rw [hsub] at hn
        exact hn
      cases CommField.mul_eq_zero hn2 with
      | inl h => exact h
      | inr h => exact h
    apply hx
    cases x; simp_all [zero]
  · let t := CommField.neg (CommField.div x.re x.im)
    have ht : CommField.add (CommField.mul t t) (CommField.add t CommField.one) = CommField.zero := by
      have hmul : CommField.mul (CommField.mul x.im x.im)
          (CommField.add (CommField.mul t t) (CommField.add t CommField.one)) = normSq x := by
        dsimp [t, CommField.div, normSq]
        let env : Nat → K := fun i => match i with | 0 => x.re | 1 => x.im | _ => CommField.inv x.im
        have hid : CommField.mul (CommField.mul x.im x.im)
            (CommField.add (CommField.mul (CommField.neg (CommField.mul x.re (CommField.inv x.im)))
              (CommField.neg (CommField.mul x.re (CommField.inv x.im))))
              (CommField.add (CommField.neg (CommField.mul x.re (CommField.inv x.im))) CommField.one)) =
            CommField.add (CommField.sub (CommField.mul x.re x.re) (CommField.mul x.re x.im)) (CommField.mul x.im x.im) := by
          -- multiply out using x.im * inv x.im = 1
          have hi : CommField.mul x.im (CommField.inv x.im) = CommField.one := CommField.mul_inv x.im him
          let e1 : PolyRefl.Expr := .mul (.mul (.var 1) (.var 1))
            (.add (.mul (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 0) (.var 2))))
              (.add (.neg (.mul (.var 0) (.var 2))) (.const 1)))
          let e2 : PolyRefl.Expr := .add
            (.sub (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))))
                  (.mul (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 2))))
            (.mul (.var 1) (.var 1))
          have eq12 : PolyRefl.eval env e1 = PolyRefl.eval env e2 :=
            PolyRefl.eq_of_norm_eq env rfl
          simpa [e1, e2, env, PolyRefl.eval, CommField.ofInt, CommField.ofNat, CommField.zero_add, hi, CommField.mul_one] using eq12
        exact hid
      rw [hn] at hmul
      cases CommField.mul_eq_zero hmul with
      | inl him2 =>
        cases CommField.mul_eq_zero him2 with
        | inl h => exact absurd h him
        | inr h => exact absurd h him
      | inr h => exact h
    exact quad_irred_of_noCubeRoot1 hne3 hnc t ht

@[instance_reducible]
def mkField {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) : CommField (KTheta K) where
  zero := zero
  one := one
  add := add
  mul := mul
  neg := neg
  inv := inv
  add_assoc := by
    intro a b c; cases a; cases b; cases c
    simp only [add, CommField.add_assoc]
  add_comm := by
    intro a b; cases a; cases b
    simp only [add, CommField.add_comm]
  zero_add := by
    intro a; cases a
    simp only [add, zero, CommField.zero_add]
  add_neg := by
    intro a; cases a
    simp only [add, neg, zero, CommField.add_neg]
  mul_assoc := by
    intro a b c
    rcases a with ⟨ar, ai⟩; rcases b with ⟨br, bi⟩; rcases c with ⟨cr, ci⟩
    let env : Nat → K := fun i => match i with | 0 => ar | 1 => ai | 2 => br | 3 => bi | 4 => cr | _ => ci
    simp only [mul]; congr 1
    · exact PolyRefl.eq_of_norm_eq env
        (e1 := .sub (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 4))
                     (.mul (.sub (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.mul (.var 1) (.var 3))) (.var 5)))
        (e2 := .sub (.mul (.var 0) (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5))))
                     (.mul (.var 1) (.sub (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.mul (.var 3) (.var 5))))) rfl
    · exact PolyRefl.eq_of_norm_eq env
        (e1 := .sub (.add (.mul (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 5))
                           (.mul (.sub (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.mul (.var 1) (.var 3))) (.var 4)))
                     (.mul (.sub (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.mul (.var 1) (.var 3))) (.var 5)))
        (e2 := .sub (.add (.mul (.var 0) (.sub (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.mul (.var 3) (.var 5))))
                           (.mul (.var 1) (.sub (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5)))))
                     (.mul (.var 1) (.sub (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.mul (.var 3) (.var 5))))) rfl
  mul_comm := by
    intro a b
    rcases a with ⟨ar, ai⟩; rcases b with ⟨br, bi⟩
    simp only [mul]; congr 1
    · rw [CommField.mul_comm ar br, CommField.mul_comm ai bi]
    · rw [CommField.mul_comm ar bi, CommField.mul_comm ai br, CommField.add_comm (CommField.mul br ai), CommField.mul_comm ai bi]
  one_mul := by
    intro a
    rcases a with ⟨ar, ai⟩
    let env : Nat → K := fun i => match i with | 0 => ar | _ => ai
    simp only [mul, one]
    congr 1
    · simpa [env, PolyRefl.eval, CommField.ofInt, CommField.ofNat, CommField.zero_add] using PolyRefl.eq_of_norm_eq env
        (e1 := .sub (.mul (.const 1) (.var 0)) (.mul (.const 0) (.var 1))) (e2 := .var 0) rfl
    · simpa [env, PolyRefl.eval, CommField.ofInt, CommField.ofNat, CommField.zero_add] using PolyRefl.eq_of_norm_eq env
        (e1 := .sub (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.mul (.const 0) (.var 1)))
        (e2 := .var 1) rfl
  mul_inv := by
    intro a ha
    have hn : normSq a ≠ CommField.zero := normSq_ne_zero hne3 hnc ha
    have hi : CommField.mul (normSq a) (CommField.inv (normSq a)) = CommField.one := CommField.mul_inv (normSq a) hn
    cases a with | mk r im =>
    simp only [mul, inv, one]
    let env : Nat → K := fun i => match i with | 0 => r | 1 => im | _ => CommField.inv (normSq ⟨r, im⟩)
    congr 1
    · have hid : CommField.sub (CommField.mul r (CommField.mul (CommField.sub r im) (CommField.inv (normSq ⟨r, im⟩))))
          (CommField.mul im (CommField.mul (CommField.neg im) (CommField.inv (normSq ⟨r, im⟩)))) =
          CommField.mul (normSq ⟨r, im⟩) (CommField.inv (normSq ⟨r, im⟩)) := by
        exact PolyRefl.eq_of_norm_eq env
          (e1 := .sub (.mul (.var 0) (.mul (.sub (.var 0) (.var 1)) (.var 2)))
                       (.mul (.var 1) (.mul (.neg (.var 1)) (.var 2))))
          (e2 := .mul (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 1))) (.mul (.var 1) (.var 1))) (.var 2)) rfl
      rw [hid, hi]
    · simpa [env, PolyRefl.eval, CommField.ofInt, CommField.ofNat, CommField.zero_add] using PolyRefl.eq_of_norm_eq env
        (e1 := .sub (.add (.mul (.var 0) (.mul (.neg (.var 1)) (.var 2)))
                           (.mul (.var 1) (.mul (.sub (.var 0) (.var 1)) (.var 2))))
                     (.mul (.var 1) (.mul (.neg (.var 1)) (.var 2))))
        (e2 := .const 0) rfl
  left_distrib := by
    intro a b c
    rcases a with ⟨ar, ai⟩; rcases b with ⟨br, bi⟩; rcases c with ⟨cr, ci⟩
    let env : Nat → K := fun i => match i with | 0 => ar | 1 => ai | 2 => br | 3 => bi | 4 => cr | _ => ci
    simp only [mul, add]; congr 1
    · exact PolyRefl.eq_of_norm_eq env
        (e1 := .sub (.mul (.var 0) (.add (.var 2) (.var 4))) (.mul (.var 1) (.add (.var 3) (.var 5))))
        (e2 := .add (.sub (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
                     (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))) rfl
    · exact PolyRefl.eq_of_norm_eq env
        (e1 := .sub (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4))))
                     (.mul (.var 1) (.add (.var 3) (.var 5))))
        (e2 := .add (.sub (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.mul (.var 1) (.var 3)))
                     (.sub (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.mul (.var 1) (.var 5)))) rfl
  zero_ne_one := by
    intro h
    have hre := congrArg KTheta.re h
    exact CommField.zero_ne_one hre

end KTheta

end Sklyanin

/-! ## 5. Sklyanin Relation Space, Graded Isomorphism, Rank-1 Tensors, and 1-Dim Reps -/

namespace Sklyanin
open CommField

@[ext] structure Mat3 (K : Type) where
  m00 : K
  m01 : K
  m02 : K
  m10 : K
  m11 : K
  m12 : K
  m20 : K
  m21 : K
  m22 : K

def det3 {K : Type} [CommField K] (M : Mat3 K) : K :=
  add (sub (mul M.m00 (sub (mul M.m11 M.m22) (mul M.m12 M.m21)))
           (mul M.m01 (sub (mul M.m10 M.m22) (mul M.m12 M.m20))))
      (mul M.m02 (sub (mul M.m10 M.m21) (mul M.m11 M.m20)))

def matId3 {K : Type} [CommField K] : Mat3 K :=
  ⟨one, zero, zero, zero, one, zero, zero, zero, one⟩

def matSwapXY {K : Type} [CommField K] : Mat3 K :=
  ⟨zero, one, zero, one, zero, zero, zero, zero, one⟩

def matScale3 {K : Type} [CommField K] (c : K) (M : Mat3 K) : Mat3 K :=
  ⟨mul c M.m00, mul c M.m01, mul c M.m02,
   mul c M.m10, mul c M.m11, mul c M.m12,
   mul c M.m20, mul c M.m21, mul c M.m22⟩

def matMul3 {K : Type} [CommField K] (A B : Mat3 K) : Mat3 K :=
  let dot (a0 a1 a2 b0 b1 b2 : K) : K := add (add (mul a0 b0) (mul a1 b1)) (mul a2 b2)
  ⟨dot A.m00 A.m01 A.m02 B.m00 B.m10 B.m20,
   dot A.m00 A.m01 A.m02 B.m01 B.m11 B.m21,
   dot A.m00 A.m01 A.m02 B.m02 B.m12 B.m22,
   dot A.m10 A.m11 A.m12 B.m00 B.m10 B.m20,
   dot A.m10 A.m11 A.m12 B.m01 B.m11 B.m21,
   dot A.m10 A.m11 A.m12 B.m02 B.m12 B.m22,
   dot A.m20 A.m21 A.m22 B.m00 B.m10 B.m20,
   dot A.m20 A.m21 A.m22 B.m01 B.m11 B.m21,
   dot A.m20 A.m21 A.m22 B.m02 B.m12 B.m22⟩

def matTranspose3 {K : Type} (M : Mat3 K) : Mat3 K :=
  ⟨M.m00, M.m10, M.m20, M.m01, M.m11, M.m21, M.m02, M.m12, M.m22⟩

theorem det3_matId3 {K : Type} [CommField K] : det3 (matId3 : Mat3 K) = one := by
  let env : Nat → K := fun _ => zero
  simpa [det3, matId3, env, PolyRefl.eval, ofInt, ofNat, zero_add] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.sub (.mul (.const 1) (.sub (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0))))
                       (.mul (.const 0) (.sub (.mul (.const 0) (.const 1)) (.mul (.const 0) (.const 0)))))
                 (.mul (.const 0) (.sub (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const 0)))))
    (e2 := .const 1) rfl

theorem det3_matSwapXY {K : Type} [CommField K] : det3 (matSwapXY : Mat3 K) = neg one := by
  let env : Nat → K := fun _ => zero
  simpa [det3, matSwapXY, env, PolyRefl.eval, ofInt, ofNat, zero_add] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.sub (.mul (.const 0) (.sub (.mul (.const 0) (.const 1)) (.mul (.const 0) (.const 0))))
                       (.mul (.const 1) (.sub (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0)))))
                 (.mul (.const 0) (.sub (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 0)))))
    (e2 := .neg (.const 1)) rfl

theorem det3_diag {K : Type} [CommField K] (d0 d1 d2 : K) :
    det3 ⟨d0, zero, zero, zero, d1, zero, zero, zero, d2⟩ = mul d0 (mul d1 d2) := by
  let env : Nat → K := fun i => match i with | 0 => d0 | 1 => d1 | _ => d2
  simpa [det3, env, PolyRefl.eval, ofInt, ofNat, zero_add] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.sub (.mul (.var 0) (.sub (.mul (.var 1) (.var 2)) (.mul (.const 0) (.const 0))))
                       (.mul (.const 0) (.sub (.mul (.const 0) (.var 2)) (.mul (.const 0) (.const 0)))))
                 (.mul (.const 0) (.sub (.mul (.const 0) (.const 0)) (.mul (.var 1) (.const 0)))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) rfl

/-- Tensor element in V ⊗ V viewed as a 3×3 matrix (entry (i,j) = coeff of x_i ⊗ x_j). -/
abbrev RelMat (K : Type) := Mat3 K

def relMatAdd {K : Type} [CommField K] (A B : RelMat K) : RelMat K :=
  ⟨add A.m00 B.m00, add A.m01 B.m01, add A.m02 B.m02,
   add A.m10 B.m10, add A.m11 B.m11, add A.m12 B.m12,
   add A.m20 B.m20, add A.m21 B.m21, add A.m22 B.m22⟩

def relMatScale {K : Type} [CommField K] (c : K) (A : RelMat K) : RelMat K :=
  matScale3 c A

/-- Action of linear substitution M (x_i = Σ_j M_{ij} u_j) on V ⊗ V:
    (M ⊗ M)(A) = Mᵀ * A * M. -/
def applyTensor {K : Type} [CommField K] (M A : Mat3 K) : Mat3 K :=
  matMul3 (matTranspose3 M) (matMul3 A M)

def sklyaninF1 (K : Type) [CommField K] (p q r : K) : RelMat K :=
  ⟨r, zero, zero, zero, zero, p, zero, q, zero⟩

def sklyaninF2 (K : Type) [CommField K] (p q r : K) : RelMat K :=
  ⟨zero, zero, q, zero, r, zero, p, zero, zero⟩

def sklyaninF3 (K : Type) [CommField K] (p q r : K) : RelMat K :=
  ⟨zero, p, zero, q, zero, zero, zero, zero, r⟩

def linCombRels {K : Type} [CommField K] (c1 c2 c3 : K) (p q r : K) : RelMat K :=
  relMatAdd (relMatScale c1 (sklyaninF1 K p q r))
    (relMatAdd (relMatScale c2 (sklyaninF2 K p q r)) (relMatScale c3 (sklyaninF3 K p q r)))

/-- Graded algebra isomorphism Q_{p,q,r} ≅ Q_{p',q',r'} over K. -/
def GradedIso (K : Type) [CommField K] (p q r p' q' r' : K) : Prop :=
  ∃ M C : Mat3 K, det3 M ≠ zero ∧ det3 C ≠ zero ∧
    applyTensor M (sklyaninF1 K p q r) = linCombRels C.m00 C.m01 C.m02 p' q' r' ∧
    applyTensor M (sklyaninF2 K p q r) = linCombRels C.m10 C.m11 C.m12 p' q' r' ∧
    applyTensor M (sklyaninF3 K p q r) = linCombRels C.m20 C.m21 C.m22 p' q' r'

theorem gradedIso_refl {K : Type} [CommField K] (p q r : K) : GradedIso K p q r p q r := by
  refine ⟨matId3, matId3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det3_matId3]; exact zero_ne_one.symm
  · rw [det3_matId3]; exact zero_ne_one.symm
  · ext <;> simp [applyTensor, matId3, matTranspose3, matMul3, linCombRels, relMatAdd, relMatScale, matScale3,
                  sklyaninF1, sklyaninF2, sklyaninF3, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero]
  · ext <;> simp [applyTensor, matId3, matTranspose3, matMul3, linCombRels, relMatAdd, relMatScale, matScale3,
                  sklyaninF1, sklyaninF2, sklyaninF3, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero]
  · ext <;> simp [applyTensor, matId3, matTranspose3, matMul3, linCombRels, relMatAdd, relMatScale, matScale3,
                  sklyaninF1, sklyaninF2, sklyaninF3, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero]

theorem gradedIso_scale {K : Type} [CommField K] {p q r lam : K} (hlam : lam ≠ zero) :
    GradedIso K p q r (mul lam p) (mul lam q) (mul lam r) := by
  let invLam := inv lam
  let C : Mat3 K := ⟨invLam, zero, zero, zero, invLam, zero, zero, zero, invLam⟩
  refine ⟨matId3, C, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det3_matId3]; exact zero_ne_one.symm
  · rw [det3_diag]
    exact mul_ne_zero (inv_ne_zero hlam) (mul_ne_zero (inv_ne_zero hlam) (inv_ne_zero hlam))
  · have hi : mul invLam lam = one := inv_mul hlam
    ext <;> simp [C, applyTensor, matId3, matTranspose3, matMul3, linCombRels, relMatAdd, relMatScale, matScale3,
                  sklyaninF1, sklyaninF2, sklyaninF3, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero,
                  ← mul_assoc, hi]
  · have hi : mul invLam lam = one := inv_mul hlam
    ext <;> simp [C, applyTensor, matId3, matTranspose3, matMul3, linCombRels, relMatAdd, relMatScale, matScale3,
                  sklyaninF1, sklyaninF2, sklyaninF3, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero,
                  ← mul_assoc, hi]
  · have hi : mul invLam lam = one := inv_mul hlam
    ext <;> simp [C, applyTensor, matId3, matTranspose3, matMul3, linCombRels, relMatAdd, relMatScale, matScale3,
                  sklyaninF1, sklyaninF2, sklyaninF3, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero,
                  ← mul_assoc, hi]

theorem gradedIso_swap {K : Type} [CommField K] (p q r : K) : GradedIso K p q r q p r := by
  refine ⟨matSwapXY, matSwapXY, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det3_matSwapXY]; intro h
    have h1 := congrArg neg h
    rw [neg_neg, neg_zero] at h1
    exact zero_ne_one h1.symm
  · rw [det3_matSwapXY]; intro h
    have h1 := congrArg neg h
    rw [neg_neg, neg_zero] at h1
    exact zero_ne_one h1.symm
  · ext <;> simp [applyTensor, matSwapXY, matTranspose3, matMul3, linCombRels, relMatAdd, relMatScale, matScale3,
                  sklyaninF1, sklyaninF2, sklyaninF3, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero]
  · ext <;> simp [applyTensor, matSwapXY, matTranspose3, matMul3, linCombRels, relMatAdd, relMatScale, matScale3,
                  sklyaninF1, sklyaninF2, sklyaninF3, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero]
  · ext <;> simp [applyTensor, matSwapXY, matTranspose3, matMul3, linCombRels, relMatAdd, relMatScale, matScale3,
                  sklyaninF1, sklyaninF2, sklyaninF3, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero]

/-! ### Rank-1 Quadratic Relations & 1-Dimensional Representations (Isomorphism Invariants) -/

def AllMinors2Zero {K : Type} [CommField K] (A : Mat3 K) : Prop :=
  mul A.m00 A.m11 = mul A.m01 A.m10 ∧
  mul A.m00 A.m12 = mul A.m02 A.m10 ∧
  mul A.m01 A.m12 = mul A.m02 A.m11 ∧
  mul A.m00 A.m21 = mul A.m01 A.m20 ∧
  mul A.m00 A.m22 = mul A.m02 A.m20 ∧
  mul A.m01 A.m22 = mul A.m02 A.m21 ∧
  mul A.m10 A.m21 = mul A.m11 A.m20 ∧
  mul A.m10 A.m22 = mul A.m12 A.m20 ∧
  mul A.m11 A.m22 = mul A.m12 A.m21

def IsRank1Rel {K : Type} [CommField K] (p q r c1 c2 c3 : K) : Prop :=
  (c1 ≠ zero ∨ c2 ≠ zero ∨ c3 ≠ zero) ∧ AllMinors2Zero (linCombRels c1 c2 c3 p q r)

def outerProd {K : Type} [CommField K] (u0 u1 u2 v0 v1 v2 : K) : Mat3 K :=
  ⟨mul u0 v0, mul u0 v1, mul u0 v2,
   mul u1 v0, mul u1 v1, mul u1 v2,
   mul u2 v0, mul u2 v1, mul u2 v2⟩

theorem allMinors2Zero_outer {K : Type} [CommField K] (u0 u1 u2 v0 v1 v2 : K) :
    AllMinors2Zero (outerProd u0 u1 u2 v0 v1 v2) := by
  dsimp [AllMinors2Zero, outerProd]
  let env : Nat → K := fun i => match i with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => v0 | 4 => v1 | _ => v2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env (e1 := .mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (e2 := .mul (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3))) rfl
  · simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env (e1 := .mul (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 5))) (e2 := .mul (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 3))) rfl
  · simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env (e1 := .mul (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))) (e2 := .mul (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) rfl
  · simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env (e1 := .mul (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 4))) (e2 := .mul (.mul (.var 0) (.var 4)) (.mul (.var 2) (.var 3))) rfl
  · simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env (e1 := .mul (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 5))) (e2 := .mul (.mul (.var 0) (.var 5)) (.mul (.var 2) (.var 3))) rfl
  · simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env (e1 := .mul (.mul (.var 0) (.var 4)) (.mul (.var 2) (.var 5))) (e2 := .mul (.mul (.var 0) (.var 5)) (.mul (.var 2) (.var 4))) rfl
  · simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env (e1 := .mul (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 4))) (e2 := .mul (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 3))) rfl
  · simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env (e1 := .mul (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 5))) (e2 := .mul (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 3))) rfl
  · simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env (e1 := .mul (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5))) (e2 := .mul (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))) rfl

theorem matMul3_outer {K : Type} [CommField K] (u0 u1 u2 v0 v1 v2 : K) (M : Mat3 K) :
    matMul3 (outerProd u0 u1 u2 v0 v1 v2) M =
    outerProd u0 u1 u2
      (add (add (mul v0 M.m00) (mul v1 M.m10)) (mul v2 M.m20))
      (add (add (mul v0 M.m01) (mul v1 M.m11)) (mul v2 M.m21))
      (add (add (mul v0 M.m02) (mul v1 M.m12)) (mul v2 M.m22)) := by
  ext <;> dsimp [matMul3, outerProd] <;>
    simp only [left_distrib, mul_assoc]

theorem outer_matMul3_left {K : Type} [CommField K] (A : Mat3 K) (u0 u1 u2 w0 w1 w2 : K) :
    matMul3 A (outerProd u0 u1 u2 w0 w1 w2) =
    outerProd
      (add (add (mul A.m00 u0) (mul A.m01 u1)) (mul A.m02 u2))
      (add (add (mul A.m10 u0) (mul A.m11 u1)) (mul A.m12 u2))
      (add (add (mul A.m20 u0) (mul A.m21 u1)) (mul A.m22 u2))
      w0 w1 w2 := by
  ext <;> dsimp [matMul3, outerProd] <;>
    simp only [right_distrib, mul_assoc]

theorem applyTensor_outer {K : Type} [CommField K] (M : Mat3 K) (u0 u1 u2 v0 v1 v2 : K) :
    applyTensor M (outerProd u0 u1 u2 v0 v1 v2) =
    outerProd
      (add (add (mul M.m00 u0) (mul M.m10 u1)) (mul M.m20 u2))
      (add (add (mul M.m01 u0) (mul M.m11 u1)) (mul M.m21 u2))
      (add (add (mul M.m02 u0) (mul M.m12 u1)) (mul M.m22 u2))
      (add (add (mul v0 M.m00) (mul v1 M.m10)) (mul v2 M.m20))
      (add (add (mul v0 M.m01) (mul v1 M.m11)) (mul v2 M.m21))
      (add (add (mul v0 M.m02) (mul v1 M.m12)) (mul v2 M.m22)) := by
  dsimp [applyTensor]
  rw [matMul3_outer, outer_matMul3_left]
  rfl

theorem rank1_factor {K : Type} [CommField K] (A : Mat3 K) (hA : AllMinors2Zero A) :
    ∃ u0 u1 u2 v0 v1 v2 : K, A = outerProd u0 u1 u2 v0 v1 v2 := by
  rcases hA with ⟨h01, h02, h03, h12, h13, h14, h23, h24, h25⟩
  have eq_of_pivot : ∀ (a b c d : K), a ≠ zero → mul a d = mul c b → d = mul (mul b (inv a)) c := by
    intro a b c d ha h
    have h1 := congrArg (mul (inv a)) h
    rw [← mul_assoc, inv_mul ha, one_mul, mul_comm c b] at h1
    rw [h1, mul_comm (inv a) (mul b c), mul_assoc b c (inv a), mul_comm c (inv a), ← mul_assoc]
  by_cases p00 : A.m00 ≠ zero
  · refine ⟨one, mul A.m10 (inv A.m00), mul A.m20 (inv A.m00), A.m00, A.m01, A.m02, ?_⟩
    rcases A with ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
    dsimp at p00 h01 h02 h12 h13 ⊢
    congr 1 <;> (try simp only [one_mul])
    · rw [mul_assoc, inv_mul p00, mul_one]
    · exact eq_of_pivot a00 a10 a01 a11 p00 h01
    · exact eq_of_pivot a00 a10 a02 a12 p00 h02
    · rw [mul_assoc, inv_mul p00, mul_one]
    · exact eq_of_pivot a00 a20 a01 a21 p00 h12
    · exact eq_of_pivot a00 a20 a02 a22 p00 h13
  have ha00 : A.m00 = zero := Classical.byContradiction p00
  by_cases p01 : A.m01 ≠ zero
  · refine ⟨one, mul A.m11 (inv A.m01), mul A.m21 (inv A.m01), zero, A.m01, A.m02, ?_⟩
    rcases A with ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
    dsimp at ha00 p01 h01 h03 h12 h14 ⊢; subst ha00
    have ha10 : a10 = zero := by
      have h := h01.symm; rw [zero_mul] at h
      exact (mul_eq_zero h).resolve_left p01
    have ha20 : a20 = zero := by
      have h := h12.symm; rw [zero_mul] at h
      exact (mul_eq_zero h).resolve_left p01
    congr 1 <;> (try simp only [one_mul, mul_zero])
    · exact ha10
    · rw [mul_assoc, inv_mul p01, mul_one]
    · exact eq_of_pivot a01 a11 a02 a12 p01 h03
    · exact ha20
    · rw [mul_assoc, inv_mul p01, mul_one]
    · exact eq_of_pivot a01 a21 a02 a22 p01 h14
  have ha01 : A.m01 = zero := Classical.byContradiction p01
  by_cases p02 : A.m02 ≠ zero
  · refine ⟨one, mul A.m12 (inv A.m02), mul A.m22 (inv A.m02), zero, zero, A.m02, ?_⟩
    rcases A with ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
    dsimp at ha00 ha01 p02 h02 h03 h13 h14 ⊢; subst ha00 ha01
    have ha10 : a10 = zero := by
      have h := h02.symm; rw [zero_mul] at h
      exact (mul_eq_zero h).resolve_left p02
    have ha11 : a11 = zero := by
      have h := h03.symm; rw [zero_mul] at h
      exact (mul_eq_zero h).resolve_left p02
    have ha20 : a20 = zero := by
      have h := h13.symm; rw [zero_mul] at h
      exact (mul_eq_zero h).resolve_left p02
    have ha21 : a21 = zero := by
      have h := h14.symm; rw [zero_mul] at h
      exact (mul_eq_zero h).resolve_left p02
    congr 1 <;> (try simp only [one_mul, mul_zero]) <;>
      (try assumption) <;> (rw [mul_assoc, inv_mul p02, mul_one])
  have ha02 : A.m02 = zero := Classical.byContradiction p02
  by_cases p10 : A.m10 ≠ zero
  · refine ⟨zero, one, mul A.m20 (inv A.m10), A.m10, A.m11, A.m12, ?_⟩
    rcases A with ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
    dsimp at ha00 ha01 ha02 p10 h23 h24 ⊢; subst ha00 ha01 ha02
    congr 1 <;> (try simp only [one_mul, zero_mul])
    · rw [mul_assoc, inv_mul p10, mul_one]
    · exact eq_of_pivot a10 a20 a11 a21 p10 h23
    · exact eq_of_pivot a10 a20 a12 a22 p10 h24
  have ha10 : A.m10 = zero := Classical.byContradiction p10
  by_cases p11 : A.m11 ≠ zero
  · refine ⟨zero, one, mul A.m21 (inv A.m11), zero, A.m11, A.m12, ?_⟩
    rcases A with ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
    dsimp at ha00 ha01 ha02 ha10 p11 h23 h25 ⊢; subst ha00 ha01 ha02 ha10
    have ha20 : a20 = zero := by
      have h := h23.symm; rw [zero_mul] at h
      exact (mul_eq_zero h).resolve_left p11
    congr 1 <;> (try simp only [one_mul, zero_mul, mul_zero])
    · exact ha20
    · rw [mul_assoc, inv_mul p11, mul_one]
    · exact eq_of_pivot a11 a21 a12 a22 p11 h25
  have ha11 : A.m11 = zero := Classical.byContradiction p11
  by_cases p12 : A.m12 ≠ zero
  · refine ⟨zero, one, mul A.m22 (inv A.m12), zero, zero, A.m12, ?_⟩
    rcases A with ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
    dsimp at ha00 ha01 ha02 ha10 ha11 p12 h24 h25 ⊢; subst ha00 ha01 ha02 ha10 ha11
    have ha20 : a20 = zero := by
      have h := h24.symm; rw [zero_mul] at h
      exact (mul_eq_zero h).resolve_left p12
    have ha21 : a21 = zero := by
      have h := h25.symm; rw [zero_mul] at h
      exact (mul_eq_zero h).resolve_left p12
    congr 1 <;> (try simp only [one_mul, zero_mul, mul_zero]) <;>
      (try assumption) <;> (rw [mul_assoc, inv_mul p12, mul_one])
  have ha12 : A.m12 = zero := Classical.byContradiction p12
  refine ⟨zero, zero, one, A.m20, A.m21, A.m22, ?_⟩
  rcases A with ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
  dsimp at ha00 ha01 ha02 ha10 ha11 ha12 ⊢; subst ha00 ha01 ha02 ha10 ha11 ha12
  congr 1 <;> (try simp only [one_mul, zero_mul])

theorem allMinors2Zero_applyTensor {K : Type} [CommField K] (M A : Mat3 K)
    (hA : AllMinors2Zero A) : AllMinors2Zero (applyTensor M A) := by
  rcases rank1_factor A hA with ⟨u0, u1, u2, v0, v1, v2, rfl⟩
  rw [applyTensor_outer]
  exact allMinors2Zero_outer _ _ _ _ _ _

end Sklyanin

/-! ## 6. Regime (ii): Adjugate, K-Form Obstructions, Fourier Isomorphisms, and Hessian Galois Descent -/

namespace Sklyanin
open CommField

/-! ### Adjugate Matrix & Invertibility Helpers -/

def adj3 {K : Type} [CommField K] (M : Mat3 K) : Mat3 K :=
  ⟨sub (mul M.m11 M.m22) (mul M.m12 M.m21),
   neg (sub (mul M.m01 M.m22) (mul M.m02 M.m21)),
   sub (mul M.m01 M.m12) (mul M.m02 M.m11),
   neg (sub (mul M.m10 M.m22) (mul M.m12 M.m20)),
   sub (mul M.m00 M.m22) (mul M.m02 M.m20),
   neg (sub (mul M.m00 M.m12) (mul M.m02 M.m10)),
   sub (mul M.m10 M.m21) (mul M.m11 M.m20),
   neg (sub (mul M.m00 M.m21) (mul M.m01 M.m20)),
   sub (mul M.m00 M.m11) (mul M.m01 M.m10)⟩

private theorem laplace_det {K : Type} [CommField K] (a0 a1 a2 b0 b1 b2 c0 c1 c2 : K) :
    add (add (mul (sub (mul b1 c2) (mul b2 c1)) a0)
             (mul (neg (sub (mul a1 c2) (mul a2 c1))) b0))
        (mul (sub (mul a1 b2) (mul a2 b1)) c0) =
    add (sub (mul a0 (sub (mul b1 c2) (mul b2 c1)))
             (mul a1 (sub (mul b0 c2) (mul b2 c0))))
        (mul a2 (sub (mul b0 c1) (mul b1 c0))) := by
  let env : Nat → K := fun i => match i with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | 5 => b2 | 6 => c0 | 7 => c1 | _ => c2
  simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.add (.mul (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 7))) (.var 0))
                       (.mul (.neg (.sub (.mul (.var 1) (.var 8)) (.mul (.var 2) (.var 7)))) (.var 3)))
                 (.mul (.sub (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))) (.var 6)))
    (e2 := .add (.sub (.mul (.var 0) (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 7))))
                       (.mul (.var 1) (.sub (.mul (.var 3) (.var 8)) (.mul (.var 5) (.var 6)))))
                 (.mul (.var 2) (.sub (.mul (.var 3) (.var 7)) (.mul (.var 4) (.var 6))))) rfl

private theorem laplace_zero {K : Type} [CommField K] (a0 a1 a2 b0 b1 b2 c0 c1 c2 : K) :
    add (add (mul (sub (mul b1 c2) (mul b2 c1)) a0)
             (mul (neg (sub (mul a1 c2) (mul a2 c1))) b0))
        (mul (sub (mul a1 b2) (mul a2 b1)) c0) =
    add (add (mul (sub (mul b1 c2) (mul b2 c1)) a0)
             (mul (neg (sub (mul a1 c2) (mul a2 c1))) b0))
        (mul (sub (mul a1 b2) (mul a2 b1)) c0) := rfl

private theorem laplace_zero_id {K : Type} [CommField K] (a1 a2 b1 b2 c1 c2 d0 d1 d2 : K) :
    add (add (mul (sub (mul b1 c2) (mul b2 c1)) d0)
             (mul (neg (sub (mul a1 c2) (mul a2 c1))) d1))
        (mul (sub (mul a1 b2) (mul a2 b1)) d2) =
    add (sub (mul d0 (sub (mul b1 c2) (mul b2 c1)))
             (mul d1 (sub (mul a1 c2) (mul a2 c1))))
        (mul d2 (sub (mul a1 b2) (mul a2 b1))) := by
  let env : Nat → K := fun i => match i with
    | 0 => d0 | 1 => d1 | 2 => d2 | 3 => a1 | 4 => a2 | 5 => b1 | 6 => b2 | 7 => c1 | _ => c2
  simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.add (.mul (.sub (.mul (.var 5) (.var 8)) (.mul (.var 6) (.var 7))) (.var 0))
                       (.mul (.neg (.sub (.mul (.var 3) (.var 8)) (.mul (.var 4) (.var 7)))) (.var 1)))
                 (.mul (.sub (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 5))) (.var 2)))
    (e2 := .add (.sub (.mul (.var 0) (.sub (.mul (.var 5) (.var 8)) (.mul (.var 6) (.var 7))))
                       (.mul (.var 1) (.sub (.mul (.var 3) (.var 8)) (.mul (.var 4) (.var 7)))))
                 (.mul (.var 2) (.sub (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 5))))) rfl

private theorem laplace_zero_eq {K : Type} [CommField K] (a0 a1 b0 b1 c0 c1 : K) :
    add (add (mul (sub (mul b0 c1) (mul b1 c0)) a0)
             (mul (neg (sub (mul a0 c1) (mul a1 c0))) b0))
        (mul (sub (mul a0 b1) (mul a1 b0)) c0) = zero := by
  let env : Nat → K := fun i => match i with
    | 0 => a0 | 1 => a1 | 2 => b0 | 3 => b1 | 4 => c0 | _ => c1
  simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.add (.mul (.sub (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.var 0))
                       (.mul (.neg (.sub (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.var 2)))
                 (.mul (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))
    (e2 := .const 0) rfl

private theorem laplace_zero_mid {K : Type} [CommField K] (a0 a1 a2 b0 b1 b2 c0 c1 c2 : K) :
    add (add (mul (neg (sub (mul b0 c2) (mul b2 c0))) a0)
             (mul (sub (mul a0 c2) (mul a2 c0)) b0))
        (mul (neg (sub (mul a0 b2) (mul a2 b0))) c0) = zero := by
  let env : Nat → K := fun i => match i with
    | 0 => a0 | 1 => a2 | 2 => b0 | 3 => b2 | 4 => c0 | _ => c2
  simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.add (.mul (.neg (.sub (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.var 0))
                       (.mul (.sub (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2)))
                 (.mul (.neg (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.var 4)))
    (e2 := .const 0) rfl

private theorem laplace_det_mid {K : Type} [CommField K] (a0 a1 a2 b0 b1 b2 c0 c1 c2 : K) :
    add (add (mul (neg (sub (mul b0 c2) (mul b2 c0))) a1)
             (mul (sub (mul a0 c2) (mul a2 c0)) b1))
        (mul (neg (sub (mul a0 b2) (mul a2 b0))) c1) =
    add (sub (mul a0 (sub (mul b1 c2) (mul b2 c1)))
             (mul a1 (sub (mul b0 c2) (mul b2 c0))))
        (mul a2 (sub (mul b0 c1) (mul b1 c0))) := by
  let env : Nat → K := fun i => match i with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | 5 => b2 | 6 => c0 | 7 => c1 | _ => c2
  simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.add (.mul (.neg (.sub (.mul (.var 3) (.var 8)) (.mul (.var 5) (.var 6)))) (.var 1))
                       (.mul (.sub (.mul (.var 0) (.var 8)) (.mul (.var 2) (.var 6))) (.var 4)))
                 (.mul (.neg (.sub (.mul (.var 0) (.var 5)) (.mul (.var 2) (.var 3)))) (.var 7)))
    (e2 := .add (.sub (.mul (.var 0) (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 7))))
                       (.mul (.var 1) (.sub (.mul (.var 3) (.var 8)) (.mul (.var 5) (.var 6)))))
                 (.mul (.var 2) (.sub (.mul (.var 3) (.var 7)) (.mul (.var 4) (.var 6))))) rfl

private theorem laplace_det_bot {K : Type} [CommField K] (a0 a1 a2 b0 b1 b2 c0 c1 c2 : K) :
    add (add (mul (sub (mul b0 c1) (mul b1 c0)) a2)
             (mul (neg (sub (mul a0 c1) (mul a1 c0))) b2))
        (mul (sub (mul a0 b1) (mul a1 b0)) c2) =
    add (sub (mul a0 (sub (mul b1 c2) (mul b2 c1)))
             (mul a1 (sub (mul b0 c2) (mul b2 c0))))
        (mul a2 (sub (mul b0 c1) (mul b1 c0))) := by
  let env : Nat → K := fun i => match i with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | 5 => b2 | 6 => c0 | 7 => c1 | _ => c2
  simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.add (.mul (.sub (.mul (.var 3) (.var 7)) (.mul (.var 4) (.var 6))) (.var 2))
                       (.mul (.neg (.sub (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.var 5)))
                 (.mul (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3))) (.var 8)))
    (e2 := .add (.sub (.mul (.var 0) (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 7))))
                       (.mul (.var 1) (.sub (.mul (.var 3) (.var 8)) (.mul (.var 5) (.var 6)))))
                 (.mul (.var 2) (.sub (.mul (.var 3) (.var 7)) (.mul (.var 4) (.var 6))))) rfl

private theorem laplace_zero_eq_alt {K : Type} [CommField K] (a0 a1 b0 b1 c0 c1 : K) :
    add (add (mul (sub (mul b1 c0) (mul b0 c1)) a0)
             (mul (neg (sub (mul a1 c0) (mul a0 c1))) b0))
        (mul (sub (mul a1 b0) (mul a0 b1)) c0) = zero := by
  let env : Nat → K := fun i => match i with
    | 0 => a0 | 1 => a1 | 2 => b0 | 3 => b1 | 4 => c0 | _ => c1
  simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.add (.mul (.sub (.mul (.var 3) (.var 4)) (.mul (.var 2) (.var 5))) (.var 0))
                       (.mul (.neg (.sub (.mul (.var 1) (.var 4)) (.mul (.var 0) (.var 5)))) (.var 2)))
                 (.mul (.sub (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) (.var 4)))
    (e2 := .const 0) rfl

private theorem laplace_zero_mid_alt {K : Type} [CommField K] (a0 a1 a2 b0 b1 b2 c0 c1 c2 : K) :
    add (add (mul (neg (sub (mul b2 c0) (mul b0 c2))) a0)
             (mul (sub (mul a2 c0) (mul a0 c2)) b0))
        (mul (neg (sub (mul a2 b0) (mul a0 b2))) c0) = zero := by
  let env : Nat → K := fun i => match i with
    | 0 => a0 | 1 => a2 | 2 => b0 | 3 => b2 | 4 => c0 | _ => c2
  simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.add (.mul (.neg (.sub (.mul (.var 3) (.var 4)) (.mul (.var 2) (.var 5)))) (.var 0))
                       (.mul (.sub (.mul (.var 1) (.var 4)) (.mul (.var 0) (.var 5))) (.var 2)))
                 (.mul (.neg (.sub (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3)))) (.var 4)))
    (e2 := .const 0) rfl

theorem matMul3_adj3 {K : Type} [CommField K] (M : Mat3 K) :
    matMul3 (adj3 M) M = matScale3 (det3 M) matId3 := by
  ext <;> dsimp [matMul3, adj3, matScale3, matId3, det3] <;> (try simp only [mul_zero, mul_one])
  · exact laplace_det M.m00 M.m01 M.m02 M.m10 M.m11 M.m12 M.m20 M.m21 M.m22
  · exact laplace_zero_eq M.m01 M.m02 M.m11 M.m12 M.m21 M.m22
  · exact laplace_zero_eq_alt M.m02 M.m01 M.m12 M.m11 M.m22 M.m21
  · exact laplace_zero_mid M.m00 M.m01 M.m02 M.m10 M.m11 M.m12 M.m20 M.m21 M.m22
  · exact laplace_det_mid M.m00 M.m01 M.m02 M.m10 M.m11 M.m12 M.m20 M.m21 M.m22
  · exact laplace_zero_mid_alt M.m02 M.m01 M.m00 M.m12 M.m11 M.m10 M.m22 M.m21 M.m20
  · exact laplace_zero_eq M.m00 M.m01 M.m10 M.m11 M.m20 M.m21
  · exact laplace_zero_eq_alt M.m01 M.m00 M.m11 M.m10 M.m21 M.m20
  · exact laplace_det_bot M.m00 M.m01 M.m02 M.m10 M.m11 M.m12 M.m20 M.m21 M.m22

def matVec3 {K : Type} [CommField K] (M : Mat3 K) (v0 v1 v2 : K) : K × K × K :=
  (add (add (mul M.m00 v0) (mul M.m01 v1)) (mul M.m02 v2),
   add (add (mul M.m10 v0) (mul M.m11 v1)) (mul M.m12 v2),
   add (add (mul M.m20 v0) (mul M.m21 v1)) (mul M.m22 v2))

theorem matVec3_mul {K : Type} [CommField K] (A B : Mat3 K) (v0 v1 v2 : K) :
    let w := matVec3 B v0 v1 v2
    matVec3 A w.1 w.2.1 w.2.2 = matVec3 (matMul3 A B) v0 v1 v2 := by
  dsimp [matVec3, matMul3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp only [left_distrib, right_distrib]; ac_rfl)

theorem matVec3_inj {K : Type} [CommField K] {M : Mat3 K} (hdet : det3 M ≠ zero)
    {u0 u1 u2 v0 v1 v2 : K} (heq : matVec3 M u0 u1 u2 = matVec3 M v0 v1 v2) :
    u0 = v0 ∧ u1 = v1 ∧ u2 = v2 := by
  have h1 := congrArg (fun p => matVec3 (adj3 M) p.1 p.2.1 p.2.2) heq
  simp only [matVec3_mul, matMul3_adj3] at h1
  have hs : ∀ (x0 x1 x2 : K), matVec3 (matScale3 (det3 M) matId3) x0 x1 x2 =
      (mul (det3 M) x0, mul (det3 M) x1, mul (det3 M) x2) := by
    intro x0 x1 x2
    dsimp [matVec3, matScale3, matId3]
    simp only [mul_one, mul_zero, zero_mul, zero_add, add_zero]
  rw [hs, hs] at h1
  have h0 := congrArg Prod.fst h1
  have h12 := congrArg Prod.snd h1
  exact ⟨mul_left_cancel hdet h0,
         mul_left_cancel hdet (congrArg Prod.fst h12),
         mul_left_cancel hdet (congrArg Prod.snd h12)⟩

theorem det3_transpose {K : Type} [CommField K] (M : Mat3 K) : det3 (matTranspose3 M) = det3 M := by
  let env : Nat → K := fun i => match i with
    | 0 => M.m00 | 1 => M.m01 | 2 => M.m02
    | 3 => M.m10 | 4 => M.m11 | 5 => M.m12
    | 6 => M.m20 | 7 => M.m21 | _ => M.m22
  simpa [det3, matTranspose3, env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.sub (.mul (.var 0) (.sub (.mul (.var 4) (.var 8)) (.mul (.var 7) (.var 5))))
                       (.mul (.var 3) (.sub (.mul (.var 1) (.var 8)) (.mul (.var 7) (.var 2)))))
                 (.mul (.var 6) (.sub (.mul (.var 1) (.var 5)) (.mul (.var 4) (.var 2)))))
    (e2 := .add (.sub (.mul (.var 0) (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 7))))
                       (.mul (.var 1) (.sub (.mul (.var 3) (.var 8)) (.mul (.var 5) (.var 6)))))
                 (.mul (.var 2) (.sub (.mul (.var 3) (.var 7)) (.mul (.var 4) (.var 6))))) rfl

def PropVec {K : Type} [CommField K] (u0 u1 u2 v0 v1 v2 : K) : Prop :=
  ∃ lam : K, lam ≠ zero ∧ u0 = mul lam v0 ∧ u1 = mul lam v1 ∧ u2 = mul lam v2

theorem matVec3_preserves_not_prop {K : Type} [CommField K] {M : Mat3 K} (hdet : det3 M ≠ zero)
    {u0 u1 u2 v0 v1 v2 : K} (hnp : ¬ PropVec u0 u1 u2 v0 v1 v2) :
    ¬ PropVec (matVec3 M u0 u1 u2).1 (matVec3 M u0 u1 u2).2.1 (matVec3 M u0 u1 u2).2.2
              (matVec3 M v0 v1 v2).1 (matVec3 M v0 v1 v2).2.1 (matVec3 M v0 v1 v2).2.2 := by
  rintro ⟨lam, hlam, e0, e1, e2⟩
  apply hnp
  refine ⟨lam, hlam, ?_⟩
  apply matVec3_inj hdet
  have hscale : ∀ (x0 x1 x2 : K),
      matVec3 M (mul lam x0) (mul lam x1) (mul lam x2) =
      (mul lam (add (add (mul M.m00 x0) (mul M.m01 x1)) (mul M.m02 x2)),
       mul lam (add (add (mul M.m10 x0) (mul M.m11 x1)) (mul M.m12 x2)),
       mul lam (add (add (mul M.m20 x0) (mul M.m21 x1)) (mul M.m22 x2))) := by
    intro x0 x1 x2
    dsimp [matVec3]
    simp only [left_distrib, ← mul_assoc, mul_comm _ lam]
  rw [hscale v0 v1 v2]
  dsimp [matVec3] at e0 e1 e2 ⊢
  exact Prod.ext e0 (Prod.ext e1 e2)

/-! ### Rank-1 Obstruction: Q_{0,0,1} ≇ Q_{1,1,1} and Q_{1,0,0} ≇ Q_{1,1,1} over K without θ -/

theorem rank1_in_R111_prop {K : Type} [CommField K] (hnc : NoCubeRoot1 K)
    {c1 c2 c3 : K} (hr : IsRank1Rel one one one c1 c2 c3) :
    PropVec c1 c2 c3 one one one := by
  rcases hr with ⟨hne, hmin⟩
  rcases hmin with ⟨h01, h02, h03, h12, h13, h14, h23, h24, h25⟩
  -- In R_{1,1,1}: linCombRels c1 c2 c3 1 1 1 is [[c1, c3, c2], [c3, c2, c1], [c2, c1, c3]]!
  dsimp [linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3] at h01 h02 h03 h12 h13 h14 h23 h24 h25
  simp only [mul_one, mul_zero, zero_mul, zero_add, add_zero] at h01 h02 h03 h12 h13 h14 h23 h24 h25
  -- h01 : c1*c2 = c3*c3, h13 : c1*c3 = c2*c2, h25 : c2*c3 = c1*c1
  have hc1ne : c1 ≠ zero := by
    intro hc1
    subst hc1
    rw [zero_mul] at h01 h13
    have hc3 : c3 = zero := by cases mul_eq_zero h01.symm with | inl h => exact h | inr h => exact h
    have hc2 : c2 = zero := by
      cases mul_eq_zero h13.symm with
      | inl h => exact h
      | inr h => exact h
    rcases hne with h | h | h
    · exact h rfl
    · exact h hc2
    · exact h hc3
  have hc2ne : c2 ≠ zero := by
    intro hc2
    subst hc2
    rw [mul_zero] at h01
    have hc3 : c3 = zero := by cases mul_eq_zero h01.symm with | inl h => exact h | inr h => exact h
    rw [hc3, mul_zero] at h25
    cases mul_eq_zero h25.symm with | inl h => exact hc1ne h | inr h => exact hc1ne h
  have hc3ne : c3 ≠ zero := by
    intro hc3
    subst hc3
    rw [mul_zero] at h13
    cases mul_eq_zero h13.symm with | inl h => exact hc2ne h | inr h => exact hc2ne h
  -- c1^3 = c2^3 = c3^3 via c1 * c2 * c3!
  have hc12_cube : mul c1 (mul c1 c1) = mul c2 (mul c2 c2) := by
    have ha : mul c1 (mul c2 c3) = mul c1 (mul c1 c1) := by rw [h25]
    have hb : mul c2 (mul c1 c3) = mul c2 (mul c2 c2) := by rw [h13]
    rw [← ha, ← hb]
    let env : Nat → K := fun i => match i with | 0 => c1 | 1 => c2 | _ => c3
    exact PolyRefl.eq_of_norm_eq env (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) rfl
  have hc13_cube : mul c1 (mul c1 c1) = mul c3 (mul c3 c3) := by
    have ha : mul c1 (mul c2 c3) = mul c1 (mul c1 c1) := by rw [h25]
    have hc : mul c3 (mul c1 c2) = mul c3 (mul c3 c3) := by rw [h01]
    rw [← ha, ← hc]
    let env : Nat → K := fun i => match i with | 0 => c1 | 1 => c2 | _ => c3
    exact PolyRefl.eq_of_norm_eq env (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.var 2) (.mul (.var 0) (.var 1))) rfl
  have eq12 : c1 = c2 := cube_eq_cube_of_noCubeRoot1 hnc hc12_cube
  have eq13 : c1 = c3 := cube_eq_cube_of_noCubeRoot1 hnc hc13_cube
  refine ⟨c1, hc1ne, ?_, ?_, ?_⟩ <;> simp only [mul_one]
  · exact eq12.symm
  · exact eq13.symm

private theorem dot_add_left {K : Type} [CommField K] (a0 a1 a2 b0 b1 b2 c0 c1 c2 : K) :
    add (add (mul (add a0 b0) c0) (mul (add a1 b1) c1)) (mul (add a2 b2) c2) =
    add (add (add (mul a0 c0) (mul a1 c1)) (mul a2 c2))
        (add (add (mul b0 c0) (mul b1 c1)) (mul b2 c2)) := by
  let env : Nat → K := fun i => match i with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | 5 => b2 | 6 => c0 | 7 => c1 | _ => c2
  simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.add (.mul (.add (.var 0) (.var 3)) (.var 6)) (.mul (.add (.var 1) (.var 4)) (.var 7)))
                 (.mul (.add (.var 2) (.var 5)) (.var 8)))
    (e2 := .add (.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8)))
                 (.add (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 7))) (.mul (.var 5) (.var 8)))) rfl

private theorem dot_add_right {K : Type} [CommField K] (a0 a1 a2 b0 b1 b2 c0 c1 c2 : K) :
    add (add (mul a0 (add b0 c0)) (mul a1 (add b1 c1))) (mul a2 (add b2 c2)) =
    add (add (add (mul a0 b0) (mul a1 b1)) (mul a2 b2))
        (add (add (mul a0 c0) (mul a1 c1)) (mul a2 c2)) := by
  let env : Nat → K := fun i => match i with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | 5 => b2 | 6 => c0 | 7 => c1 | _ => c2
  simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.add (.mul (.var 0) (.add (.var 3) (.var 6))) (.mul (.var 1) (.add (.var 4) (.var 7))))
                 (.mul (.var 2) (.add (.var 5) (.var 8))))
    (e2 := .add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
                 (.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8)))) rfl

private theorem dot_scale_right {K : Type} [CommField K] (s a0 a1 a2 b0 b1 b2 : K) :
    add (add (mul a0 (mul s b0)) (mul a1 (mul s b1))) (mul a2 (mul s b2)) =
    mul s (add (add (mul a0 b0) (mul a1 b1)) (mul a2 b2)) := by
  let env : Nat → K := fun i => match i with
    | 0 => s | 1 => a0 | 2 => a1 | 3 => a2 | 4 => b0 | 5 => b1 | _ => b2
  simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.add (.mul (.var 1) (.mul (.var 0) (.var 4))) (.mul (.var 2) (.mul (.var 0) (.var 5))))
                 (.mul (.var 3) (.mul (.var 0) (.var 6))))
    (e2 := .mul (.var 0) (.add (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 6)))) rfl

private theorem dot_scale_left {K : Type} [CommField K] (s a0 a1 a2 b0 b1 b2 : K) :
    add (add (mul (mul s a0) b0) (mul (mul s a1) b1)) (mul (mul s a2) b2) =
    mul s (add (add (mul a0 b0) (mul a1 b1)) (mul a2 b2)) := by
  let env : Nat → K := fun i => match i with
    | 0 => s | 1 => a0 | 2 => a1 | 3 => a2 | 4 => b0 | 5 => b1 | _ => b2
  simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.add (.mul (.mul (.var 0) (.var 1)) (.var 4)) (.mul (.mul (.var 0) (.var 2)) (.var 5)))
                 (.mul (.mul (.var 0) (.var 3)) (.var 6)))
    (e2 := .mul (.var 0) (.add (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 6)))) rfl

theorem matMul3_add_left {K : Type} [CommField K] (A B C : Mat3 K) :
    matMul3 (relMatAdd A B) C = relMatAdd (matMul3 A C) (matMul3 B C) := by
  ext <;> dsimp [matMul3, relMatAdd] <;> apply dot_add_left

theorem matMul3_add_right {K : Type} [CommField K] (A B C : Mat3 K) :
    matMul3 A (relMatAdd B C) = relMatAdd (matMul3 A B) (matMul3 A C) := by
  ext <;> dsimp [matMul3, relMatAdd] <;> apply dot_add_right

theorem matMul3_scale_left {K : Type} [CommField K] (s : K) (A B : Mat3 K) :
    matMul3 (relMatScale s A) B = relMatScale s (matMul3 A B) := by
  ext <;> dsimp [matMul3, relMatScale, matScale3] <;> apply dot_scale_left

theorem matMul3_scale_right {K : Type} [CommField K] (s : K) (A B : Mat3 K) :
    matMul3 A (relMatScale s B) = relMatScale s (matMul3 A B) := by
  ext <;> dsimp [matMul3, relMatScale, matScale3] <;> apply dot_scale_right

theorem applyTensor_add {K : Type} [CommField K] (M A B : Mat3 K) :
    applyTensor M (relMatAdd A B) = relMatAdd (applyTensor M A) (applyTensor M B) := by
  dsimp [applyTensor]
  rw [matMul3_add_left, matMul3_add_right]

theorem applyTensor_scale {K : Type} [CommField K] (M : Mat3 K) (s : K) (A : Mat3 K) :
    applyTensor M (relMatScale s A) = relMatScale s (applyTensor M A) := by
  dsimp [applyTensor]
  rw [matMul3_scale_left, matMul3_scale_right]

private theorem dot_factor_right {K : Type} [CommField K] (c1 c2 c3 a b g x : K) :
    add (mul c1 (mul a x)) (add (mul c2 (mul b x)) (mul c3 (mul g x))) =
    mul (add (add (mul c1 a) (mul c2 b)) (mul c3 g)) x := by
  let env : Nat → K := fun i => match i with
    | 0 => c1 | 1 => c2 | 2 => c3 | 3 => a | 4 => b | 5 => g | _ => x
  simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
    (e1 := .add (.mul (.var 0) (.mul (.var 3) (.var 6)))
                 (.add (.mul (.var 1) (.mul (.var 4) (.var 6))) (.mul (.var 2) (.mul (.var 5) (.var 6)))))
    (e2 := .mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5))) (.var 6)) rfl

theorem linCombRels_lin {K : Type} [CommField K] (p q r : K)
    (c1 c2 c3 a0 a1 a2 b0 b1 b2 g0 g1 g2 : K) :
    relMatAdd (relMatScale c1 (linCombRels a0 a1 a2 p q r))
      (relMatAdd (relMatScale c2 (linCombRels b0 b1 b2 p q r))
        (relMatScale c3 (linCombRels g0 g1 g2 p q r))) =
    linCombRels
      (add (add (mul c1 a0) (mul c2 b0)) (mul c3 g0))
      (add (add (mul c1 a1) (mul c2 b1)) (mul c3 g1))
      (add (add (mul c1 a2) (mul c2 b2)) (mul c3 g2)) p q r := by
  ext <;> dsimp [linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3] <;>
    simp only [mul_zero, zero_mul, zero_add, add_zero, dot_factor_right]

theorem applyTensor_linCombRels {K : Type} [CommField K] (M C : Mat3 K) (p q r p' q' r' : K)
    (h1 : applyTensor M (sklyaninF1 K p q r) = linCombRels C.m00 C.m01 C.m02 p' q' r')
    (h2 : applyTensor M (sklyaninF2 K p q r) = linCombRels C.m10 C.m11 C.m12 p' q' r')
    (h3 : applyTensor M (sklyaninF3 K p q r) = linCombRels C.m20 C.m21 C.m22 p' q' r')
    (c1 c2 c3 : K) :
    let d := matVec3 (matTranspose3 C) c1 c2 c3
    applyTensor M (linCombRels c1 c2 c3 p q r) = linCombRels d.1 d.2.1 d.2.2 p' q' r' := by
  dsimp [matVec3, matTranspose3, linCombRels]
  rw [applyTensor_add, applyTensor_add, applyTensor_scale, applyTensor_scale, applyTensor_scale,
      h1, h2, h3]
  have hlin := linCombRels_lin p' q' r' c1 c2 c3 C.m00 C.m01 C.m02 C.m10 C.m11 C.m12 C.m20 C.m21 C.m22
  rw [hlin]
  dsimp [linCombRels]
  rw [mul_comm C.m00 c1, mul_comm C.m10 c2, mul_comm C.m20 c3,
      mul_comm C.m01 c1, mul_comm C.m11 c2, mul_comm C.m21 c3,
      mul_comm C.m02 c1, mul_comm C.m12 c2, mul_comm C.m22 c3]

theorem not_gradedIso_to_111_of_two_rank1 {K : Type} [CommField K] (hnc : NoCubeRoot1 K)
    {p q r u0 u1 u2 v0 v1 v2 : K}
    (hr1 : IsRank1Rel p q r u0 u1 u2) (hr2 : IsRank1Rel p q r v0 v1 v2)
    (hnp : ¬ PropVec u0 u1 u2 v0 v1 v2) :
    ¬ GradedIso K p q r one one one := by
  rintro ⟨M, C, hM, hC, h1, h2, h3⟩
  have hCt : det3 (matTranspose3 C) ≠ zero := by rw [det3_transpose]; exact hC
  let d1 := matVec3 (matTranspose3 C) u0 u1 u2
  let d2 := matVec3 (matTranspose3 C) v0 v1 v2
  have vec_ne_zero_of_rank1 : ∀ x0 x1 x2 : K, (x0 ≠ zero ∨ x1 ≠ zero ∨ x2 ≠ zero) →
      let dx := matVec3 (matTranspose3 C) x0 x1 x2
      dx.1 ≠ zero ∨ dx.2.1 ≠ zero ∨ dx.2.2 ≠ zero := by
    intro x0 x1 x2 hx
    apply Classical.byContradiction
    intro h
    have h0 : matVec3 (matTranspose3 C) x0 x1 x2 = (zero, zero, zero) := by
      have ha : (matVec3 (matTranspose3 C) x0 x1 x2).1 = zero :=
        Classical.byContradiction (fun hne => h (Or.inl hne))
      have hb : (matVec3 (matTranspose3 C) x0 x1 x2).2.1 = zero :=
        Classical.byContradiction (fun hne => h (Or.inr (Or.inl hne)))
      have hc : (matVec3 (matTranspose3 C) x0 x1 x2).2.2 = zero :=
        Classical.byContradiction (fun hne => h (Or.inr (Or.inr hne)))
      exact Prod.ext ha (Prod.ext hb hc)
    have h0' : matVec3 (matTranspose3 C) x0 x1 x2 = matVec3 (matTranspose3 C) zero zero zero := by
      rw [h0]; dsimp [matVec3]; simp [mul_zero, zero_add]
    have hinj := matVec3_inj hCt h0'
    rcases hx with hne | hne | hne
    · exact hne hinj.1
    · exact hne hinj.2.1
    · exact hne hinj.2.2
  have hd1_rk : IsRank1Rel one one one d1.1 d1.2.1 d1.2.2 := by
    refine ⟨vec_ne_zero_of_rank1 u0 u1 u2 hr1.1, ?_⟩
    rw [← applyTensor_linCombRels M C p q r one one one h1 h2 h3 u0 u1 u2]
    exact allMinors2Zero_applyTensor M _ hr1.2
  have hd2_rk : IsRank1Rel one one one d2.1 d2.2.1 d2.2.2 := by
    refine ⟨vec_ne_zero_of_rank1 v0 v1 v2 hr2.1, ?_⟩
    rw [← applyTensor_linCombRels M C p q r one one one h1 h2 h3 v0 v1 v2]
    exact allMinors2Zero_applyTensor M _ hr2.2
  have hp1 := rank1_in_R111_prop hnc hd1_rk
  have hp2 := rank1_in_R111_prop hnc hd2_rk
  have hd12_prop : PropVec d1.1 d1.2.1 d1.2.2 d2.1 d2.2.1 d2.2.2 := by
    rcases hp1 with ⟨l1, hl1, a1, b1, c1⟩
    rcases hp2 with ⟨l2, hl2, a2, b2, c2⟩
    refine ⟨div l1 l2, mul_ne_zero hl1 (inv_ne_zero hl2), ?_, ?_, ?_⟩
    · rw [a1, a2, mul_one, mul_one]; dsimp [div]; rw [mul_assoc, inv_mul hl2, mul_one]
    · rw [b1, b2, mul_one, mul_one]; dsimp [div]; rw [mul_assoc, inv_mul hl2, mul_one]
    · rw [c1, c2, mul_one, mul_one]; dsimp [div]; rw [mul_assoc, inv_mul hl2, mul_one]
  exact matVec3_preserves_not_prop hCt hnp hd12_prop

theorem not_gradedIso_001_111 {K : Type} [CommField K] (hnc : NoCubeRoot1 K) :
    ¬ GradedIso K zero zero one one one one := by
  apply not_gradedIso_to_111_of_two_rank1 hnc (u0 := one) (u1 := zero) (u2 := zero) (v0 := zero) (v1 := one) (v2 := zero)
  · refine ⟨Or.inl zero_ne_one.symm, ?_⟩
    dsimp [AllMinors2Zero, linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3]
    simp [mul_one, mul_zero, zero_mul, zero_add, add_zero]
  · refine ⟨Or.inr (Or.inl zero_ne_one.symm), ?_⟩
    dsimp [AllMinors2Zero, linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3]
    simp [mul_one, mul_zero, zero_mul, zero_add, add_zero]
  · rintro ⟨lam, hlam, e0, e1, e2⟩
    rw [mul_zero] at e0
    exact zero_ne_one e0.symm

theorem not_gradedIso_100_111 {K : Type} [CommField K] (hnc : NoCubeRoot1 K) :
    ¬ GradedIso K one zero zero one one one := by
  apply not_gradedIso_to_111_of_two_rank1 hnc (u0 := one) (u1 := zero) (u2 := zero) (v0 := zero) (v1 := one) (v2 := zero)
  · refine ⟨Or.inl zero_ne_one.symm, ?_⟩
    dsimp [AllMinors2Zero, linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3]
    simp [mul_one, mul_zero, zero_mul, zero_add, add_zero]
  · refine ⟨Or.inr (Or.inl zero_ne_one.symm), ?_⟩
    dsimp [AllMinors2Zero, linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3]
    simp [mul_one, mul_zero, zero_mul, zero_add, add_zero]
  · rintro ⟨lam, hlam, e0, e1, e2⟩
    rw [mul_zero] at e0
    exact zero_ne_one e0.symm


/-! ### 1-Dimensional Representations & Obstruction Q_{1,1,0} ≇ Q_{1,1,-2} -/

def evalQuad {K : Type} [CommField K] (A : Mat3 K) (a b c : K) : K :=
  add (add (mul a (add (add (mul A.m00 a) (mul A.m01 b)) (mul A.m02 c)))
           (mul b (add (add (mul A.m10 a) (mul A.m11 b)) (mul A.m12 c))))
      (mul c (add (add (mul A.m20 a) (mul A.m21 b)) (mul A.m22 c)))

theorem evalQuad_applyTensor {K : Type} [CommField K] (M A : Mat3 K) (a b c : K) :
    let w := matVec3 M a b c
    evalQuad (applyTensor M A) a b c = evalQuad A w.1 w.2.1 w.2.2 := by
  dsimp [evalQuad, applyTensor, matVec3, matMul3, matTranspose3]
  simp only [left_distrib, right_distrib]
  ac_rfl

theorem evalQuad_linCombRels {K : Type} [CommField K] (c1 c2 c3 p q r a b c : K) :
    evalQuad (linCombRels c1 c2 c3 p q r) a b c =
    add (add (mul c1 (evalQuad (sklyaninF1 K p q r) a b c))
             (mul c2 (evalQuad (sklyaninF2 K p q r) a b c)))
        (mul c3 (evalQuad (sklyaninF3 K p q r) a b c)) := by
  dsimp [evalQuad, linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3]
  simp only [left_distrib, right_distrib, mul_zero, zero_mul, zero_add, add_zero]
  ac_rfl

def IsOneDimRep {K : Type} [CommField K] (p q r a b c : K) : Prop :=
  evalQuad (sklyaninF1 K p q r) a b c = zero ∧
  evalQuad (sklyaninF2 K p q r) a b c = zero ∧
  evalQuad (sklyaninF3 K p q r) a b c = zero

theorem evalQuad_sklyaninF1 {K : Type} [CommField K] (p q r a b c : K) :
    evalQuad (sklyaninF1 K p q r) a b c = add (mul (add p q) (mul b c)) (mul r (mul a a)) := by
  dsimp [evalQuad, sklyaninF1]
  simp only [left_distrib, right_distrib, mul_zero, zero_mul, zero_add, add_zero]
  ac_rfl

theorem evalQuad_sklyaninF2 {K : Type} [CommField K] (p q r a b c : K) :
    evalQuad (sklyaninF2 K p q r) a b c = add (mul (add p q) (mul c a)) (mul r (mul b b)) := by
  dsimp [evalQuad, sklyaninF2]
  simp only [left_distrib, right_distrib, mul_zero, zero_mul, zero_add, add_zero]
  ac_rfl

theorem evalQuad_sklyaninF3 {K : Type} [CommField K] (p q r a b c : K) :
    evalQuad (sklyaninF3 K p q r) a b c = add (mul (add p q) (mul a b)) (mul r (mul c c)) := by
  dsimp [evalQuad, sklyaninF3]
  simp only [left_distrib, right_distrib, mul_zero, zero_mul, zero_add, add_zero]
  ac_rfl

theorem oneDimRep_11m2_prop {K : Type} [CommField K] (hne2 : CharNe2 K) (hnc : NoCubeRoot1 K)
    {a b c : K} (hne : a ≠ zero ∨ b ≠ zero ∨ c ≠ zero)
    (hrep : IsOneDimRep one one (ofInt (-2)) a b c) :
    PropVec a b c one one one := by
  rcases hrep with ⟨e1, e2, e3⟩
  rw [evalQuad_sklyaninF1] at e1
  rw [evalQuad_sklyaninF2] at e2
  rw [evalQuad_sklyaninF3] at e3
  -- (1+1)*bc + (-2)*a^2 = 0 => 2*(bc - a^2) = 0 => bc = a^2, ca = b^2, ab = c^2!
  have eq_bc : mul b c = mul a a := by
    have h2 : mul (ofInt 2) (sub (mul b c) (mul a a)) = zero := by
      rw [← e1]
      let env : Nat → K := fun i => match i with | 0 => a | 1 => b | _ => c
      simpa [env, PolyRefl.eval, ofInt, ofNat, zero_add] using PolyRefl.eq_of_norm_eq env
        (e1 := .mul (.const 2) (.sub (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 0))))
        (e2 := .add (.mul (.add (.const 1) (.const 1)) (.mul (.var 1) (.var 2)))
                     (.mul (.const (-2)) (.mul (.var 0) (.var 0)))) rfl
    exact eq_of_sub_eq_zero ((mul_eq_zero h2).resolve_left hne2)
  have eq_ca : mul c a = mul b b := by
    have h2 : mul (ofInt 2) (sub (mul c a) (mul b b)) = zero := by
      rw [← e2]
      let env : Nat → K := fun i => match i with | 0 => a | 1 => b | _ => c
      simpa [env, PolyRefl.eval, ofInt, ofNat, zero_add] using PolyRefl.eq_of_norm_eq env
        (e1 := .mul (.const 2) (.sub (.mul (.var 2) (.var 0)) (.mul (.var 1) (.var 1))))
        (e2 := .add (.mul (.add (.const 1) (.const 1)) (.mul (.var 2) (.var 0)))
                     (.mul (.const (-2)) (.mul (.var 1) (.var 1)))) rfl
    exact eq_of_sub_eq_zero ((mul_eq_zero h2).resolve_left hne2)
  have eq_ab : mul a b = mul c c := by
    have h2 : mul (ofInt 2) (sub (mul a b) (mul c c)) = zero := by
      rw [← e3]
      let env : Nat → K := fun i => match i with | 0 => a | 1 => b | _ => c
      simpa [env, PolyRefl.eval, ofInt, ofNat, zero_add] using PolyRefl.eq_of_norm_eq env
        (e1 := .mul (.const 2) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2))))
        (e2 := .add (.mul (.add (.const 1) (.const 1)) (.mul (.var 0) (.var 1)))
                     (.mul (.const (-2)) (.mul (.var 2) (.var 2)))) rfl
    exact eq_of_sub_eq_zero ((mul_eq_zero h2).resolve_left hne2)
  have h12 : mul a (mul a a) = mul b (mul b b) := by
    have ha : mul a (mul b c) = mul a (mul a a) := by rw [eq_bc]
    have hb : mul b (mul c a) = mul b (mul b b) := by rw [eq_ca]
    rw [← ha, ← hb]
    let env : Nat → K := fun i => match i with | 0 => a | 1 => b | _ => c
    exact PolyRefl.eq_of_norm_eq env
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.var 1) (.mul (.var 2) (.var 0))) rfl
  have h13 : mul a (mul a a) = mul c (mul c c) := by
    have ha : mul a (mul b c) = mul a (mul a a) := by rw [eq_bc]
    have hc : mul c (mul a b) = mul c (mul c c) := by rw [eq_ab]
    rw [← ha, ← hc]
    let env : Nat → K := fun i => match i with | 0 => a | 1 => b | _ => c
    exact PolyRefl.eq_of_norm_eq env
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.var 2) (.mul (.var 0) (.var 1))) rfl
  have eqab : a = b := cube_eq_cube_of_noCubeRoot1 hnc h12
  have eqac : a = c := cube_eq_cube_of_noCubeRoot1 hnc h13
  have hane : a ≠ zero := by
    intro ha
    subst ha
    rcases hne with h | h | h
    · exact h rfl
    · exact h eqab.symm
    · exact h eqac.symm
  refine ⟨a, hane, ?_, ?_, ?_⟩ <;> simp only [mul_one]
  · exact eqab.symm
  · exact eqac.symm

theorem matMul3_adj3_right {K : Type} [CommField K] (M : Mat3 K) :
    matMul3 M (adj3 M) = matScale3 (det3 M) matId3 := by
  -- Note (M * adj M)^T = (adj M)^T * M^T = adj(M^T) * M^T = det(M^T) * I = det(M) * I!
  have hT : matMul3 (adj3 (matTranspose3 M)) (matTranspose3 M) = matScale3 (det3 (matTranspose3 M)) matId3 :=
    matMul3_adj3 (matTranspose3 M)
  rw [det3_transpose] at hT
  -- Check adj3 (M^T) = (adj3 M)^T and (A * B)^T = B^T * A^T!
  have hadjT : adj3 (matTranspose3 M) = matTranspose3 (adj3 M) := by
    ext <;> dsimp [adj3, matTranspose3] <;>
      (try rfl) <;>
      (try simp only [mul_comm]) <;>
      (try (congr 1; simp only [mul_comm]))
  have hmulT : ∀ A B : Mat3 K, matTranspose3 (matMul3 A B) = matMul3 (matTranspose3 B) (matTranspose3 A) := by
    intro A B; ext <;> dsimp [matTranspose3, matMul3] <;> simp only [mul_comm]
  have hsT : ∀ s : K, matTranspose3 (matScale3 s (matId3 : Mat3 K)) = matScale3 s matId3 := by
    intro s; ext <;> rfl
  have h1 := congrArg matTranspose3 hT
  rw [hmulT, hadjT, hsT] at h1
  have hMt : matTranspose3 (matTranspose3 M) = M := by cases M; rfl
  have hAt : matTranspose3 (matTranspose3 (adj3 M)) = adj3 M := by cases adj3 M; rfl
  rw [hMt, hAt] at h1
  exact h1

theorem not_gradedIso_110_11m2 {K : Type} [CommField K] (hne2 : CharNe2 K) (hnc : NoCubeRoot1 K) :
    ¬ GradedIso K one one zero one one (ofInt (-2)) := by
  rintro ⟨M, C, hM, hC, h1, h2, h3⟩
  -- For any u that is a 1-dim rep of Q_{1,1,0}, let w = adj3 M * u.
  -- Then M * w = (det3 M) * u, which is also a 1-dim rep of Q_{1,1,0},
  -- so C * [evalQuad F'_j w] = 0 => w is a 1-dim rep of Q_{1,1,-2}!
  have transport_rep : ∀ u0 u1 u2 : K, IsOneDimRep one one zero u0 u1 u2 →
      let w := matVec3 (adj3 M) u0 u1 u2
      IsOneDimRep one one (ofInt (-2)) w.1 w.2.1 w.2.2 := by
    intro u0 u1 u2 hu
    let w := matVec3 (adj3 M) u0 u1 u2
    have hMw : matVec3 M w.1 w.2.1 w.2.2 = (mul (det3 M) u0, mul (det3 M) u1, mul (det3 M) u2) := by
      dsimp [w]
      rw [matVec3_mul, matMul3_adj3_right]
      dsimp [matVec3, matScale3, matId3]
      simp only [mul_one, mul_zero, zero_mul, zero_add, add_zero]
    have hMrep : ∀ A : Mat3 K, evalQuad A u0 u1 u2 = zero →
        evalQuad (applyTensor M A) w.1 w.2.1 w.2.2 = zero := by
      intro A hA
      rw [evalQuad_applyTensor, hMw]
      have hsq : evalQuad A (mul (det3 M) u0) (mul (det3 M) u1) (mul (det3 M) u2) =
          mul (mul (det3 M) (det3 M)) (evalQuad A u0 u1 u2) := by
        dsimp [evalQuad]
        simp only [left_distrib, right_distrib]
        ac_rfl
      rw [hsq, hA, mul_zero]
    rcases hu with ⟨hu1, hu2, hu3⟩
    have hf1 := hMrep _ hu1
    have hf2 := hMrep _ hu2
    have hf3 := hMrep _ hu3
    rw [h1, evalQuad_linCombRels] at hf1
    rw [h2, evalQuad_linCombRels] at hf2
    rw [h3, evalQuad_linCombRels] at hf3
    let r1 := evalQuad (sklyaninF1 K one one (ofInt (-2))) w.1 w.2.1 w.2.2
    let r2 := evalQuad (sklyaninF2 K one one (ofInt (-2))) w.1 w.2.1 w.2.2
    let r3 := evalQuad (sklyaninF3 K one one (ofInt (-2))) w.1 w.2.1 w.2.2
    have hvec : matVec3 C r1 r2 r3 = matVec3 C zero zero zero := by
      dsimp [matVec3]
      simp only [mul_zero, zero_add]
      exact Prod.ext hf1 (Prod.ext hf2 hf3)
    exact matVec3_inj hC hvec
  have rep_e1 : IsOneDimRep (one : K) one zero one zero zero := by
    dsimp [IsOneDimRep]; rw [evalQuad_sklyaninF1, evalQuad_sklyaninF2, evalQuad_sklyaninF3]
    simp [mul_zero, zero_mul, add_zero]
  have rep_e2 : IsOneDimRep (one : K) one zero zero one zero := by
    dsimp [IsOneDimRep]; rw [evalQuad_sklyaninF1, evalQuad_sklyaninF2, evalQuad_sklyaninF3]
    simp [mul_zero, zero_mul, add_zero]
  let w1 := matVec3 (adj3 M) one zero zero
  let w2 := matVec3 (adj3 M) zero one zero
  have adj_inj : ∀ x0 x1 x2 y0 y1 y2 : K,
      matVec3 (adj3 M) x0 x1 x2 = matVec3 (adj3 M) y0 y1 y2 → x0 = y0 ∧ x1 = y1 ∧ x2 = y2 := by
    intro x0 x1 x2 y0 y1 y2 h
    have h' := congrArg (fun p => matVec3 M p.1 p.2.1 p.2.2) h
    simp only [matVec3_mul, matMul3_adj3_right] at h'
    have hs : ∀ a b c : K, matVec3 (matScale3 (det3 M) matId3) a b c = (mul (det3 M) a, mul (det3 M) b, mul (det3 M) c) := by
      intro a b c; dsimp [matVec3, matScale3, matId3]; simp [mul_one, mul_zero, zero_mul, zero_add, add_zero]
    rw [hs, hs] at h'
    exact ⟨mul_left_cancel hM (congrArg Prod.fst h'),
           mul_left_cancel hM (congrArg Prod.fst (congrArg Prod.snd h')),
           mul_left_cancel hM (congrArg Prod.snd (congrArg Prod.snd h'))⟩
  have hw1_ne : w1.1 ≠ zero ∨ w1.2.1 ≠ zero ∨ w1.2.2 ≠ zero := by
    apply Classical.byContradiction
    intro h
    have h0 : w1 = matVec3 (adj3 M) zero zero zero := by
      have hx : w1.1 = zero := Classical.byContradiction (fun hne => h (Or.inl hne))
      have hy : w1.2.1 = zero := Classical.byContradiction (fun hne => h (Or.inr (Or.inl hne)))
      have hz : w1.2.2 = zero := Classical.byContradiction (fun hne => h (Or.inr (Or.inr hne)))
      dsimp [matVec3]; simp only [mul_zero, zero_add]
      exact Prod.ext hx (Prod.ext hy hz)
    exact zero_ne_one (adj_inj _ _ _ _ _ _ h0).1.symm
  have hw2_ne : w2.1 ≠ zero ∨ w2.2.1 ≠ zero ∨ w2.2.2 ≠ zero := by
    apply Classical.byContradiction
    intro h
    have h0 : w2 = matVec3 (adj3 M) zero zero zero := by
      have hx : w2.1 = zero := Classical.byContradiction (fun hne => h (Or.inl hne))
      have hy : w2.2.1 = zero := Classical.byContradiction (fun hne => h (Or.inr (Or.inl hne)))
      have hz : w2.2.2 = zero := Classical.byContradiction (fun hne => h (Or.inr (Or.inr hne)))
      dsimp [matVec3]; simp only [mul_zero, zero_add]
      exact Prod.ext hx (Prod.ext hy hz)
    exact zero_ne_one (adj_inj _ _ _ _ _ _ h0).2.1.symm
  have hp1 := oneDimRep_11m2_prop hne2 hnc hw1_ne (transport_rep _ _ _ rep_e1)
  have hp2 := oneDimRep_11m2_prop hne2 hnc hw2_ne (transport_rep _ _ _ rep_e2)
  have hw12_prop : PropVec w1.1 w1.2.1 w1.2.2 w2.1 w2.2.1 w2.2.2 := by
    rcases hp1 with ⟨l1, hl1, a1, b1, c1⟩
    rcases hp2 with ⟨l2, hl2, a2, b2, c2⟩
    refine ⟨div l1 l2, mul_ne_zero hl1 (inv_ne_zero hl2), ?_, ?_, ?_⟩
    · rw [a1, a2, mul_one, mul_one]; dsimp [div]; rw [mul_assoc, inv_mul hl2, mul_one]
    · rw [b1, b2, mul_one, mul_one]; dsimp [div]; rw [mul_assoc, inv_mul hl2, mul_one]
    · rw [c1, c2, mul_one, mul_one]; dsimp [div]; rw [mul_assoc, inv_mul hl2, mul_one]
  -- Contradiction since (1,0,0) and (0,1,0) are not proportional and adj3 M is invertible!
  rcases hw12_prop with ⟨lam, hlam, e0, e1, e2⟩
  have hmul_adj : matVec3 (adj3 M) one zero zero = matVec3 (adj3 M) zero lam zero := by
    dsimp [w1, w2, matVec3] at e0 e1 e2 ⊢
    simp only [mul_one, mul_zero, zero_add, add_zero] at e0 e1 e2 ⊢
    rw [mul_comm (adj3 M).m01 lam, mul_comm (adj3 M).m11 lam, mul_comm (adj3 M).m21 lam]
    exact Prod.ext e0 (Prod.ext e1 e2)
  exact zero_ne_one (adj_inj _ _ _ _ _ _ hmul_adj).1.symm

end Sklyanin

/-! ### Fourier Matrix Isomorphisms over K(θ) and Hessian Galois Descent -/

namespace RegimeII
open Sklyanin

def embedK {K : Type} [CommField K] (a : K) : KTheta K := ⟨a, CommField.zero⟩

theorem embedK_zero {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    embedK (CommField.zero : K) = CommField.zero := rfl

theorem embedK_one {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    embedK (CommField.one : K) = CommField.one := rfl

theorem embedK_add {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) (a b : K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    embedK (CommField.add a b) = CommField.add (embedK a) (embedK b) := by
  change (⟨CommField.add a b, CommField.zero⟩ : KTheta K) = ⟨CommField.add a b, CommField.add CommField.zero CommField.zero⟩
  rw [CommField.add_zero]

theorem embedK_neg {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) (a : K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    embedK (CommField.neg a) = CommField.neg (embedK a) := by
  change (⟨CommField.neg a, CommField.zero⟩ : KTheta K) = ⟨CommField.neg a, CommField.neg CommField.zero⟩
  rw [CommField.neg_zero]

theorem embedK_sub {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) (a b : K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    embedK (CommField.sub a b) = CommField.sub (embedK a) (embedK b) := by
  rw [CommField.sub, embedK_add hne3 hnc, embedK_neg hne3 hnc]
  rfl

theorem embedK_mul {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) (a b : K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    embedK (CommField.mul a b) = CommField.mul (embedK a) (embedK b) := by
  change (⟨CommField.mul a b, CommField.zero⟩ : KTheta K) = KTheta.mul ⟨a, CommField.zero⟩ ⟨b, CommField.zero⟩
  dsimp [KTheta.mul, CommField.sub]
  congr 1 <;> simp

theorem embedK_ofNat {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) (n : Nat) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    embedK (CommField.ofNat n : K) = CommField.ofNat n := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  induction n with
  | zero => rfl
  | succ k ih =>
    change embedK (CommField.add (CommField.ofNat k) CommField.one) =
      CommField.add (CommField.ofNat k) CommField.one
    rw [embedK_add, ih, embedK_one]

theorem embedK_ofInt {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) (c : Int) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    embedK (CommField.ofInt c : K) = CommField.ofInt c := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  cases c with
  | ofNat n => exact embedK_ofNat hne3 hnc n
  | negSucc n =>
    change embedK (CommField.neg (CommField.ofNat (n + 1))) =
      CommField.neg (CommField.ofNat (n + 1))
    rw [embedK_neg, embedK_ofNat]

def toKTheta {K : Type} [CommField K] (a b : Int) : KTheta K :=
  ⟨CommField.ofInt a, CommField.ofInt b⟩

theorem kt_zero {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    (CommField.zero : KTheta K) = toKTheta 0 0 := rfl

theorem kt_one {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    (CommField.one : KTheta K) = toKTheta 1 0 := by
  change (⟨CommField.one, CommField.zero⟩ : KTheta K) = ⟨CommField.ofInt 1, CommField.ofInt 0⟩
  congr 1; exact CommField.ofInt_one.symm

theorem kt_kone {K : Type} [CommField K] : (KTheta.one : KTheta K) = toKTheta 1 0 := by
  change (⟨CommField.one, CommField.zero⟩ : KTheta K) = ⟨CommField.ofInt 1, CommField.ofInt 0⟩
  congr 1; exact CommField.ofInt_one.symm

theorem kt_ktheta {K : Type} [CommField K] : (KTheta.theta : KTheta K) = toKTheta 0 1 := by
  change (⟨CommField.zero, CommField.one⟩ : KTheta K) = ⟨CommField.ofInt 0, CommField.ofInt 1⟩
  congr 1; exact CommField.ofInt_one.symm

def theta2 {K : Type} [CommField K] : KTheta K :=
  ⟨CommField.neg CommField.one, CommField.neg CommField.one⟩

theorem kt_theta2 {K : Type} [CommField K] : (theta2 : KTheta K) = toKTheta (-1) (-1) := by
  change (⟨CommField.neg CommField.one, CommField.neg CommField.one⟩ : KTheta K) =
    ⟨CommField.ofInt (-1), CommField.ofInt (-1)⟩
  have h : (CommField.neg CommField.one : K) = CommField.ofInt (-1) := by
    rw [CommField.ofInt_neg, CommField.ofInt_one]
  congr 1

theorem kt_ofInt {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) (c : Int) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    (CommField.ofInt c : KTheta K) = toKTheta c 0 := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  rw [← embedK_ofInt hne3 hnc c]
  rfl

theorem kt_add {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) (a1 b1 a2 b2 : Int) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    CommField.add (toKTheta a1 b1 : KTheta K) (toKTheta a2 b2) = toKTheta (a1 + a2) (b1 + b2) := by
  change KTheta.add ⟨CommField.ofInt a1, CommField.ofInt b1⟩ ⟨CommField.ofInt a2, CommField.ofInt b2⟩ =
    ⟨CommField.ofInt (a1 + a2), CommField.ofInt (b1 + b2)⟩
  dsimp [KTheta.add]
  rw [CommField.ofInt_add, CommField.ofInt_add]

theorem kt_neg {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) (a b : Int) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    CommField.neg (toKTheta a b : KTheta K) = toKTheta (-a) (-b) := by
  change KTheta.neg ⟨CommField.ofInt a, CommField.ofInt b⟩ = ⟨CommField.ofInt (-a), CommField.ofInt (-b)⟩
  dsimp [KTheta.neg]
  rw [CommField.ofInt_neg, CommField.ofInt_neg]

theorem kt_sub {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) (a1 b1 a2 b2 : Int) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    CommField.sub (toKTheta a1 b1 : KTheta K) (toKTheta a2 b2) = toKTheta (a1 - a2) (b1 - b2) := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  change CommField.add (toKTheta a1 b1 : KTheta K) (CommField.neg (toKTheta a2 b2)) = toKTheta (a1 - a2) (b1 - b2)
  rw [kt_neg hne3 hnc, kt_add hne3 hnc]
  rfl

theorem kt_mul {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) (a1 b1 a2 b2 : Int) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    CommField.mul (toKTheta a1 b1 : KTheta K) (toKTheta a2 b2) =
      toKTheta (a1 * a2 - b1 * b2) (a1 * b2 + b1 * a2 - b1 * b2) := by
  change KTheta.mul ⟨CommField.ofInt a1, CommField.ofInt b1⟩ ⟨CommField.ofInt a2, CommField.ofInt b2⟩ = _
  dsimp [KTheta.mul, toKTheta, CommField.sub]
  simp only [← CommField.ofInt_mul, ← CommField.ofInt_neg, ← CommField.ofInt_add]
  congr 1 <;> congr 1 <;> omega

def fourierMat {K : Type} [CommField K] : Mat3 (KTheta K) :=
  ⟨KTheta.theta, theta2, KTheta.one,
   theta2, KTheta.theta, KTheta.one,
   KTheta.one, KTheta.one, KTheta.one⟩

def fourierC {K : Type} [CommField K] : Mat3 (KTheta K) :=
  ⟨theta2, KTheta.theta, KTheta.one,
   KTheta.theta, theta2, KTheta.one,
   KTheta.one, KTheta.one, KTheta.one⟩

theorem fourierMat_det_ne_zero {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    det3 (fourierMat : Mat3 (KTheta K)) ≠ CommField.zero := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  intro hdet
  have hval : det3 (fourierMat : Mat3 (KTheta K)) = toKTheta (-3) (-6) := by
    dsimp [det3, fourierMat]
    simp only [kt_ktheta, kt_theta2, kt_kone, kt_sub hne3 hnc, kt_mul hne3 hnc, kt_add hne3 hnc]
    congr 1 <;> exact congrArg CommField.ofInt rfl
  rw [hval] at hdet
  have hre := congrArg KTheta.re hdet
  dsimp [toKTheta, KTheta.zero] at hre
  have h3z : (CommField.ofInt 3 : K) = CommField.zero := by
    have hn : CommField.neg (CommField.ofInt (-3) : K) = CommField.ofInt 3 := by
      rw [← CommField.ofInt_neg]; rfl
    have hz : (CommField.zero : KTheta K).re = CommField.zero := rfl
    rw [← hn, hre, hz, CommField.neg_zero]
  exact hne3 h3z

theorem fourierC_det_ne_zero {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    det3 (fourierC : Mat3 (KTheta K)) ≠ CommField.zero := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  intro hdet
  have hval : det3 (fourierC : Mat3 (KTheta K)) = toKTheta 3 6 := by
    dsimp [det3, fourierC]
    simp only [kt_ktheta, kt_theta2, kt_kone, kt_sub hne3 hnc, kt_mul hne3 hnc, kt_add hne3 hnc]
    congr 1 <;> exact congrArg CommField.ofInt rfl
  rw [hval] at hdet
  have hre := congrArg KTheta.re hdet
  exact hne3 hre

theorem det3_scale {K : Type} [CommField K] (s : K) (M : Mat3 K) :
    det3 (matScale3 s M) = CommField.mul (CommField.mul s (CommField.mul s s)) (det3 M) := by
  dsimp [det3, matScale3, CommField.sub]
  simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_neg, CommField.neg_mul, CommField.neg_add_distrib]
  ac_rfl

theorem gradedIso_001_111_eqs {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    applyTensor (fourierMat : Mat3 (KTheta K)) (sklyaninF1 (KTheta K) CommField.zero CommField.zero CommField.one) =
      linCombRels fourierC.m00 fourierC.m01 fourierC.m02 CommField.one CommField.one CommField.one ∧
    applyTensor (fourierMat : Mat3 (KTheta K)) (sklyaninF2 (KTheta K) CommField.zero CommField.zero CommField.one) =
      linCombRels fourierC.m10 fourierC.m11 fourierC.m12 CommField.one CommField.one CommField.one ∧
    applyTensor (fourierMat : Mat3 (KTheta K)) (sklyaninF3 (KTheta K) CommField.zero CommField.zero CommField.one) =
      linCombRels fourierC.m20 fourierC.m21 fourierC.m22 CommField.one CommField.one CommField.one := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext <;>
    (dsimp [applyTensor, matMul3, matTranspose3, fourierMat, fourierC,
            linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3]
     simp only [kt_zero hne3 hnc, kt_one hne3 hnc, kt_kone, kt_ktheta, kt_theta2,
                kt_mul hne3 hnc, kt_add hne3 hnc]
     congr 1 <;> exact congrArg CommField.ofInt rfl)

theorem gradedIso_001_111_over_KTheta {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    GradedIso (KTheta K) CommField.zero CommField.zero CommField.one CommField.one CommField.one CommField.one := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  rcases gradedIso_001_111_eqs hne3 hnc with ⟨h1, h2, h3⟩
  exact ⟨fourierMat, fourierC, fourierMat_det_ne_zero hne3 hnc, fourierC_det_ne_zero hne3 hnc, h1, h2, h3⟩

theorem gradedIso_110_11m2_eqs {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    let negC := matScale3 (CommField.neg CommField.one) (fourierC : Mat3 (KTheta K))
    applyTensor (fourierMat : Mat3 (KTheta K)) (sklyaninF1 (KTheta K) CommField.one CommField.one CommField.zero) =
      linCombRels negC.m00 negC.m01 negC.m02 CommField.one CommField.one (CommField.ofInt (-2)) ∧
    applyTensor (fourierMat : Mat3 (KTheta K)) (sklyaninF2 (KTheta K) CommField.one CommField.one CommField.zero) =
      linCombRels negC.m10 negC.m11 negC.m12 CommField.one CommField.one (CommField.ofInt (-2)) ∧
    applyTensor (fourierMat : Mat3 (KTheta K)) (sklyaninF3 (KTheta K) CommField.one CommField.one CommField.zero) =
      linCombRels negC.m20 negC.m21 negC.m22 CommField.one CommField.one (CommField.ofInt (-2)) := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext <;>
    (dsimp [applyTensor, matMul3, matTranspose3, fourierMat, fourierC,
            linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3]
     simp only [kt_zero hne3 hnc, kt_one hne3 hnc, kt_ofInt hne3 hnc, kt_kone, kt_ktheta, kt_theta2,
                kt_neg hne3 hnc, kt_mul hne3 hnc, kt_add hne3 hnc]
     congr 1 <;> exact congrArg CommField.ofInt rfl)

theorem gradedIso_110_11m2_over_KTheta {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    GradedIso (KTheta K) CommField.one CommField.one CommField.zero
      CommField.one CommField.one (CommField.ofInt (-2)) := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  let negC := matScale3 (CommField.neg CommField.one) (fourierC : Mat3 (KTheta K))
  have hdetC : det3 negC ≠ CommField.zero := by
    intro h
    rw [det3_scale] at h
    have hneg1 : (CommField.neg (CommField.one : KTheta K)) ≠ CommField.zero := by
      intro h0
      have h1 := congrArg CommField.neg h0
      rw [CommField.neg_neg, CommField.neg_zero] at h1
      exact CommField.zero_ne_one h1.symm
    cases CommField.mul_eq_zero h with
    | inl h3 =>
      cases CommField.mul_eq_zero h3 with
      | inl h1 => exact hneg1 h1
      | inr h2 =>
        cases CommField.mul_eq_zero h2 with
        | inl h1 => exact hneg1 h1
        | inr h1 => exact hneg1 h1
    | inr hf => exact fourierC_det_ne_zero hne3 hnc hf
  rcases gradedIso_110_11m2_eqs hne3 hnc with ⟨h1, h2, h3⟩
  exact ⟨fourierMat, negC, fourierMat_det_ne_zero hne3 hnc, hdetC, h1, h2, h3⟩

theorem gradedIso_diag_M1_over_KTheta {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K)
    (a : K) (ha : CommField.add (CommField.mul (CommField.ofInt 2) a) CommField.one ≠ CommField.zero) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    let a' := CommField.div (CommField.sub CommField.one a)
                (CommField.add (CommField.mul (CommField.ofInt 2) a) CommField.one)
    GradedIso (KTheta K) (embedK a) (embedK a) CommField.one (embedK a') (embedK a') CommField.one := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  let denom := CommField.add (CommField.mul (CommField.ofInt 2) a) CommField.one
  let a' := CommField.div (CommField.sub CommField.one a) denom
  let C' : Mat3 (KTheta K) := matScale3 (embedK denom) (fourierC : Mat3 (KTheta K))
  have hd_ne : embedK denom ≠ (CommField.zero : KTheta K) := by
    intro hd; exact ha (congrArg KTheta.re hd)
  have hdetC' : det3 C' ≠ CommField.zero := by
    intro h
    rw [det3_scale] at h
    cases CommField.mul_eq_zero h with
    | inl h3 =>
      cases CommField.mul_eq_zero h3 with
      | inl h1 => exact hd_ne h1
      | inr h2 =>
        cases CommField.mul_eq_zero h2 with
        | inl h1 => exact hd_ne h1
        | inr h1 => exact hd_ne h1
    | inr hf => exact fourierC_det_ne_zero hne3 hnc hf
  have hda : CommField.mul denom a' = CommField.sub CommField.one a := by
    dsimp [a', CommField.div]
    rw [CommField.mul_comm, CommField.mul_assoc, CommField.inv_mul ha, CommField.mul_one]
  have hda_kt : CommField.mul (embedK denom) (embedK a') = CommField.sub CommField.one (embedK a) := by
    rw [← embedK_mul hne3 hnc, hda, embedK_sub hne3 hnc, embedK_one]
  have hdenom_kt : embedK denom = CommField.add (CommField.mul (CommField.ofInt 2) (embedK a)) CommField.one := by
    dsimp [denom]
    rw [embedK_add hne3 hnc, embedK_mul hne3 hnc, embedK_ofInt hne3 hnc, embedK_one]
  rcases gradedIso_001_111_eqs hne3 hnc with ⟨hz1, hz2, hz3⟩
  rcases gradedIso_110_11m2_eqs hne3 hnc with ⟨ho1, ho2, ho3⟩
  have hneg1_mul : ∀ x : KTheta K, CommField.mul (CommField.neg CommField.one) x = CommField.neg x := by
    intro x; rw [CommField.neg_mul, CommField.one_mul]
  dsimp only [matScale3] at ho1 ho2 ho3
  simp only [hneg1_mul] at ho1 ho2 ho3
  have combine : ∀ (c0 c1 c2 : KTheta K),
      relMatAdd (relMatScale (embedK a) (linCombRels (CommField.neg c0) (CommField.neg c1) (CommField.neg c2) CommField.one CommField.one (CommField.ofInt (-2))))
                (linCombRels c0 c1 c2 CommField.one CommField.one CommField.one) =
      linCombRels (CommField.mul (embedK denom) c0) (CommField.mul (embedK denom) c1) (CommField.mul (embedK denom) c2)
                  (embedK a') (embedK a') CommField.one := by
    intro c0 c1 c2
    have h_off : ∀ c : KTheta K, CommField.add (CommField.mul (embedK a) (CommField.neg c)) c =
        CommField.mul (CommField.mul (embedK denom) c) (embedK a') := by
      intro c
      rw [CommField.mul_neg, CommField.mul_comm (embedK a) c, CommField.mul_comm (embedK denom) c,
          CommField.mul_assoc c (embedK denom) (embedK a'), hda_kt]
      rw [CommField.sub, CommField.left_distrib, CommField.mul_one, CommField.mul_neg, CommField.add_comm]
    have h_diag : ∀ c : KTheta K, CommField.add (CommField.mul (embedK a) (CommField.mul (CommField.neg c) (CommField.ofInt (-2)))) c =
        CommField.mul (embedK denom) c := by
      intro c
      rw [hdenom_kt, CommField.right_distrib, CommField.one_mul]
      congr 1
      let env : Nat → KTheta K := fun i => match i with | 0 => embedK a | _ => c
      simpa [env, PolyRefl.eval] using PolyRefl.eq_of_norm_eq env
        (e1 := .mul (.var 0) (.mul (.neg (.var 1)) (.const (-2))))
        (e2 := .mul (.mul (.const 2) (.var 0)) (.var 1)) rfl
    ext <;> dsimp [linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3] <;>
      simp only [CommField.mul_zero, CommField.zero_add, CommField.add_zero, CommField.mul_one]
    · exact h_diag c0
    · exact h_off c2
    · exact h_off c1
    · exact h_off c2
    · exact h_diag c1
    · exact h_off c0
    · exact h_off c1
    · exact h_off c0
    · exact h_diag c2
  refine ⟨fourierMat, C', fourierMat_det_ne_zero hne3 hnc, hdetC', ?_, ?_, ?_⟩
  · have hs : sklyaninF1 (KTheta K) (embedK a) (embedK a) CommField.one =
        relMatAdd (relMatScale (embedK a) (sklyaninF1 (KTheta K) CommField.one CommField.one CommField.zero))
                  (sklyaninF1 (KTheta K) CommField.zero CommField.zero CommField.one) := by
      ext <;> simp [sklyaninF1, relMatAdd, relMatScale, matScale3, CommField.mul_zero, CommField.mul_one, CommField.zero_add, CommField.add_zero]
    rw [hs, applyTensor_add, applyTensor_scale, ho1, hz1]
    dsimp only [C', matScale3]
    exact combine fourierC.m00 fourierC.m01 fourierC.m02
  · have hs : sklyaninF2 (KTheta K) (embedK a) (embedK a) CommField.one =
        relMatAdd (relMatScale (embedK a) (sklyaninF2 (KTheta K) CommField.one CommField.one CommField.zero))
                  (sklyaninF2 (KTheta K) CommField.zero CommField.zero CommField.one) := by
      ext <;> simp [sklyaninF2, relMatAdd, relMatScale, matScale3, CommField.mul_zero, CommField.mul_one, CommField.zero_add, CommField.add_zero]
    rw [hs, applyTensor_add, applyTensor_scale, ho2, hz2]
    dsimp only [C', matScale3]
    exact combine fourierC.m10 fourierC.m11 fourierC.m12
  · have hs : sklyaninF3 (KTheta K) (embedK a) (embedK a) CommField.one =
        relMatAdd (relMatScale (embedK a) (sklyaninF3 (KTheta K) CommField.one CommField.one CommField.zero))
                  (sklyaninF3 (KTheta K) CommField.zero CommField.zero CommField.one) := by
      ext <;> simp [sklyaninF3, relMatAdd, relMatScale, matScale3, CommField.mul_zero, CommField.mul_one, CommField.zero_add, CommField.add_zero]
    rw [hs, applyTensor_add, applyTensor_scale, ho3, hz3]
    dsimp only [C', matScale3]
    exact combine fourierC.m20 fourierC.m21 fourierC.m22

/-! ### Multiplicativity of det3, GradedIso Symmetry, and Hessian Galois Descent -/

structure ExprMat3 where
  m00 : PolyRefl.Expr
  m01 : PolyRefl.Expr
  m02 : PolyRefl.Expr
  m10 : PolyRefl.Expr
  m11 : PolyRefl.Expr
  m12 : PolyRefl.Expr
  m20 : PolyRefl.Expr
  m21 : PolyRefl.Expr
  m22 : PolyRefl.Expr

def det3Expr (M : ExprMat3) : PolyRefl.Expr :=
  .add (.sub (.mul M.m00 (.sub (.mul M.m11 M.m22) (.mul M.m12 M.m21)))
             (.mul M.m01 (.sub (.mul M.m10 M.m22) (.mul M.m12 M.m20))))
       (.mul M.m02 (.sub (.mul M.m10 M.m21) (.mul M.m11 M.m20)))

def matMul3Expr (A B : ExprMat3) : ExprMat3 :=
  let dot (a0 a1 a2 b0 b1 b2 : PolyRefl.Expr) : PolyRefl.Expr :=
    .add (.add (.mul a0 b0) (.mul a1 b1)) (.mul a2 b2)
  ⟨dot A.m00 A.m01 A.m02 B.m00 B.m10 B.m20,
   dot A.m00 A.m01 A.m02 B.m01 B.m11 B.m21,
   dot A.m00 A.m01 A.m02 B.m02 B.m12 B.m22,
   dot A.m10 A.m11 A.m12 B.m00 B.m10 B.m20,
   dot A.m10 A.m11 A.m12 B.m01 B.m11 B.m21,
   dot A.m10 A.m11 A.m12 B.m02 B.m12 B.m22,
   dot A.m20 A.m21 A.m22 B.m00 B.m10 B.m20,
   dot A.m20 A.m21 A.m22 B.m01 B.m11 B.m21,
   dot A.m20 A.m21 A.m22 B.m02 B.m12 B.m22⟩

theorem det3_transpose {K : Type} [CommField K] (M : Mat3 K) :
    det3 (matTranspose3 M) = det3 M := by
  let env : Nat → K := fun i => match i with
    | 0 => M.m00 | 1 => M.m01 | 2 => M.m02
    | 3 => M.m10 | 4 => M.m11 | 5 => M.m12
    | 6 => M.m20 | 7 => M.m21 | _ => M.m22
  let Me : ExprMat3 := ⟨.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8⟩
  let Mte : ExprMat3 := ⟨.var 0, .var 3, .var 6, .var 1, .var 4, .var 7, .var 2, .var 5, .var 8⟩
  exact PolyRefl.eq_of_norm_eq env (e1 := det3Expr Mte) (e2 := det3Expr Me) rfl

def vecAdd {K : Type} [CommField K] (u v : K × K × K) : K × K × K :=
  (CommField.add u.1 v.1, CommField.add u.2.1 v.2.1, CommField.add u.2.2 v.2.2)

def vecScale {K : Type} [CommField K] (s : K) (u : K × K × K) : K × K × K :=
  (CommField.mul s u.1, CommField.mul s u.2.1, CommField.mul s u.2.2)

def det3Row {K : Type} [CommField K] (r0 r1 r2 : K × K × K) : K :=
  det3 ⟨r0.1, r0.2.1, r0.2.2, r1.1, r1.2.1, r1.2.2, r2.1, r2.2.1, r2.2.2⟩

theorem det3Row_add0 {K : Type} [CommField K] (u v r1 r2 : K × K × K) :
    det3Row (vecAdd u v) r1 r2 = CommField.add (det3Row u r1 r2) (det3Row v r1 r2) := by
  dsimp [det3Row, vecAdd, det3, CommField.sub]
  simp only [CommField.right_distrib, CommField.neg_add_distrib]
  ac_rfl

theorem det3Row_scale0 {K : Type} [CommField K] (s : K) (u r1 r2 : K × K × K) :
    det3Row (vecScale s u) r1 r2 = CommField.mul s (det3Row u r1 r2) := by
  dsimp [det3Row, vecScale, det3, CommField.sub]
  simp only [CommField.left_distrib, CommField.mul_neg, CommField.mul_assoc]

theorem det3Row_swap01 {K : Type} [CommField K] (r0 r1 r2 : K × K × K) :
    det3Row r0 r1 r2 = CommField.neg (det3Row r1 r0 r2) := by
  let env : Nat → K := fun i => match i with
    | 0 => r0.1 | 1 => r0.2.1 | 2 => r0.2.2
    | 3 => r1.1 | 4 => r1.2.1 | 5 => r1.2.2
    | 6 => r2.1 | 7 => r2.2.1 | _ => r2.2.2
  exact PolyRefl.eq_of_norm_eq env
    (e1 := det3Expr ⟨.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8⟩)
    (e2 := .neg (det3Expr ⟨.var 3, .var 4, .var 5, .var 0, .var 1, .var 2, .var 6, .var 7, .var 8⟩)) rfl

theorem det3Row_swap12 {K : Type} [CommField K] (r0 r1 r2 : K × K × K) :
    det3Row r0 r1 r2 = CommField.neg (det3Row r0 r2 r1) := by
  let env : Nat → K := fun i => match i with
    | 0 => r0.1 | 1 => r0.2.1 | 2 => r0.2.2
    | 3 => r1.1 | 4 => r1.2.1 | 5 => r1.2.2
    | 6 => r2.1 | 7 => r2.2.1 | _ => r2.2.2
  exact PolyRefl.eq_of_norm_eq env
    (e1 := det3Expr ⟨.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8⟩)
    (e2 := .neg (det3Expr ⟨.var 0, .var 1, .var 2, .var 6, .var 7, .var 8, .var 3, .var 4, .var 5⟩)) rfl

theorem det3Row_swap02 {K : Type} [CommField K] (r0 r1 r2 : K × K × K) :
    det3Row r0 r1 r2 = CommField.neg (det3Row r2 r1 r0) := by
  rw [det3Row_swap01, det3Row_swap12, det3Row_swap01, CommField.neg_neg]

theorem det3Row_dup01 {K : Type} [CommField K] (r r2 : K × K × K) :
    det3Row r r r2 = CommField.zero := by
  let env : Nat → K := fun i => match i with
    | 0 => r.1 | 1 => r.2.1 | 2 => r.2.2
    | 3 => r2.1 | 4 => r2.2.1 | _ => r2.2.2
  exact PolyRefl.eq_of_norm_eq env
    (e1 := det3Expr ⟨.var 0, .var 1, .var 2, .var 0, .var 1, .var 2, .var 3, .var 4, .var 5⟩)
    (e2 := .const 0) rfl

theorem det3Row_dup12 {K : Type} [CommField K] (r0 r : K × K × K) :
    det3Row r0 r r = CommField.zero := by
  rw [det3Row_swap01, det3Row_swap12, det3Row_dup01, CommField.neg_zero, CommField.neg_zero]

theorem det3Row_dup02 {K : Type} [CommField K] (r r1 : K × K × K) :
    det3Row r r1 r = CommField.zero := by
  rw [det3Row_swap12, det3Row_dup01, CommField.neg_zero]

theorem det3Row_comb0 {K : Type} [CommField K] (c0 c1 c2 : K) (b0 b1 b2 r1 r2 : K × K × K) :
    det3Row (vecAdd (vecAdd (vecScale c0 b0) (vecScale c1 b1)) (vecScale c2 b2)) r1 r2 =
    CommField.add (CommField.add (CommField.mul c0 (det3Row b0 r1 r2)) (CommField.mul c1 (det3Row b1 r1 r2)))
                  (CommField.mul c2 (det3Row b2 r1 r2)) := by
  rw [det3Row_add0, det3Row_add0, det3Row_scale0, det3Row_scale0, det3Row_scale0]

theorem det3Row_comb1 {K : Type} [CommField K] (c0 c1 c2 : K) (r0 b0 b1 b2 r2 : K × K × K) :
    det3Row r0 (vecAdd (vecAdd (vecScale c0 b0) (vecScale c1 b1)) (vecScale c2 b2)) r2 =
    CommField.add (CommField.add (CommField.mul c0 (det3Row r0 b0 r2)) (CommField.mul c1 (det3Row r0 b1 r2)))
                  (CommField.mul c2 (det3Row r0 b2 r2)) := by
  rw [det3Row_swap01, det3Row_comb0, CommField.neg_add_distrib, CommField.neg_add_distrib]
  simp only [← CommField.mul_neg, ← det3Row_swap01]

theorem det3Row_comb2 {K : Type} [CommField K] (c0 c1 c2 : K) (r0 r1 b0 b1 b2 : K × K × K) :
    det3Row r0 r1 (vecAdd (vecAdd (vecScale c0 b0) (vecScale c1 b1)) (vecScale c2 b2)) =
    CommField.add (CommField.add (CommField.mul c0 (det3Row r0 r1 b0)) (CommField.mul c1 (det3Row r0 r1 b1)))
                  (CommField.mul c2 (det3Row r0 r1 b2)) := by
  rw [det3Row_swap12, det3Row_comb1, CommField.neg_add_distrib, CommField.neg_add_distrib]
  simp only [← CommField.mul_neg, ← det3Row_swap12]

theorem det3_mul {K : Type} [CommField K] (A B : Mat3 K) :
    det3 (matMul3 A B) = CommField.mul (det3 A) (det3 B) := by
  let b0 : K × K × K := (B.m00, B.m01, B.m02)
  let b1 : K × K × K := (B.m10, B.m11, B.m12)
  let b2 : K × K × K := (B.m20, B.m21, B.m22)
  let r0 := vecAdd (vecAdd (vecScale A.m00 b0) (vecScale A.m01 b1)) (vecScale A.m02 b2)
  let r1 := vecAdd (vecAdd (vecScale A.m10 b0) (vecScale A.m11 b1)) (vecScale A.m12 b2)
  let r2 := vecAdd (vecAdd (vecScale A.m20 b0) (vecScale A.m21 b1)) (vecScale A.m22 b2)
  have hm : det3 (matMul3 A B) = det3Row r0 r1 r2 := rfl
  have hb0 : det3Row b0 r1 r2 = CommField.mul (CommField.sub (CommField.mul A.m11 A.m22) (CommField.mul A.m12 A.m21)) (det3 B) := by
    dsimp [r1, r2]
    rw [det3Row_comb1, det3Row_dup01, CommField.mul_zero, CommField.zero_add]
    rw [det3Row_comb2, det3Row_comb2, det3Row_dup02, det3Row_dup12, det3Row_dup02, det3Row_dup12]
    have hsw : det3Row b0 b2 b1 = CommField.neg (det3 B) := by rw [det3Row_swap12]; rfl
    have hD : det3Row b0 b1 b2 = det3 B := rfl
    rw [hD, hsw]
    simp only [CommField.mul_zero, CommField.zero_add, CommField.add_zero]
    let env : Nat → K := fun i => match i with | 0 => A.m11 | 1 => A.m12 | 2 => A.m21 | 3 => A.m22 | _ => det3 B
    exact PolyRefl.eq_of_norm_eq env
      (e1 := .add (.mul (.var 0) (.mul (.var 3) (.var 4)))
                   (.mul (.var 1) (.mul (.var 2) (.neg (.var 4)))))
      (e2 := .mul (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)) rfl
  have hb1 : det3Row b1 r1 r2 = CommField.mul (CommField.neg (CommField.sub (CommField.mul A.m10 A.m22) (CommField.mul A.m12 A.m20))) (det3 B) := by
    dsimp [r1, r2]
    rw [det3Row_comb1, det3Row_dup01, CommField.mul_zero, CommField.add_zero]
    rw [det3Row_comb2, det3Row_comb2, det3Row_dup02, det3Row_dup12, det3Row_dup02, det3Row_dup12]
    have h102 : det3Row b1 b0 b2 = CommField.neg (det3 B) := by rw [det3Row_swap01]; rfl
    have h120 : det3Row b1 b2 b0 = det3 B := by rw [det3Row_swap01, det3Row_swap02, CommField.neg_neg]; rfl
    rw [h102, h120]
    simp only [CommField.mul_zero, CommField.zero_add, CommField.add_zero]
    let env : Nat → K := fun i => match i with | 0 => A.m10 | 1 => A.m12 | 2 => A.m20 | 3 => A.m22 | _ => det3 B
    exact PolyRefl.eq_of_norm_eq env
      (e1 := .add (.mul (.var 0) (.mul (.var 3) (.neg (.var 4))))
                   (.mul (.var 1) (.mul (.var 2) (.var 4))))
      (e2 := .mul (.neg (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.var 4)) rfl
  have hb2 : det3Row b2 r1 r2 = CommField.mul (CommField.sub (CommField.mul A.m10 A.m21) (CommField.mul A.m11 A.m20)) (det3 B) := by
    dsimp [r1, r2]
    rw [det3Row_comb1, det3Row_dup01, CommField.mul_zero, CommField.add_zero]
    rw [det3Row_comb2, det3Row_comb2, det3Row_dup02, det3Row_dup12, det3Row_dup02, det3Row_dup12]
    have h201 : det3Row b2 b0 b1 = det3 B := by rw [det3Row_swap02, det3Row_swap01, CommField.neg_neg]; rfl
    have h210 : det3Row b2 b1 b0 = CommField.neg (det3 B) := by rw [det3Row_swap02]; rfl
    rw [h201, h210]
    simp only [CommField.mul_zero, CommField.zero_add, CommField.add_zero]
    let env : Nat → K := fun i => match i with | 0 => A.m10 | 1 => A.m11 | 2 => A.m20 | 3 => A.m21 | _ => det3 B
    exact PolyRefl.eq_of_norm_eq env
      (e1 := .add (.mul (.var 0) (.mul (.var 3) (.var 4)))
                   (.mul (.var 1) (.mul (.var 2) (.neg (.var 4)))))
      (e2 := .mul (.sub (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)) rfl
  rw [hm]
  dsimp [r0]
  rw [det3Row_comb0, hb0, hb1, hb2]
  dsimp [det3, CommField.sub]
  simp only [CommField.right_distrib, CommField.left_distrib, CommField.mul_neg, CommField.neg_mul, CommField.neg_add_distrib, CommField.neg_neg, CommField.mul_assoc]
  ac_rfl

theorem matMul3_assoc {K : Type} [CommField K] (A B C : Mat3 K) :
    matMul3 (matMul3 A B) C = matMul3 A (matMul3 B C) := by
  ext <;> dsimp [matMul3] <;>
    simp only [CommField.left_distrib, CommField.right_distrib] <;> ac_rfl

theorem matMul3_id_left {K : Type} [CommField K] (A : Mat3 K) :
    matMul3 matId3 A = A := by
  ext <;> dsimp [matMul3, matId3] <;>
    simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]

theorem matMul3_id_right {K : Type} [CommField K] (A : Mat3 K) :
    matMul3 A matId3 = A := by
  ext <;> dsimp [matMul3, matId3] <;>
    simp [CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero]

theorem matTranspose3_mul {K : Type} [CommField K] (A B : Mat3 K) :
    matTranspose3 (matMul3 A B) = matMul3 (matTranspose3 B) (matTranspose3 A) := by
  ext <;> dsimp [matTranspose3, matMul3] <;>
    simp only [CommField.mul_comm, CommField.add_assoc]

theorem applyTensor_comp {K : Type} [CommField K] (M N A : Mat3 K) :
    applyTensor N (applyTensor M A) = applyTensor (matMul3 M N) A := by
  dsimp [applyTensor]
  rw [matTranspose3_mul, matMul3_assoc,
      matMul3_assoc (matTranspose3 N) (matTranspose3 M) (matMul3 A (matMul3 M N)),
      ← matMul3_assoc A M N]

theorem applyTensor_id {K : Type} [CommField K] (A : Mat3 K) :
    applyTensor matId3 A = A := by
  dsimp [applyTensor]
  have ht : matTranspose3 (matId3 : Mat3 K) = matId3 := rfl
  rw [ht, matMul3_id_left, matMul3_id_right]

theorem applyTensor_linCombRels_general {K : Type} [CommField K] (M : Mat3 K) (c1 c2 c3 p q r : K) :
    applyTensor M (linCombRels c1 c2 c3 p q r) =
    relMatAdd (relMatScale c1 (applyTensor M (sklyaninF1 K p q r)))
      (relMatAdd (relMatScale c2 (applyTensor M (sklyaninF2 K p q r)))
                 (relMatScale c3 (applyTensor M (sklyaninF3 K p q r)))) := by
  dsimp [linCombRels]
  rw [applyTensor_add, applyTensor_add, applyTensor_scale, applyTensor_scale, applyTensor_scale]

theorem linCombRels_add {K : Type} [CommField K] (a1 a2 a3 b1 b2 b3 p q r : K) :
    relMatAdd (linCombRels a1 a2 a3 p q r) (linCombRels b1 b2 b3 p q r) =
    linCombRels (CommField.add a1 b1) (CommField.add a2 b2) (CommField.add a3 b3) p q r := by
  ext <;> dsimp [linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3] <;>
    simp only [CommField.right_distrib, CommField.mul_zero, CommField.zero_add, CommField.add_zero] <;> ac_rfl

theorem linCombRels_scale {K : Type} [CommField K] (s c1 c2 c3 p q r : K) :
    relMatScale s (linCombRels c1 c2 c3 p q r) =
    linCombRels (CommField.mul s c1) (CommField.mul s c2) (CommField.mul s c3) p q r := by
  ext <;> dsimp [linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3] <;>
    simp only [CommField.left_distrib, CommField.mul_zero, CommField.zero_add, CommField.add_zero, CommField.mul_assoc]

theorem linCombRels_one_e1 {K : Type} [CommField K] (p q r : K) :
    linCombRels CommField.one CommField.zero CommField.zero p q r = sklyaninF1 K p q r := by
  ext <;> dsimp [linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3] <;>
    simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]

theorem linCombRels_one_e2 {K : Type} [CommField K] (p q r : K) :
    linCombRels CommField.zero CommField.one CommField.zero p q r = sklyaninF2 K p q r := by
  ext <;> dsimp [linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3] <;>
    simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]

theorem linCombRels_one_e3 {K : Type} [CommField K] (p q r : K) :
    linCombRels CommField.zero CommField.zero CommField.one p q r = sklyaninF3 K p q r := by
  ext <;> dsimp [linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3] <;>
    simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]

theorem gradedIso_symm {K : Type} [CommField K] {p q r p' q' r' : K}
    (h : GradedIso K p q r p' q' r') : GradedIso K p' q' r' p q r := by
  rcases h with ⟨M, C, hM, hC, e1, e2, e3⟩
  let M' := matScale3 (CommField.inv (det3 M)) (adj3 M)
  let C' := matScale3 (CommField.inv (det3 C)) (adj3 C)
  have hMM' : matMul3 M M' = matId3 := by
    dsimp [M']
    change matMul3 M (relMatScale (CommField.inv (det3 M)) (adj3 M)) = matId3
    rw [matMul3_scale_right, matMul3_adj3_right]
    ext <;> dsimp [relMatScale, matScale3, matId3] <;>
      simp [CommField.inv_mul hM, CommField.mul_zero]
  have hC'C : matMul3 C' C = matId3 := by
    dsimp [C']
    change matMul3 (relMatScale (CommField.inv (det3 C)) (adj3 C)) C = matId3
    rw [matMul3_scale_left, matMul3_adj3]
    ext <;> dsimp [relMatScale, matScale3, matId3] <;>
      simp [CommField.inv_mul hC, CommField.mul_zero]
  have hdetM' : det3 M' ≠ CommField.zero := by
    intro h0
    have hd : CommField.mul (det3 M) (det3 M') = CommField.one := by
      rw [← det3_mul, hMM', det3_matId3]
    rw [h0, CommField.mul_zero] at hd
    exact CommField.zero_ne_one hd
  have hdetC' : det3 C' ≠ CommField.zero := by
    intro h0
    have hd : CommField.mul (det3 C') (det3 C) = CommField.one := by
      rw [← det3_mul, hC'C, det3_matId3]
    rw [h0, CommField.zero_mul] at hd
    exact CommField.zero_ne_one hd
  have he1' : applyTensor M' (applyTensor M (sklyaninF1 K p q r)) = sklyaninF1 K p q r := by
    rw [applyTensor_comp, hMM', applyTensor_id]
  have he2' : applyTensor M' (applyTensor M (sklyaninF2 K p q r)) = sklyaninF2 K p q r := by
    rw [applyTensor_comp, hMM', applyTensor_id]
  have he3' : applyTensor M' (applyTensor M (sklyaninF3 K p q r)) = sklyaninF3 K p q r := by
    rw [applyTensor_comp, hMM', applyTensor_id]
  rw [e1, applyTensor_linCombRels_general] at he1'
  rw [e2, applyTensor_linCombRels_general] at he2'
  rw [e3, applyTensor_linCombRels_general] at he3'
  have combineRow : ∀ (r0 r1 r2 : K),
      relMatAdd (relMatScale r0 (sklyaninF1 K p q r))
        (relMatAdd (relMatScale r1 (sklyaninF2 K p q r)) (relMatScale r2 (sklyaninF3 K p q r))) =
      relMatAdd (relMatScale (CommField.add (CommField.add (CommField.mul r0 C.m00) (CommField.mul r1 C.m10)) (CommField.mul r2 C.m20))
                             (applyTensor M' (sklyaninF1 K p' q' r')))
        (relMatAdd (relMatScale (CommField.add (CommField.add (CommField.mul r0 C.m01) (CommField.mul r1 C.m11)) (CommField.mul r2 C.m21))
                               (applyTensor M' (sklyaninF2 K p' q' r')))
                   (relMatScale (CommField.add (CommField.add (CommField.mul r0 C.m02) (CommField.mul r1 C.m12)) (CommField.mul r2 C.m22))
                               (applyTensor M' (sklyaninF3 K p' q' r')))) := by
    intro r0 r1 r2
    rw [← he1', ← he2', ← he3']
    ext <;> dsimp [relMatAdd, relMatScale, matScale3] <;>
      simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_assoc] <;> ac_rfl
  have pick1 : ∀ A1 A2 A3 : Mat3 K,
      relMatAdd (relMatScale CommField.one A1) (relMatAdd (relMatScale CommField.zero A2) (relMatScale CommField.zero A3)) = A1 := by
    intro A1 A2 A3
    ext <;> dsimp [relMatAdd, relMatScale, matScale3] <;>
      simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
  have pick2 : ∀ A1 A2 A3 : Mat3 K,
      relMatAdd (relMatScale CommField.zero A1) (relMatAdd (relMatScale CommField.one A2) (relMatScale CommField.zero A3)) = A2 := by
    intro A1 A2 A3
    ext <;> dsimp [relMatAdd, relMatScale, matScale3] <;>
      simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
  have pick3 : ∀ A1 A2 A3 : Mat3 K,
      relMatAdd (relMatScale CommField.zero A1) (relMatAdd (relMatScale CommField.zero A2) (relMatScale CommField.one A3)) = A3 := by
    intro A1 A2 A3
    ext <;> dsimp [relMatAdd, relMatScale, matScale3] <;>
      simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
  refine ⟨M', C', hdetM', hdetC', ?_, ?_, ?_⟩
  · have hr := combineRow C'.m00 C'.m01 C'.m02
    have h00 : CommField.add (CommField.add (CommField.mul C'.m00 C.m00) (CommField.mul C'.m01 C.m10)) (CommField.mul C'.m02 C.m20) = CommField.one := congrArg Mat3.m00 hC'C
    have h01 : CommField.add (CommField.add (CommField.mul C'.m00 C.m01) (CommField.mul C'.m01 C.m11)) (CommField.mul C'.m02 C.m21) = CommField.zero := congrArg Mat3.m01 hC'C
    have h02 : CommField.add (CommField.add (CommField.mul C'.m00 C.m02) (CommField.mul C'.m01 C.m12)) (CommField.mul C'.m02 C.m22) = CommField.zero := congrArg Mat3.m02 hC'C
    rw [h00, h01, h02, pick1] at hr
    exact hr.symm
  · have hr := combineRow C'.m10 C'.m11 C'.m12
    have h10 : CommField.add (CommField.add (CommField.mul C'.m10 C.m00) (CommField.mul C'.m11 C.m10)) (CommField.mul C'.m12 C.m20) = CommField.zero := congrArg Mat3.m10 hC'C
    have h11 : CommField.add (CommField.add (CommField.mul C'.m10 C.m01) (CommField.mul C'.m11 C.m11)) (CommField.mul C'.m12 C.m21) = CommField.one := congrArg Mat3.m11 hC'C
    have h12 : CommField.add (CommField.add (CommField.mul C'.m10 C.m02) (CommField.mul C'.m11 C.m12)) (CommField.mul C'.m12 C.m22) = CommField.zero := congrArg Mat3.m12 hC'C
    rw [h10, h11, h12, pick2] at hr
    exact hr.symm
  · have hr := combineRow C'.m20 C'.m21 C'.m22
    have h20 : CommField.add (CommField.add (CommField.mul C'.m20 C.m00) (CommField.mul C'.m21 C.m10)) (CommField.mul C'.m22 C.m20) = CommField.zero := congrArg Mat3.m20 hC'C
    have h21 : CommField.add (CommField.add (CommField.mul C'.m20 C.m01) (CommField.mul C'.m21 C.m11)) (CommField.mul C'.m22 C.m21) = CommField.zero := congrArg Mat3.m21 hC'C
    have h22 : CommField.add (CommField.add (CommField.mul C'.m20 C.m02) (CommField.mul C'.m21 C.m12)) (CommField.mul C'.m22 C.m22) = CommField.one := congrArg Mat3.m22 hC'C
    rw [h20, h21, h22, pick3] at hr
    exact hr.symm

theorem gradedIso_trans {K : Type} [CommField K] {p1 q1 r1 p2 q2 r2 p3 q3 r3 : K}
    (h12 : GradedIso K p1 q1 r1 p2 q2 r2) (h23 : GradedIso K p2 q2 r2 p3 q3 r3) :
    GradedIso K p1 q1 r1 p3 q3 r3 := by
  rcases h12 with ⟨M1, C1, dM1, dC1, e11, e12, e13⟩
  rcases h23 with ⟨M2, C2, dM2, dC2, e21, e22, e23⟩
  refine ⟨matMul3 M1 M2, matMul3 C1 C2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det3_mul]; exact CommField.mul_ne_zero dM1 dM2
  · rw [det3_mul]; exact CommField.mul_ne_zero dC1 dC2
  · rw [← applyTensor_comp, e11, applyTensor_linCombRels_general, e21, e22, e23]
    simp only [linCombRels_scale, linCombRels_add, CommField.add_assoc]; dsimp [matMul3]; simp only [CommField.add_assoc]
  · rw [← applyTensor_comp, e12, applyTensor_linCombRels_general, e21, e22, e23]
    simp only [linCombRels_scale, linCombRels_add, CommField.add_assoc]; dsimp [matMul3]; simp only [CommField.add_assoc]
  · rw [← applyTensor_comp, e13, applyTensor_linCombRels_general, e21, e22, e23]
    simp only [linCombRels_scale, linCombRels_add, CommField.add_assoc]; dsimp [matMul3]; simp only [CommField.add_assoc]

def embedMat {K : Type} [CommField K] (M : Mat3 K) : Mat3 (KTheta K) :=
  ⟨embedK M.m00, embedK M.m01, embedK M.m02,
   embedK M.m10, embedK M.m11, embedK M.m12,
   embedK M.m20, embedK M.m21, embedK M.m22⟩

theorem det3_embedMat {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K) (M : Mat3 K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    det3 (embedMat M) = embedK (det3 M) := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  dsimp [det3, embedMat]
  simp only [embedK_mul hne3 hnc, embedK_sub hne3 hnc, embedK_add hne3 hnc]

theorem gradedIso_embed_witness {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K)
    {p q r p' q' r' : K} (M C : Mat3 K)
    (dM : det3 M ≠ CommField.zero) (dC : det3 C ≠ CommField.zero)
    (e1 : applyTensor M (sklyaninF1 K p q r) = linCombRels C.m00 C.m01 C.m02 p' q' r')
    (e2 : applyTensor M (sklyaninF2 K p q r) = linCombRels C.m10 C.m11 C.m12 p' q' r')
    (e3 : applyTensor M (sklyaninF3 K p q r) = linCombRels C.m20 C.m21 C.m22 p' q' r') :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    det3 (embedMat M) ≠ CommField.zero ∧ det3 (embedMat C) ≠ CommField.zero ∧
    applyTensor (embedMat M) (sklyaninF1 (KTheta K) (embedK p) (embedK q) (embedK r)) =
      linCombRels (embedMat C).m00 (embedMat C).m01 (embedMat C).m02 (embedK p') (embedK q') (embedK r') ∧
    applyTensor (embedMat M) (sklyaninF2 (KTheta K) (embedK p) (embedK q) (embedK r)) =
      linCombRels (embedMat C).m10 (embedMat C).m11 (embedMat C).m12 (embedK p') (embedK q') (embedK r') ∧
    applyTensor (embedMat M) (sklyaninF3 (KTheta K) (embedK p) (embedK q) (embedK r)) =
      linCombRels (embedMat C).m20 (embedMat C).m21 (embedMat C).m22 (embedK p') (embedK q') (embedK r') := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  have hsk1 : sklyaninF1 (KTheta K) (embedK p) (embedK q) (embedK r) = embedMat (sklyaninF1 K p q r) := by
    ext <;> rfl
  have hsk2 : sklyaninF2 (KTheta K) (embedK p) (embedK q) (embedK r) = embedMat (sklyaninF2 K p q r) := by
    ext <;> rfl
  have hsk3 : sklyaninF3 (KTheta K) (embedK p) (embedK q) (embedK r) = embedMat (sklyaninF3 K p q r) := by
    ext <;> rfl
  have happ : ∀ (A B : Mat3 K), applyTensor (embedMat A) (embedMat B) = embedMat (applyTensor A B) := by
    intro A B
    ext <;> dsimp [applyTensor, matMul3, matTranspose3, embedMat] <;>
      simp only [embedK_mul hne3 hnc, embedK_add hne3 hnc]
  have hlin : ∀ (c1 c2 c3 : K),
      linCombRels (embedK c1) (embedK c2) (embedK c3) (embedK p') (embedK q') (embedK r') =
      embedMat (linCombRels c1 c2 c3 p' q' r') := by
    intro c1 c2 c3
    ext <;> dsimp [linCombRels, relMatAdd, relMatScale, matScale3, embedMat, sklyaninF1, sklyaninF2, sklyaninF3] <;>
      simp only [embedK_zero hne3 hnc, embedK_mul hne3 hnc, embedK_add hne3 hnc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [det3_embedMat]; intro h0; exact dM (congrArg KTheta.re h0)
  · rw [det3_embedMat]; intro h0; exact dC (congrArg KTheta.re h0)
  · rw [hsk1, happ, e1]; exact (hlin C.m00 C.m01 C.m02).symm
  · rw [hsk2, happ, e2]; exact (hlin C.m10 C.m11 C.m12).symm
  · rw [hsk3, happ, e3]; exact (hlin C.m20 C.m21 C.m22).symm

theorem gradedIso_embed {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K)
    {p q r p' q' r' : K} (h : GradedIso K p q r p' q' r') :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    GradedIso (KTheta K) (embedK p) (embedK q) (embedK r) (embedK p') (embedK q') (embedK r') := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  rcases h with ⟨M, C, dM, dC, e1, e2, e3⟩
  rcases gradedIso_embed_witness hne3 hnc M C dM dC e1 e2 e3 with ⟨hMK, hCK, ee1, ee2, ee3⟩
  exact ⟨embedMat M, embedMat C, hMK, hCK, ee1, ee2, ee3⟩

def IsHesseFlex {K : Type} [CommField K] (v : K × K × K) : Prop :=
  (v.1 ≠ CommField.zero ∨ v.2.1 ≠ CommField.zero ∨ v.2.2 ≠ CommField.zero) ∧
  CommField.add (CommField.add (CommField.mul v.1 (CommField.mul v.1 v.1))
                               (CommField.mul v.2.1 (CommField.mul v.2.1 v.2.1)))
                (CommField.mul v.2.2 (CommField.mul v.2.2 v.2.2)) = CommField.zero ∧
  CommField.mul v.1 (CommField.mul v.2.1 v.2.2) = CommField.zero

def PreservesNineFlexes {K : Type} [CommField K] (M : Mat3 K) : Prop :=
  ∀ v0 v1 v2 : K, IsHesseFlex (v0, v1, v2) → IsHesseFlex (matVec3 M v0 v1 v2)

def permId {K : Type} [CommField K] : Mat3 K := matId3
def perm12 {K : Type} [CommField K] : Mat3 K := matSwapXY
def perm23 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.one, CommField.zero, CommField.zero,
   CommField.zero, CommField.zero, CommField.one,
   CommField.zero, CommField.one, CommField.zero⟩
def perm13 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.zero, CommField.one,
   CommField.zero, CommField.one, CommField.zero,
   CommField.one, CommField.zero, CommField.zero⟩
def perm123 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.zero, CommField.one,
   CommField.one, CommField.zero, CommField.zero,
   CommField.zero, CommField.one, CommField.zero⟩
def perm132 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.one, CommField.zero,
   CommField.zero, CommField.zero, CommField.one,
   CommField.one, CommField.zero, CommField.zero⟩

def IsPermMat3 {K : Type} [CommField K] (P : Mat3 K) : Prop :=
  P = permId ∨ P = perm12 ∨ P = perm23 ∨ P = perm13 ∨ P = perm123 ∨ P = perm132

theorem permMat3_det_ne_zero {K : Type} [CommField K] {P : Mat3 K} (hP : IsPermMat3 P) :
    det3 P ≠ CommField.zero := by
  have hneg : CommField.neg (CommField.one : K) ≠ CommField.zero := by
    intro h0
    have h1 := congrArg CommField.neg h0
    rw [CommField.neg_neg, CommField.neg_zero] at h1
    exact CommField.zero_ne_one h1.symm
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp [permId]; rw [det3_matId3]; exact CommField.zero_ne_one.symm
  · dsimp [perm12]; rw [det3_matSwapXY]; exact hneg
  · have hd : det3 (perm23 : Mat3 K) = CommField.neg CommField.one := by
      let env : Nat → K := fun _ => CommField.zero
      simpa [det3, perm23, env, PolyRefl.eval, CommField.ofInt, CommField.ofNat, CommField.zero_add] using
        PolyRefl.eq_of_norm_eq env
          (e1 := .add (.sub (.mul (.const 1) (.sub (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const 1))))
                             (.mul (.const 0) (.sub (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const 0)))))
                       (.mul (.const 0) (.sub (.mul (.const 0) (.const 1)) (.mul (.const 0) (.const 0)))))
          (e2 := .neg (.const 1)) rfl
    rw [hd]; exact hneg
  · have hd : det3 (perm13 : Mat3 K) = CommField.neg CommField.one := by
      let env : Nat → K := fun _ => CommField.zero
      simpa [det3, perm13, env, PolyRefl.eval, CommField.ofInt, CommField.ofNat, CommField.zero_add] using
        PolyRefl.eq_of_norm_eq env
          (e1 := .add (.sub (.mul (.const 0) (.sub (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 0))))
                             (.mul (.const 0) (.sub (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 1)))))
                       (.mul (.const 1) (.sub (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const 1)))))
          (e2 := .neg (.const 1)) rfl
    rw [hd]; exact hneg
  · have hd : det3 (perm123 : Mat3 K) = CommField.one := by
      let env : Nat → K := fun _ => CommField.zero
      simpa [det3, perm123, env, PolyRefl.eval, CommField.ofInt, CommField.ofNat, CommField.zero_add] using
        PolyRefl.eq_of_norm_eq env
          (e1 := .add (.sub (.mul (.const 0) (.sub (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 1))))
                             (.mul (.const 0) (.sub (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 0)))))
                       (.mul (.const 1) (.sub (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0)))))
          (e2 := .const 1) rfl
    rw [hd]; exact CommField.zero_ne_one.symm
  · have hd : det3 (perm132 : Mat3 K) = CommField.one := by
      let env : Nat → K := fun _ => CommField.zero
      simpa [det3, perm132, env, PolyRefl.eval, CommField.ofInt, CommField.ofNat, CommField.zero_add] using
        PolyRefl.eq_of_norm_eq env
          (e1 := .add (.sub (.mul (.const 0) (.sub (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const 0))))
                             (.mul (.const 1) (.sub (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const 1)))))
                       (.mul (.const 0) (.sub (.mul (.const 0) (.const 1)) (.mul (.const 0) (.const 0)))))
          (e2 := .const 1) rfl
    rw [hd]; exact CommField.zero_ne_one.symm

theorem permMat3_inv {K : Type} [CommField K] {P : Mat3 K} (hP : IsPermMat3 P) :
    ∃ Q : Mat3 K, IsPermMat3 Q ∧ matMul3 Q P = matId3 ∧ matMul3 P Q = matId3 := by
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨permId, Or.inl rfl, ?_, ?_⟩ <;>
    · ext <;> dsimp [matMul3, permId, matId3] <;> simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
  · refine ⟨perm12, Or.inr (Or.inl rfl), ?_, ?_⟩ <;>
    · ext <;> dsimp [matMul3, perm12, matSwapXY, matId3] <;> simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
  · refine ⟨perm23, Or.inr (Or.inr (Or.inl rfl)), ?_, ?_⟩ <;>
    · ext <;> dsimp [matMul3, perm23, matId3] <;> simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
  · refine ⟨perm13, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_⟩ <;>
    · ext <;> dsimp [matMul3, perm13, matId3] <;> simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
  · refine ⟨perm132, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), ?_, ?_⟩ <;>
    · ext <;> dsimp [matMul3, perm123, perm132, matId3] <;> simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
  · refine ⟨perm123, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_, ?_⟩ <;>
    · ext <;> dsimp [matMul3, perm123, perm132, matId3] <;> simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]

theorem permMat3_preservesNineFlexes {K : Type} [CommField K] {P : Mat3 K} (hP : IsPermMat3 P) :
    PreservesNineFlexes P := by
  intro v0 v1 v2 ⟨hne, hsum, hprod⟩
  dsimp at hne hsum hprod
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · dsimp [matVec3, permId, perm12, perm23, perm13, perm123, perm132, matId3, matSwapXY]
    simp only [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rcases hne with h | h | h <;> simp [h]
    · dsimp
      rw [← hsum]; try ac_rfl
    · dsimp
      rw [← hprod]; try ac_rfl

theorem matVec3_mul {K : Type} [CommField K] (A B : Mat3 K) (v0 v1 v2 : K) :
    matVec3 (matMul3 A B) v0 v1 v2 =
    let w := matVec3 B v0 v1 v2
    matVec3 A w.1 w.2.1 w.2.2 := by
  dsimp [matVec3, matMul3]
  congr 1
  · simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_assoc]; ac_rfl
  · congr 1 <;> (simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_assoc]; ac_rfl)

theorem matVec3_scale {K : Type} [CommField K] (s : K) (M : Mat3 K) (v0 v1 v2 : K) :
    matVec3 (matScale3 s M) v0 v1 v2 =
    let w := matVec3 M v0 v1 v2
    (CommField.mul s w.1, CommField.mul s w.2.1, CommField.mul s w.2.2) := by
  dsimp [matVec3, matScale3]
  simp only [CommField.left_distrib, CommField.mul_assoc]

theorem matVec3_eq_zero_of_det_ne_zero {K : Type} [CommField K] (M : Mat3 K) (hdet : det3 M ≠ CommField.zero)
    {v0 v1 v2 : K} (hz : matVec3 M v0 v1 v2 = (CommField.zero, CommField.zero, CommField.zero)) :
    v0 = CommField.zero ∧ v1 = CommField.zero ∧ v2 = CommField.zero := by
  have hadj := matMul3_adj3 M
  have hmv : matVec3 (matMul3 (adj3 M) M) v0 v1 v2 = (CommField.zero, CommField.zero, CommField.zero) := by
    rw [matVec3_mul, hz]
    dsimp [matVec3]
    simp [CommField.mul_zero, CommField.zero_add]
  rw [hadj] at hmv
  dsimp [matVec3, matScale3, matId3] at hmv
  simp only [CommField.mul_one, CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at hmv
  have h0 := congrArg Prod.fst hmv
  have h1 := congrArg (fun p => p.2.1) hmv
  have h2 := congrArg (fun p => p.2.2) hmv
  exact ⟨(CommField.mul_eq_zero h0).resolve_left hdet,
         (CommField.mul_eq_zero h1).resolve_left hdet,
         (CommField.mul_eq_zero h2).resolve_left hdet⟩

theorem rational_flex_classify {K : Type} [CommField K] (hnc : NoCubeRoot1 K)
    {w0 w1 w2 : K} (hf : IsHesseFlex (w0, w1, w2)) :
    (w0 = CommField.zero ∧ w1 ≠ CommField.zero ∧ w2 = CommField.neg w1) ∨
    (w1 = CommField.zero ∧ w0 ≠ CommField.zero ∧ w2 = CommField.neg w0) ∨
    (w2 = CommField.zero ∧ w0 ≠ CommField.zero ∧ w1 = CommField.neg w0) := by
  rcases hf with ⟨hne, hsum, hprod⟩
  have hneg_cube : ∀ a : K, CommField.neg (CommField.mul a (CommField.mul a a)) =
      CommField.mul (CommField.neg a) (CommField.mul (CommField.neg a) (CommField.neg a)) := by
    intro a
    let env : Nat → K := fun _ => a
    exact PolyRefl.eq_of_norm_eq env
      (e1 := .neg (.mul (.var 0) (.mul (.var 0) (.var 0))))
      (e2 := .mul (.neg (.var 0)) (.mul (.neg (.var 0)) (.neg (.var 0)))) rfl
  cases CommField.mul_eq_zero hprod with
  | inl hx =>
    left
    rw [hx, CommField.zero_mul, CommField.zero_add] at hsum
    have hc : CommField.mul w2 (CommField.mul w2 w2) = CommField.mul (CommField.neg w1) (CommField.mul (CommField.neg w1) (CommField.neg w1)) := by
      rw [← hneg_cube]
      exact (CommField.neg_eq_of_add_eq_zero hsum).symm
    have heq := cube_eq_cube_of_noCubeRoot1 hnc hc
    have hw1 : w1 ≠ CommField.zero := by
      intro h1
      rw [h1, CommField.neg_zero] at heq
      rcases hne with h | h | h
      · exact h hx
      · exact h h1
      · exact h heq
    exact ⟨hx, hw1, heq⟩
  | inr hyz =>
    cases CommField.mul_eq_zero hyz with
    | inl hy =>
      right; left
      rw [hy, CommField.zero_mul, CommField.add_zero] at hsum
      have hc : CommField.mul w2 (CommField.mul w2 w2) = CommField.mul (CommField.neg w0) (CommField.mul (CommField.neg w0) (CommField.neg w0)) := by
        rw [← hneg_cube]
        exact (CommField.neg_eq_of_add_eq_zero hsum).symm
      have heq := cube_eq_cube_of_noCubeRoot1 hnc hc
      have hw0 : w0 ≠ CommField.zero := by
        intro h0
        rw [h0, CommField.neg_zero] at heq
        rcases hne with h | h | h
        · exact h h0
        · exact h hy
        · exact h heq
      exact ⟨hy, hw0, heq⟩
    | inr hz =>
      right; right
      rw [hz, CommField.zero_mul, CommField.add_zero] at hsum
      have hc : CommField.mul w1 (CommField.mul w1 w1) = CommField.mul (CommField.neg w0) (CommField.mul (CommField.neg w0) (CommField.neg w0)) := by
        rw [← hneg_cube]
        exact (CommField.neg_eq_of_add_eq_zero hsum).symm
      have heq := cube_eq_cube_of_noCubeRoot1 hnc hc
      have hw0 : w0 ≠ CommField.zero := by
        intro h0
        rw [h0, CommField.neg_zero] at heq
        rcases hne with h | h | h
        · exact h h0
        · exact h heq
        · exact h hz
      exact ⟨hz, hw0, heq⟩

theorem hessian_rational_is_S3 {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K)
    (M : Mat3 K) (hdet : det3 M ≠ CommField.zero)
    (hpres : letI : CommField (KTheta K) := KTheta.mkField hne3 hnc; PreservesNineFlexes (embedMat M)) :
    ∃ c : K, c ≠ CommField.zero ∧ ∃ P : Mat3 K, IsPermMat3 P ∧ M = matScale3 c P := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  have hf1 : IsHesseFlex (CommField.zero, CommField.one, CommField.neg (CommField.one : K)) := by
    refine ⟨Or.inr (Or.inl CommField.zero_ne_one.symm), ?_, ?_⟩
    · let env : Nat → K := fun _ => CommField.zero
      simpa [env, PolyRefl.eval, CommField.ofInt, CommField.ofNat, CommField.zero_add] using
        PolyRefl.eq_of_norm_eq env
          (e1 := .add (.add (.mul (.const 0) (.mul (.const 0) (.const 0))) (.mul (.const 1) (.mul (.const 1) (.const 1))))
                       (.mul (.neg (.const 1)) (.mul (.neg (.const 1)) (.neg (.const 1)))))
          (e2 := .const 0) rfl
    · simp
  have hf2 : IsHesseFlex (CommField.one, CommField.zero, CommField.neg (CommField.one : K)) := by
    refine ⟨Or.inl CommField.zero_ne_one.symm, ?_, ?_⟩
    · let env : Nat → K := fun _ => CommField.zero
      simpa [env, PolyRefl.eval, CommField.ofInt, CommField.ofNat, CommField.zero_add] using
        PolyRefl.eq_of_norm_eq env
          (e1 := .add (.add (.mul (.const 1) (.mul (.const 1) (.const 1))) (.mul (.const 0) (.mul (.const 0) (.const 0))))
                       (.mul (.neg (.const 1)) (.mul (.neg (.const 1)) (.neg (.const 1)))))
          (e2 := .const 0) rfl
    · simp
  have hf3 : IsHesseFlex (CommField.one, CommField.neg (CommField.one : K), CommField.zero) := by
    refine ⟨Or.inl CommField.zero_ne_one.symm, ?_, ?_⟩
    · let env : Nat → K := fun _ => CommField.zero
      simpa [env, PolyRefl.eval, CommField.ofInt, CommField.ofNat, CommField.zero_add] using
        PolyRefl.eq_of_norm_eq env
          (e1 := .add (.add (.mul (.const 1) (.mul (.const 1) (.const 1))) (.mul (.neg (.const 1)) (.mul (.neg (.const 1)) (.neg (.const 1)))))
                       (.mul (.const 0) (.mul (.const 0) (.const 0))))
          (e2 := .const 0) rfl
    · simp
  have liftFlex : ∀ v0 v1 v2 : K, IsHesseFlex (v0, v1, v2) →
      IsHesseFlex (embedK v0, embedK v1, embedK v2) := by
    intro v0 v1 v2 ⟨hn, hs, hp⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases hn with h | h | h
      · exact Or.inl (fun h0 => h (congrArg KTheta.re h0))
      · exact Or.inr (Or.inl (fun h0 => h (congrArg KTheta.re h0)))
      · exact Or.inr (Or.inr (fun h0 => h (congrArg KTheta.re h0)))
    · rw [← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc,
          ← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc, ← embedK_add hne3 hnc, ← embedK_add hne3 hnc, hs]; rfl
    · rw [← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc, hp]; rfl
  have downFlex : ∀ v0 v1 v2 : K,
      IsHesseFlex (matVec3 (embedMat M) (embedK v0) (embedK v1) (embedK v2)) →
      IsHesseFlex (matVec3 M v0 v1 v2) := by
    intro v0 v1 v2 hf
    have hvec : matVec3 (embedMat M) (embedK v0) (embedK v1) (embedK v2) =
        (embedK (matVec3 M v0 v1 v2).1, embedK (matVec3 M v0 v1 v2).2.1, embedK (matVec3 M v0 v1 v2).2.2) := by
      dsimp [matVec3, embedMat]
      simp only [embedK_mul hne3 hnc, embedK_add hne3 hnc]
    rw [hvec] at hf
    rcases hf with ⟨hn, hs, hp⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases hn with h | h | h
      · exact Or.inl (fun h0 => h (by rw [h0]; rfl))
      · exact Or.inr (Or.inl (fun h0 => h (by rw [h0]; rfl)))
      · exact Or.inr (Or.inr (fun h0 => h (by rw [h0]; rfl)))
    · rw [← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc,
          ← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc, ← embedK_add hne3 hnc, ← embedK_add hne3 hnc] at hs
      exact congrArg KTheta.re hs
    · rw [← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc] at hp
      exact congrArg KTheta.re hp
  have hw1 := rational_flex_classify hnc (downFlex _ _ _ (hpres _ _ _ (liftFlex _ _ _ hf1)))
  have hw2 := rational_flex_classify hnc (downFlex _ _ _ (hpres _ _ _ (liftFlex _ _ _ hf2)))
  have hw3 := rational_flex_classify hnc (downFlex _ _ _ (hpres _ _ _ (liftFlex _ _ _ hf3)))
  -- Helper: given a permutation P that aligns the three rays, reduce M' = P * M to scalar I.
  have align_to_scalar : ∀ P : Mat3 K, IsPermMat3 P →
      let M' := matMul3 P M
      ((matVec3 M' CommField.zero CommField.one (CommField.neg CommField.one)).1 = CommField.zero ∧
       (matVec3 M' CommField.zero CommField.one (CommField.neg CommField.one)).2.1 ≠ CommField.zero ∧
       (matVec3 M' CommField.zero CommField.one (CommField.neg CommField.one)).2.2 =
         CommField.neg (matVec3 M' CommField.zero CommField.one (CommField.neg CommField.one)).2.1) →
      ((matVec3 M' CommField.one CommField.zero (CommField.neg CommField.one)).2.1 = CommField.zero ∧
       (matVec3 M' CommField.one CommField.zero (CommField.neg CommField.one)).1 ≠ CommField.zero ∧
       (matVec3 M' CommField.one CommField.zero (CommField.neg CommField.one)).2.2 =
         CommField.neg (matVec3 M' CommField.one CommField.zero (CommField.neg CommField.one)).1) →
      ((matVec3 M' CommField.one (CommField.neg CommField.one) CommField.zero).2.2 = CommField.zero ∧
       (matVec3 M' CommField.one (CommField.neg CommField.one) CommField.zero).1 ≠ CommField.zero ∧
       (matVec3 M' CommField.one (CommField.neg CommField.one) CommField.zero).2.1 =
         CommField.neg (matVec3 M' CommField.one (CommField.neg CommField.one) CommField.zero).1) →
      ∃ c : K, c ≠ CommField.zero ∧ ∃ Q : Mat3 K, IsPermMat3 Q ∧ M = matScale3 c Q := by
    intro P hP M' ⟨a0, ha, a2⟩ ⟨b1, hb, b2⟩ ⟨c2, hc, c1⟩
    let α := (matVec3 M' CommField.zero CommField.one (CommField.neg CommField.one)).2.1
    let β := (matVec3 M' CommField.one CommField.zero (CommField.neg CommField.one)).1
    let γ := (matVec3 M' CommField.one (CommField.neg CommField.one) CommField.zero).1
    have hsum_vec : ∀ i j k : K,
        (matVec3 M' CommField.zero CommField.one (CommField.neg CommField.one)).1 = CommField.zero →
        True := fun _ _ _ _ => trivial
    -- Notice f1 + f3 = f2: (0,1,-1) + (1,-1,0) = (1,0,-1)!
    have hlin : CommField.add (matVec3 M' CommField.zero CommField.one (CommField.neg CommField.one)).1
                              (matVec3 M' CommField.one (CommField.neg CommField.one) CommField.zero).1 =
                (matVec3 M' CommField.one CommField.zero (CommField.neg CommField.one)).1 ∧
                CommField.add (matVec3 M' CommField.zero CommField.one (CommField.neg CommField.one)).2.1
                              (matVec3 M' CommField.one (CommField.neg CommField.one) CommField.zero).2.1 =
                (matVec3 M' CommField.one CommField.zero (CommField.neg CommField.one)).2.1 ∧
                CommField.add (matVec3 M' CommField.zero CommField.one (CommField.neg CommField.one)).2.2
                              (matVec3 M' CommField.one (CommField.neg CommField.one) CommField.zero).2.2 =
                (matVec3 M' CommField.one CommField.zero (CommField.neg CommField.one)).2.2 := by
      dsimp [matVec3]
      simp only [CommField.mul_zero, CommField.mul_one, CommField.zero_add, CommField.add_zero, CommField.mul_neg]
      refine ⟨?_, ?_, ?_⟩ <;>
      · let env : Nat → K := fun i => match i with
          | 0 => M'.m00 | 1 => M'.m01 | 2 => M'.m02
          | 3 => M'.m10 | 4 => M'.m11 | 5 => M'.m12
          | 6 => M'.m20 | 7 => M'.m21 | _ => M'.m22
        first
        | exact PolyRefl.eq_of_norm_eq env
            (e1 := .add (.add (.var 1) (.neg (.var 2))) (.add (.var 0) (.neg (.var 1))))
            (e2 := .add (.var 0) (.neg (.var 2))) rfl
        | exact PolyRefl.eq_of_norm_eq env
            (e1 := .add (.add (.var 4) (.neg (.var 5))) (.add (.var 3) (.neg (.var 4))))
            (e2 := .add (.var 3) (.neg (.var 5))) rfl
        | exact PolyRefl.eq_of_norm_eq env
            (e1 := .add (.add (.var 7) (.neg (.var 8))) (.add (.var 6) (.neg (.var 7))))
            (e2 := .add (.var 6) (.neg (.var 8))) rfl
    rcases hlin with ⟨hl0, hl1, hl2⟩
    rw [a0, CommField.zero_add] at hl0
    rw [c1, b1] at hl1
    rw [a2, c2, CommField.add_zero, b2] at hl2
    have hγβ : γ = β := hl0
    have hαγ : α = γ := by
      have h := CommField.neg_eq_of_add_eq_zero hl1
      have h' := congrArg CommField.neg h
      rw [CommField.neg_neg, CommField.neg_neg] at h'
      exact h'
    have hαβ : α = β := by rw [hαγ, hγβ]
    let M'' := matScale3 (CommField.inv α) M'
    have hM''1 : matVec3 M'' CommField.zero CommField.one (CommField.neg CommField.one) =
        (CommField.zero, CommField.one, CommField.neg CommField.one) := by
      rw [matVec3_scale]
      dsimp
      rw [a0, a2, CommField.mul_zero, CommField.inv_mul ha, CommField.mul_neg, CommField.inv_mul ha]
    have hM''2 : matVec3 M'' CommField.one CommField.zero (CommField.neg CommField.one) =
        (CommField.one, CommField.zero, CommField.neg CommField.one) := by
      rw [matVec3_scale]
      dsimp
      have hβ : (matVec3 M' CommField.one CommField.zero (CommField.neg CommField.one)).1 = α := hαβ.symm
      rw [b1, b2, hβ, CommField.mul_zero, CommField.inv_mul ha, CommField.mul_neg, CommField.inv_mul ha]
    have hM''3 : matVec3 M'' CommField.one (CommField.neg CommField.one) CommField.zero =
        (CommField.one, CommField.neg CommField.one, CommField.zero) := by
      rw [matVec3_scale]
      dsimp
      have hγ : (matVec3 M' CommField.one (CommField.neg CommField.one) CommField.zero).1 = α := hαγ.symm
      rw [c1, c2, hγ, CommField.mul_zero, CommField.inv_mul ha, CommField.mul_neg, CommField.inv_mul ha]
    -- Parameterize M'' = ⟨u+1, u, u, v, v+1, v, w, w, w+1⟩
    let u := M''.m02
    let v := M''.m12
    let w := M''.m20
    have e01 : M''.m01 = u := by
      have h := congrArg Prod.fst hM''1
      dsimp [matVec3] at h
      have hid : CommField.sub M''.m01 u = CommField.zero := by
        simpa [u, CommField.sub, CommField.zero_mul, CommField.one_mul, CommField.mul_neg, CommField.mul_one, CommField.zero_add] using h
      exact CommField.eq_of_sub_eq_zero hid
    have e00 : M''.m00 = CommField.add u CommField.one := by
      have h := congrArg Prod.fst hM''2
      dsimp [matVec3] at h
      have hid : CommField.sub M''.m00 u = CommField.one := by
        simpa [u, CommField.sub, CommField.mul_one, CommField.mul_zero, CommField.add_zero, CommField.mul_neg] using h
      have := congrArg (fun x => CommField.add u x) hid
      dsimp [CommField.sub] at this
      rw [CommField.add_comm M''.m00 (CommField.neg u), ← CommField.add_assoc, CommField.add_neg, CommField.zero_add] at this
      rw [this, CommField.add_comm]
    have e10 : M''.m10 = v := by
      have h := congrArg (fun p => p.2.1) hM''2
      dsimp [matVec3] at h
      have hid : CommField.sub M''.m10 v = CommField.zero := by
        simpa [v, CommField.sub, CommField.mul_one, CommField.mul_zero, CommField.add_zero, CommField.mul_neg] using h
      exact CommField.eq_of_sub_eq_zero hid
    have e11 : M''.m11 = CommField.add v CommField.one := by
      have h := congrArg (fun p => p.2.1) hM''1
      dsimp [matVec3] at h
      have hid : CommField.sub M''.m11 v = CommField.one := by
        simpa [v, CommField.sub, CommField.mul_zero, CommField.zero_add, CommField.mul_one, CommField.mul_neg] using h
      have := congrArg (fun x => CommField.add v x) hid
      dsimp [CommField.sub] at this
      rw [CommField.add_comm M''.m11 (CommField.neg v), ← CommField.add_assoc, CommField.add_neg, CommField.zero_add] at this
      rw [this, CommField.add_comm]
    have e21 : M''.m21 = w := by
      have h := congrArg (fun p => p.2.2) hM''3
      dsimp [matVec3] at h
      have hid : CommField.sub M''.m20 M''.m21 = CommField.zero := by
        simpa [CommField.sub, CommField.mul_one, CommField.mul_neg, CommField.mul_zero, CommField.add_zero] using h
      exact (CommField.eq_of_sub_eq_zero hid).symm
    have e22 : M''.m22 = CommField.add w CommField.one := by
      have h := congrArg (fun p => p.2.2) hM''2
      dsimp [matVec3] at h
      have hid : CommField.sub w M''.m22 = CommField.neg CommField.one := by
        simpa [w, CommField.sub, CommField.mul_one, CommField.mul_zero, CommField.add_zero, CommField.mul_neg] using h
      have h1 := congrArg (fun x => CommField.add x M''.m22) hid
      dsimp [CommField.sub] at h1
      rw [CommField.add_assoc, CommField.neg_add, CommField.add_zero] at h1
      have h2 := congrArg (fun x => CommField.add CommField.one x) h1
      rw [← CommField.add_assoc, CommField.add_neg, CommField.zero_add, CommField.add_comm CommField.one w] at h2
      exact h2.symm
    -- Now check PreservesNineFlexes (embedMat M'')!
    have hpres'' : PreservesNineFlexes (embedMat M'') := by
      intro x0 x1 x2 hxf
      have hPflex := permMat3_preservesNineFlexes hP
      have h1 := hpres x0 x1 x2 hxf
      have hembP : embedMat (matMul3 P M) = matMul3 (embedMat P) (embedMat M) := by
        ext <;> dsimp [embedMat, matMul3] <;> simp only [embedK_mul hne3 hnc, embedK_add hne3 hnc]
      have h2 : IsHesseFlex (matVec3 (embedMat M') x0 x1 x2) := by
        rw [show M' = matMul3 P M from rfl, hembP, matVec3_mul]
        exact permMat3_preservesNineFlexes (P := embedMat P) (by
          rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (by ext <;> rfl)
          · exact Or.inr (Or.inl (by ext <;> rfl))
          · exact Or.inr (Or.inr (Or.inl (by ext <;> rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> rfl)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext <;> rfl)))))) _ _ _ h1
      have hembS : embedMat M'' = matScale3 (embedK (CommField.inv α)) (embedMat M') := by
        ext <;> dsimp [embedMat, matScale3, M''] <;> exact embedK_mul hne3 hnc _ _
      rw [hembS, matVec3_scale]
      rcases h2 with ⟨hn2, hs2, hp2⟩
      have hinv_ne : embedK (CommField.inv α) ≠ (CommField.zero : KTheta K) :=
        fun h0 => CommField.inv_ne_zero ha (congrArg KTheta.re h0)
      let s := embedK (CommField.inv α)
      let wt := matVec3 (embedMat M') x0 x1 x2
      refine ⟨?_, ?_, ?_⟩
      · rcases hn2 with h | h | h
        · exact Or.inl (CommField.mul_ne_zero hinv_ne h)
        · exact Or.inr (Or.inl (CommField.mul_ne_zero hinv_ne h))
        · exact Or.inr (Or.inr (CommField.mul_ne_zero hinv_ne h))
      · have hs3 : CommField.add (CommField.add (CommField.mul (CommField.mul s wt.1) (CommField.mul (CommField.mul s wt.1) (CommField.mul s wt.1)))
                                               (CommField.mul (CommField.mul s wt.2.1) (CommField.mul (CommField.mul s wt.2.1) (CommField.mul s wt.2.1))))
                                 (CommField.mul (CommField.mul s wt.2.2) (CommField.mul (CommField.mul s wt.2.2) (CommField.mul s wt.2.2))) =
            CommField.mul (CommField.mul s (CommField.mul s s))
              (CommField.add (CommField.add (CommField.mul wt.1 (CommField.mul wt.1 wt.1)) (CommField.mul wt.2.1 (CommField.mul wt.2.1 wt.2.1)))
                            (CommField.mul wt.2.2 (CommField.mul wt.2.2 wt.2.2))) := by
          simp only [CommField.left_distrib, CommField.mul_assoc]; ac_rfl
        exact hs3.trans (by rw [hs2, CommField.mul_zero])
      · have hp3 : CommField.mul (CommField.mul s wt.1) (CommField.mul (CommField.mul s wt.2.1) (CommField.mul s wt.2.2)) =
            CommField.mul (CommField.mul s (CommField.mul s s)) (CommField.mul wt.1 (CommField.mul wt.2.1 wt.2.2)) := by
          simp only [CommField.mul_assoc]; ac_rfl
        exact hp3.trans (by rw [hp2, CommField.mul_zero])
    -- Test on (0, 1, -θ), (1, 0, -θ), (1, -θ, 0)
    have hq1 : IsHesseFlex (CommField.zero, CommField.one, CommField.neg (KTheta.theta : KTheta K)) := by
      refine ⟨Or.inr (Or.inl CommField.zero_ne_one.symm), ?_, ?_⟩
      · simp only [kt_zero hne3 hnc, kt_one hne3 hnc, kt_ktheta, kt_neg hne3 hnc, kt_mul hne3 hnc, kt_add hne3 hnc]
        congr 1 <;> exact congrArg CommField.ofInt rfl
      · simp
    have hq3 : IsHesseFlex (CommField.one, CommField.zero, CommField.neg (KTheta.theta : KTheta K)) := by
      refine ⟨Or.inl CommField.zero_ne_one.symm, ?_, ?_⟩
      · simp only [kt_zero hne3 hnc, kt_one hne3 hnc, kt_ktheta, kt_neg hne3 hnc, kt_mul hne3 hnc, kt_add hne3 hnc]
        congr 1 <;> exact congrArg CommField.ofInt rfl
      · simp
    have hq5 : IsHesseFlex (CommField.one, CommField.neg (KTheta.theta : KTheta K), CommField.zero) := by
      refine ⟨Or.inl CommField.zero_ne_one.symm, ?_, ?_⟩
      · simp only [kt_zero hne3 hnc, kt_one hne3 hnc, kt_ktheta, kt_neg hne3 hnc, kt_mul hne3 hnc, kt_add hne3 hnc]
        congr 1 <;> exact congrArg CommField.ofInt rfl
      · simp
    have hne_1p : ∀ x : K, (⟨CommField.add x CommField.one, CommField.neg x⟩ : KTheta K) ≠ CommField.zero := by
      intro x h0
      have hre : CommField.add x CommField.one = CommField.zero := congrArg KTheta.re h0
      have him : CommField.neg x = CommField.zero := congrArg KTheta.im h0
      have hx : x = CommField.zero := by
        have := congrArg CommField.neg him
        rw [CommField.neg_neg, CommField.neg_zero] at this; exact this
      rw [hx, CommField.zero_add] at hre
      exact CommField.zero_ne_one hre.symm
    have hne_m1p : ∀ x : K, (⟨x, CommField.neg (CommField.add x CommField.one)⟩ : KTheta K) ≠ CommField.zero := by
      intro x h0
      have hre : x = CommField.zero := congrArg KTheta.re h0
      have him : CommField.neg (CommField.add x CommField.one) = CommField.zero := congrArg KTheta.im h0
      rw [hre, CommField.zero_add] at him
      have := congrArg CommField.neg him
      rw [CommField.neg_neg, CommField.neg_zero] at this
      exact CommField.zero_ne_one this.symm
    have hM''_mat : M'' = ⟨CommField.add u CommField.one, u, u, v, CommField.add v CommField.one, v, w, w, CommField.add w CommField.one⟩ := by
      ext <;> first | rfl | assumption
    have hu : u = CommField.zero := by
      rcases hpres'' _ _ _ hq1 with ⟨_, _, hp⟩
      rw [hM''_mat] at hp
      have hc0 : (matVec3 (embedMat ⟨CommField.add u CommField.one, u, u, v, CommField.add v CommField.one, v, w, w, CommField.add w CommField.one⟩)
            CommField.zero CommField.one (CommField.neg KTheta.theta)).1 = ⟨u, CommField.neg u⟩ := by
        dsimp [matVec3, embedMat]
        change KTheta.add (KTheta.add (KTheta.mul ⟨CommField.add u CommField.one, CommField.zero⟩ ⟨CommField.zero, CommField.zero⟩)
                                      (KTheta.mul ⟨u, CommField.zero⟩ ⟨CommField.one, CommField.zero⟩))
                          (KTheta.mul ⟨u, CommField.zero⟩ (KTheta.neg ⟨CommField.zero, CommField.one⟩)) = ⟨u, CommField.neg u⟩
        dsimp [KTheta.add, KTheta.mul, KTheta.neg, CommField.sub]
        congr 1 <;> simp [CommField.mul_zero, CommField.zero_mul, CommField.mul_one, CommField.zero_add, CommField.add_zero, CommField.mul_neg, CommField.neg_zero]
      have hc1 : (matVec3 (embedMat ⟨CommField.add u CommField.one, u, u, v, CommField.add v CommField.one, v, w, w, CommField.add w CommField.one⟩)
            CommField.zero CommField.one (CommField.neg KTheta.theta)).2.1 = ⟨CommField.add v CommField.one, CommField.neg v⟩ := by
        dsimp [matVec3, embedMat]
        change KTheta.add (KTheta.add (KTheta.mul ⟨v, CommField.zero⟩ ⟨CommField.zero, CommField.zero⟩)
                                      (KTheta.mul ⟨CommField.add v CommField.one, CommField.zero⟩ ⟨CommField.one, CommField.zero⟩))
                          (KTheta.mul ⟨v, CommField.zero⟩ (KTheta.neg ⟨CommField.zero, CommField.one⟩)) = ⟨CommField.add v CommField.one, CommField.neg v⟩
        dsimp [KTheta.add, KTheta.mul, KTheta.neg, CommField.sub]
        congr 1 <;> simp [CommField.mul_zero, CommField.zero_mul, CommField.mul_one, CommField.zero_add, CommField.add_zero, CommField.mul_neg, CommField.neg_zero]
      have hc2 : (matVec3 (embedMat ⟨CommField.add u CommField.one, u, u, v, CommField.add v CommField.one, v, w, w, CommField.add w CommField.one⟩)
            CommField.zero CommField.one (CommField.neg KTheta.theta)).2.2 = ⟨w, CommField.neg (CommField.add w CommField.one)⟩ := by
        dsimp [matVec3, embedMat]
        change KTheta.add (KTheta.add (KTheta.mul ⟨w, CommField.zero⟩ ⟨CommField.zero, CommField.zero⟩)
                                      (KTheta.mul ⟨w, CommField.zero⟩ ⟨CommField.one, CommField.zero⟩))
                          (KTheta.mul ⟨CommField.add w CommField.one, CommField.zero⟩ (KTheta.neg ⟨CommField.zero, CommField.one⟩)) =
               ⟨w, CommField.neg (CommField.add w CommField.one)⟩
        dsimp [KTheta.add, KTheta.mul, KTheta.neg, CommField.sub]
        congr 1 <;> simp [CommField.mul_zero, CommField.zero_mul, CommField.mul_one, CommField.zero_add, CommField.add_zero, CommField.mul_neg, CommField.neg_zero]
      rw [hc0, hc1, hc2] at hp
      rcases CommField.mul_eq_zero hp with h0 | h12
      · exact congrArg KTheta.re h0
      · rcases CommField.mul_eq_zero h12 with h1 | h2
        · exact absurd h1 (hne_1p v)
        · exact absurd h2 (hne_m1p w)
    have hv : v = CommField.zero := by
      rcases hpres'' _ _ _ hq3 with ⟨_, _, hp⟩
      rw [hM''_mat] at hp
      have hc0 : (matVec3 (embedMat ⟨CommField.add u CommField.one, u, u, v, CommField.add v CommField.one, v, w, w, CommField.add w CommField.one⟩)
            CommField.one CommField.zero (CommField.neg KTheta.theta)).1 = ⟨CommField.add u CommField.one, CommField.neg u⟩ := by
        dsimp [matVec3, embedMat]
        change KTheta.add (KTheta.add (KTheta.mul ⟨CommField.add u CommField.one, CommField.zero⟩ ⟨CommField.one, CommField.zero⟩)
                                      (KTheta.mul ⟨u, CommField.zero⟩ ⟨CommField.zero, CommField.zero⟩))
                          (KTheta.mul ⟨u, CommField.zero⟩ (KTheta.neg ⟨CommField.zero, CommField.one⟩)) = ⟨CommField.add u CommField.one, CommField.neg u⟩
        dsimp [KTheta.add, KTheta.mul, KTheta.neg, CommField.sub]
        congr 1 <;> simp [CommField.mul_zero, CommField.zero_mul, CommField.mul_one, CommField.zero_add, CommField.add_zero, CommField.mul_neg, CommField.neg_zero]
      have hc1 : (matVec3 (embedMat ⟨CommField.add u CommField.one, u, u, v, CommField.add v CommField.one, v, w, w, CommField.add w CommField.one⟩)
            CommField.one CommField.zero (CommField.neg KTheta.theta)).2.1 = ⟨v, CommField.neg v⟩ := by
        dsimp [matVec3, embedMat]
        change KTheta.add (KTheta.add (KTheta.mul ⟨v, CommField.zero⟩ ⟨CommField.one, CommField.zero⟩)
                                      (KTheta.mul ⟨CommField.add v CommField.one, CommField.zero⟩ ⟨CommField.zero, CommField.zero⟩))
                          (KTheta.mul ⟨v, CommField.zero⟩ (KTheta.neg ⟨CommField.zero, CommField.one⟩)) = ⟨v, CommField.neg v⟩
        dsimp [KTheta.add, KTheta.mul, KTheta.neg, CommField.sub]
        congr 1 <;> simp [CommField.mul_zero, CommField.zero_mul, CommField.mul_one, CommField.zero_add, CommField.add_zero, CommField.mul_neg, CommField.neg_zero]
      have hc2 : (matVec3 (embedMat ⟨CommField.add u CommField.one, u, u, v, CommField.add v CommField.one, v, w, w, CommField.add w CommField.one⟩)
            CommField.one CommField.zero (CommField.neg KTheta.theta)).2.2 = ⟨w, CommField.neg (CommField.add w CommField.one)⟩ := by
        dsimp [matVec3, embedMat]
        change KTheta.add (KTheta.add (KTheta.mul ⟨w, CommField.zero⟩ ⟨CommField.one, CommField.zero⟩)
                                      (KTheta.mul ⟨w, CommField.zero⟩ ⟨CommField.zero, CommField.zero⟩))
                          (KTheta.mul ⟨CommField.add w CommField.one, CommField.zero⟩ (KTheta.neg ⟨CommField.zero, CommField.one⟩)) =
               ⟨w, CommField.neg (CommField.add w CommField.one)⟩
        dsimp [KTheta.add, KTheta.mul, KTheta.neg, CommField.sub]
        congr 1 <;> simp [CommField.mul_zero, CommField.zero_mul, CommField.mul_one, CommField.zero_add, CommField.add_zero, CommField.mul_neg, CommField.neg_zero]
      rw [hc0, hc1, hc2] at hp
      rcases CommField.mul_eq_zero hp with h0 | h12
      · exact absurd h0 (hne_1p u)
      · rcases CommField.mul_eq_zero h12 with h1 | h2
        · exact congrArg KTheta.re h1
        · exact absurd h2 (hne_m1p w)
    have hw : w = CommField.zero := by
      rcases hpres'' _ _ _ hq5 with ⟨_, _, hp⟩
      rw [hM''_mat] at hp
      have hc0 : (matVec3 (embedMat ⟨CommField.add u CommField.one, u, u, v, CommField.add v CommField.one, v, w, w, CommField.add w CommField.one⟩)
            CommField.one (CommField.neg KTheta.theta) CommField.zero).1 = ⟨CommField.add u CommField.one, CommField.neg u⟩ := by
        dsimp [matVec3, embedMat]
        change KTheta.add (KTheta.add (KTheta.mul ⟨CommField.add u CommField.one, CommField.zero⟩ ⟨CommField.one, CommField.zero⟩)
                                      (KTheta.mul ⟨u, CommField.zero⟩ (KTheta.neg ⟨CommField.zero, CommField.one⟩)))
                          (KTheta.mul ⟨u, CommField.zero⟩ ⟨CommField.zero, CommField.zero⟩) = ⟨CommField.add u CommField.one, CommField.neg u⟩
        dsimp [KTheta.add, KTheta.mul, KTheta.neg, CommField.sub]
        congr 1 <;> simp [CommField.mul_zero, CommField.zero_mul, CommField.mul_one, CommField.zero_add, CommField.add_zero, CommField.mul_neg, CommField.neg_zero]
      have hc1 : (matVec3 (embedMat ⟨CommField.add u CommField.one, u, u, v, CommField.add v CommField.one, v, w, w, CommField.add w CommField.one⟩)
            CommField.one (CommField.neg KTheta.theta) CommField.zero).2.1 = ⟨v, CommField.neg (CommField.add v CommField.one)⟩ := by
        dsimp [matVec3, embedMat]
        change KTheta.add (KTheta.add (KTheta.mul ⟨v, CommField.zero⟩ ⟨CommField.one, CommField.zero⟩)
                                      (KTheta.mul ⟨CommField.add v CommField.one, CommField.zero⟩ (KTheta.neg ⟨CommField.zero, CommField.one⟩)))
                          (KTheta.mul ⟨v, CommField.zero⟩ ⟨CommField.zero, CommField.zero⟩) = ⟨v, CommField.neg (CommField.add v CommField.one)⟩
        dsimp [KTheta.add, KTheta.mul, KTheta.neg, CommField.sub]
        congr 1 <;> simp [CommField.mul_zero, CommField.zero_mul, CommField.mul_one, CommField.zero_add, CommField.add_zero, CommField.mul_neg, CommField.neg_zero]
      have hc2 : (matVec3 (embedMat ⟨CommField.add u CommField.one, u, u, v, CommField.add v CommField.one, v, w, w, CommField.add w CommField.one⟩)
            CommField.one (CommField.neg KTheta.theta) CommField.zero).2.2 = ⟨w, CommField.neg w⟩ := by
        dsimp [matVec3, embedMat]
        change KTheta.add (KTheta.add (KTheta.mul ⟨w, CommField.zero⟩ ⟨CommField.one, CommField.zero⟩)
                                      (KTheta.mul ⟨w, CommField.zero⟩ (KTheta.neg ⟨CommField.zero, CommField.one⟩)))
                          (KTheta.mul ⟨CommField.add w CommField.one, CommField.zero⟩ ⟨CommField.zero, CommField.zero⟩) = ⟨w, CommField.neg w⟩
        dsimp [KTheta.add, KTheta.mul, KTheta.neg, CommField.sub]
        congr 1 <;> simp [CommField.mul_zero, CommField.zero_mul, CommField.mul_one, CommField.zero_add, CommField.add_zero, CommField.mul_neg, CommField.neg_zero]
      rw [hc0, hc1, hc2] at hp
      rcases CommField.mul_eq_zero hp with h0 | h12
      · exact absurd h0 (hne_1p u)
      · rcases CommField.mul_eq_zero h12 with h1 | h2
        · exact absurd h1 (hne_m1p v)
        · exact congrArg KTheta.re h2
    have hM''_id : M'' = matId3 := by
      rw [hM''_mat, hu, hv, hw]
      ext <;> simp [matId3, CommField.zero_add]
    have hM'_sc : M' = matScale3 α matId3 := by
      have hs : matScale3 α M'' = M' := by
        ext <;> dsimp [M'', matScale3] <;>
          rw [← CommField.mul_assoc, CommField.mul_inv α ha, CommField.one_mul]
      rw [← hs, hM''_id]
    rcases permMat3_inv hP with ⟨Q, hQ, hQP, _⟩
    refine ⟨α, ha, Q, hQ, ?_⟩
    have h1 := congrArg (matMul3 Q) hM'_sc
    dsimp [M'] at h1
    rw [← matMul3_assoc, hQP, matMul3_id_left,
        show matScale3 α (matId3 : Mat3 K) = relMatScale α matId3 from rfl,
        matMul3_scale_right, matMul3_id_right] at h1
    exact h1
  have matVec3_comb : ∀ (c1 c2 u0 u1 u2 v0 v1 v2 : K),
      matVec3 M (CommField.sub (CommField.mul c1 u0) (CommField.mul c2 v0))
                (CommField.sub (CommField.mul c1 u1) (CommField.mul c2 v1))
                (CommField.sub (CommField.mul c1 u2) (CommField.mul c2 v2)) =
      (CommField.sub (CommField.mul c1 (matVec3 M u0 u1 u2).1) (CommField.mul c2 (matVec3 M v0 v1 v2).1),
       CommField.sub (CommField.mul c1 (matVec3 M u0 u1 u2).2.1) (CommField.mul c2 (matVec3 M v0 v1 v2).2.1),
       CommField.sub (CommField.mul c1 (matVec3 M u0 u1 u2).2.2) (CommField.mul c2 (matVec3 M v0 v1 v2).2.2)) := by
    intro c1 c2 u0 u1 u2 v0 v1 v2
    dsimp [matVec3, CommField.sub]
    congr 1
    · let env : Nat → K := fun i => match i with
        | 0 => M.m00 | 1 => M.m01 | 2 => M.m02
        | 3 => c1 | 4 => c2 | 5 => u0 | 6 => u1 | 7 => u2 | 8 => v0 | 9 => v1 | _ => v2
      exact PolyRefl.eq_of_norm_eq env
        (e1 := .add (.add (.mul (.var 0) (.sub (.mul (.var 3) (.var 5)) (.mul (.var 4) (.var 8))))
                           (.mul (.var 1) (.sub (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 9)))))
                     (.mul (.var 2) (.sub (.mul (.var 3) (.var 7)) (.mul (.var 4) (.var 10)))))
        (e2 := .sub (.mul (.var 3) (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 7))))
                     (.mul (.var 4) (.add (.add (.mul (.var 0) (.var 8)) (.mul (.var 1) (.var 9))) (.mul (.var 2) (.var 10))))) rfl
    · congr 1
      · let env : Nat → K := fun i => match i with
          | 0 => M.m10 | 1 => M.m11 | 2 => M.m12
          | 3 => c1 | 4 => c2 | 5 => u0 | 6 => u1 | 7 => u2 | 8 => v0 | 9 => v1 | _ => v2
        exact PolyRefl.eq_of_norm_eq env
          (e1 := .add (.add (.mul (.var 0) (.sub (.mul (.var 3) (.var 5)) (.mul (.var 4) (.var 8))))
                             (.mul (.var 1) (.sub (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 9)))))
                       (.mul (.var 2) (.sub (.mul (.var 3) (.var 7)) (.mul (.var 4) (.var 10)))))
          (e2 := .sub (.mul (.var 3) (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 7))))
                       (.mul (.var 4) (.add (.add (.mul (.var 0) (.var 8)) (.mul (.var 1) (.var 9))) (.mul (.var 2) (.var 10))))) rfl
      · let env : Nat → K := fun i => match i with
          | 0 => M.m20 | 1 => M.m21 | 2 => M.m22
          | 3 => c1 | 4 => c2 | 5 => u0 | 6 => u1 | 7 => u2 | 8 => v0 | 9 => v1 | _ => v2
        exact PolyRefl.eq_of_norm_eq env
          (e1 := .add (.add (.mul (.var 0) (.sub (.mul (.var 3) (.var 5)) (.mul (.var 4) (.var 8))))
                             (.mul (.var 1) (.sub (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 9)))))
                       (.mul (.var 2) (.sub (.mul (.var 3) (.var 7)) (.mul (.var 4) (.var 10)))))
          (e2 := .sub (.mul (.var 3) (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 6))) (.mul (.var 2) (.var 7))))
                       (.mul (.var 4) (.add (.add (.mul (.var 0) (.var 8)) (.mul (.var 1) (.var 9))) (.mul (.var 2) (.var 10))))) rfl
  have kill_same_ray : ∀ u0 u1 u2 v0 v1 v2 : K,
      ((u0 = CommField.zero ∧ v0 ≠ CommField.zero) ∨
       (u1 = CommField.zero ∧ v1 ≠ CommField.zero) ∨
       (u2 = CommField.zero ∧ v2 ≠ CommField.zero)) →
      ∀ x0 x1 x2 y0 y1 y2 : K,
      matVec3 M u0 u1 u2 = (x0, x1, x2) →
      matVec3 M v0 v1 v2 = (y0, y1, y2) →
      ¬ ((x0 = CommField.zero ∧ x1 ≠ CommField.zero ∧ x2 = CommField.neg x1 ∧
          y0 = CommField.zero ∧ y1 ≠ CommField.zero ∧ y2 = CommField.neg y1) ∨
         (x1 = CommField.zero ∧ x0 ≠ CommField.zero ∧ x2 = CommField.neg x0 ∧
          y1 = CommField.zero ∧ y0 ≠ CommField.zero ∧ y2 = CommField.neg y0) ∨
         (x2 = CommField.zero ∧ x0 ≠ CommField.zero ∧ x1 = CommField.neg x0 ∧
          y2 = CommField.zero ∧ y0 ≠ CommField.zero ∧ y1 = CommField.neg y0)) := by
    intro u0 u1 u2 v0 v1 v2 h01 x0 x1 x2 y0 y1 y2 hmu hmv hray
    have contra_vec : ∀ c1 c2 : K, c1 ≠ CommField.zero → c2 ≠ CommField.zero →
        matVec3 M (CommField.sub (CommField.mul c1 u0) (CommField.mul c2 v0))
                  (CommField.sub (CommField.mul c1 u1) (CommField.mul c2 v1))
                  (CommField.sub (CommField.mul c1 u2) (CommField.mul c2 v2)) =
        (CommField.zero, CommField.zero, CommField.zero) → False := by
      intro c1 c2 hc1 hc2 hz
      rcases matVec3_eq_zero_of_det_ne_zero M hdet hz with ⟨e0, e1, e2⟩
      rcases h01 with ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
      · rw [hu0, CommField.mul_zero, CommField.sub, CommField.zero_add] at e0
        have := congrArg CommField.neg e0
        rw [CommField.neg_neg, CommField.neg_zero] at this
        exact absurd this (CommField.mul_ne_zero hc2 hv0)
      · rw [hu1, CommField.mul_zero, CommField.sub, CommField.zero_add] at e1
        have := congrArg CommField.neg e1
        rw [CommField.neg_neg, CommField.neg_zero] at this
        exact absurd this (CommField.mul_ne_zero hc2 hv1)
      · rw [hu2, CommField.mul_zero, CommField.sub, CommField.zero_add] at e2
        have := congrArg CommField.neg e2
        rw [CommField.neg_neg, CommField.neg_zero] at this
        exact absurd this (CommField.mul_ne_zero hc2 hv2)
    rcases hray with ⟨hx0, hx1, hx2, hy0, hy1, hy2⟩ | ⟨hx1, hx0, hx2, hy1, hy0, hy2⟩ | ⟨hx2, hx0, hx1, hy2, hy0, hy1⟩
    · apply contra_vec y1 x1 hy1 hx1
      rw [matVec3_comb, hmu, hmv]
      simp [hx0, hx2, hy0, hy2, CommField.sub, CommField.mul_zero, CommField.add_neg,
            CommField.mul_neg, CommField.neg_neg, CommField.mul_comm x1 y1]
    · apply contra_vec y0 x0 hy0 hx0
      rw [matVec3_comb, hmu, hmv]
      simp [hx1, hx2, hy1, hy2, CommField.sub, CommField.mul_zero, CommField.add_neg,
            CommField.mul_neg, CommField.neg_neg, CommField.mul_comm x0 y0]
    · apply contra_vec y0 x0 hy0 hx0
      rw [matVec3_comb, hmu, hmv]
      simp [hx2, hx1, hy2, hy1, CommField.sub, CommField.mul_zero, CommField.add_neg,
            CommField.mul_neg, CommField.neg_neg, CommField.mul_comm x0 y0]
  have hn12 := kill_same_ray CommField.zero CommField.one (CommField.neg CommField.one)
                             CommField.one CommField.zero (CommField.neg CommField.one)
                             (Or.inl ⟨rfl, CommField.zero_ne_one.symm⟩) _ _ _ _ _ _ rfl rfl
  have hn13 := kill_same_ray CommField.zero CommField.one (CommField.neg CommField.one)
                             CommField.one (CommField.neg CommField.one) CommField.zero
                             (Or.inl ⟨rfl, CommField.zero_ne_one.symm⟩) _ _ _ _ _ _ rfl rfl
  have hn23 := kill_same_ray CommField.one CommField.zero (CommField.neg CommField.one)
                             CommField.one (CommField.neg CommField.one) CommField.zero
                             (Or.inr (Or.inl ⟨rfl, fun h => by
                               have h1 := congrArg CommField.neg h
                               rw [CommField.neg_neg, CommField.neg_zero] at h1
                               exact CommField.zero_ne_one h1.symm⟩)) _ _ _ _ _ _ rfl rfl
  have neg_symm : ∀ a b : K, a ≠ CommField.zero → b = CommField.neg a →
      b ≠ CommField.zero ∧ a = CommField.neg b := by
    intro a b ha hb
    refine ⟨fun h0 => ha ?_, by rw [hb, CommField.neg_neg]⟩
    have h := congrArg CommField.neg hb
    rw [h0, CommField.neg_zero, CommField.neg_neg] at h
    exact h.symm
  rcases hw1 with ⟨h10, h11, h12⟩ | ⟨h11, h10, h12⟩ | ⟨h12, h10, h11⟩ <;>
  rcases hw2 with ⟨h20, h21, h22⟩ | ⟨h21, h20, h22⟩ | ⟨h22, h20, h21⟩ <;>
  rcases hw3 with ⟨h30, h31, h32⟩ | ⟨h31, h30, h32⟩ | ⟨h32, h30, h31⟩
  · exfalso; exact hn12 (Or.inl ⟨h10, h11, h12, h20, h21, h22⟩)
  · exfalso; exact hn12 (Or.inl ⟨h10, h11, h12, h20, h21, h22⟩)
  · exfalso; exact hn12 (Or.inl ⟨h10, h11, h12, h20, h21, h22⟩)
  · exfalso; exact hn13 (Or.inl ⟨h10, h11, h12, h30, h31, h32⟩)
  · exfalso; exact hn23 (Or.inr (Or.inl ⟨h21, h20, h22, h31, h30, h32⟩))
  · -- (0, 1, 2) -> permId
    apply align_to_scalar permId (Or.inl rfl)
    · rw [matVec3_mul]; dsimp [permId, matVec3, matId3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h10 h11 h12 ⊢; exact ⟨h10, h11, h12⟩
    · rw [matVec3_mul]; dsimp [permId, matVec3, matId3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h20 h21 h22 ⊢; exact ⟨h21, h20, h22⟩
    · rw [matVec3_mul]; dsimp [permId, matVec3, matId3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h30 h31 h32 ⊢; exact ⟨h32, h30, h31⟩
  · exfalso; exact hn13 (Or.inl ⟨h10, h11, h12, h30, h31, h32⟩)
  · -- (0, 2, 1) -> perm23
    apply align_to_scalar perm23 (Or.inr (Or.inr (Or.inl rfl)))
    · rw [matVec3_mul]; dsimp [perm23, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h10 h11 h12 ⊢; exact ⟨h10, neg_symm _ _ h11 h12⟩
    · rw [matVec3_mul]; dsimp [perm23, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h20 h21 h22 ⊢; exact ⟨h22, h20, h21⟩
    · rw [matVec3_mul]; dsimp [perm23, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h30 h31 h32 ⊢; exact ⟨h31, h30, h32⟩
  · exfalso; exact hn23 (Or.inr (Or.inr ⟨h22, h20, h21, h32, h30, h31⟩))
  · exfalso; exact hn23 (Or.inl ⟨h20, h21, h22, h30, h31, h32⟩)
  · exfalso; exact hn13 (Or.inr (Or.inl ⟨h11, h10, h12, h31, h30, h32⟩))
  · -- (1, 0, 2) -> perm12
    apply align_to_scalar perm12 (Or.inr (Or.inl rfl))
    · rw [matVec3_mul]; dsimp [perm12, matSwapXY, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h10 h11 h12 ⊢; exact ⟨h11, h10, h12⟩
    · rw [matVec3_mul]; dsimp [perm12, matSwapXY, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h20 h21 h22 ⊢; exact ⟨h20, h21, h22⟩
    · rw [matVec3_mul]; dsimp [perm12, matSwapXY, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h30 h31 h32 ⊢; exact ⟨h32, neg_symm _ _ h30 h31⟩
  · exfalso; exact hn12 (Or.inr (Or.inl ⟨h11, h10, h12, h21, h20, h22⟩))
  · exfalso; exact hn12 (Or.inr (Or.inl ⟨h11, h10, h12, h21, h20, h22⟩))
  · exfalso; exact hn12 (Or.inr (Or.inl ⟨h11, h10, h12, h21, h20, h22⟩))
  · -- (1, 2, 0) -> perm132
    apply align_to_scalar perm132 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · rw [matVec3_mul]; dsimp [perm132, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h10 h11 h12 ⊢; exact ⟨h11, neg_symm _ _ h10 h12⟩
    · rw [matVec3_mul]; dsimp [perm132, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h20 h21 h22 ⊢; exact ⟨h22, neg_symm _ _ h20 h21⟩
    · rw [matVec3_mul]; dsimp [perm132, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h30 h31 h32 ⊢; exact ⟨h30, h31, h32⟩
  · exfalso; exact hn13 (Or.inr (Or.inl ⟨h11, h10, h12, h31, h30, h32⟩))
  · exfalso; exact hn23 (Or.inr (Or.inr ⟨h22, h20, h21, h32, h30, h31⟩))
  · exfalso; exact hn23 (Or.inl ⟨h20, h21, h22, h30, h31, h32⟩)
  · -- (2, 0, 1) -> perm123
    apply align_to_scalar perm123 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · rw [matVec3_mul]; dsimp [perm123, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h10 h11 h12 ⊢; exact ⟨h12, h10, h11⟩
    · rw [matVec3_mul]; dsimp [perm123, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h20 h21 h22 ⊢; exact ⟨h20, neg_symm _ _ h21 h22⟩
    · rw [matVec3_mul]; dsimp [perm123, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h30 h31 h32 ⊢; exact ⟨h31, neg_symm _ _ h30 h32⟩
  · exfalso; exact hn13 (Or.inr (Or.inr ⟨h12, h10, h11, h32, h30, h31⟩))
  · -- (2, 1, 0) -> perm13
    apply align_to_scalar perm13 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [matVec3_mul]; dsimp [perm13, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h10 h11 h12 ⊢; exact ⟨h12, neg_symm _ _ h10 h11⟩
    · rw [matVec3_mul]; dsimp [perm13, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h20 h21 h22 ⊢; exact ⟨h21, neg_symm _ _ h20 h22⟩
    · rw [matVec3_mul]; dsimp [perm13, matVec3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at h30 h31 h32 ⊢; exact ⟨h30, neg_symm _ _ h31 h32⟩
  · exfalso; exact hn23 (Or.inr (Or.inl ⟨h21, h20, h22, h31, h30, h32⟩))
  · exfalso; exact hn13 (Or.inr (Or.inr ⟨h12, h10, h11, h32, h30, h31⟩))
  · exfalso; exact hn12 (Or.inr (Or.inr ⟨h12, h10, h11, h22, h20, h21⟩))
  · exfalso; exact hn12 (Or.inr (Or.inr ⟨h12, h10, h11, h22, h20, h21⟩))
  · exfalso; exact hn12 (Or.inr (Or.inr ⟨h12, h10, h11, h22, h20, h21⟩))

/-! ### Point Scheme Cubic, Smoothness, Flex Preservation, and M_1 Rational Classification -/

def relPointMat {K : Type} [CommField K] (F1 F2 F3 : Mat3 K) (v0 v1 v2 : K) : Mat3 K :=
  let c0 := matVec3 F1 v0 v1 v2
  let c1 := matVec3 F2 v0 v1 v2
  let c2 := matVec3 F3 v0 v1 v2
  ⟨c0.1, c1.1, c2.1, c0.2.1, c1.2.1, c2.2.1, c0.2.2, c1.2.2, c2.2.2⟩

def pointCubic {K : Type} [CommField K] (p q r v0 v1 v2 : K) : K :=
  CommField.sub
    (CommField.mul (CommField.add (CommField.add (CommField.mul p (CommField.mul p p))
                                                 (CommField.mul q (CommField.mul q q)))
                                  (CommField.mul r (CommField.mul r r)))
                   (CommField.mul v0 (CommField.mul v1 v2)))
    (CommField.mul (CommField.mul p (CommField.mul q r))
                   (CommField.add (CommField.add (CommField.mul v0 (CommField.mul v0 v0))
                                                 (CommField.mul v1 (CommField.mul v1 v1)))
                                  (CommField.mul v2 (CommField.mul v2 v2))))

theorem relPointMat_det_sklyanin {K : Type} [CommField K] (p q r v0 v1 v2 : K) :
    det3 (relPointMat (sklyaninF1 K p q r) (sklyaninF2 K p q r) (sklyaninF3 K p q r) v0 v1 v2) =
    pointCubic p q r v0 v1 v2 := by
  dsimp [relPointMat, sklyaninF1, sklyaninF2, sklyaninF3, matVec3, det3, pointCubic]
  simp only [CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
  let env : Nat → K := fun i => match i with
    | 0 => p | 1 => q | 2 => r | 3 => v0 | 4 => v1 | _ => v2
  exact PolyRefl.eq_of_norm_eq env
    (e1 := .add (.sub (.mul (.mul (.var 2) (.var 3)) (.sub (.mul (.mul (.var 2) (.var 4)) (.mul (.var 2) (.var 5)))
                                                             (.mul (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 3)))))
                       (.mul (.mul (.var 1) (.var 5)) (.sub (.mul (.mul (.var 0) (.var 5)) (.mul (.var 2) (.var 5)))
                                                             (.mul (.mul (.var 1) (.var 3)) (.mul (.var 1) (.var 4))))))
                 (.mul (.mul (.var 0) (.var 4)) (.sub (.mul (.mul (.var 0) (.var 5)) (.mul (.var 0) (.var 3)))
                                                       (.mul (.mul (.var 2) (.var 4)) (.mul (.var 1) (.var 4))))))
    (e2 := .sub (.mul (.add (.add (.mul (.var 0) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.mul (.var 1) (.var 1))))
                             (.mul (.var 2) (.mul (.var 2) (.var 2))))
                      (.mul (.var 3) (.mul (.var 4) (.var 5))))
                 (.mul (.mul (.var 0) (.mul (.var 1) (.var 2)))
                       (.add (.add (.mul (.var 3) (.mul (.var 3) (.var 3))) (.mul (.var 4) (.mul (.var 4) (.var 4))))
                             (.mul (.var 5) (.mul (.var 5) (.var 5)))))) rfl

theorem relPointMat_applyTensor {K : Type} [CommField K] (M F1 F2 F3 : Mat3 K) (v0 v1 v2 : K) :
    let w := matVec3 M v0 v1 v2
    relPointMat (applyTensor M F1) (applyTensor M F2) (applyTensor M F3) v0 v1 v2 =
    matMul3 (matTranspose3 M) (relPointMat F1 F2 F3 w.1 w.2.1 w.2.2) := by
  ext <;> dsimp [relPointMat, applyTensor, matMul3, matTranspose3, matVec3] <;>
    simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_assoc] <;> ac_rfl

theorem relPointMat_linComb {K : Type} [CommField K] (C : Mat3 K) (p q r v0 v1 v2 : K) :
    relPointMat (linCombRels C.m00 C.m01 C.m02 p q r)
                (linCombRels C.m10 C.m11 C.m12 p q r)
                (linCombRels C.m20 C.m21 C.m22 p q r) v0 v1 v2 =
    matMul3 (relPointMat (sklyaninF1 K p q r) (sklyaninF2 K p q r) (sklyaninF3 K p q r) v0 v1 v2)
            (matTranspose3 C) := by
  ext <;> dsimp [relPointMat, linCombRels, relMatAdd, relMatScale, matScale3, matMul3, matTranspose3, matVec3,
                 sklyaninF1, sklyaninF2, sklyaninF3] <;>
    simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_zero, CommField.zero_mul,
               CommField.zero_add, CommField.add_zero, CommField.mul_assoc] <;> try ac_rfl

theorem gradedIso_pointCubic {K : Type} [CommField K] {p q r p' q' r' : K}
    (M C : Mat3 K)
    (e1 : applyTensor M (sklyaninF1 K p q r) = linCombRels C.m00 C.m01 C.m02 p' q' r')
    (e2 : applyTensor M (sklyaninF2 K p q r) = linCombRels C.m10 C.m11 C.m12 p' q' r')
    (e3 : applyTensor M (sklyaninF3 K p q r) = linCombRels C.m20 C.m21 C.m22 p' q' r')
    (v0 v1 v2 : K) :
    let w := matVec3 M v0 v1 v2
    CommField.mul (det3 M) (pointCubic p q r w.1 w.2.1 w.2.2) =
    CommField.mul (pointCubic p' q' r' v0 v1 v2) (det3 C) := by
  have h1 := relPointMat_applyTensor M (sklyaninF1 K p q r) (sklyaninF2 K p q r) (sklyaninF3 K p q r) v0 v1 v2
  rw [e1, e2, e3, relPointMat_linComb] at h1
  have hd := congrArg det3 h1
  rw [det3_mul, det3_mul, det3_transpose, det3_transpose, relPointMat_det_sklyanin, relPointMat_det_sklyanin] at hd
  exact hd.symm

def InM1 {K : Type} [CommField K] (a b : K) : Prop :=
  CommField.add (CommField.add a b) CommField.one ≠ CommField.zero ∧
  ¬ (a = CommField.zero ∧ b = CommField.zero) ∧
  ¬ (a = CommField.one ∧ b = CommField.one)

private theorem hesse_step1_norm :
    let Ue := PolyRefl.Expr.var 0
    let Ve : PolyRefl.Expr := .mul (.const 3) (.mul (.var 1) (.var 2))
    let Ne : PolyRefl.Expr := .neg (.mul (.var 1) (.var 2))
    PolyRefl.norm (.add (.mul Ue (.mul Ue Ue)) (.mul (.const 27) (.mul Ne (.mul Ne Ne)))) =
    PolyRefl.norm (.mul (.sub Ue Ve) (.add (.add (.mul Ue Ue) (.mul Ue Ve)) (.mul Ve Ve))) := by
  rfl

private theorem hesse_step2_norm :
    let A := PolyRefl.Expr.var 0; let B := PolyRefl.Expr.var 1
    let Ue : PolyRefl.Expr := .add (.add (.mul A (.mul A A)) (.mul B (.mul B B))) (.const 1)
    let Ve : PolyRefl.Expr := .mul (.const 3) (.mul A B)
    let nsq (u v : PolyRefl.Expr) : PolyRefl.Expr := .add (.sub (.mul u u) (.mul u v)) (.mul v v)
    PolyRefl.norm (.sub Ue Ve) =
    PolyRefl.norm (.mul (.add (.add A B) (.const 1)) (nsq (.sub A (.const 1)) (.sub B (.const 1)))) := by
  rfl

private theorem hesse_step3_norm :
    let A := PolyRefl.Expr.var 0; let B := PolyRefl.Expr.var 1
    let Ue : PolyRefl.Expr := .add (.add (.mul A (.mul A A)) (.mul B (.mul B B))) (.const 1)
    let Ve : PolyRefl.Expr := .mul (.const 3) (.mul A B)
    let nsq (u v : PolyRefl.Expr) : PolyRefl.Expr := .add (.sub (.mul u u) (.mul u v)) (.mul v v)
    PolyRefl.norm (.add (.add (.mul Ue Ue) (.mul Ue Ve)) (.mul Ve Ve)) =
    PolyRefl.norm (.mul (nsq (.add A (.const 1)) B) (.mul (nsq (.add A B) (.const 1)) (nsq A (.add B (.const 1))))) := by
  rfl

theorem hesse_smooth_of_inM1 {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K)
    {a b : K} (hab : InM1 a b) :
    let c1 := CommField.add (CommField.add (CommField.mul a (CommField.mul a a))
                                           (CommField.mul b (CommField.mul b b))) CommField.one
    let c2 := CommField.neg (CommField.mul a b)
    CommField.add (CommField.mul c1 (CommField.mul c1 c1))
                  (CommField.mul (CommField.ofInt 27) (CommField.mul c2 (CommField.mul c2 c2))) ≠ CommField.zero := by
  rcases hab with ⟨hs, h00, h11⟩
  have hfac : ∀ c1 c2 : K,
      c1 = CommField.add (CommField.add (CommField.mul a (CommField.mul a a))
                                        (CommField.mul b (CommField.mul b b))) CommField.one →
      c2 = CommField.neg (CommField.mul a b) →
      CommField.add (CommField.mul c1 (CommField.mul c1 c1))
                    (CommField.mul (CommField.ofInt 27) (CommField.mul c2 (CommField.mul c2 c2))) =
      CommField.mul (CommField.add (CommField.add a b) CommField.one)
        (CommField.mul (KTheta.normSq ⟨CommField.sub a CommField.one, CommField.sub b CommField.one⟩)
          (CommField.mul (KTheta.normSq ⟨CommField.add a CommField.one, b⟩)
            (CommField.mul (KTheta.normSq ⟨CommField.add a b, CommField.one⟩)
                           (KTheta.normSq ⟨a, CommField.add b CommField.one⟩)))) := by
    intro c1 c2 hc1 hc2
    rw [hc1, hc2]
    dsimp [KTheta.normSq]
    let U := CommField.add (CommField.add (CommField.mul a (CommField.mul a a))
                                         (CommField.mul b (CommField.mul b b))) CommField.one
    let V := CommField.mul (CommField.ofInt 3) (CommField.mul a b)
    have step1 : CommField.add (CommField.mul U (CommField.mul U U))
                               (CommField.mul (CommField.ofInt 27) (CommField.mul (CommField.neg (CommField.mul a b))
                                 (CommField.mul (CommField.neg (CommField.mul a b)) (CommField.neg (CommField.mul a b))))) =
        CommField.mul (CommField.sub U V)
          (CommField.add (CommField.add (CommField.mul U U) (CommField.mul U V)) (CommField.mul V V)) := by
      let env : Nat → K := fun i => match i with | 0 => U | 1 => a | _ => b
      exact PolyRefl.eq_of_norm_eq env hesse_step1_norm
    have step2 : CommField.sub U V =
        CommField.mul (CommField.add (CommField.add a b) CommField.one)
          (CommField.add (CommField.sub (CommField.mul (CommField.sub a CommField.one) (CommField.sub a CommField.one))
                                       (CommField.mul (CommField.sub a CommField.one) (CommField.sub b CommField.one)))
                         (CommField.mul (CommField.sub b CommField.one) (CommField.sub b CommField.one))) := by
      let env : Nat → K := fun i => match i with | 0 => a | _ => b
      dsimp only [U, V]
      rw [← CommField.ofInt_one]
      exact PolyRefl.eq_of_norm_eq env hesse_step2_norm
    have step3 : CommField.add (CommField.add (CommField.mul U U) (CommField.mul U V)) (CommField.mul V V) =
        CommField.mul (CommField.add (CommField.sub (CommField.mul (CommField.add a CommField.one) (CommField.add a CommField.one))
                                                   (CommField.mul (CommField.add a CommField.one) b)) (CommField.mul b b))
          (CommField.mul (CommField.add (CommField.sub (CommField.mul (CommField.add a b) (CommField.add a b))
                                                      (CommField.mul (CommField.add a b) CommField.one))
                                        (CommField.mul CommField.one CommField.one))
                         (CommField.add (CommField.sub (CommField.mul a a) (CommField.mul a (CommField.add b CommField.one)))
                                        (CommField.mul (CommField.add b CommField.one) (CommField.add b CommField.one)))) := by
      let env : Nat → K := fun i => match i with | 0 => a | _ => b
      dsimp only [U, V]
      rw [← CommField.ofInt_one]
      exact PolyRefl.eq_of_norm_eq env hesse_step3_norm
    change CommField.add (CommField.mul U (CommField.mul U U))
                         (CommField.mul (CommField.ofInt 27) (CommField.mul (CommField.neg (CommField.mul a b))
                           (CommField.mul (CommField.neg (CommField.mul a b)) (CommField.neg (CommField.mul a b))))) = _
    rw [step1, step2, step3]
    simp only [CommField.mul_assoc]
  dsimp only
  rw [hfac _ _ rfl rfl]
  have n1 : KTheta.normSq ⟨CommField.sub a CommField.one, CommField.sub b CommField.one⟩ ≠ CommField.zero := by
    intro hz
    have h0 : (⟨CommField.sub a CommField.one, CommField.sub b CommField.one⟩ : KTheta K) = KTheta.zero :=
      Classical.byContradiction (fun hne => KTheta.normSq_ne_zero hne3 hnc hne hz)
    exact h11 ⟨CommField.eq_of_sub_eq_zero (congrArg KTheta.re h0), CommField.eq_of_sub_eq_zero (congrArg KTheta.im h0)⟩
  have n2 : KTheta.normSq ⟨CommField.add a CommField.one, b⟩ ≠ CommField.zero := by
    intro hz
    have h0 : (⟨CommField.add a CommField.one, b⟩ : KTheta K) = KTheta.zero :=
      Classical.byContradiction (fun hne => KTheta.normSq_ne_zero hne3 hnc hne hz)
    have ha : CommField.add a CommField.one = CommField.zero := congrArg KTheta.re h0
    have hb : b = CommField.zero := congrArg KTheta.im h0
    rw [hb, CommField.add_zero, CommField.add_comm] at hs
    rw [CommField.add_comm] at ha
    exact hs ha
  have n3 : KTheta.normSq ⟨CommField.add a b, CommField.one⟩ ≠ CommField.zero := by
    intro hz
    have h0 : (⟨CommField.add a b, CommField.one⟩ : KTheta K) = KTheta.zero :=
      Classical.byContradiction (fun hne => KTheta.normSq_ne_zero hne3 hnc hne hz)
    exact CommField.zero_ne_one (congrArg KTheta.im h0).symm
  have n4 : KTheta.normSq ⟨a, CommField.add b CommField.one⟩ ≠ CommField.zero := by
    intro hz
    have h0 : (⟨a, CommField.add b CommField.one⟩ : KTheta K) = KTheta.zero :=
      Classical.byContradiction (fun hne => KTheta.normSq_ne_zero hne3 hnc hne hz)
    have ha : a = CommField.zero := congrArg KTheta.re h0
    have hb : CommField.add b CommField.one = CommField.zero := congrArg KTheta.im h0
    rw [ha, CommField.zero_add] at hs
    exact hs hb
  exact CommField.mul_ne_zero hs (CommField.mul_ne_zero n1 (CommField.mul_ne_zero n2 (CommField.mul_ne_zero n3 n4)))

def pointCubicC {K : Type} [CommField K] (c1 c2 x y z : K) : K :=
  CommField.add (CommField.mul c1 (CommField.mul x (CommField.mul y z)))
    (CommField.mul c2 (CommField.add (CommField.add (CommField.mul x (CommField.mul x x))
                                                    (CommField.mul y (CommField.mul y y)))
                                     (CommField.mul z (CommField.mul z z))))

def tanGrad {K : Type} [CommField K] (c1 c2 x y z : K) : K × K × K :=
  (CommField.add (CommField.mul c1 (CommField.mul y z)) (CommField.mul (CommField.ofInt 3) (CommField.mul c2 (CommField.mul x x))),
   CommField.add (CommField.mul c1 (CommField.mul x z)) (CommField.mul (CommField.ofInt 3) (CommField.mul c2 (CommField.mul y y))),
   CommField.add (CommField.mul c1 (CommField.mul x y)) (CommField.mul (CommField.ofInt 3) (CommField.mul c2 (CommField.mul z z))))

def dot3 {K : Type} [CommField K] (a b : K × K × K) : K :=
  CommField.add (CommField.add (CommField.mul a.1 b.1) (CommField.mul a.2.1 b.2.1)) (CommField.mul a.2.2 b.2.2)

def tanB {K : Type} [CommField K] (c1 c2 x y z u v w : K) : K :=
  CommField.add
    (CommField.mul c1 (CommField.add (CommField.add (CommField.mul x (CommField.mul v w))
                                                    (CommField.mul y (CommField.mul u w)))
                                     (CommField.mul z (CommField.mul u v))))
    (CommField.mul (CommField.ofInt 3)
      (CommField.mul c2 (CommField.add (CommField.add (CommField.mul x (CommField.mul u u))
                                                      (CommField.mul y (CommField.mul v v)))
                                       (CommField.mul z (CommField.mul w w)))))

private theorem tanB_yz_norm :
    let C1 := PolyRefl.Expr.var 0
    let C2 := PolyRefl.Expr.var 1
    let X := PolyRefl.Expr.var 2
    let Y := PolyRefl.Expr.var 3
    let Z := PolyRefl.Expr.var 4
    let Ty : PolyRefl.Expr := .add (.mul C1 (.mul X Z)) (.mul (.const 3) (.mul C2 (.mul Y Y)))
    let Tz : PolyRefl.Expr := .add (.mul C1 (.mul X Y)) (.mul (.const 3) (.mul C2 (.mul Z Z)))
    let Ce : PolyRefl.Expr := .add (.mul C1 (.mul X (.mul Y Z)))
      (.mul C2 (.add (.add (.mul X (.mul X X)) (.mul Y (.mul Y Y))) (.mul Z (.mul Z Z))))
    let Be : PolyRefl.Expr := .add
      (.mul C1 (.add (.add (.mul X (.mul Tz (.neg Ty))) (.mul Y (.mul (.const 0) (.neg Ty)))) (.mul Z (.mul (.const 0) Tz))))
      (.mul (.const 3) (.mul C2 (.add (.add (.mul X (.mul (.const 0) (.const 0))) (.mul Y (.mul Tz Tz))) (.mul Z (.mul (.neg Ty) (.neg Ty))))))
    PolyRefl.norm (.add Be (.mul (.add (.mul C1 (.mul C1 C1)) (.mul (.const 27) (.mul C2 (.mul C2 C2))))
                                (.mul (.mul X (.mul X X)) (.mul Y Z)))) =
    PolyRefl.norm (.mul (.mul (.const 27) (.mul C2 (.mul C2 (.mul Y Z)))) Ce) := by
  rfl

theorem tanB_identity_yz {K : Type} [CommField K] (c1 c2 x y z : K) :
    let T := tanGrad c1 c2 x y z
    CommField.add (tanB c1 c2 x y z CommField.zero T.2.2 (CommField.neg T.2.1))
      (CommField.mul (CommField.add (CommField.mul c1 (CommField.mul c1 c1))
                                    (CommField.mul (CommField.ofInt 27) (CommField.mul c2 (CommField.mul c2 c2))))
                     (CommField.mul (CommField.mul x (CommField.mul x x)) (CommField.mul y z))) =
    CommField.mul (CommField.mul (CommField.ofInt 27) (CommField.mul c2 (CommField.mul c2 (CommField.mul y z))))
                  (pointCubicC c1 c2 x y z) := by
  dsimp [tanGrad, tanB, pointCubicC]
  let env : Nat → K := fun i => match i with | 0 => c1 | 1 => c2 | 2 => x | 3 => y | _ => z
  simpa [env, PolyRefl.eval, CommField.ofInt_zero] using PolyRefl.eq_of_norm_eq env tanB_yz_norm

private theorem tanB_xz_norm :
    let C1 := PolyRefl.Expr.var 0; let C2 := PolyRefl.Expr.var 1
    let X := PolyRefl.Expr.var 2; let Y := PolyRefl.Expr.var 3; let Z := PolyRefl.Expr.var 4
    let Tx : PolyRefl.Expr := .add (.mul C1 (.mul Y Z)) (.mul (.const 3) (.mul C2 (.mul X X)))
    let Tz : PolyRefl.Expr := .add (.mul C1 (.mul X Y)) (.mul (.const 3) (.mul C2 (.mul Z Z)))
    let Ce : PolyRefl.Expr := .add (.mul C1 (.mul X (.mul Y Z)))
      (.mul C2 (.add (.add (.mul X (.mul X X)) (.mul Y (.mul Y Y))) (.mul Z (.mul Z Z))))
    let Be : PolyRefl.Expr := .add
      (.mul C1 (.add (.add (.mul X (.mul (.const 0) (.neg Tx))) (.mul Y (.mul Tz (.neg Tx)))) (.mul Z (.mul Tz (.const 0)))))
      (.mul (.const 3) (.mul C2 (.add (.add (.mul X (.mul Tz Tz)) (.mul Y (.mul (.const 0) (.const 0)))) (.mul Z (.mul (.neg Tx) (.neg Tx))))))
    PolyRefl.norm (.add Be (.mul (.add (.mul C1 (.mul C1 C1)) (.mul (.const 27) (.mul C2 (.mul C2 C2))))
                                (.mul X (.mul (.mul Y (.mul Y Y)) Z)))) =
    PolyRefl.norm (.mul (.mul (.const 27) (.mul C2 (.mul C2 (.mul X Z)))) Ce) := by
  rfl

theorem tanB_identity_xz {K : Type} [CommField K] (c1 c2 x y z : K) :
    let T := tanGrad c1 c2 x y z
    CommField.add (tanB c1 c2 x y z T.2.2 CommField.zero (CommField.neg T.1))
      (CommField.mul (CommField.add (CommField.mul c1 (CommField.mul c1 c1))
                                    (CommField.mul (CommField.ofInt 27) (CommField.mul c2 (CommField.mul c2 c2))))
                     (CommField.mul x (CommField.mul (CommField.mul y (CommField.mul y y)) z))) =
    CommField.mul (CommField.mul (CommField.ofInt 27) (CommField.mul c2 (CommField.mul c2 (CommField.mul x z))))
                  (pointCubicC c1 c2 x y z) := by
  dsimp [tanGrad, tanB, pointCubicC]
  let env : Nat → K := fun i => match i with | 0 => c1 | 1 => c2 | 2 => x | 3 => y | _ => z
  simpa [env, PolyRefl.eval, CommField.ofInt_zero] using PolyRefl.eq_of_norm_eq env tanB_xz_norm

private theorem tanB_xy_norm :
    let C1 := PolyRefl.Expr.var 0; let C2 := PolyRefl.Expr.var 1
    let X := PolyRefl.Expr.var 2; let Y := PolyRefl.Expr.var 3; let Z := PolyRefl.Expr.var 4
    let Tx : PolyRefl.Expr := .add (.mul C1 (.mul Y Z)) (.mul (.const 3) (.mul C2 (.mul X X)))
    let Ty : PolyRefl.Expr := .add (.mul C1 (.mul X Z)) (.mul (.const 3) (.mul C2 (.mul Y Y)))
    let Ce : PolyRefl.Expr := .add (.mul C1 (.mul X (.mul Y Z)))
      (.mul C2 (.add (.add (.mul X (.mul X X)) (.mul Y (.mul Y Y))) (.mul Z (.mul Z Z))))
    let Be : PolyRefl.Expr := .add
      (.mul C1 (.add (.add (.mul X (.mul (.neg Tx) (.const 0))) (.mul Y (.mul Ty (.const 0)))) (.mul Z (.mul Ty (.neg Tx)))))
      (.mul (.const 3) (.mul C2 (.add (.add (.mul X (.mul Ty Ty)) (.mul Y (.mul (.neg Tx) (.neg Tx)))) (.mul Z (.mul (.const 0) (.const 0))))))
    PolyRefl.norm (.add Be (.mul (.add (.mul C1 (.mul C1 C1)) (.mul (.const 27) (.mul C2 (.mul C2 C2))))
                                (.mul X (.mul Y (.mul Z (.mul Z Z)))))) =
    PolyRefl.norm (.mul (.mul (.const 27) (.mul C2 (.mul C2 (.mul X Y)))) Ce) := by
  rfl

theorem tanB_identity_xy {K : Type} [CommField K] (c1 c2 x y z : K) :
    let T := tanGrad c1 c2 x y z
    CommField.add (tanB c1 c2 x y z T.2.1 (CommField.neg T.1) CommField.zero)
      (CommField.mul (CommField.add (CommField.mul c1 (CommField.mul c1 c1))
                                    (CommField.mul (CommField.ofInt 27) (CommField.mul c2 (CommField.mul c2 c2))))
                     (CommField.mul x (CommField.mul y (CommField.mul z (CommField.mul z z))))) =
    CommField.mul (CommField.mul (CommField.ofInt 27) (CommField.mul c2 (CommField.mul c2 (CommField.mul x y))))
                  (pointCubicC c1 c2 x y z) := by
  dsimp [tanGrad, tanB, pointCubicC]
  let env : Nat → K := fun i => match i with | 0 => c1 | 1 => c2 | 2 => x | 3 => y | _ => z
  simpa [env, PolyRefl.eval, CommField.ofInt_zero] using PolyRefl.eq_of_norm_eq env tanB_xy_norm

private theorem tanB_x0_norm :
    let C1 := PolyRefl.Expr.var 0; let C2 := PolyRefl.Expr.var 1
    let Y := PolyRefl.Expr.var 2; let Z := PolyRefl.Expr.var 3
    let U := PolyRefl.Expr.var 4; let V := PolyRefl.Expr.var 5; let W := PolyRefl.Expr.var 6
    let Be : PolyRefl.Expr := .add
      (.mul C1 (.add (.add (.mul (.const 0) (.mul V W)) (.mul Y (.mul U W))) (.mul Z (.mul U V))))
      (.mul (.const 3) (.mul C2 (.add (.add (.mul (.const 0) (.mul U U)) (.mul Y (.mul V V))) (.mul Z (.mul W W)))))
    let Te : PolyRefl.Expr := .add
      (.add (.mul (.add (.mul C1 (.mul Y Z)) (.mul (.const 3) (.mul C2 (.mul (.const 0) (.const 0))))) U)
            (.mul (.add (.mul C1 (.mul (.const 0) Z)) (.mul (.const 3) (.mul C2 (.mul Y Y)))) V))
      (.mul (.add (.mul C1 (.mul (.const 0) Y)) (.mul (.const 3) (.mul C2 (.mul Z Z)))) W)
    PolyRefl.norm (.mul (.mul Y Z) Be) =
    PolyRefl.norm (.sub (.mul (.add (.mul Y W) (.mul Z V)) Te)
                        (.mul (.const 3) (.mul C2 (.mul (.add (.mul Y (.mul Y Y)) (.mul Z (.mul Z Z))) (.mul V W))))) := by
  rfl

theorem tanB_of_x0 {K : Type} [CommField K] (c1 c2 y z u v w : K) :
    CommField.mul (CommField.mul y z) (tanB c1 c2 CommField.zero y z u v w) =
    CommField.sub
      (CommField.mul (CommField.add (CommField.mul y w) (CommField.mul z v))
                     (dot3 (tanGrad c1 c2 CommField.zero y z) (u, v, w)))
      (CommField.mul (CommField.ofInt 3)
        (CommField.mul c2 (CommField.mul (CommField.add (CommField.mul y (CommField.mul y y))
                                                        (CommField.mul z (CommField.mul z z)))
                                         (CommField.mul v w)))) := by
  dsimp [tanB, dot3, tanGrad]
  let env : Nat → K := fun i => match i with
    | 0 => c1 | 1 => c2 | 2 => y | 3 => z | 4 => u | 5 => v | _ => w
  simpa [env, PolyRefl.eval, CommField.ofInt_zero] using PolyRefl.eq_of_norm_eq env tanB_x0_norm

theorem hesse_flex_of_tanB {K : Type} [CommField K] (c1 c2 : K)
    (hc2 : c2 ≠ CommField.zero)
    (hsm : CommField.add (CommField.mul c1 (CommField.mul c1 c1))
                         (CommField.mul (CommField.ofInt 27) (CommField.mul c2 (CommField.mul c2 c2))) ≠ CommField.zero)
    {x y z : K} (hne : x ≠ CommField.zero ∨ y ≠ CommField.zero ∨ z ≠ CommField.zero)
    (hC : pointCubicC c1 c2 x y z = CommField.zero)
    (hB : ∀ u v w : K, dot3 (tanGrad c1 c2 x y z) (u, v, w) = CommField.zero → tanB c1 c2 x y z u v w = CommField.zero) :
    IsHesseFlex (x, y, z) := by
  let T := tanGrad c1 c2 x y z
  have hyz_dot : dot3 T (CommField.zero, T.2.2, CommField.neg T.2.1) = CommField.zero := by
    dsimp [dot3]
    let env : Nat → K := fun i => match i with | 0 => T.1 | 1 => T.2.1 | _ => T.2.2
    simpa [env, PolyRefl.eval, CommField.ofInt_zero] using
      PolyRefl.eq_of_norm_eq env
        (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))) (.mul (.var 2) (.neg (.var 1))))
        (e2 := .const 0) rfl
  have hid := tanB_identity_yz c1 c2 x y z
  dsimp only at hid
  rw [hB _ _ _ hyz_dot, hC, CommField.mul_zero, CommField.zero_add] at hid
  have hxyz : CommField.mul x (CommField.mul y z) = CommField.zero := by
    cases CommField.mul_eq_zero hid with
    | inl h0 => exact absurd h0 hsm
    | inr hm =>
      cases CommField.mul_eq_zero hm with
      | inl hx3 =>
        have hx : x = CommField.zero := by
          cases CommField.mul_eq_zero hx3 with
          | inl h => exact h
          | inr h => cases CommField.mul_eq_zero h with | inl h' => exact h' | inr h' => exact h'
        rw [hx, CommField.zero_mul]
      | inr hyz => rw [hyz, CommField.mul_zero]
  refine ⟨hne, ?_, hxyz⟩
  dsimp [pointCubicC] at hC
  rw [hxyz, CommField.mul_zero, CommField.zero_add] at hC
  exact (CommField.mul_eq_zero hC).resolve_left hc2

theorem tanB_of_hesse_flex {K : Type} [CommField K] (c1 c2 : K)
    {x y z : K} (hf : IsHesseFlex (x, y, z))
    {u v w : K} (hd : dot3 (tanGrad c1 c2 x y z) (u, v, w) = CommField.zero) :
    tanB c1 c2 x y z u v w = CommField.zero := by
  rcases hf with ⟨hne, hsum, hprod⟩
  dsimp at hne hsum hprod
  -- Permute (x,y,z) and (u,v,w) cyclically so the zero coordinate is in position 0!
  have aux_x0 : ∀ a b c p q r : K,
      (a = CommField.zero ∧ (b ≠ CommField.zero ∨ c ≠ CommField.zero)) →
      CommField.add (CommField.mul b (CommField.mul b b)) (CommField.mul c (CommField.mul c c)) = CommField.zero →
      dot3 (tanGrad c1 c2 a b c) (p, q, r) = CommField.zero →
      tanB c1 c2 a b c p q r = CommField.zero := by
    intro a b c p q r ⟨ha, hbc⟩ hs3 hdt
    subst ha
    have hb : b ≠ CommField.zero := by
      rcases hbc with h | h
      · exact h
      · intro hb0; rw [hb0, CommField.zero_mul, CommField.zero_add] at hs3
        cases CommField.mul_eq_zero hs3 with
        | inl hc0 => exact h hc0
        | inr hc2 => cases CommField.mul_eq_zero hc2 with | inl hc0 => exact h hc0 | inr hc0 => exact h hc0
    have hc : c ≠ CommField.zero := by
      intro hc0; rw [hc0, CommField.zero_mul, CommField.add_zero] at hs3
      cases CommField.mul_eq_zero hs3 with
      | inl hb0 => exact hb hb0
      | inr hb2 => cases CommField.mul_eq_zero hb2 with | inl hb0 => exact hb hb0 | inr hb0 => exact hb hb0
    have hid := tanB_of_x0 c1 c2 b c p q r
    rw [hdt, hs3, CommField.mul_zero, CommField.zero_mul, CommField.mul_zero, CommField.mul_zero, CommField.sub, CommField.neg_zero, CommField.add_zero] at hid
    exact (CommField.mul_eq_zero hid).resolve_left (CommField.mul_ne_zero hb hc)
  cases CommField.mul_eq_zero hprod with
  | inl hx =>
    apply aux_x0 x y z u v w ⟨hx, by rcases hne with h | h | h; exact absurd hx h; exact Or.inl h; exact Or.inr h⟩
    · rw [hx, CommField.zero_mul, CommField.zero_add] at hsum; exact hsum
    · exact hd
  | inr hyz =>
    cases CommField.mul_eq_zero hyz with
    | inl hy =>
      have hcy : tanB c1 c2 x y z u v w = tanB c1 c2 y z x v w u := by
        dsimp [tanB]; simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_assoc]; ac_rfl
      rw [hcy]
      apply aux_x0 y z x v w u ⟨hy, by rcases hne with h | h | h; exact Or.inr h; exact absurd hy h; exact Or.inl h⟩
      · rw [hy, CommField.zero_mul, CommField.add_zero] at hsum; rw [CommField.add_comm]; exact hsum
      · have hd' : dot3 (tanGrad c1 c2 y z x) (v, w, u) = dot3 (tanGrad c1 c2 x y z) (u, v, w) := by
          dsimp [dot3, tanGrad]; simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_assoc]; ac_rfl
        rw [hd', hd]
    | inr hz =>
      have hcy : tanB c1 c2 x y z u v w = tanB c1 c2 z x y w u v := by
        dsimp [tanB]; simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_assoc]; ac_rfl
      rw [hcy]
      apply aux_x0 z x y w u v ⟨hz, by rcases hne with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd hz h⟩
      · rw [hz, CommField.zero_mul, CommField.add_zero] at hsum; exact hsum
      · have hd' : dot3 (tanGrad c1 c2 z x y) (w, u, v) = dot3 (tanGrad c1 c2 x y z) (u, v, w) := by
          dsimp [dot3, tanGrad]; simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_assoc]; ac_rfl
        rw [hd', hd]

private theorem pointCubicC_taylor_norm :
    let C1 := PolyRefl.Expr.var 0; let C2 := PolyRefl.Expr.var 1
    let Px := PolyRefl.Expr.var 2; let Py := PolyRefl.Expr.var 3; let Pz := PolyRefl.Expr.var 4
    let Qx := PolyRefl.Expr.var 5; let Qy := PolyRefl.Expr.var 6; let Qz := PolyRefl.Expr.var 7
    let T := PolyRefl.Expr.var 8
    let X := PolyRefl.Expr.add Px (.mul T Qx)
    let Y := PolyRefl.Expr.add Py (.mul T Qy)
    let Z := PolyRefl.Expr.add Pz (.mul T Qz)
    let cub (a b c : PolyRefl.Expr) : PolyRefl.Expr :=
      .add (.mul C1 (.mul a (.mul b c))) (.mul C2 (.add (.add (.mul a (.mul a a)) (.mul b (.mul b b))) (.mul c (.mul c c))))
    let grad : PolyRefl.Expr :=
      .add (.add (.mul (.add (.mul C1 (.mul Py Pz)) (.mul (.const 3) (.mul C2 (.mul Px Px)))) Qx)
                 (.mul (.add (.mul C1 (.mul Px Pz)) (.mul (.const 3) (.mul C2 (.mul Py Py)))) Qy))
           (.mul (.add (.mul C1 (.mul Px Py)) (.mul (.const 3) (.mul C2 (.mul Pz Pz)))) Qz)
    let bform : PolyRefl.Expr :=
      .add (.mul C1 (.add (.add (.mul Px (.mul Qy Qz)) (.mul Py (.mul Qx Qz))) (.mul Pz (.mul Qx Qy))))
           (.mul (.const 3) (.mul C2 (.add (.add (.mul Px (.mul Qx Qx)) (.mul Py (.mul Qy Qy))) (.mul Pz (.mul Qz Qz)))))
    PolyRefl.norm (cub X Y Z) =
    PolyRefl.norm (.add (.add (cub Px Py Pz) (.mul T grad))
                        (.add (.mul (.mul T T) bform) (.mul (.mul T (.mul T T)) (cub Qx Qy Qz)))) := by
  rfl

theorem pointCubicC_taylor_fourier {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K)
    (c1 c2 px py pz qx qy qz : KTheta K) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    let t1 := pointCubicC c1 c2 (CommField.add px qx) (CommField.add py qy) (CommField.add pz qz)
    let t2 := pointCubicC c1 c2 (CommField.add px (CommField.mul KTheta.theta qx))
                                (CommField.add py (CommField.mul KTheta.theta qy))
                                (CommField.add pz (CommField.mul KTheta.theta qz))
    let t3 := pointCubicC c1 c2 (CommField.add px (CommField.mul theta2 qx))
                                (CommField.add py (CommField.mul theta2 qy))
                                (CommField.add pz (CommField.mul theta2 qz))
    CommField.add (CommField.add t1 (CommField.mul theta2 t2)) (CommField.mul KTheta.theta t3) =
      CommField.mul (CommField.ofInt 3) (dot3 (tanGrad c1 c2 px py pz) (qx, qy, qz)) ∧
    CommField.add (CommField.add t1 (CommField.mul KTheta.theta t2)) (CommField.mul theta2 t3) =
      CommField.mul (CommField.ofInt 3) (tanB c1 c2 px py pz qx qy qz) := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  have hθ2 : (theta2 : KTheta K) = CommField.mul KTheta.theta KTheta.theta := by
    simp only [kt_ktheta, kt_theta2, kt_mul hne3 hnc]; rfl
  have h1θ : CommField.add (CommField.add (CommField.one : KTheta K) KTheta.theta) theta2 = CommField.zero := by
    simp only [kt_one hne3 hnc, kt_ktheta, kt_theta2, kt_add hne3 hnc, kt_zero hne3 hnc]
    congr 1 <;> exact congrArg CommField.ofInt rfl
  have hθ3 : CommField.mul KTheta.theta (CommField.mul KTheta.theta KTheta.theta) = (CommField.one : KTheta K) := by
    simp only [kt_ktheta, kt_one hne3 hnc, kt_mul hne3 hnc]
    congr 1 <;> exact congrArg CommField.ofInt rfl
  -- Expand C(P + t Q) = C(P) + t*(∇C(P)·Q) + t^2*B_P(Q) + t^3*C(Q) universally over CommField!
  have taylor : ∀ t : KTheta K,
      pointCubicC c1 c2 (CommField.add px (CommField.mul t qx))
                        (CommField.add py (CommField.mul t qy))
                        (CommField.add pz (CommField.mul t qz)) =
      CommField.add
        (CommField.add (pointCubicC c1 c2 px py pz)
                       (CommField.mul t (dot3 (tanGrad c1 c2 px py pz) (qx, qy, qz))))
        (CommField.add (CommField.mul (CommField.mul t t) (tanB c1 c2 px py pz qx qy qz))
                       (CommField.mul (CommField.mul t (CommField.mul t t)) (pointCubicC c1 c2 qx qy qz))) := by
    intro t
    dsimp [pointCubicC, dot3, tanGrad, tanB]
    let env : Nat → KTheta K := fun i => match i with
      | 0 => c1 | 1 => c2 | 2 => px | 3 => py | 4 => pz | 5 => qx | 6 => qy | 7 => qz | _ => t
    simpa [env, PolyRefl.eval, CommField.ofInt_zero] using PolyRefl.eq_of_norm_eq env pointCubicC_taylor_norm
  have ht1 := taylor CommField.one
  simp only [CommField.one_mul] at ht1
  have ht2 := taylor KTheta.theta
  have ht3 := taylor theta2
  -- Use θ^2 = theta2, 1 + θ + theta2 = 0, θ^3 = 1, theta2^2 = θ, theta2^3 = 1
  have ht2_2 : CommField.mul (theta2 : KTheta K) theta2 = KTheta.theta := by
    simp only [kt_theta2, kt_ktheta, kt_mul hne3 hnc]; rfl
  have ht2_3 : CommField.mul (theta2 : KTheta K) (CommField.mul theta2 theta2) = CommField.one := by
    rw [ht2_2]; simp only [kt_theta2, kt_ktheta, kt_one hne3 hnc, kt_mul hne3 hnc]
    congr 1 <;> exact congrArg CommField.ofInt rfl
  have hsum3 : ∀ x : KTheta K, CommField.add (CommField.add x x) x = CommField.mul (CommField.ofInt 3) x := by
    intro x
    let env : Nat → KTheta K := fun _ => x
    simpa [env, PolyRefl.eval, CommField.ofInt, CommField.ofNat, CommField.zero_add] using
      PolyRefl.eq_of_norm_eq env
        (e1 := .add (.add (.var 0) (.var 0)) (.var 0)) (e2 := .mul (.const 3) (.var 0)) rfl
  rw [ht1, ht2, ht3, hθ3, ht2_3, ← hθ2, ht2_2]
  constructor
  · -- ∇C · Q: coeff of C(P) is 1+θ^2+θ=0, grad is 1+θ^3+θ^3=3, B is 1+θ^4+θ^2=0, C(Q) is 1+θ^2+θ=0
    have hl : ∀ a b c d : KTheta K,
        CommField.add (CommField.add (CommField.add (CommField.add a b) (CommField.add c d))
                                     (CommField.mul theta2 (CommField.add (CommField.add a (CommField.mul KTheta.theta b))
                                                                          (CommField.add (CommField.mul theta2 c) (CommField.mul CommField.one d)))))
                      (CommField.mul KTheta.theta (CommField.add (CommField.add a (CommField.mul theta2 b))
                                                                 (CommField.add (CommField.mul KTheta.theta c) (CommField.mul CommField.one d)))) =
        CommField.add (CommField.add b b) b := by
      intro a b c d
      simp only [CommField.left_distrib, CommField.mul_one, ← CommField.mul_assoc]
      have hth2 : CommField.mul KTheta.theta (theta2 : KTheta K) = CommField.one := by
        rw [hθ2]; exact hθ3
      have hth2' : CommField.mul (theta2 : KTheta K) KTheta.theta = CommField.one := by
        rw [CommField.mul_comm]; exact hth2
      rw [hth2, hth2', ht2_2, ← hθ2, CommField.one_mul]
      have hz0 : ∀ z : KTheta K, CommField.add (CommField.add z (CommField.mul theta2 z)) (CommField.mul KTheta.theta z) = CommField.zero := by
        intro z
        have : CommField.add (CommField.add z (CommField.mul theta2 z)) (CommField.mul KTheta.theta z) =
            CommField.mul (CommField.add (CommField.add CommField.one KTheta.theta) theta2) z := by
          simp only [CommField.right_distrib, CommField.one_mul]; ac_rfl
        rw [this, h1θ, CommField.zero_mul]
      have hz1 : ∀ z : KTheta K, CommField.add (CommField.add z (CommField.mul KTheta.theta z)) (CommField.mul theta2 z) = CommField.zero := by
        intro z
        have : CommField.add (CommField.add z (CommField.mul KTheta.theta z)) (CommField.mul theta2 z) =
            CommField.mul (CommField.add (CommField.add CommField.one KTheta.theta) theta2) z := by
          simp only [CommField.right_distrib, CommField.one_mul]
        rw [this, h1θ, CommField.zero_mul]
      have hr : CommField.add (CommField.add (CommField.add (CommField.add a b) (CommField.add c d))
                                             (CommField.add (CommField.add (CommField.mul theta2 a) b) (CommField.add (CommField.mul KTheta.theta c) (CommField.mul theta2 d))))
                              (CommField.add (CommField.add (CommField.mul KTheta.theta a) b) (CommField.add (CommField.mul theta2 c) (CommField.mul KTheta.theta d))) =
          CommField.add (CommField.add (CommField.add a (CommField.mul theta2 a)) (CommField.mul KTheta.theta a))
            (CommField.add (CommField.add b (CommField.add b b))
              (CommField.add (CommField.add (CommField.add c (CommField.mul KTheta.theta c)) (CommField.mul theta2 c))
                             (CommField.add (CommField.add d (CommField.mul theta2 d)) (CommField.mul KTheta.theta d)))) := by ac_rfl
      rw [hr, hz0 a, hz1 c, hz0 d, CommField.zero_add, CommField.add_zero, CommField.add_zero]
      ac_rfl
    rw [hl, hsum3]
  · have hl : ∀ a b c d : KTheta K,
        CommField.add (CommField.add (CommField.add (CommField.add a b) (CommField.add c d))
                                     (CommField.mul KTheta.theta (CommField.add (CommField.add a (CommField.mul KTheta.theta b))
                                                                                (CommField.add (CommField.mul theta2 c) (CommField.mul CommField.one d)))))
                      (CommField.mul theta2 (CommField.add (CommField.add a (CommField.mul theta2 b))
                                                           (CommField.add (CommField.mul KTheta.theta c) (CommField.mul CommField.one d)))) =
        CommField.add (CommField.add c c) c := by
      intro a b c d
      simp only [CommField.left_distrib, CommField.mul_one, ← CommField.mul_assoc]
      have hth2 : CommField.mul KTheta.theta (theta2 : KTheta K) = CommField.one := by
        rw [hθ2]; exact hθ3
      have hth2' : CommField.mul (theta2 : KTheta K) KTheta.theta = CommField.one := by
        rw [CommField.mul_comm]; exact hth2
      rw [hth2, hth2', ht2_2, ← hθ2, CommField.one_mul]
      have hz0 : ∀ z : KTheta K, CommField.add (CommField.add z (CommField.mul theta2 z)) (CommField.mul KTheta.theta z) = CommField.zero := by
        intro z
        have : CommField.add (CommField.add z (CommField.mul theta2 z)) (CommField.mul KTheta.theta z) =
            CommField.mul (CommField.add (CommField.add CommField.one KTheta.theta) theta2) z := by
          simp only [CommField.right_distrib, CommField.one_mul]; ac_rfl
        rw [this, h1θ, CommField.zero_mul]
      have hz1 : ∀ z : KTheta K, CommField.add (CommField.add z (CommField.mul KTheta.theta z)) (CommField.mul theta2 z) = CommField.zero := by
        intro z
        have : CommField.add (CommField.add z (CommField.mul KTheta.theta z)) (CommField.mul theta2 z) =
            CommField.mul (CommField.add (CommField.add CommField.one KTheta.theta) theta2) z := by
          simp only [CommField.right_distrib, CommField.one_mul]
        rw [this, h1θ, CommField.zero_mul]
      have hr : CommField.add (CommField.add (CommField.add (CommField.add a b) (CommField.add c d))
                                             (CommField.add (CommField.add (CommField.mul KTheta.theta a) (CommField.mul theta2 b)) (CommField.add c (CommField.mul KTheta.theta d))))
                              (CommField.add (CommField.add (CommField.mul theta2 a) (CommField.mul KTheta.theta b)) (CommField.add c (CommField.mul theta2 d))) =
          CommField.add (CommField.add (CommField.add a (CommField.mul KTheta.theta a)) (CommField.mul theta2 a))
            (CommField.add (CommField.add (CommField.add b (CommField.mul theta2 b)) (CommField.mul KTheta.theta b))
              (CommField.add (CommField.add c (CommField.add c c))
                             (CommField.add (CommField.add d (CommField.mul KTheta.theta d)) (CommField.mul theta2 d)))) := by ac_rfl
      rw [hr, hz1 a, hz0 b, hz1 d, CommField.zero_add, CommField.zero_add, CommField.add_zero]
      ac_rfl
    rw [hl, hsum3]

theorem pointCubic_preserves_flexes {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K)
    {a b a' b' : K} (hab : InM1 a b) (hab' : InM1 a' b')
    (ha_nz : CommField.mul a b ≠ CommField.zero) (ha'_nz : CommField.mul a' b' ≠ CommField.zero)
    (M C : Mat3 K) (hM : det3 M ≠ CommField.zero) (hC : det3 C ≠ CommField.zero)
    (hcub : letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
            ∀ v0 v1 v2 : KTheta K,
            let w := matVec3 (embedMat M) v0 v1 v2
            CommField.mul (det3 (embedMat M)) (pointCubic (embedK a) (embedK b) CommField.one w.1 w.2.1 w.2.2) =
            CommField.mul (pointCubic (embedK a') (embedK b') CommField.one v0 v1 v2) (det3 (embedMat C))) :
    letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
    PreservesNineFlexes (embedMat M) := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  let c1 := embedK (CommField.add (CommField.add (CommField.mul a (CommField.mul a a))
                                                 (CommField.mul b (CommField.mul b b))) CommField.one)
  let c2 := embedK (CommField.neg (CommField.mul a b))
  let c1' := embedK (CommField.add (CommField.add (CommField.mul a' (CommField.mul a' a'))
                                                  (CommField.mul b' (CommField.mul b' b'))) CommField.one)
  let c2' := embedK (CommField.neg (CommField.mul a' b'))
  have hpc : ∀ p q r x y z : K,
      pointCubic (embedK p) (embedK q) (embedK r) = fun v0 v1 v2 =>
        pointCubicC (embedK (CommField.add (CommField.add (CommField.mul p (CommField.mul p p))
                                                          (CommField.mul q (CommField.mul q q)))
                                           (CommField.mul r (CommField.mul r r))))
                    (embedK (CommField.neg (CommField.mul p (CommField.mul q r)))) v0 v1 v2 := by
    intro p q r _ _ _; funext v0 v1 v2
    dsimp [pointCubic, pointCubicC]
    simp only [embedK_mul hne3 hnc, embedK_add hne3 hnc, embedK_neg hne3 hnc, CommField.sub, CommField.neg_mul]
  have hc2 : c2 ≠ (CommField.zero : KTheta K) := by
    intro h0
    have hre := congrArg KTheta.re h0
    dsimp [c2] at hre
    change CommField.neg (CommField.mul a b) = CommField.zero at hre
    have h1 := congrArg CommField.neg hre
    rw [CommField.neg_neg, CommField.neg_zero] at h1
    exact ha_nz h1
  have hsm : CommField.add (CommField.mul c1 (CommField.mul c1 c1))
                           (CommField.mul (CommField.ofInt 27) (CommField.mul c2 (CommField.mul c2 c2))) ≠ CommField.zero := by
    intro h0
    have hre := congrArg KTheta.re h0
    have hraw := hesse_smooth_of_inM1 hne3 hnc hab
    dsimp [c1, c2] at hre
    rw [← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc,
        ← embedK_ofInt hne3 hnc, ← embedK_mul hne3 hnc, ← embedK_add hne3 hnc] at hre
    exact hraw hre
  have hdetM : det3 (embedMat M) ≠ (CommField.zero : KTheta K) := by
    rw [det3_embedMat]; intro h0; exact hM (congrArg KTheta.re h0)
  have hdetC : det3 (embedMat C) ≠ (CommField.zero : KTheta K) := by
    rw [det3_embedMat]; intro h0; exact hC (congrArg KTheta.re h0)
  have hcubC : ∀ v0 v1 v2 : KTheta K,
      let w := matVec3 (embedMat M) v0 v1 v2
      CommField.mul (det3 (embedMat M)) (pointCubicC c1 c2 w.1 w.2.1 w.2.2) =
      CommField.mul (det3 (embedMat C)) (pointCubicC c1' c2' v0 v1 v2) := by
    intro v0 v1 v2
    have h := hcub v0 v1 v2
    have eL : pointCubic (embedK a) (embedK b) CommField.one = pointCubicC c1 c2 := by
      funext u0 u1 u2
      have := congrFun (congrFun (congrFun (hpc a b CommField.one CommField.zero CommField.zero CommField.zero) u0) u1) u2
      simpa [c1, c2, CommField.mul_one, embedK_one hne3 hnc] using this
    have eR : pointCubic (embedK a') (embedK b') CommField.one = pointCubicC c1' c2' := by
      funext u0 u1 u2
      have := congrFun (congrFun (congrFun (hpc a' b' CommField.one CommField.zero CommField.zero CommField.zero) u0) u1) u2
      simpa [c1', c2', CommField.mul_one, embedK_one hne3 hnc] using this
    rw [eL, eR] at h
    dsimp only at h ⊢
    rw [h, CommField.mul_comm]
  have h3_ne : (CommField.ofInt 3 : KTheta K) ≠ CommField.zero := by
    intro h0; have hr := congrArg KTheta.re h0; rw [← embedK_ofInt hne3 hnc] at hr; exact hne3 hr
  intro px py pz hf
  let w := matVec3 (embedMat M) px py pz
  have hw_ne : w.1 ≠ CommField.zero ∨ w.2.1 ≠ CommField.zero ∨ w.2.2 ≠ CommField.zero := by
    rcases hf with ⟨hne, _, _⟩
    apply Classical.byContradiction
    intro h0
    have hw0 : matVec3 (embedMat M) px py pz = (CommField.zero, CommField.zero, CommField.zero) := by
      have ha : w.1 = CommField.zero := Classical.byContradiction (fun h' => h0 (Or.inl h'))
      have hb : w.2.1 = CommField.zero := Classical.byContradiction (fun h' => h0 (Or.inr (Or.inl h')))
      have hc : w.2.2 = CommField.zero := Classical.byContradiction (fun h' => h0 (Or.inr (Or.inr h')))
      exact Prod.ext ha (Prod.ext hb hc)
    rcases matVec3_eq_zero_of_det_ne_zero (embedMat M) hdetM hw0 with ⟨e0, e1, e2⟩
    rcases hne with h | h | h
    · exact h e0
    · exact h e1
    · exact h e2
  have hw_C : pointCubicC c1 c2 w.1 w.2.1 w.2.2 = CommField.zero := by
    have h := hcubC px py pz
    have hc' : pointCubicC c1' c2' px py pz = CommField.zero := by
      rcases hf with ⟨_, hs, hp⟩
      dsimp [pointCubicC]
      rw [hp, hs, CommField.mul_zero, CommField.mul_zero, CommField.add_zero]
    rw [hc', CommField.mul_zero] at h
    exact (CommField.mul_eq_zero h).resolve_left hdetM
  apply hesse_flex_of_tanB c1 c2 hc2 hsm hw_ne hw_C
  intro u0 u1 u2 hdu
  -- Invert u = (u0, u1, u2) via q = (det M)^(-1) * adj3 M * u so M * q = u!
  let Minv := matScale3 (CommField.inv (det3 (embedMat M))) (adj3 (embedMat M))
  let q := matVec3 Minv u0 u1 u2
  have hMq : matVec3 (embedMat M) q.1 q.2.1 q.2.2 = (u0, u1, u2) := by
    have hMMi : matMul3 (embedMat M) Minv = matId3 := by
      dsimp [Minv]
      change matMul3 (embedMat M) (relMatScale (CommField.inv (det3 (embedMat M))) (adj3 (embedMat M))) = matId3
      rw [matMul3_scale_right, matMul3_adj3_right]
      ext <;> dsimp [relMatScale, matScale3, matId3] <;> simp [CommField.inv_mul hdetM, CommField.mul_zero]
    rw [← matVec3_mul, hMMi]
    dsimp [matVec3, matId3]; simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
  have hlin_pt : ∀ t : KTheta K,
      matVec3 (embedMat M) (CommField.add px (CommField.mul t q.1))
                           (CommField.add py (CommField.mul t q.2.1))
                           (CommField.add pz (CommField.mul t q.2.2)) =
      (CommField.add w.1 (CommField.mul t u0),
       CommField.add w.2.1 (CommField.mul t u1),
       CommField.add w.2.2 (CommField.mul t u2)) := by
    intro t
    have hq_eq := hMq
    dsimp [w, matVec3] at hq_eq ⊢
    rcases Prod.mk.inj hq_eq with ⟨e0, e12⟩
    rcases Prod.mk.inj e12 with ⟨e1, e2⟩
    congr 1
    · rw [← e0]; simp only [CommField.left_distrib, CommField.mul_assoc]; ac_rfl
    · congr 1
      · rw [← e1]; simp only [CommField.left_distrib, CommField.mul_assoc]; ac_rfl
      · rw [← e2]; simp only [CommField.left_distrib, CommField.mul_assoc]; ac_rfl
  have ht1 := hcubC (CommField.add px q.1) (CommField.add py q.2.1) (CommField.add pz q.2.2)
  have hlt1 := hlin_pt CommField.one
  simp only [CommField.one_mul] at hlt1
  dsimp at ht1; rw [hlt1] at ht1
  have ht2 := hcubC (CommField.add px (CommField.mul KTheta.theta q.1))
                    (CommField.add py (CommField.mul KTheta.theta q.2.1))
                    (CommField.add pz (CommField.mul KTheta.theta q.2.2))
  dsimp at ht2; rw [hlin_pt KTheta.theta] at ht2
  have ht3 := hcubC (CommField.add px (CommField.mul theta2 q.1))
                    (CommField.add py (CommField.mul theta2 q.2.1))
                    (CommField.add pz (CommField.mul theta2 q.2.2))
  dsimp at ht3; rw [hlin_pt theta2] at ht3
  rcases pointCubicC_taylor_fourier hne3 hnc c1 c2 w.1 w.2.1 w.2.2 u0 u1 u2 with ⟨hf1_L, hf2_L⟩
  rcases pointCubicC_taylor_fourier hne3 hnc c1' c2' px py pz q.1 q.2.1 q.2.2 with ⟨hf1_R, hf2_R⟩
  have mul_lcomm : ∀ x y z : KTheta K,
      CommField.mul x (CommField.mul y z) = CommField.mul y (CommField.mul x z) := fun x y z => by ac_rfl
  have hdot_rel : CommField.mul (det3 (embedMat M)) (CommField.mul (CommField.ofInt 3) (dot3 (tanGrad c1 c2 w.1 w.2.1 w.2.2) (u0, u1, u2))) =
      CommField.mul (det3 (embedMat C)) (CommField.mul (CommField.ofInt 3) (dot3 (tanGrad c1' c2' px py pz) (q.1, q.2.1, q.2.2))) := by
    rw [← hf1_L, ← hf1_R]
    simp only [CommField.left_distrib]
    rw [← ht1]
    have h2 : CommField.mul (det3 (embedMat M)) (CommField.mul theta2 (pointCubicC c1 c2 (CommField.add w.1 (CommField.mul KTheta.theta u0))
        (CommField.add w.2.1 (CommField.mul KTheta.theta u1)) (CommField.add w.2.2 (CommField.mul KTheta.theta u2)))) =
        CommField.mul (det3 (embedMat C)) (CommField.mul theta2 (pointCubicC c1' c2' (CommField.add px (CommField.mul KTheta.theta q.1))
        (CommField.add py (CommField.mul KTheta.theta q.2.1)) (CommField.add pz (CommField.mul KTheta.theta q.2.2)))) := by
      rw [mul_lcomm (det3 (embedMat M)) theta2, ht2, mul_lcomm]
    have h3 : CommField.mul (det3 (embedMat M)) (CommField.mul KTheta.theta (pointCubicC c1 c2 (CommField.add w.1 (CommField.mul theta2 u0))
        (CommField.add w.2.1 (CommField.mul theta2 u1)) (CommField.add w.2.2 (CommField.mul theta2 u2)))) =
        CommField.mul (det3 (embedMat C)) (CommField.mul KTheta.theta (pointCubicC c1' c2' (CommField.add px (CommField.mul theta2 q.1))
        (CommField.add py (CommField.mul theta2 q.2.1)) (CommField.add pz (CommField.mul theta2 q.2.2)))) := by
      rw [mul_lcomm (det3 (embedMat M)) KTheta.theta, ht3, mul_lcomm]
    rw [h2, h3]
  have hq_dot : dot3 (tanGrad c1' c2' px py pz) (q.1, q.2.1, q.2.2) = CommField.zero := by
    rw [hdu, CommField.mul_zero, CommField.mul_zero] at hdot_rel
    exact (CommField.mul_eq_zero ((CommField.mul_eq_zero hdot_rel.symm).resolve_left hdetC)).resolve_left h3_ne
  have hB_q := tanB_of_hesse_flex c1' c2' hf hq_dot
  have hB_rel : CommField.mul (det3 (embedMat M)) (CommField.mul (CommField.ofInt 3) (tanB c1 c2 w.1 w.2.1 w.2.2 u0 u1 u2)) =
      CommField.mul (det3 (embedMat C)) (CommField.mul (CommField.ofInt 3) (tanB c1' c2' px py pz q.1 q.2.1 q.2.2)) := by
    rw [← hf2_L, ← hf2_R]
    simp only [CommField.left_distrib]
    rw [← ht1]
    have h2 : CommField.mul (det3 (embedMat M)) (CommField.mul KTheta.theta (pointCubicC c1 c2 (CommField.add w.1 (CommField.mul KTheta.theta u0))
        (CommField.add w.2.1 (CommField.mul KTheta.theta u1)) (CommField.add w.2.2 (CommField.mul KTheta.theta u2)))) =
        CommField.mul (det3 (embedMat C)) (CommField.mul KTheta.theta (pointCubicC c1' c2' (CommField.add px (CommField.mul KTheta.theta q.1))
        (CommField.add py (CommField.mul KTheta.theta q.2.1)) (CommField.add pz (CommField.mul KTheta.theta q.2.2)))) := by
      rw [mul_lcomm (det3 (embedMat M)) KTheta.theta, ht2, mul_lcomm]
    have h3 : CommField.mul (det3 (embedMat M)) (CommField.mul theta2 (pointCubicC c1 c2 (CommField.add w.1 (CommField.mul theta2 u0))
        (CommField.add w.2.1 (CommField.mul theta2 u1)) (CommField.add w.2.2 (CommField.mul theta2 u2)))) =
        CommField.mul (det3 (embedMat C)) (CommField.mul theta2 (pointCubicC c1' c2' (CommField.add px (CommField.mul theta2 q.1))
        (CommField.add py (CommField.mul theta2 q.2.1)) (CommField.add pz (CommField.mul theta2 q.2.2)))) := by
      rw [mul_lcomm (det3 (embedMat M)) theta2, ht3, mul_lcomm]
    rw [h2, h3]
  rw [hB_q, CommField.mul_zero, CommField.mul_zero] at hB_rel
  exact (CommField.mul_eq_zero ((CommField.mul_eq_zero hB_rel).resolve_left hdetM)).resolve_left h3_ne

theorem M1_perm_action {K : Type} [CommField K] (a b a' b' : K) (c : K) (hc : c ≠ CommField.zero)
    (P C : Mat3 K) (hP : IsPermMat3 P)
    (e1 : applyTensor (matScale3 c P) (sklyaninF1 K a b CommField.one) = linCombRels C.m00 C.m01 C.m02 a' b' CommField.one)
    (e2 : applyTensor (matScale3 c P) (sklyaninF2 K a b CommField.one) = linCombRels C.m10 C.m11 C.m12 a' b' CommField.one)
    (e3 : applyTensor (matScale3 c P) (sklyaninF3 K a b CommField.one) = linCombRels C.m20 C.m21 C.m22 a' b' CommField.one) :
    (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  have hc2 : CommField.mul c c ≠ CommField.zero := CommField.mul_ne_zero hc hc
  have solve_eq : ∀ u u' : K, CommField.mul c (CommField.mul u c) = CommField.mul (CommField.mul c c) u' → u' = u := by
    intro u u' h
    rw [CommField.mul_comm u c, ← CommField.mul_assoc] at h
    exact (CommField.mul_left_cancel hc2 h).symm
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · -- permId
    have d00 := congrArg Mat3.m00 e1
    have h01 := congrArg Mat3.m12 e1
    have h02 := congrArg Mat3.m21 e1
    dsimp [applyTensor, matMul3, matTranspose3, matScale3, permId, matId3, linCombRels, relMatAdd, relMatScale,
           sklyaninF1, sklyaninF2, sklyaninF3] at d00 h01 h02
    simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at d00 h01 h02
    rw [← d00] at h01 h02
    exact Or.inl ⟨solve_eq a a' h01, solve_eq b b' h02⟩
  · -- perm12
    have d00 := congrArg Mat3.m11 e1
    have h01 := congrArg Mat3.m02 e1
    have h02 := congrArg Mat3.m20 e1
    dsimp [applyTensor, matMul3, matTranspose3, matScale3, perm12, matSwapXY, linCombRels, relMatAdd, relMatScale,
           sklyaninF1, sklyaninF2, sklyaninF3] at d00 h01 h02
    simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at d00 h01 h02
    rw [← d00] at h01 h02
    exact Or.inr ⟨solve_eq b a' h02, solve_eq a b' h01⟩
  · -- perm23
    have d00 := congrArg Mat3.m00 e1
    have h01 := congrArg Mat3.m12 e1
    have h02 := congrArg Mat3.m21 e1
    dsimp [applyTensor, matMul3, matTranspose3, matScale3, perm23, linCombRels, relMatAdd, relMatScale,
           sklyaninF1, sklyaninF2, sklyaninF3] at d00 h01 h02
    simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at d00 h01 h02
    rw [← d00] at h01 h02
    exact Or.inr ⟨solve_eq b a' h01, solve_eq a b' h02⟩
  · -- perm13
    have d00 := congrArg Mat3.m22 e1
    have h01 := congrArg Mat3.m01 e1
    have h02 := congrArg Mat3.m10 e1
    dsimp [applyTensor, matMul3, matTranspose3, matScale3, perm13, linCombRels, relMatAdd, relMatScale,
           sklyaninF1, sklyaninF2, sklyaninF3] at d00 h01 h02
    simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at d00 h01 h02
    rw [← d00] at h01 h02
    exact Or.inr ⟨solve_eq b a' h01, solve_eq a b' h02⟩
  · -- perm123
    have d00 := congrArg Mat3.m22 e1
    have h01 := congrArg Mat3.m01 e1
    have h02 := congrArg Mat3.m10 e1
    dsimp [applyTensor, matMul3, matTranspose3, matScale3, perm123, linCombRels, relMatAdd, relMatScale,
           sklyaninF1, sklyaninF2, sklyaninF3] at d00 h01 h02
    simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at d00 h01 h02
    rw [← d00] at h01 h02
    exact Or.inl ⟨solve_eq a a' h01, solve_eq b b' h02⟩
  · -- perm132
    have d00 := congrArg Mat3.m11 e1
    have h01 := congrArg Mat3.m20 e1
    have h02 := congrArg Mat3.m02 e1
    dsimp [applyTensor, matMul3, matTranspose3, matScale3, perm132, linCombRels, relMatAdd, relMatScale,
           sklyaninF1, sklyaninF2, sklyaninF3] at d00 h01 h02
    simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at d00 h01 h02
    rw [← d00] at h01 h02
    exact Or.inl ⟨solve_eq a a' h01, solve_eq b b' h02⟩

theorem gradedIso_diag_only_M1 {K : Type} [CommField K] (hnc : NoCubeRoot1 K)
    {x y a' b' d0 d1 d2 : K}
    (hx_ne : x ≠ CommField.zero ∨ y ≠ CommField.zero) (hxy : CommField.mul x y = CommField.zero)
    (hd0 : d0 ≠ CommField.zero) (hd1 : d1 ≠ CommField.zero) (hd2 : d2 ≠ CommField.zero)
    (C : Mat3 K)
    (e1 : applyTensor ⟨d0, CommField.zero, CommField.zero, CommField.zero, d1, CommField.zero, CommField.zero, CommField.zero, d2⟩
                      (sklyaninF1 K x y CommField.one) = linCombRels C.m00 C.m01 C.m02 a' b' CommField.one)
    (e2 : applyTensor ⟨d0, CommField.zero, CommField.zero, CommField.zero, d1, CommField.zero, CommField.zero, CommField.zero, d2⟩
                      (sklyaninF2 K x y CommField.one) = linCombRels C.m10 C.m11 C.m12 a' b' CommField.one)
    (e3 : applyTensor ⟨d0, CommField.zero, CommField.zero, CommField.zero, d1, CommField.zero, CommField.zero, CommField.zero, d2⟩
                      (sklyaninF3 K x y CommField.one) = linCombRels C.m20 C.m21 C.m22 a' b' CommField.one) :
    a' = x ∧ b' = y := by
  have c00 := congrArg Mat3.m00 e1
  have c11 := congrArg Mat3.m11 e2
  have c22 := congrArg Mat3.m22 e3
  dsimp [applyTensor, matMul3, matTranspose3, linCombRels, relMatAdd, relMatScale, matScale3,
         sklyaninF1, sklyaninF2, sklyaninF3] at c00 c11 c22
  simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at c00 c11 c22
  have e1_12 := congrArg Mat3.m12 e1; have e1_21 := congrArg Mat3.m21 e1
  have e2_20 := congrArg Mat3.m20 e2; have e2_02 := congrArg Mat3.m02 e2
  have e3_01 := congrArg Mat3.m01 e3; have e3_10 := congrArg Mat3.m10 e3
  dsimp [applyTensor, matMul3, matTranspose3, linCombRels, relMatAdd, relMatScale, matScale3,
         sklyaninF1, sklyaninF2, sklyaninF3] at e1_12 e1_21 e2_20 e2_02 e3_01 e3_10
  simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at e1_12 e1_21 e2_20 e2_02 e3_01 e3_10
  rw [← c00] at e1_12 e1_21
  rw [← c11] at e2_20 e2_02
  rw [← c22] at e3_01 e3_10
  cases CommField.mul_eq_zero hxy with
  | inl hx =>
    have hy : y ≠ CommField.zero := hx_ne.resolve_left (fun h => h hx)
    rw [hx, CommField.zero_mul, CommField.mul_zero] at e1_12
    have ha' : a' = CommField.zero := (CommField.mul_eq_zero e1_12.symm).resolve_left (CommField.mul_ne_zero hd0 hd0)
    have hb' : b' ≠ CommField.zero := by
      intro hb0; rw [hb0, CommField.mul_zero] at e1_21
      exact hy ((CommField.mul_eq_zero ((CommField.mul_eq_zero e1_21).resolve_left hd2)).resolve_right hd1)
    have h01 : CommField.mul (CommField.mul y (CommField.mul d2 b'))
                             (CommField.sub (CommField.mul d1 (CommField.mul d1 d1)) (CommField.mul d0 (CommField.mul d0 d0))) = CommField.zero := by
      have p1 : CommField.mul (CommField.mul d2 (CommField.mul y d1)) (CommField.mul (CommField.mul d1 d1) b') =
                CommField.mul (CommField.mul (CommField.mul d0 d0) b') (CommField.mul d0 (CommField.mul y d2)) := by
        rw [e1_21, e2_02]
      let env : Nat → K := fun i => match i with | 0 => y | 1 => d0 | 2 => d1 | 3 => d2 | _ => b'
      have hre : CommField.sub (CommField.mul (CommField.mul d2 (CommField.mul y d1)) (CommField.mul (CommField.mul d1 d1) b'))
                               (CommField.mul (CommField.mul (CommField.mul d0 d0) b') (CommField.mul d0 (CommField.mul y d2))) =
                 CommField.mul (CommField.mul y (CommField.mul d2 b'))
                               (CommField.sub (CommField.mul d1 (CommField.mul d1 d1)) (CommField.mul d0 (CommField.mul d0 d0))) :=
        PolyRefl.eq_of_norm_eq env
          (e1 := .sub (.mul (.mul (.var 3) (.mul (.var 0) (.var 2))) (.mul (.mul (.var 2) (.var 2)) (.var 4)))
                       (.mul (.mul (.mul (.var 1) (.var 1)) (.var 4)) (.mul (.var 1) (.mul (.var 0) (.var 3)))))
          (e2 := .mul (.mul (.var 0) (.mul (.var 3) (.var 4)))
                      (.sub (.mul (.var 2) (.mul (.var 2) (.var 2))) (.mul (.var 1) (.mul (.var 1) (.var 1))))) rfl
      rw [← hre]; exact CommField.sub_eq_zero_iff.mpr p1
    have hd10 : d1 = d0 := cube_eq_cube_of_noCubeRoot1 hnc
      (CommField.eq_of_sub_eq_zero ((CommField.mul_eq_zero h01).resolve_left (CommField.mul_ne_zero hy (CommField.mul_ne_zero hd2 hb'))))
    have h02 : CommField.mul (CommField.mul y (CommField.mul d1 b'))
                             (CommField.sub (CommField.mul d2 (CommField.mul d2 d2)) (CommField.mul d0 (CommField.mul d0 d0))) = CommField.zero := by
      have p1 : CommField.mul (CommField.mul d2 (CommField.mul y d1)) (CommField.mul (CommField.mul d2 d2) b') =
                CommField.mul (CommField.mul (CommField.mul d0 d0) b') (CommField.mul d1 (CommField.mul y d0)) := by
        rw [e1_21, e3_10]
      let env : Nat → K := fun i => match i with | 0 => y | 1 => d0 | 2 => d1 | 3 => d2 | _ => b'
      have hre : CommField.sub (CommField.mul (CommField.mul d2 (CommField.mul y d1)) (CommField.mul (CommField.mul d2 d2) b'))
                               (CommField.mul (CommField.mul (CommField.mul d0 d0) b') (CommField.mul d1 (CommField.mul y d0))) =
                 CommField.mul (CommField.mul y (CommField.mul d1 b'))
                               (CommField.sub (CommField.mul d2 (CommField.mul d2 d2)) (CommField.mul d0 (CommField.mul d0 d0))) :=
        PolyRefl.eq_of_norm_eq env
          (e1 := .sub (.mul (.mul (.var 3) (.mul (.var 0) (.var 2))) (.mul (.mul (.var 3) (.var 3)) (.var 4)))
                       (.mul (.mul (.mul (.var 1) (.var 1)) (.var 4)) (.mul (.var 2) (.mul (.var 0) (.var 1)))))
          (e2 := .mul (.mul (.var 0) (.mul (.var 2) (.var 4)))
                      (.sub (.mul (.var 3) (.mul (.var 3) (.var 3))) (.mul (.var 1) (.mul (.var 1) (.var 1))))) rfl
      rw [← hre]; exact CommField.sub_eq_zero_iff.mpr p1
    have hd20 : d2 = d0 := cube_eq_cube_of_noCubeRoot1 hnc
      (CommField.eq_of_sub_eq_zero ((CommField.mul_eq_zero h02).resolve_left (CommField.mul_ne_zero hy (CommField.mul_ne_zero hd1 hb'))))
    rw [hd10, hd20] at e1_21
    have hyb : CommField.mul (CommField.mul d0 d0) y = CommField.mul (CommField.mul d0 d0) b' := by
      rw [← e1_21]; ac_rfl
    exact ⟨by rw [ha', hx], (CommField.mul_left_cancel (CommField.mul_ne_zero hd0 hd0) hyb).symm⟩
  | inr hy =>
    have hx : x ≠ CommField.zero := hx_ne.resolve_right (fun h => h hy)
    rw [hy, CommField.zero_mul, CommField.mul_zero] at e1_21
    have hb' : b' = CommField.zero := (CommField.mul_eq_zero e1_21.symm).resolve_left (CommField.mul_ne_zero hd0 hd0)
    have ha' : a' ≠ CommField.zero := by
      intro ha0; rw [ha0, CommField.mul_zero] at e1_12
      exact hx ((CommField.mul_eq_zero ((CommField.mul_eq_zero e1_12).resolve_left hd1)).resolve_right hd2)
    have h01 : CommField.mul (CommField.mul x (CommField.mul d2 a'))
                             (CommField.sub (CommField.mul d1 (CommField.mul d1 d1)) (CommField.mul d0 (CommField.mul d0 d0))) = CommField.zero := by
      have p1 : CommField.mul (CommField.mul d1 (CommField.mul x d2)) (CommField.mul (CommField.mul d1 d1) a') =
                CommField.mul (CommField.mul (CommField.mul d0 d0) a') (CommField.mul d2 (CommField.mul x d0)) := by
        rw [e1_12, e2_20]
      let env : Nat → K := fun i => match i with | 0 => x | 1 => d0 | 2 => d1 | 3 => d2 | _ => a'
      have hre : CommField.sub (CommField.mul (CommField.mul d1 (CommField.mul x d2)) (CommField.mul (CommField.mul d1 d1) a'))
                               (CommField.mul (CommField.mul (CommField.mul d0 d0) a') (CommField.mul d2 (CommField.mul x d0))) =
                 CommField.mul (CommField.mul x (CommField.mul d2 a'))
                               (CommField.sub (CommField.mul d1 (CommField.mul d1 d1)) (CommField.mul d0 (CommField.mul d0 d0))) :=
        PolyRefl.eq_of_norm_eq env
          (e1 := .sub (.mul (.mul (.var 2) (.mul (.var 0) (.var 3))) (.mul (.mul (.var 2) (.var 2)) (.var 4)))
                       (.mul (.mul (.mul (.var 1) (.var 1)) (.var 4)) (.mul (.var 3) (.mul (.var 0) (.var 1)))))
          (e2 := .mul (.mul (.var 0) (.mul (.var 3) (.var 4)))
                      (.sub (.mul (.var 2) (.mul (.var 2) (.var 2))) (.mul (.var 1) (.mul (.var 1) (.var 1))))) rfl
      rw [← hre]; exact CommField.sub_eq_zero_iff.mpr p1
    have hd10 : d1 = d0 := cube_eq_cube_of_noCubeRoot1 hnc
      (CommField.eq_of_sub_eq_zero ((CommField.mul_eq_zero h01).resolve_left (CommField.mul_ne_zero hx (CommField.mul_ne_zero hd2 ha'))))
    have h02 : CommField.mul (CommField.mul x (CommField.mul d1 a'))
                             (CommField.sub (CommField.mul d2 (CommField.mul d2 d2)) (CommField.mul d0 (CommField.mul d0 d0))) = CommField.zero := by
      have p1 : CommField.mul (CommField.mul d1 (CommField.mul x d2)) (CommField.mul (CommField.mul d2 d2) a') =
                CommField.mul (CommField.mul (CommField.mul d0 d0) a') (CommField.mul d0 (CommField.mul x d1)) := by
        rw [e1_12, e3_01]
      let env : Nat → K := fun i => match i with | 0 => x | 1 => d0 | 2 => d1 | 3 => d2 | _ => a'
      have hre : CommField.sub (CommField.mul (CommField.mul d1 (CommField.mul x d2)) (CommField.mul (CommField.mul d2 d2) a'))
                               (CommField.mul (CommField.mul (CommField.mul d0 d0) a') (CommField.mul d0 (CommField.mul x d1))) =
                 CommField.mul (CommField.mul x (CommField.mul d1 a'))
                               (CommField.sub (CommField.mul d2 (CommField.mul d2 d2)) (CommField.mul d0 (CommField.mul d0 d0))) :=
        PolyRefl.eq_of_norm_eq env
          (e1 := .sub (.mul (.mul (.var 2) (.mul (.var 0) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 4)))
                       (.mul (.mul (.mul (.var 1) (.var 1)) (.var 4)) (.mul (.var 1) (.mul (.var 0) (.var 2)))))
          (e2 := .mul (.mul (.var 0) (.mul (.var 2) (.var 4)))
                      (.sub (.mul (.var 3) (.mul (.var 3) (.var 3))) (.mul (.var 1) (.mul (.var 1) (.var 1))))) rfl
      rw [← hre]; exact CommField.sub_eq_zero_iff.mpr p1
    have hd20 : d2 = d0 := cube_eq_cube_of_noCubeRoot1 hnc
      (CommField.eq_of_sub_eq_zero ((CommField.mul_eq_zero h02).resolve_left (CommField.mul_ne_zero hx (CommField.mul_ne_zero hd1 ha'))))
    rw [hd10, hd20] at e1_12
    have hxa : CommField.mul (CommField.mul d0 d0) x = CommField.mul (CommField.mul d0 d0) a' := by
      rw [← e1_12]; ac_rfl
    exact ⟨(CommField.mul_left_cancel (CommField.mul_ne_zero hd0 hd0) hxa).symm, by rw [hb', hy]⟩

theorem permMat3_F_action {K : Type} [CommField K] (a b : K) {P : Mat3 K} (hP : IsPermMat3 P) :
    (P = permId ∧ applyTensor P (sklyaninF1 K a b CommField.one) = sklyaninF1 K a b CommField.one ∧
                  applyTensor P (sklyaninF2 K a b CommField.one) = sklyaninF2 K a b CommField.one ∧
                  applyTensor P (sklyaninF3 K a b CommField.one) = sklyaninF3 K a b CommField.one) ∨
    (P = perm12 ∧ applyTensor P (sklyaninF1 K a b CommField.one) = sklyaninF2 K b a CommField.one ∧
                  applyTensor P (sklyaninF2 K a b CommField.one) = sklyaninF1 K b a CommField.one ∧
                  applyTensor P (sklyaninF3 K a b CommField.one) = sklyaninF3 K b a CommField.one) ∨
    (P = perm23 ∧ applyTensor P (sklyaninF1 K a b CommField.one) = sklyaninF1 K b a CommField.one ∧
                  applyTensor P (sklyaninF2 K a b CommField.one) = sklyaninF3 K b a CommField.one ∧
                  applyTensor P (sklyaninF3 K a b CommField.one) = sklyaninF2 K b a CommField.one) ∨
    (P = perm13 ∧ applyTensor P (sklyaninF1 K a b CommField.one) = sklyaninF3 K b a CommField.one ∧
                  applyTensor P (sklyaninF2 K a b CommField.one) = sklyaninF2 K b a CommField.one ∧
                  applyTensor P (sklyaninF3 K a b CommField.one) = sklyaninF1 K b a CommField.one) ∨
    (P = perm123 ∧ applyTensor P (sklyaninF1 K a b CommField.one) = sklyaninF3 K a b CommField.one ∧
                   applyTensor P (sklyaninF2 K a b CommField.one) = sklyaninF1 K a b CommField.one ∧
                   applyTensor P (sklyaninF3 K a b CommField.one) = sklyaninF2 K a b CommField.one) ∨
    (P = perm132 ∧ applyTensor P (sklyaninF1 K a b CommField.one) = sklyaninF2 K a b CommField.one ∧
                   applyTensor P (sklyaninF2 K a b CommField.one) = sklyaninF3 K a b CommField.one ∧
                   applyTensor P (sklyaninF3 K a b CommField.one) = sklyaninF1 K a b CommField.one) := by
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · left; refine ⟨rfl, ?_, ?_, ?_⟩ <;> (ext <;> dsimp [applyTensor, matMul3, matTranspose3, permId, matId3, sklyaninF1, sklyaninF2, sklyaninF3] <;> simp [CommField.one_mul, CommField.zero_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero])
  · right; left; refine ⟨rfl, ?_, ?_, ?_⟩ <;> (ext <;> dsimp [applyTensor, matMul3, matTranspose3, perm12, matSwapXY, sklyaninF1, sklyaninF2, sklyaninF3] <;> simp [CommField.one_mul, CommField.zero_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero])
  · right; right; left; refine ⟨rfl, ?_, ?_, ?_⟩ <;> (ext <;> dsimp [applyTensor, matMul3, matTranspose3, perm23, sklyaninF1, sklyaninF2, sklyaninF3] <;> simp [CommField.one_mul, CommField.zero_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero])
  · right; right; right; left; refine ⟨rfl, ?_, ?_, ?_⟩ <;> (ext <;> dsimp [applyTensor, matMul3, matTranspose3, perm13, sklyaninF1, sklyaninF2, sklyaninF3] <;> simp [CommField.one_mul, CommField.zero_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero])
  · right; right; right; right; left; refine ⟨rfl, ?_, ?_, ?_⟩ <;> (ext <;> dsimp [applyTensor, matMul3, matTranspose3, perm123, sklyaninF1, sklyaninF2, sklyaninF3] <;> simp [CommField.one_mul, CommField.zero_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero])
  · right; right; right; right; right; refine ⟨rfl, ?_, ?_, ?_⟩ <;> (ext <;> dsimp [applyTensor, matMul3, matTranspose3, perm132, sklyaninF1, sklyaninF2, sklyaninF3] <;> simp [CommField.one_mul, CommField.zero_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero])

theorem M1_ab0_a'b'0_false {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K)
    {a b a' b' : K} (hab : InM1 a b)
    (h1 : CommField.mul a b = CommField.zero) (h2 : CommField.mul a' b' ≠ CommField.zero)
    (h : GradedIso K a b CommField.one a' b' CommField.one) : False := by
  letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
  rcases h with ⟨M, C, hM, hC, e1, e2, e3⟩
  rcases gradedIso_embed_witness hne3 hnc M C hM hC e1 e2 e3 with ⟨hMK, hCK, ee1, ee2, ee3⟩
  have hcub := gradedIso_pointCubic (embedMat M) (embedMat C) ee1 ee2 ee3
  simp only [embedK_one hne3 hnc] at hcub
  have hpc_simp : ∀ u0 u1 u2 : KTheta K,
      pointCubic (embedK a) (embedK b) CommField.one u0 u1 u2 =
      CommField.mul (embedK (CommField.add (CommField.add (CommField.mul a (CommField.mul a a)) (CommField.mul b (CommField.mul b b))) CommField.one))
                    (CommField.mul u0 (CommField.mul u1 u2)) := by
    intro u0 u1 u2
    dsimp [pointCubic]
    rw [CommField.one_mul, CommField.one_mul, CommField.mul_one,
        ← embedK_one hne3 hnc, ← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc,
        ← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc,
        ← embedK_add hne3 hnc, ← embedK_add hne3 hnc]
    have h1k : embedK (CommField.mul a b) = CommField.zero := by rw [h1]; rfl
    rw [← embedK_mul hne3 hnc, h1k, CommField.zero_mul, CommField.sub, CommField.neg_zero, CommField.add_zero]
  have hsm1 : CommField.add (CommField.add (CommField.mul a (CommField.mul a a)) (CommField.mul b (CommField.mul b b))) CommField.one ≠ CommField.zero := by
    have hs := hesse_smooth_of_inM1 hne3 hnc hab
    intro hz; rw [hz, h1] at hs; simp at hs
  have hs1k : embedK (CommField.add (CommField.add (CommField.mul a (CommField.mul a a)) (CommField.mul b (CommField.mul b b))) CommField.one) ≠ CommField.zero := by
    intro h0; exact hsm1 (congrArg KTheta.re h0)
  have hv_flex := hcub CommField.zero CommField.one (CommField.neg KTheta.theta)
  have hrhs0 : pointCubic (embedK a') (embedK b') (CommField.one : KTheta K)
      CommField.zero CommField.one (CommField.neg KTheta.theta) = CommField.zero := by
    dsimp [pointCubic]
    rw [CommField.zero_mul, CommField.mul_zero, CommField.mul_zero, CommField.zero_mul, CommField.zero_add,
        CommField.mul_one, CommField.sub, CommField.zero_add]
    have hc3 : CommField.add (CommField.one : KTheta K) (CommField.mul (CommField.neg KTheta.theta) (CommField.mul (CommField.neg KTheta.theta) (CommField.neg KTheta.theta))) = CommField.zero := by
      simp only [kt_one hne3 hnc, kt_ktheta, kt_neg hne3 hnc, kt_mul hne3 hnc, kt_add hne3 hnc, kt_zero hne3 hnc]
      congr 1 <;> exact congrArg CommField.ofInt rfl
    rw [CommField.mul_one, CommField.mul_one, hc3, CommField.mul_zero, CommField.neg_zero]
  rw [hrhs0, CommField.zero_mul] at hv_flex
  have hLHS := (CommField.mul_eq_zero hv_flex).resolve_left hMK
  rw [hpc_simp] at hLHS
  have hwprod := (CommField.mul_eq_zero hLHS).resolve_left hs1k
  have km : ∀ m0 m1 m2 : K,
      CommField.add (CommField.add (CommField.mul (embedK m0) CommField.zero) (CommField.mul (embedK m1) CommField.one))
                    (CommField.mul (embedK m2) (CommField.neg KTheta.theta)) = CommField.zero →
      m1 = CommField.zero := by
    intro m0 m1 m2 he
    rw [CommField.mul_zero, CommField.zero_add, CommField.mul_one] at he
    have he' : (⟨m1, CommField.neg m2⟩ : KTheta K) = CommField.zero := by
      rw [← he]
      change ⟨m1, CommField.neg m2⟩ = KTheta.add ⟨m1, CommField.zero⟩ (KTheta.mul ⟨m2, CommField.zero⟩ (KTheta.neg ⟨CommField.zero, CommField.one⟩))
      dsimp [KTheta.add, KTheta.mul, KTheta.neg, CommField.sub]
      congr 1 <;> simp [CommField.mul_zero, CommField.zero_mul, CommField.mul_one, CommField.add_zero, CommField.zero_add, CommField.mul_neg, CommField.neg_zero]
    exact congrArg KTheta.re he'
  have hv010 := hcub CommField.zero CommField.one CommField.zero
  have hrhs_nz : CommField.mul (pointCubic (embedK a') (embedK b') (CommField.one : KTheta K)
      CommField.zero CommField.one CommField.zero) (det3 (embedMat C)) ≠ CommField.zero := by
    have hpc : pointCubic (embedK a') (embedK b') (CommField.one : KTheta K)
        CommField.zero CommField.one CommField.zero = embedK (CommField.neg (CommField.mul a' b')) := by
      dsimp [pointCubic]
      simp only [CommField.zero_mul, CommField.mul_zero, CommField.mul_one,
          CommField.add_zero, CommField.zero_add, CommField.sub,
          ← embedK_mul hne3 hnc, ← embedK_neg hne3 hnc]
    rw [hpc]
    apply CommField.mul_ne_zero
    · intro h0; have hr := congrArg KTheta.re h0
      change CommField.neg (CommField.mul a' b') = CommField.zero at hr
      have h1' := congrArg CommField.neg hr; rw [CommField.neg_neg, CommField.neg_zero] at h1'; exact h2 h1'
    · exact hCK
  apply hrhs_nz; rw [← hv010]
  have hlhs0 : pointCubic (embedK a) (embedK b) (CommField.one : KTheta K)
      (matVec3 (embedMat M) CommField.zero CommField.one CommField.zero).1
      (matVec3 (embedMat M) CommField.zero CommField.one CommField.zero).2.1
      (matVec3 (embedMat M) CommField.zero CommField.one CommField.zero).2.2 = CommField.zero := by
    rw [hpc_simp]
    have hprod0 : CommField.mul (matVec3 (embedMat M) CommField.zero CommField.one CommField.zero).1
        (CommField.mul (matVec3 (embedMat M) CommField.zero CommField.one CommField.zero).2.1
                       (matVec3 (embedMat M) CommField.zero CommField.one CommField.zero).2.2) = CommField.zero := by
      dsimp [matVec3, embedMat] at hwprod ⊢
      simp only [CommField.mul_zero, CommField.mul_one, CommField.zero_add, CommField.add_zero, embedK_zero hne3 hnc]
      cases CommField.mul_eq_zero hwprod with
      | inl h0 =>
        have hm01 := km M.m00 M.m01 M.m02 h0
        rw [hm01, embedK_zero hne3 hnc, CommField.zero_mul]
      | inr h12 =>
        cases CommField.mul_eq_zero h12 with
        | inl h1 =>
          have hm11 := km M.m10 M.m11 M.m12 h1
          rw [hm11, embedK_zero hne3 hnc, CommField.zero_mul, CommField.mul_zero]
        | inr h2 =>
          have hm21 := km M.m20 M.m21 M.m22 h2
          rw [hm21, embedK_zero hne3 hnc, CommField.mul_zero, CommField.mul_zero]
    rw [hprod0, CommField.mul_zero]
  rw [hlhs0, CommField.mul_zero]

theorem M1_rational_iso_iff {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K)
    (a b a' b' : K) (hab : InM1 a b) (hab' : InM1 a' b') :
    GradedIso K a b CommField.one a' b' CommField.one ↔
      (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  constructor
  · intro h
    by_cases h1 : CommField.mul a b = CommField.zero <;>
    by_cases h2 : CommField.mul a' b' = CommField.zero
    · -- Both ab = 0 and a'b' = 0
      letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
      rcases h with ⟨M, C, hM, hC, e1, e2, e3⟩
      rcases gradedIso_embed_witness hne3 hnc M C hM hC e1 e2 e3 with ⟨hMK, hCK, ee1, ee2, ee3⟩
      have hcub := gradedIso_pointCubic (embedMat M) (embedMat C) ee1 ee2 ee3
      simp only [embedK_one hne3 hnc] at hcub
      have hsm1 : CommField.add (CommField.add (CommField.mul a (CommField.mul a a)) (CommField.mul b (CommField.mul b b))) CommField.one ≠ CommField.zero := by
        have hs := hesse_smooth_of_inM1 hne3 hnc hab
        intro hz; rw [hz, h1] at hs; simp at hs
      have hsm2 : CommField.add (CommField.add (CommField.mul a' (CommField.mul a' a')) (CommField.mul b' (CommField.mul b' b'))) CommField.one ≠ CommField.zero := by
        have hs := hesse_smooth_of_inM1 hne3 hnc hab'
        intro hz; rw [hz, h2] at hs; simp at hs
      have hprod_eq : ∀ v0 v1 v2 : KTheta K,
          let w := matVec3 (embedMat M) v0 v1 v2
          CommField.mul w.1 (CommField.mul w.2.1 w.2.2) = CommField.zero ↔
          CommField.mul v0 (CommField.mul v1 v2) = CommField.zero := by
        intro v0 v1 v2
        have hc := hcub v0 v1 v2
        have hpc_simp : ∀ x y : K, CommField.mul x y = CommField.zero → ∀ u0 u1 u2 : KTheta K,
            pointCubic (embedK x) (embedK y) CommField.one u0 u1 u2 =
            CommField.mul (embedK (CommField.add (CommField.add (CommField.mul x (CommField.mul x x)) (CommField.mul y (CommField.mul y y))) CommField.one))
                          (CommField.mul u0 (CommField.mul u1 u2)) := by
          intro x y hxy u0 u1 u2
          dsimp [pointCubic]
          rw [CommField.one_mul, CommField.one_mul, CommField.mul_one,
              ← embedK_one hne3 hnc, ← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc,
              ← embedK_mul hne3 hnc, ← embedK_mul hne3 hnc,
              ← embedK_add hne3 hnc, ← embedK_add hne3 hnc]
          have hxyk : embedK (CommField.mul x y) = CommField.zero := by rw [hxy]; rfl
          rw [← embedK_mul hne3 hnc, hxyk, CommField.zero_mul, CommField.sub, CommField.neg_zero, CommField.add_zero]
        rw [hpc_simp a b h1, hpc_simp a' b' h2] at hc
        have hdM : det3 (embedMat M) ≠ (CommField.zero : KTheta K) := hMK
        have hdC : det3 (embedMat C) ≠ (CommField.zero : KTheta K) := hCK
        have hs1k : embedK (CommField.add (CommField.add (CommField.mul a (CommField.mul a a)) (CommField.mul b (CommField.mul b b))) CommField.one) ≠ CommField.zero := by
          intro h0; exact hsm1 (congrArg KTheta.re h0)
        have hs2k : embedK (CommField.add (CommField.add (CommField.mul a' (CommField.mul a' a')) (CommField.mul b' (CommField.mul b' b'))) CommField.one) ≠ CommField.zero := by
          intro h0; exact hsm2 (congrArg KTheta.re h0)
        constructor
        · intro hw0
          rw [hw0, CommField.mul_zero, CommField.mul_zero] at hc
          exact CommField.mul_eq_zero ((CommField.mul_eq_zero hc.symm).resolve_right hdC) |>.resolve_left hs2k
        · intro hv0
          rw [hv0, CommField.mul_zero, CommField.zero_mul] at hc
          exact CommField.mul_eq_zero ((CommField.mul_eq_zero hc).resolve_left hdM) |>.resolve_left hs1k
      -- Pigeonhole over {0, 1, θ, θ^2} in KTheta K
      have h0_1 : (CommField.zero : KTheta K) ≠ CommField.one := CommField.zero_ne_one
      have h0_t : (CommField.zero : KTheta K) ≠ KTheta.theta := by
        intro h0; exact CommField.zero_ne_one (congrArg KTheta.im h0)
      have h0_t2 : (CommField.zero : KTheta K) ≠ theta2 := by
        intro h0
        have hi := congrArg KTheta.im h0
        have hi' := congrArg CommField.neg hi
        rw [show (CommField.zero : KTheta K).im = CommField.zero from rfl,
            show (theta2 : KTheta K).im = CommField.neg CommField.one from rfl,
            CommField.neg_neg, CommField.neg_zero] at hi'
        exact CommField.zero_ne_one hi'
      have h1_t : (CommField.one : KTheta K) ≠ KTheta.theta := by
        intro h0; exact CommField.zero_ne_one (congrArg KTheta.im h0)
      have h1_t2 : (CommField.one : KTheta K) ≠ theta2 := by
        intro h0
        have hi := congrArg KTheta.im h0
        have hi' := congrArg CommField.neg hi
        rw [show (CommField.one : KTheta K).im = CommField.zero from rfl,
            show (theta2 : KTheta K).im = CommField.neg CommField.one from rfl,
            CommField.neg_neg, CommField.neg_zero] at hi'
        exact CommField.zero_ne_one hi'
      have ht_t2 : (KTheta.theta : KTheta K) ≠ theta2 := by
        intro h0
        have hr := congrArg KTheta.re h0
        have hr' := congrArg CommField.neg hr
        rw [show (KTheta.theta : KTheta K).re = CommField.zero from rfl,
            show (theta2 : KTheta K).re = CommField.neg CommField.one from rfl,
            CommField.neg_neg, CommField.neg_zero] at hr'
        exact CommField.zero_ne_one hr'
      have kill_lin : ∀ (u v : K), ∀ s1 s2 : KTheta K, s1 ≠ s2 →
          CommField.add (embedK u) (CommField.mul (embedK v) s1) = CommField.zero →
          CommField.add (embedK u) (CommField.mul (embedK v) s2) = CommField.zero →
          u = CommField.zero ∧ v = CommField.zero := by
        intro u v s1 s2 hne e1' e2'
        have hsub : CommField.mul (embedK v) (CommField.sub s1 s2) = CommField.zero := by
          let env : Nat → KTheta K := fun i => match i with | 0 => embedK u | 1 => embedK v | 2 => s1 | _ => s2
          have hre : CommField.sub (CommField.add (embedK u) (CommField.mul (embedK v) s1))
                                   (CommField.add (embedK u) (CommField.mul (embedK v) s2)) =
                     CommField.mul (embedK v) (CommField.sub s1 s2) :=
            PolyRefl.eq_of_norm_eq env
              (e1 := .sub (.add (.var 0) (.mul (.var 1) (.var 2))) (.add (.var 0) (.mul (.var 1) (.var 3))))
              (e2 := .mul (.var 1) (.sub (.var 2) (.var 3))) rfl
          rw [← hre, e1', e2']
          simp only [CommField.sub, CommField.neg_zero, CommField.add_zero]
        have hv0 : embedK v = CommField.zero := (CommField.mul_eq_zero hsub).resolve_right (fun hs => hne (CommField.eq_of_sub_eq_zero hs))
        rw [hv0, CommField.zero_mul, CommField.add_zero] at e1'
        exact ⟨congrArg KTheta.re e1', congrArg KTheta.re hv0⟩
      have pig4 : ∀ P0 P1 P2 : KTheta K → Prop,
          (∀ s, s = CommField.zero ∨ s = CommField.one ∨ s = KTheta.theta ∨ s = theta2 → P0 s ∨ P1 s ∨ P2 s) →
          (∃ s1 s2, s1 ≠ s2 ∧ P0 s1 ∧ P0 s2) ∨
          (∃ s1 s2, s1 ≠ s2 ∧ P1 s1 ∧ P1 s2) ∨
          (∃ s1 s2, s1 ≠ s2 ∧ P2 s1 ∧ P2 s2) := by
        intro P0 P1 P2 h
        rcases h CommField.zero (Or.inl rfl) with a0 | b0 | c0 <;>
        rcases h CommField.one (Or.inr (Or.inl rfl)) with a1 | b1 | c1 <;>
        rcases h KTheta.theta (Or.inr (Or.inr (Or.inl rfl))) with a2 | b2 | c2 <;>
        rcases h theta2 (Or.inr (Or.inr (Or.inr rfl))) with a3 | b3 | c3 <;>
        first
        | exact Or.inl ⟨CommField.zero, CommField.one, h0_1, a0, a1⟩
        | exact Or.inl ⟨CommField.zero, KTheta.theta, h0_t, a0, a2⟩
        | exact Or.inl ⟨CommField.zero, theta2, h0_t2, a0, a3⟩
        | exact Or.inl ⟨CommField.one, KTheta.theta, h1_t, a1, a2⟩
        | exact Or.inl ⟨CommField.one, theta2, h1_t2, a1, a3⟩
        | exact Or.inl ⟨KTheta.theta, theta2, ht_t2, a2, a3⟩
        | exact Or.inr (Or.inl ⟨CommField.zero, CommField.one, h0_1, b0, b1⟩)
        | exact Or.inr (Or.inl ⟨CommField.zero, KTheta.theta, h0_t, b0, b2⟩)
        | exact Or.inr (Or.inl ⟨CommField.zero, theta2, h0_t2, b0, b3⟩)
        | exact Or.inr (Or.inl ⟨CommField.one, KTheta.theta, h1_t, b1, b2⟩)
        | exact Or.inr (Or.inl ⟨CommField.one, theta2, h1_t2, b1, b3⟩)
        | exact Or.inr (Or.inl ⟨KTheta.theta, theta2, ht_t2, b2, b3⟩)
        | exact Or.inr (Or.inr ⟨CommField.zero, CommField.one, h0_1, c0, c1⟩)
        | exact Or.inr (Or.inr ⟨CommField.zero, KTheta.theta, h0_t, c0, c2⟩)
        | exact Or.inr (Or.inr ⟨CommField.zero, theta2, h0_t2, c0, c3⟩)
        | exact Or.inr (Or.inr ⟨CommField.one, KTheta.theta, h1_t, c1, c2⟩)
        | exact Or.inr (Or.inr ⟨CommField.one, theta2, h1_t2, c1, c3⟩)
        | exact Or.inr (Or.inr ⟨KTheta.theta, theta2, ht_t2, c2, c3⟩)
      have hcol0 : (M.m01 = CommField.zero ∧ M.m02 = CommField.zero) ∨
                   (M.m11 = CommField.zero ∧ M.m12 = CommField.zero) ∨
                   (M.m21 = CommField.zero ∧ M.m22 = CommField.zero) := by
        have h4 := pig4 (fun s => CommField.add (embedK M.m01) (CommField.mul (embedK M.m02) s) = CommField.zero)
                        (fun s => CommField.add (embedK M.m11) (CommField.mul (embedK M.m12) s) = CommField.zero)
                        (fun s => CommField.add (embedK M.m21) (CommField.mul (embedK M.m22) s) = CommField.zero) (by
          intro s _
          have hp := (hprod_eq CommField.zero CommField.one s).mpr (by simp)
          dsimp [matVec3, embedMat] at hp
          simp only [CommField.mul_zero, CommField.mul_one, CommField.zero_add, embedK_zero hne3 hnc, embedK_one hne3 hnc] at hp
          rcases CommField.mul_eq_zero hp with hw0 | hw12
          · exact Or.inl hw0
          · rcases CommField.mul_eq_zero hw12 with hw1 | hw2
            · exact Or.inr (Or.inl hw1)
            · exact Or.inr (Or.inr hw2))
        rcases h4 with ⟨s1, s2, hs, e1', e2'⟩ | ⟨s1, s2, hs, e1', e2'⟩ | ⟨s1, s2, hs, e1', e2'⟩
        · exact Or.inl (kill_lin M.m01 M.m02 s1 s2 hs e1' e2')
        · exact Or.inr (Or.inl (kill_lin M.m11 M.m12 s1 s2 hs e1' e2'))
        · exact Or.inr (Or.inr (kill_lin M.m21 M.m22 s1 s2 hs e1' e2'))
      have hcol1 : (M.m00 = CommField.zero ∧ M.m02 = CommField.zero) ∨
                   (M.m10 = CommField.zero ∧ M.m12 = CommField.zero) ∨
                   (M.m20 = CommField.zero ∧ M.m22 = CommField.zero) := by
        have h4 := pig4 (fun s => CommField.add (embedK M.m00) (CommField.mul (embedK M.m02) s) = CommField.zero)
                        (fun s => CommField.add (embedK M.m10) (CommField.mul (embedK M.m12) s) = CommField.zero)
                        (fun s => CommField.add (embedK M.m20) (CommField.mul (embedK M.m22) s) = CommField.zero) (by
          intro s _
          have hp := (hprod_eq CommField.one CommField.zero s).mpr (by simp)
          dsimp [matVec3, embedMat] at hp
          simp only [CommField.mul_zero, CommField.mul_one, CommField.zero_add, CommField.add_zero, embedK_zero hne3 hnc, embedK_one hne3 hnc] at hp
          rcases CommField.mul_eq_zero hp with hw0 | hw12
          · exact Or.inl hw0
          · rcases CommField.mul_eq_zero hw12 with hw1 | hw2
            · exact Or.inr (Or.inl hw1)
            · exact Or.inr (Or.inr hw2))
        rcases h4 with ⟨s1, s2, hs, e1', e2'⟩ | ⟨s1, s2, hs, e1', e2'⟩ | ⟨s1, s2, hs, e1', e2'⟩
        · exact Or.inl (kill_lin M.m00 M.m02 s1 s2 hs e1' e2')
        · exact Or.inr (Or.inl (kill_lin M.m10 M.m12 s1 s2 hs e1' e2'))
        · exact Or.inr (Or.inr (kill_lin M.m20 M.m22 s1 s2 hs e1' e2'))
      have hcol2 : (M.m00 = CommField.zero ∧ M.m01 = CommField.zero) ∨
                   (M.m10 = CommField.zero ∧ M.m11 = CommField.zero) ∨
                   (M.m20 = CommField.zero ∧ M.m21 = CommField.zero) := by
        have h4 := pig4 (fun s => CommField.add (embedK M.m00) (CommField.mul (embedK M.m01) s) = CommField.zero)
                        (fun s => CommField.add (embedK M.m10) (CommField.mul (embedK M.m11) s) = CommField.zero)
                        (fun s => CommField.add (embedK M.m20) (CommField.mul (embedK M.m21) s) = CommField.zero) (by
          intro s _
          have hp := (hprod_eq CommField.one s CommField.zero).mpr (by simp)
          dsimp [matVec3, embedMat] at hp
          simp only [CommField.mul_zero, CommField.mul_one, CommField.add_zero, embedK_zero hne3 hnc, embedK_one hne3 hnc] at hp
          rcases CommField.mul_eq_zero hp with hw0 | hw12
          · exact Or.inl hw0
          · rcases CommField.mul_eq_zero hw12 with hw1 | hw2
            · exact Or.inr (Or.inl hw1)
            · exact Or.inr (Or.inr hw2))
        rcases h4 with ⟨s1, s2, hs, e1', e2'⟩ | ⟨s1, s2, hs, e1', e2'⟩ | ⟨s1, s2, hs, e1', e2'⟩
        · exact Or.inl (kill_lin M.m00 M.m01 s1 s2 hs e1' e2')
        · exact Or.inr (Or.inl (kill_lin M.m10 M.m11 s1 s2 hs e1' e2'))
        · exact Or.inr (Or.inr (kill_lin M.m20 M.m21 s1 s2 hs e1' e2'))
      -- Helper to kill zero rows via det3 M != 0
      have r0_nz : ¬ (M.m00 = CommField.zero ∧ M.m01 = CommField.zero ∧ M.m02 = CommField.zero) := by
        rintro ⟨z0, z1, z2⟩; apply hM; dsimp [det3, CommField.sub]; rw [z0, z1, z2]; simp
      have r1_nz : ¬ (M.m10 = CommField.zero ∧ M.m11 = CommField.zero ∧ M.m12 = CommField.zero) := by
        rintro ⟨z0, z1, z2⟩; apply hM; dsimp [det3, CommField.sub]; rw [z0, z1, z2]; simp
      have r2_nz : ¬ (M.m20 = CommField.zero ∧ M.m21 = CommField.zero ∧ M.m22 = CommField.zero) := by
        rintro ⟨z0, z1, z2⟩; apply hM; dsimp [det3, CommField.sub]; rw [z0, z1, z2]; simp
      have hab_ne : a ≠ CommField.zero ∨ b ≠ CommField.zero := by
        apply Classical.byContradiction
        intro h0
        apply hab.2.1
        exact ⟨Classical.byContradiction (fun ha => h0 (Or.inl ha)),
               Classical.byContradiction (fun hb => h0 (Or.inr hb))⟩
      have diag_step : ∀ (d0 d1 d2 : K) (P : Mat3 K), IsPermMat3 P →
          M = matMul3 P ⟨d0, CommField.zero, CommField.zero, CommField.zero, d1, CommField.zero, CommField.zero, CommField.zero, d2⟩ →
          (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
        intro d0 d1 d2 P hP hMP
        let D : Mat3 K := ⟨d0, CommField.zero, CommField.zero, CommField.zero, d1, CommField.zero, CommField.zero, CommField.zero, d2⟩
        have hdetD : det3 D ≠ CommField.zero := by
          intro hd
          apply hM
          rw [hMP, det3_mul, hd, CommField.mul_zero]
        rw [det3_diag] at hdetD
        have hd0 : d0 ≠ CommField.zero := fun h0 => hdetD (by rw [h0, CommField.zero_mul])
        have hd1 : d1 ≠ CommField.zero := fun h0 => hdetD (by rw [h0, CommField.zero_mul, CommField.mul_zero])
        have hd2 : d2 ≠ CommField.zero := fun h0 => hdetD (by rw [h0, CommField.mul_zero, CommField.mul_zero])
        rw [hMP] at e1 e2 e3
        rw [← applyTensor_comp] at e1 e2 e3
        rcases permMat3_F_action a b hP with
          ⟨_, f1, f2, f3⟩ | ⟨_, f1, f2, f3⟩ | ⟨_, f1, f2, f3⟩ |
          ⟨_, f1, f2, f3⟩ | ⟨_, f1, f2, f3⟩ | ⟨_, f1, f2, f3⟩
        · rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
          exact Or.inl (gradedIso_diag_only_M1 hnc hab_ne h1 hd0 hd1 hd2 C e1 e2 e3)
        · rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
          let C' : Mat3 K := ⟨C.m10, C.m11, C.m12, C.m00, C.m01, C.m02, C.m20, C.m21, C.m22⟩
          exact Or.inr (gradedIso_diag_only_M1 hnc hab_ne.symm (by rw [CommField.mul_comm]; exact h1) hd0 hd1 hd2 C' e2 e1 e3)
        · rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
          let C' : Mat3 K := ⟨C.m00, C.m01, C.m02, C.m20, C.m21, C.m22, C.m10, C.m11, C.m12⟩
          exact Or.inr (gradedIso_diag_only_M1 hnc hab_ne.symm (by rw [CommField.mul_comm]; exact h1) hd0 hd1 hd2 C' e1 e3 e2)
        · rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
          let C' : Mat3 K := ⟨C.m20, C.m21, C.m22, C.m10, C.m11, C.m12, C.m00, C.m01, C.m02⟩
          exact Or.inr (gradedIso_diag_only_M1 hnc hab_ne.symm (by rw [CommField.mul_comm]; exact h1) hd0 hd1 hd2 C' e3 e2 e1)
        · rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
          let C' : Mat3 K := ⟨C.m10, C.m11, C.m12, C.m20, C.m21, C.m22, C.m00, C.m01, C.m02⟩
          exact Or.inl (gradedIso_diag_only_M1 hnc hab_ne h1 hd0 hd1 hd2 C' e2 e3 e1)
        · rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
          let C' : Mat3 K := ⟨C.m20, C.m21, C.m22, C.m00, C.m01, C.m02, C.m10, C.m11, C.m12⟩
          exact Or.inl (gradedIso_diag_only_M1 hnc hab_ne h1 hd0 hd1 hd2 C' e3 e1 e2)
      rcases hcol0 with ⟨z01, z02⟩ | ⟨z11, z12⟩ | ⟨z21, z22⟩ <;>
      rcases hcol1 with ⟨w00, w02⟩ | ⟨w10, w12⟩ | ⟨w20, w22⟩ <;>
      rcases hcol2 with ⟨u00, u01⟩ | ⟨u10, u11⟩ | ⟨u20, u21⟩
      · exact absurd ⟨w00, z01, z02⟩ r0_nz
      · exact absurd ⟨w00, z01, z02⟩ r0_nz
      · exact absurd ⟨w00, z01, z02⟩ r0_nz
      · exact absurd ⟨u00, u01, z02⟩ r0_nz
      · exact absurd ⟨w10, u11, w12⟩ r1_nz
      · -- (0, 1, 2) -> permId
        apply diag_step M.m00 M.m11 M.m22 permId (Or.inl rfl)
        ext <;> dsimp [matMul3, permId, matId3] <;> simp [z01, z02, w10, w12, u20, u21, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
      · exact absurd ⟨u00, u01, z02⟩ r0_nz
      · -- (0, 2, 1) -> perm23
        apply diag_step M.m00 M.m21 M.m12 perm23 (Or.inr (Or.inr (Or.inl rfl)))
        ext <;> dsimp [matMul3, perm23] <;> simp [z01, z02, u10, u11, w20, w22, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
      · exact absurd ⟨w20, u21, w22⟩ r2_nz
      · exact absurd ⟨w00, u01, w02⟩ r0_nz
      · exact absurd ⟨u10, z11, z12⟩ r1_nz
      · -- (1, 0, 2) -> perm12
        apply diag_step M.m10 M.m01 M.m22 perm12 (Or.inr (Or.inl rfl))
        ext <;> dsimp [matMul3, perm12, matSwapXY] <;> simp [w00, w02, z11, z12, u20, u21, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
      · exact absurd ⟨w10, z11, z12⟩ r1_nz
      · exact absurd ⟨u10, u11, z12⟩ r1_nz
      · exact absurd ⟨w10, z11, z12⟩ r1_nz
      · -- (1, 2, 0) -> perm123
        apply diag_step M.m10 M.m21 M.m02 perm123 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        ext <;> dsimp [matMul3, perm123] <;> simp [u00, u01, z11, z12, w20, w22, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
      · exact absurd ⟨u10, z11, z12⟩ r1_nz
      · exact absurd ⟨w20, u21, w22⟩ r2_nz
      · exact absurd ⟨w00, u01, w02⟩ r0_nz
      · -- (2, 0, 1) -> perm132
        apply diag_step M.m20 M.m01 M.m12 perm132 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        ext <;> dsimp [matMul3, perm132] <;> simp [w00, w02, u10, u11, z21, z22, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
      · exact absurd ⟨u20, z21, z22⟩ r2_nz
      · -- (2, 1, 0) -> perm13
        apply diag_step M.m20 M.m11 M.m02 perm13 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        ext <;> dsimp [matMul3, perm13] <;> simp [u00, u01, w10, w12, z21, z22, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
      · exact absurd ⟨w10, u11, w12⟩ r1_nz
      · exact absurd ⟨u20, u21, z22⟩ r2_nz
      · exact absurd ⟨w20, z21, z22⟩ r2_nz
      · exact absurd ⟨w20, z21, z22⟩ r2_nz
      · exact absurd ⟨u20, u21, z22⟩ r2_nz
    · -- ab = 0, a'b' ≠ 0
      exact absurd h (M1_ab0_a'b'0_false hne3 hnc hab h1 h2)
    · -- ab ≠ 0, a'b' = 0
      exact absurd (gradedIso_symm h) (M1_ab0_a'b'0_false hne3 hnc hab' h2 h1)
    · -- Both ab ≠ 0 and a'b' ≠ 0: smooth Hesse cubics!
      letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
      rcases h with ⟨M, C, hM, hC, e1, e2, e3⟩
      rcases gradedIso_embed_witness hne3 hnc M C hM hC e1 e2 e3 with ⟨_, _, ee1, ee2, ee3⟩
      have hcub := gradedIso_pointCubic (embedMat M) (embedMat C) ee1 ee2 ee3
      simp only [embedK_one hne3 hnc] at hcub
      have hpres := pointCubic_preserves_flexes hne3 hnc hab hab' h1 h2 M C hM hC hcub
      rcases hessian_rational_is_S3 hne3 hnc M hM hpres with ⟨c, hc, P, hP, rfl⟩
      exact M1_perm_action a b a' b' c hc P C hP e1 e2 e3
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact gradedIso_refl _ _ CommField.one
    · exact gradedIso_swap _ _ CommField.one

theorem M1_diag_KForm {K : Type} [CommField K] (hne3 : CharNe3 K) (hnc : NoCubeRoot1 K)
    (a : K) (hab : InM1 a a)
    (hden : CommField.add (CommField.mul (CommField.ofInt 2) a) CommField.one ≠ CommField.zero)
    (hneq : CommField.sub (CommField.add (CommField.mul (CommField.ofInt 2) (CommField.mul a a))
                                         (CommField.mul (CommField.ofInt 2) a)) CommField.one ≠ CommField.zero) :
    let a' := CommField.div (CommField.sub CommField.one a)
                (CommField.add (CommField.mul (CommField.ofInt 2) a) CommField.one)
    InM1 a' a' →
    (letI : CommField (KTheta K) := KTheta.mkField hne3 hnc
     GradedIso (KTheta K) (embedK a) (embedK a) CommField.one (embedK a') (embedK a') CommField.one) ∧
    ¬ GradedIso K a a CommField.one a' a' CommField.one := by
  intro a' hab'
  refine ⟨gradedIso_diag_M1_over_KTheta hne3 hnc a hden, ?_⟩
  rw [M1_rational_iso_iff hne3 hnc a a a' a' hab hab']
  rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;>
  · apply hneq
    have hmul : CommField.mul a (CommField.add (CommField.mul (CommField.ofInt 2) a) CommField.one) =
                CommField.sub CommField.one a := by
      dsimp [a', CommField.div] at ha
      have h1 := congrArg (fun x => CommField.mul x (CommField.add (CommField.mul (CommField.ofInt 2) a) CommField.one)) ha
      rw [CommField.mul_assoc, CommField.inv_mul hden, CommField.mul_one] at h1
      exact h1.symm
    have hs := CommField.sub_eq_zero_iff.mpr hmul
    let env : Nat → K := fun _ => a
    have hre : CommField.sub (CommField.mul a (CommField.add (CommField.mul (CommField.ofInt 2) a) CommField.one))
                             (CommField.sub CommField.one a) =
               CommField.sub (CommField.add (CommField.mul (CommField.ofInt 2) (CommField.mul a a))
                                            (CommField.mul (CommField.ofInt 2) a)) CommField.one := by
      simpa [env, PolyRefl.eval, CommField.ofInt_zero, CommField.ofInt_one] using
        PolyRefl.eq_of_norm_eq env
          (e1 := .sub (.mul (.var 0) (.add (.mul (.const 2) (.var 0)) (.const 1))) (.sub (.const 1) (.var 0)))
          (e2 := .sub (.add (.mul (.const 2) (.mul (.var 0) (.var 0))) (.mul (.const 2) (.var 0))) (.const 1)) rfl
    rw [← hre]; exact hs

end RegimeII

/-! ## 5. Characteristic 3 Complete Classification (Regime I) -/

namespace RegimeI
open Sklyanin

theorem char3_charNe2 {K : Type} [CommField K] (h3 : Char3 K) : CharNe2 K := by
  intro h2
  have h : CommField.add (CommField.ofInt 2 : K) CommField.one = CommField.zero := by
    rw [← CommField.ofInt_one, ← CommField.ofInt_add]
    exact h3
  rw [h2, CommField.zero_add] at h
  exact CommField.zero_ne_one h.symm

theorem char3_ofInt_m2_eq_one {K : Type} [CommField K] (h3 : Char3 K) :
    (CommField.ofInt (-2) : K) = CommField.one := by
  have h : CommField.add (CommField.ofInt 2 : K) CommField.one = CommField.zero := by
    rw [← CommField.ofInt_one, ← CommField.ofInt_add]
    exact h3
  have hsub := congrArg (fun x => CommField.sub x (CommField.ofInt 2)) h
  dsimp [CommField.sub] at hsub
  rw [CommField.zero_add] at hsub
  have h2m : CommField.add (CommField.add (CommField.ofInt 2 : K) CommField.one) (CommField.neg (CommField.ofInt 2)) = CommField.one := by
    let env : Nat → K := fun _ => CommField.zero
    simpa [env, PolyRefl.eval, CommField.ofInt_one] using
      PolyRefl.eq_of_norm_eq env
        (e1 := .add (.add (.const 2) (.const 1)) (.neg (.const 2)))
        (e2 := .const 1) rfl
  rw [h2m] at hsub
  exact hsub.symm

theorem not_gradedIso_001_100 {K : Type} [CommField K] :
    ¬ GradedIso K CommField.zero CommField.zero CommField.one CommField.one CommField.zero CommField.zero := by
  rintro ⟨M, C, hM, hC, e1, e2, e3⟩
  let w := matVec3 M CommField.one CommField.zero CommField.zero
  have hf : ∀ A : Mat3 K, evalQuad A w.1 w.2.1 w.2.2 =
      evalQuad (applyTensor M A) CommField.one CommField.zero CommField.zero := fun A =>
    (evalQuad_applyTensor M A CommField.one CommField.zero CommField.zero).symm
  have rep_e1 : IsOneDimRep (CommField.one : K) CommField.zero CommField.zero
      CommField.one CommField.zero CommField.zero := by
    dsimp [IsOneDimRep]; rw [evalQuad_sklyaninF1, evalQuad_sklyaninF2, evalQuad_sklyaninF3]
    simp [CommField.mul_zero, CommField.zero_mul, CommField.add_zero]
  have z1 : evalQuad (sklyaninF1 K CommField.zero CommField.zero CommField.one) w.1 w.2.1 w.2.2 = CommField.zero := by
    rw [hf, e1, evalQuad_linCombRels, rep_e1.1, rep_e1.2.1, rep_e1.2.2]
    simp [CommField.mul_zero, CommField.add_zero]
  have z2 : evalQuad (sklyaninF2 K CommField.zero CommField.zero CommField.one) w.1 w.2.1 w.2.2 = CommField.zero := by
    rw [hf, e2, evalQuad_linCombRels, rep_e1.1, rep_e1.2.1, rep_e1.2.2]
    simp [CommField.mul_zero, CommField.add_zero]
  have z3 : evalQuad (sklyaninF3 K CommField.zero CommField.zero CommField.one) w.1 w.2.1 w.2.2 = CommField.zero := by
    rw [hf, e3, evalQuad_linCombRels, rep_e1.1, rep_e1.2.1, rep_e1.2.2]
    simp [CommField.mul_zero, CommField.add_zero]
  rw [evalQuad_sklyaninF1, CommField.zero_add, CommField.zero_mul, CommField.zero_add, CommField.one_mul] at z1
  rw [evalQuad_sklyaninF2, CommField.zero_add, CommField.zero_mul, CommField.zero_add, CommField.one_mul] at z2
  rw [evalQuad_sklyaninF3, CommField.zero_add, CommField.zero_mul, CommField.zero_add, CommField.one_mul] at z3
  have hw1 : w.1 = CommField.zero := (CommField.mul_eq_zero z1).elim id id
  have hw2 : w.2.1 = CommField.zero := (CommField.mul_eq_zero z2).elim id id
  have hw3 : w.2.2 = CommField.zero := (CommField.mul_eq_zero z3).elim id id
  have hvec : matVec3 M CommField.one CommField.zero CommField.zero = matVec3 M CommField.zero CommField.zero CommField.zero := by
    have hz : matVec3 M CommField.zero CommField.zero CommField.zero = (CommField.zero, CommField.zero, CommField.zero) := by
      dsimp [matVec3]; simp [CommField.mul_zero, CommField.add_zero]
    rw [hz]
    exact Prod.ext hw1 (Prod.ext hw2 hw3)
  exact CommField.zero_ne_one (matVec3_inj hM hvec).1.symm

theorem not_gradedIso_001_main {K : Type} [CommField K] (hnc : NoCubeRoot1 K) {a b : K}
    (hne : a ≠ CommField.zero ∨ b ≠ CommField.zero)
    (hn11 : ¬ (a = CommField.one ∧ b = CommField.one)) :
    ¬ GradedIso K CommField.zero CommField.zero CommField.one a b CommField.one := by
  rintro ⟨M, C, hM, hC, e1, e2, e3⟩
  have hd0 : C.m00 ≠ CommField.zero ∨ C.m01 ≠ CommField.zero ∨ C.m02 ≠ CommField.zero := by
    apply Classical.byContradiction
    intro h0; apply hC
    have c0 : C.m00 = CommField.zero := Classical.byContradiction fun hn => h0 (Or.inl hn)
    have c1 : C.m01 = CommField.zero := Classical.byContradiction fun hn => h0 (Or.inr (Or.inl hn))
    have c2 : C.m02 = CommField.zero := Classical.byContradiction fun hn => h0 (Or.inr (Or.inr hn))
    dsimp [det3]; rw [c0, c1, c2]; simp [CommField.zero_mul, CommField.sub, CommField.neg_zero, CommField.add_zero]
  have hm : AllMinors2Zero (linCombRels C.m00 C.m01 C.m02 a b CommField.one) := by
    rw [← e1]
    apply allMinors2Zero_applyTensor
    dsimp [AllMinors2Zero, sklyaninF1]
    simp [CommField.mul_zero, CommField.zero_mul]
  dsimp [AllMinors2Zero, linCombRels, relMatAdd, relMatScale, matScale3, sklyaninF1, sklyaninF2, sklyaninF3] at hm
  simp only [CommField.mul_one, CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at hm
  rcases hm with ⟨m01, m02, m03, m10, m11, m12, m20, m21, m22⟩
  by_cases ha : a = CommField.zero
  · have hb : b ≠ CommField.zero := hne.resolve_left (fun h => h ha)
    simp only [ha, CommField.mul_zero, CommField.zero_mul] at m10 m03 m21
    have hc0 : C.m00 = CommField.zero := by
      have h00 : CommField.mul (CommField.mul C.m00 C.m00) b = CommField.zero := by
        rw [CommField.mul_assoc, m10]
      exact (CommField.mul_eq_zero ((CommField.mul_eq_zero h00).resolve_right hb)).elim id id
    have hc1 : C.m01 = CommField.zero := by
      have h11 : CommField.mul (CommField.mul C.m01 C.m01) b = CommField.zero := by
        have h : CommField.mul (CommField.mul C.m01 C.m01) b = CommField.mul (CommField.mul C.m01 b) C.m01 := by ac_rfl
        rw [h, ← m03]
      exact (CommField.mul_eq_zero ((CommField.mul_eq_zero h11).resolve_right hb)).elim id id
    have hc2 : C.m02 = CommField.zero := by
      have h22 : CommField.mul (CommField.mul C.m02 C.m02) b = CommField.zero := by
        have h : CommField.mul (CommField.mul C.m02 C.m02) b = CommField.mul (CommField.mul C.m02 b) C.m02 := by ac_rfl
        rw [h, m21]
      exact (CommField.mul_eq_zero ((CommField.mul_eq_zero h22).resolve_right hb)).elim id id
    rcases hd0 with h | h | h
    · exact h hc0
    · exact h hc1
    · exact h hc2
  · by_cases hb : b = CommField.zero
    · simp only [hb, CommField.mul_zero, CommField.zero_mul] at m02 m12 m20
      have hc0 : C.m00 = CommField.zero := by
        have h00 : CommField.mul (CommField.mul C.m00 C.m00) a = CommField.zero := by
          rw [CommField.mul_assoc, m02]
        exact (CommField.mul_eq_zero ((CommField.mul_eq_zero h00).resolve_right ha)).elim id id
      have hc1 : C.m01 = CommField.zero := by
        have h11 : CommField.mul (CommField.mul C.m01 C.m01) a = CommField.zero := by
          rw [CommField.mul_assoc, ← m20]
        exact (CommField.mul_eq_zero ((CommField.mul_eq_zero h11).resolve_right ha)).elim id id
      have hc2 : C.m02 = CommField.zero := by
        have h22 : CommField.mul (CommField.mul C.m02 C.m02) a = CommField.zero := by
          have h : CommField.mul (CommField.mul C.m02 C.m02) a = CommField.mul (CommField.mul C.m02 a) C.m02 := by ac_rfl
          rw [h, m12]
        exact (CommField.mul_eq_zero ((CommField.mul_eq_zero h22).resolve_right ha)).elim id id
      rcases hd0 with h | h | h
      · exact h hc0
      · exact h hc1
      · exact h hc2
    · have hab_nz : CommField.mul a b ≠ CommField.zero := CommField.mul_ne_zero ha hb
      have hc_prod1 : CommField.mul (CommField.mul a b) (CommField.mul C.m02 (CommField.mul C.m02 C.m02)) =
          CommField.mul C.m00 (CommField.mul C.m01 C.m02) := by
        have h := congrArg (fun x => CommField.mul x C.m02) m01
        have hs : CommField.mul (CommField.mul C.m00 C.m01) C.m02 = CommField.mul C.m00 (CommField.mul C.m01 C.m02) := by ac_rfl
        have hr : CommField.mul (CommField.mul (CommField.mul C.m02 a) (CommField.mul C.m02 b)) C.m02 =
            CommField.mul (CommField.mul a b) (CommField.mul C.m02 (CommField.mul C.m02 C.m02)) := by ac_rfl
        rw [← hr, ← h, hs]
      have hc_prod2 : CommField.mul (CommField.mul a b) (CommField.mul C.m01 (CommField.mul C.m01 C.m01)) =
          CommField.mul C.m00 (CommField.mul C.m01 C.m02) := by
        have h := congrArg (fun x => CommField.mul x C.m01) m11
        have hs : CommField.mul (CommField.mul C.m00 C.m02) C.m01 = CommField.mul C.m00 (CommField.mul C.m01 C.m02) := by ac_rfl
        have hr : CommField.mul (CommField.mul (CommField.mul C.m01 b) (CommField.mul C.m01 a)) C.m01 =
            CommField.mul (CommField.mul a b) (CommField.mul C.m01 (CommField.mul C.m01 C.m01)) := by ac_rfl
        rw [← hr, ← h, hs]
      have hc_prod3 : CommField.mul (CommField.mul a b) (CommField.mul C.m00 (CommField.mul C.m00 C.m00)) =
          CommField.mul C.m00 (CommField.mul C.m01 C.m02) := by
        have h := congrArg (fun x => CommField.mul x C.m00) m22
        have hs : CommField.mul (CommField.mul C.m01 C.m02) C.m00 = CommField.mul C.m00 (CommField.mul C.m01 C.m02) := by ac_rfl
        have hr : CommField.mul (CommField.mul (CommField.mul C.m00 a) (CommField.mul C.m00 b)) C.m00 =
            CommField.mul (CommField.mul a b) (CommField.mul C.m00 (CommField.mul C.m00 C.m00)) := by ac_rfl
        rw [← hr, ← h, hs]
      have hc02 : C.m02 = C.m00 := cube_eq_cube_of_noCubeRoot1 hnc
        (CommField.mul_left_cancel hab_nz (hc_prod1.trans hc_prod3.symm))
      have hc01 : C.m01 = C.m00 := cube_eq_cube_of_noCubeRoot1 hnc
        (CommField.mul_left_cancel hab_nz (hc_prod2.trans hc_prod3.symm))
      rw [hc01, hc02] at hd0 m01 m02
      have hc0_nz : C.m00 ≠ CommField.zero := by
        rcases hd0 with h | h | h <;> exact h
      have hc00_nz : CommField.mul C.m00 C.m00 ≠ CommField.zero := CommField.mul_ne_zero hc0_nz hc0_nz
      have hab1 : CommField.mul a b = CommField.one := by
        have hm' : CommField.mul (CommField.mul C.m00 C.m00) CommField.one =
            CommField.mul (CommField.mul C.m00 C.m00) (CommField.mul a b) := by
          rw [CommField.mul_one]
          have h : CommField.mul (CommField.mul C.m00 a) (CommField.mul C.m00 b) =
              CommField.mul (CommField.mul C.m00 C.m00) (CommField.mul a b) := by ac_rfl
          rw [← h, ← m01]
        exact (CommField.mul_left_cancel hc00_nz hm').symm
      have hab2 : a = CommField.mul b b := by
        have hm' : CommField.mul (CommField.mul C.m00 C.m00) a =
            CommField.mul (CommField.mul C.m00 C.m00) (CommField.mul b b) := by
          have h1 : CommField.mul (CommField.mul C.m00 C.m00) a = CommField.mul C.m00 (CommField.mul C.m00 a) := by ac_rfl
          have h2 : CommField.mul (CommField.mul C.m00 b) (CommField.mul C.m00 b) = CommField.mul (CommField.mul C.m00 C.m00) (CommField.mul b b) := by ac_rfl
          rw [h1, m02, h2]
        exact CommField.mul_left_cancel hc00_nz hm'
      have hb3 : CommField.mul b (CommField.mul b b) = CommField.one := by
        rw [← hab2, CommField.mul_comm b a]; exact hab1
      have hb1 : b = CommField.one := hnc b hb3
      have ha1 : a = CommField.one := by rw [hab2, hb1, CommField.mul_one]
      exact hn11 ⟨ha1, hb1⟩

theorem char3_intermediate_110_not_111 {K : Type} [CommField K] (h3 : Char3 K) :
    ¬ GradedIso K CommField.one CommField.one CommField.zero CommField.one CommField.one CommField.one := by
  have h := not_gradedIso_110_11m2 (char3_charNe2 h3) (char3_noCubeRoot1 h3)
  rwa [char3_ofInt_m2_eq_one h3] at h

theorem oneDimRep_main_none {K : Type} [CommField K] (h3 : Char3 K) {p q r a b c : K}
    (hr : r ≠ CommField.zero) (hs : CommField.add (CommField.add p q) r ≠ CommField.zero)
    (hrep : IsOneDimRep p q r a b c) :
    a = CommField.zero ∧ b = CommField.zero ∧ c = CommField.zero := by
  rcases hrep with ⟨e1, e2, e3⟩
  rw [evalQuad_sklyaninF1] at e1
  rw [evalQuad_sklyaninF2] at e2
  rw [evalQuad_sklyaninF3] at e3
  have ha3 : CommField.mul r (CommField.mul a (CommField.mul a a)) =
      CommField.neg (CommField.mul (CommField.add p q) (CommField.mul a (CommField.mul b c))) := by
    have ha := congrArg (fun x => CommField.mul a x) e1
    rw [CommField.mul_zero, CommField.left_distrib] at ha
    have ha' : CommField.add (CommField.mul (CommField.add p q) (CommField.mul a (CommField.mul b c)))
        (CommField.mul r (CommField.mul a (CommField.mul a a))) = CommField.zero := by
      rw [← ha]; ac_rfl
    exact (CommField.neg_eq_of_add_eq_zero ha').symm
  have hb3 : CommField.mul r (CommField.mul b (CommField.mul b b)) =
      CommField.neg (CommField.mul (CommField.add p q) (CommField.mul a (CommField.mul b c))) := by
    have hb := congrArg (fun x => CommField.mul b x) e2
    rw [CommField.mul_zero, CommField.left_distrib] at hb
    have hb' : CommField.add (CommField.mul (CommField.add p q) (CommField.mul a (CommField.mul b c)))
        (CommField.mul r (CommField.mul b (CommField.mul b b))) = CommField.zero := by
      rw [← hb]; ac_rfl
    exact (CommField.neg_eq_of_add_eq_zero hb').symm
  have hc3 : CommField.mul r (CommField.mul c (CommField.mul c c)) =
      CommField.neg (CommField.mul (CommField.add p q) (CommField.mul a (CommField.mul b c))) := by
    have hc := congrArg (fun x => CommField.mul c x) e3
    rw [CommField.mul_zero, CommField.left_distrib] at hc
    have hc' : CommField.add (CommField.mul (CommField.add p q) (CommField.mul a (CommField.mul b c)))
        (CommField.mul r (CommField.mul c (CommField.mul c c))) = CommField.zero := by
      rw [← hc]; ac_rfl
    exact (CommField.neg_eq_of_add_eq_zero hc').symm
  have hnc := char3_noCubeRoot1 h3
  have hab : a = b := cube_eq_cube_of_noCubeRoot1 hnc (CommField.mul_left_cancel hr (ha3.trans hb3.symm))
  have hbc : b = c := cube_eq_cube_of_noCubeRoot1 hnc (CommField.mul_left_cancel hr (hb3.trans hc3.symm))
  rw [← hab, ← hbc, ← hab] at e1
  have hsum : CommField.mul (CommField.add (CommField.add p q) r) (CommField.mul a a) = CommField.zero := by
    rw [CommField.right_distrib, e1]
  have ha2 : CommField.mul a a = CommField.zero := (CommField.mul_eq_zero hsum).resolve_left hs
  have ha0 : a = CommField.zero := (CommField.mul_eq_zero ha2).elim id id
  exact ⟨ha0, by rw [← hab, ha0], by rw [← hbc, ← hab, ha0]⟩

private theorem transport_oneDimRep {K : Type} [CommField K] {p q r p' q' r' : K}
    (M C : Mat3 K)
    (e1 : applyTensor M (sklyaninF1 K p q r) = linCombRels C.m00 C.m01 C.m02 p' q' r')
    (e2 : applyTensor M (sklyaninF2 K p q r) = linCombRels C.m10 C.m11 C.m12 p' q' r')
    (e3 : applyTensor M (sklyaninF3 K p q r) = linCombRels C.m20 C.m21 C.m22 p' q' r')
    {v0 v1 v2 : K} (hrep : IsOneDimRep p' q' r' v0 v1 v2) :
    let w := matVec3 M v0 v1 v2
    IsOneDimRep p q r w.1 w.2.1 w.2.2 := by
  intro w
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [← evalQuad_applyTensor M _ v0 v1 v2]
    first | rw [e1] | rw [e2] | rw [e3]
    rw [evalQuad_linCombRels, hrep.1, hrep.2.1, hrep.2.2]
    simp [CommField.mul_zero, CommField.add_zero]

theorem not_gradedIso_r0_main_char3 {K : Type} [CommField K] (h3 : Char3 K)
    {q a b : K} (hs : CommField.add (CommField.add a b) CommField.one ≠ CommField.zero) :
    ¬ GradedIso K a b CommField.one CommField.one q CommField.zero := by
  rintro ⟨M, C, hM, hC, e1, e2, e3⟩
  have rep_e1 : IsOneDimRep (CommField.one : K) q CommField.zero CommField.one CommField.zero CommField.zero := by
    dsimp [IsOneDimRep]; rw [evalQuad_sklyaninF1, evalQuad_sklyaninF2, evalQuad_sklyaninF3]
    simp [CommField.mul_zero, CommField.zero_mul, CommField.add_zero]
  have hw := transport_oneDimRep M C e1 e2 e3 rep_e1
  have h0 := oneDimRep_main_none h3 CommField.zero_ne_one.symm hs hw
  have hvec : matVec3 M CommField.one CommField.zero CommField.zero =
      matVec3 M CommField.zero CommField.zero CommField.zero := by
    have hz : matVec3 M CommField.zero CommField.zero CommField.zero = (CommField.zero, CommField.zero, CommField.zero) := by
      dsimp [matVec3]; simp [CommField.mul_zero, CommField.add_zero]
    rw [hz]
    exact Prod.ext h0.1 (Prod.ext h0.2.1 h0.2.2)
  exact CommField.zero_ne_one (matVec3_inj hM hvec).1.symm

theorem not_gradedIso_sum0_main_char3 {K : Type} [CommField K] (h3 : Char3 K)
    {p q a b : K} (hs : CommField.add (CommField.add a b) CommField.one ≠ CommField.zero) :
    ¬ GradedIso K a b CommField.one p q (CommField.neg (CommField.add p q)) := by
  rintro ⟨M, C, hM, hC, e1, e2, e3⟩
  have rep_111 : IsOneDimRep p q (CommField.neg (CommField.add p q)) CommField.one CommField.one CommField.one := by
    dsimp [IsOneDimRep]; rw [evalQuad_sklyaninF1, evalQuad_sklyaninF2, evalQuad_sklyaninF3]
    simp [CommField.mul_one, CommField.add_neg]
  have hw := transport_oneDimRep M C e1 e2 e3 rep_111
  have h0 := oneDimRep_main_none h3 CommField.zero_ne_one.symm hs hw
  have hvec : matVec3 M CommField.one CommField.one CommField.one =
      matVec3 M CommField.zero CommField.zero CommField.zero := by
    have hz : matVec3 M CommField.zero CommField.zero CommField.zero = (CommField.zero, CommField.zero, CommField.zero) := by
      dsimp [matVec3]; simp [CommField.mul_zero, CommField.add_zero]
    rw [hz]
    exact Prod.ext h0.1 (Prod.ext h0.2.1 h0.2.2)
  exact CommField.zero_ne_one (matVec3_inj hM hvec).1.symm

theorem not_gradedIso_r0_sum0_char3 {K : Type} [CommField K] (h3 : Char3 K)
    {q p' q' : K} (hq : CommField.add CommField.one q ≠ CommField.zero)
    (hr' : CommField.add p' q' ≠ CommField.zero) :
    ¬ GradedIso K p' q' (CommField.neg (CommField.add p' q')) CommField.one q CommField.zero := by
  rintro ⟨M, C, hM, hC, e1, e2, e3⟩
  have hr'_nz : CommField.neg (CommField.add p' q') ≠ CommField.zero := by
    intro h0; exact hr' (by have := congrArg CommField.neg h0; rw [CommField.neg_neg, CommField.neg_zero] at this; exact this)
  have oneDim_sum0 : ∀ v0 v1 v2 : K,
      IsOneDimRep p' q' (CommField.neg (CommField.add p' q')) v0 v1 v2 → v0 = v1 ∧ v1 = v2 := by
    intro v0 v1 v2 ⟨f1, f2, f3⟩
    rw [evalQuad_sklyaninF1] at f1
    rw [evalQuad_sklyaninF2] at f2
    rw [evalQuad_sklyaninF3] at f3
    have ha3 : CommField.mul (CommField.neg (CommField.add p' q')) (CommField.mul v0 (CommField.mul v0 v0)) =
        CommField.neg (CommField.mul (CommField.add p' q') (CommField.mul v0 (CommField.mul v1 v2))) := by
      have ha := congrArg (fun x => CommField.mul v0 x) f1
      rw [CommField.mul_zero, CommField.left_distrib] at ha
      have ha' : CommField.add (CommField.mul (CommField.add p' q') (CommField.mul v0 (CommField.mul v1 v2)))
          (CommField.mul (CommField.neg (CommField.add p' q')) (CommField.mul v0 (CommField.mul v0 v0))) = CommField.zero := by
        rw [← ha]; ac_rfl
      exact (CommField.neg_eq_of_add_eq_zero ha').symm
    have hb3 : CommField.mul (CommField.neg (CommField.add p' q')) (CommField.mul v1 (CommField.mul v1 v1)) =
        CommField.neg (CommField.mul (CommField.add p' q') (CommField.mul v0 (CommField.mul v1 v2))) := by
      have hb := congrArg (fun x => CommField.mul v1 x) f2
      rw [CommField.mul_zero, CommField.left_distrib] at hb
      have hb' : CommField.add (CommField.mul (CommField.add p' q') (CommField.mul v0 (CommField.mul v1 v2)))
          (CommField.mul (CommField.neg (CommField.add p' q')) (CommField.mul v1 (CommField.mul v1 v1))) = CommField.zero := by
        rw [← hb]; ac_rfl
      exact (CommField.neg_eq_of_add_eq_zero hb').symm
    have hc3 : CommField.mul (CommField.neg (CommField.add p' q')) (CommField.mul v2 (CommField.mul v2 v2)) =
        CommField.neg (CommField.mul (CommField.add p' q') (CommField.mul v0 (CommField.mul v1 v2))) := by
      have hc := congrArg (fun x => CommField.mul v2 x) f3
      rw [CommField.mul_zero, CommField.left_distrib] at hc
      have hc' : CommField.add (CommField.mul (CommField.add p' q') (CommField.mul v0 (CommField.mul v1 v2)))
          (CommField.mul (CommField.neg (CommField.add p' q')) (CommField.mul v2 (CommField.mul v2 v2))) = CommField.zero := by
        rw [← hc]; ac_rfl
      exact (CommField.neg_eq_of_add_eq_zero hc').symm
    have hnc := char3_noCubeRoot1 h3
    exact ⟨cube_eq_cube_of_noCubeRoot1 hnc (CommField.mul_left_cancel hr'_nz (ha3.trans hb3.symm)),
           cube_eq_cube_of_noCubeRoot1 hnc (CommField.mul_left_cancel hr'_nz (hb3.trans hc3.symm))⟩
  have rep_e1 : IsOneDimRep (CommField.one : K) q CommField.zero CommField.one CommField.zero CommField.zero := by
    dsimp [IsOneDimRep]; rw [evalQuad_sklyaninF1, evalQuad_sklyaninF2, evalQuad_sklyaninF3]
    simp [CommField.mul_zero, CommField.zero_mul, CommField.add_zero]
  have rep_e2 : IsOneDimRep (CommField.one : K) q CommField.zero CommField.zero CommField.one CommField.zero := by
    dsimp [IsOneDimRep]; rw [evalQuad_sklyaninF1, evalQuad_sklyaninF2, evalQuad_sklyaninF3]
    simp [CommField.mul_zero, CommField.zero_mul, CommField.add_zero]
  have hw1 := oneDim_sum0 _ _ _ (transport_oneDimRep M C e1 e2 e3 rep_e1)
  have hw2 := oneDim_sum0 _ _ _ (transport_oneDimRep M C e1 e2 e3 rep_e2)
  let w1 := matVec3 M CommField.one CommField.zero CommField.zero
  let w2 := matVec3 M CommField.zero CommField.one CommField.zero
  have hlin : matVec3 M w2.1 (CommField.neg w1.1) CommField.zero =
      matVec3 M CommField.zero CommField.zero CommField.zero := by
    have hz : matVec3 M CommField.zero CommField.zero CommField.zero = (CommField.zero, CommField.zero, CommField.zero) := by
      dsimp [matVec3]; simp [CommField.mul_zero, CommField.add_zero]
    rw [hz]
    dsimp [w1, w2, matVec3] at hw1 hw2 ⊢
    simp only [CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero, CommField.mul_neg] at hw1 hw2 ⊢
    rcases hw1 with ⟨h10, h12⟩
    rcases hw2 with ⟨h20, h22⟩
    have cancel : ∀ u v : K, CommField.add (CommField.mul u v) (CommField.neg (CommField.mul v u)) = CommField.zero := by
      intro u v; rw [CommField.mul_comm u v, CommField.add_neg]
    refine Prod.ext (cancel M.m00 M.m01) (Prod.ext ?_ ?_)
    · rw [← h10, ← h20]; exact cancel M.m00 M.m01
    · rw [← h12, ← h10, ← h22, ← h20]; exact cancel M.m00 M.m01
  have hinj := matVec3_inj hM hlin
  have hm00 : M.m00 = CommField.zero := by
    have h0 := congrArg CommField.neg hinj.2.1
    rw [CommField.neg_neg, CommField.neg_zero] at h0
    dsimp [w1, matVec3] at h0
    simp only [CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero] at h0
    exact h0
  have hm10 : M.m10 = CommField.zero := by
    dsimp [w1, matVec3] at hw1; simp only [CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero] at hw1
    rw [← hw1.1, hm00]
  have hm20 : M.m20 = CommField.zero := by
    dsimp [w1, matVec3] at hw1; simp only [CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero] at hw1
    rw [← hw1.2, ← hw1.1, hm00]
  apply hM
  dsimp [det3, CommField.sub]
  rw [hm00, hm10, hm20]
  simp [CommField.zero_mul, CommField.mul_zero, CommField.neg_zero, CommField.add_zero]

theorem not_gradedIso_1m10_1q0 {K : Type} [CommField K] {q : K} (hq : CommField.add CommField.one q ≠ CommField.zero) :
    ¬ GradedIso K CommField.one (CommField.neg CommField.one) CommField.zero CommField.one q CommField.zero := by
  rintro ⟨M, C, hM, hC, e1, e2, e3⟩
  have hne1 : ∀ v0 v1 v2 : K,
      evalQuad (applyTensor M (sklyaninF1 K CommField.one (CommField.neg CommField.one) CommField.zero)) v0 v1 v2 = CommField.zero := by
    intro v0 v1 v2
    rw [evalQuad_applyTensor, evalQuad_sklyaninF1, CommField.add_neg, CommField.zero_mul, CommField.zero_mul, CommField.zero_add]
  have hf1 : ∀ v0 v1 v2 : K,
      evalQuad (linCombRels C.m00 C.m01 C.m02 CommField.one q CommField.zero) v0 v1 v2 = CommField.zero := by
    intro v0 v1 v2; rw [← e1]; exact hne1 v0 v1 v2
  have hf2 : ∀ v0 v1 v2 : K,
      evalQuad (linCombRels C.m10 C.m11 C.m12 CommField.one q CommField.zero) v0 v1 v2 = CommField.zero := by
    intro v0 v1 v2; rw [← e2]
    rw [evalQuad_applyTensor, evalQuad_sklyaninF2, CommField.add_neg, CommField.zero_mul, CommField.zero_mul, CommField.zero_add]
  have hf3 : ∀ v0 v1 v2 : K,
      evalQuad (linCombRels C.m20 C.m21 C.m22 CommField.one q CommField.zero) v0 v1 v2 = CommField.zero := by
    intro v0 v1 v2; rw [← e3]
    rw [evalQuad_applyTensor, evalQuad_sklyaninF3, CommField.add_neg, CommField.zero_mul, CommField.zero_mul, CommField.zero_add]
  have h111_0 : ∀ c0 c1 c2 : K,
      evalQuad (linCombRels c0 c1 c2 CommField.one q CommField.zero) CommField.one CommField.one CommField.one = CommField.zero →
      CommField.add (CommField.add c0 c1) c2 = CommField.zero := by
    intro c0 c1 c2 h
    rw [evalQuad_linCombRels, evalQuad_sklyaninF1, evalQuad_sklyaninF2, evalQuad_sklyaninF3] at h
    simp only [CommField.mul_one, CommField.zero_mul, CommField.add_zero] at h
    have hfac : CommField.mul (CommField.add CommField.one q) (CommField.add (CommField.add c0 c1) c2) = CommField.zero := by
      rw [← h]; simp only [CommField.left_distrib, CommField.right_distrib]; ac_rfl
    exact (CommField.mul_eq_zero hfac).resolve_left hq
  -- In fact look at (0,1,1), (1,0,1), (1,1,0) on f1!
  have k_row : ∀ c0 c1 c2 : K,
      (∀ v0 v1 v2 : K, evalQuad (linCombRels c0 c1 c2 CommField.one q CommField.zero) v0 v1 v2 = CommField.zero) →
      c0 = CommField.zero ∧ c1 = CommField.zero ∧ c2 = CommField.zero := by
    intro c0 c1 c2 hall
    have h011 := hall CommField.zero CommField.one CommField.one
    have h101 := hall CommField.one CommField.zero CommField.one
    have h110 := hall CommField.one CommField.one CommField.zero
    rw [evalQuad_linCombRels, evalQuad_sklyaninF1, evalQuad_sklyaninF2, evalQuad_sklyaninF3] at h011 h101 h110
    simp only [CommField.mul_one, CommField.mul_zero, CommField.zero_mul, CommField.add_zero, CommField.zero_add] at h011 h101 h110
    exact ⟨(CommField.mul_eq_zero h011).resolve_right hq,
           (CommField.mul_eq_zero h101).resolve_right hq,
           (CommField.mul_eq_zero h110).resolve_right hq⟩
  rcases k_row C.m00 C.m01 C.m02 hf1 with ⟨z0, z1, z2⟩
  apply hC; dsimp [det3]; rw [z0, z1, z2]; simp [CommField.zero_mul, CommField.sub, CommField.neg_zero, CommField.add_zero]

private theorem evalQuad_applyTensor_diag_B {K : Type} [CommField K] (d0 d1 d2 q q' : K)
    (C : Mat3 K)
    (e1 : applyTensor ⟨d0, CommField.zero, CommField.zero, CommField.zero, d1, CommField.zero, CommField.zero, CommField.zero, d2⟩
                      (sklyaninF1 K CommField.one q CommField.zero) =
          linCombRels C.m00 C.m01 C.m02 CommField.one q' CommField.zero)
    (hd1 : d1 ≠ CommField.zero) (hd2 : d2 ≠ CommField.zero) :
    q' = q := by
  have h12 := congrArg Mat3.m12 e1
  have h21 := congrArg Mat3.m21 e1
  dsimp [applyTensor, matMul3, matTranspose3, linCombRels, relMatAdd, relMatScale, matScale3,
         sklyaninF1, sklyaninF2, sklyaninF3] at h12 h21
  simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul,
             CommField.zero_add, CommField.add_zero] at h12 h21
  have hd12 : CommField.mul d1 d2 ≠ CommField.zero := CommField.mul_ne_zero hd1 hd2
  have hmul : CommField.mul (CommField.mul d1 d2) q' = CommField.mul (CommField.mul d1 d2) q := by
    have h1 : CommField.mul (CommField.mul d1 d2) q' = CommField.mul C.m00 q' := by rw [← h12]
    have h2 : CommField.mul (CommField.mul d1 d2) q = CommField.mul d2 (CommField.mul q d1) := by ac_rfl
    rw [h1, h2, h21]
  exact CommField.mul_left_cancel hd12 hmul

theorem quantumPoly_iso_iff {K : Type} [CommField K] {q q' : K}
    (hq0 : q ≠ CommField.zero) (hq0' : q' ≠ CommField.zero)
    (hq1 : CommField.add CommField.one q ≠ CommField.zero)
    (hq1' : CommField.add CommField.one q' ≠ CommField.zero) :
    GradedIso K CommField.one q CommField.zero CommField.one q' CommField.zero ↔
      (q' = q ∨ CommField.mul q q' = CommField.one) := by
  constructor
  · intro h
    rcases h with ⟨M, C, hM, hC, e1, e2, e3⟩
    have oneDim_B : ∀ p v0 v1 v2 : K, CommField.add CommField.one p ≠ CommField.zero →
        IsOneDimRep CommField.one p CommField.zero v0 v1 v2 →
        (v1 = CommField.zero ∧ v2 = CommField.zero) ∨
        (v0 = CommField.zero ∧ v2 = CommField.zero) ∨
        (v0 = CommField.zero ∧ v1 = CommField.zero) := by
      intro p v0 v1 v2 hp ⟨f1, f2, f3⟩
      rw [evalQuad_sklyaninF1] at f1
      rw [evalQuad_sklyaninF2] at f2
      rw [evalQuad_sklyaninF3] at f3
      simp only [CommField.zero_mul, CommField.add_zero] at f1 f2 f3
      have h12 : CommField.mul v1 v2 = CommField.zero := (CommField.mul_eq_zero f1).resolve_left hp
      have h20 : CommField.mul v2 v0 = CommField.zero := (CommField.mul_eq_zero f2).resolve_left hp
      have h01 : CommField.mul v0 v1 = CommField.zero := (CommField.mul_eq_zero f3).resolve_left hp
      cases CommField.mul_eq_zero h01 with
      | inl hz0 =>
        cases CommField.mul_eq_zero h12 with
        | inl hz1 => exact Or.inr (Or.inr ⟨hz0, hz1⟩)
        | inr hz2 => exact Or.inr (Or.inl ⟨hz0, hz2⟩)
      | inr hz1 =>
        cases CommField.mul_eq_zero h20 with
        | inl hz2 => exact Or.inl ⟨hz1, hz2⟩
        | inr hz0 => exact Or.inr (Or.inr ⟨hz0, hz1⟩)
    have rep_e1 : IsOneDimRep (CommField.one : K) q' CommField.zero CommField.one CommField.zero CommField.zero := by
      dsimp [IsOneDimRep]; rw [evalQuad_sklyaninF1, evalQuad_sklyaninF2, evalQuad_sklyaninF3]
      simp [CommField.mul_zero, CommField.zero_mul, CommField.add_zero]
    have rep_e2 : IsOneDimRep (CommField.one : K) q' CommField.zero CommField.zero CommField.one CommField.zero := by
      dsimp [IsOneDimRep]; rw [evalQuad_sklyaninF1, evalQuad_sklyaninF2, evalQuad_sklyaninF3]
      simp [CommField.mul_zero, CommField.zero_mul, CommField.add_zero]
    have rep_e3 : IsOneDimRep (CommField.one : K) q' CommField.zero CommField.zero CommField.zero CommField.one := by
      dsimp [IsOneDimRep]; rw [evalQuad_sklyaninF1, evalQuad_sklyaninF2, evalQuad_sklyaninF3]
      simp [CommField.mul_zero, CommField.zero_mul, CommField.add_zero]
    have hcol0 := oneDim_B q _ _ _ hq1 (transport_oneDimRep M C e1 e2 e3 rep_e1)
    have hcol1 := oneDim_B q _ _ _ hq1 (transport_oneDimRep M C e1 e2 e3 rep_e2)
    have hcol2 := oneDim_B q _ _ _ hq1 (transport_oneDimRep M C e1 e2 e3 rep_e3)
    dsimp [matVec3] at hcol0 hcol1 hcol2
    simp only [CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero] at hcol0 hcol1 hcol2
    have r0_nz : ¬ (M.m00 = CommField.zero ∧ M.m01 = CommField.zero ∧ M.m02 = CommField.zero) := by
      rintro ⟨z0, z1, z2⟩; apply hM; dsimp [det3, CommField.sub]; rw [z0, z1, z2]; simp
    have r1_nz : ¬ (M.m10 = CommField.zero ∧ M.m11 = CommField.zero ∧ M.m12 = CommField.zero) := by
      rintro ⟨z0, z1, z2⟩; apply hM; dsimp [det3, CommField.sub]; rw [z0, z1, z2]; simp
    have r2_nz : ¬ (M.m20 = CommField.zero ∧ M.m21 = CommField.zero ∧ M.m22 = CommField.zero) := by
      rintro ⟨z0, z1, z2⟩; apply hM; dsimp [det3, CommField.sub]; rw [z0, z1, z2]; simp
    have perm_step : ∀ (d0 d1 d2 : K) (P : Mat3 K), RegimeII.IsPermMat3 P →
        M = matMul3 P ⟨d0, CommField.zero, CommField.zero, CommField.zero, d1, CommField.zero, CommField.zero, CommField.zero, d2⟩ →
        q' = q ∨ CommField.mul q q' = CommField.one := by
      intro d0 d1 d2 P hP hMP
      let D : Mat3 K := ⟨d0, CommField.zero, CommField.zero, CommField.zero, d1, CommField.zero, CommField.zero, CommField.zero, d2⟩
      have hdetD : det3 D ≠ CommField.zero := by
        intro hd; apply hM; rw [hMP, RegimeII.det3_mul, hd, CommField.mul_zero]
      rw [det3_diag] at hdetD
      have hd0 : d0 ≠ CommField.zero := fun h0 => hdetD (by rw [h0, CommField.zero_mul])
      have hd1 : d1 ≠ CommField.zero := fun h0 => hdetD (by rw [h0, CommField.zero_mul, CommField.mul_zero])
      have hd2 : d2 ≠ CommField.zero := fun h0 => hdetD (by rw [h0, CommField.mul_zero, CommField.mul_zero])
      rw [hMP, ← RegimeII.applyTensor_comp] at e1 e2 e3
      rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
      · have f1 : applyTensor RegimeII.permId (sklyaninF1 K CommField.one q CommField.zero) =
            sklyaninF1 K CommField.one q CommField.zero := by
          ext <;> dsimp [applyTensor, RegimeII.permId, matId3, matTranspose3, matMul3, sklyaninF1] <;>
            simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
        rw [f1] at e1
        exact Or.inl (evalQuad_applyTensor_diag_B d0 d1 d2 q q' C e1 hd1 hd2)
      · have f3 : applyTensor RegimeII.perm12 (sklyaninF3 K CommField.one q CommField.zero) =
            sklyaninF3 K q CommField.one CommField.zero := by
          ext <;> dsimp [applyTensor, RegimeII.perm12, matSwapXY, matTranspose3, matMul3, sklyaninF3] <;>
            simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
        rw [f3] at e3
        have h01 := congrArg Mat3.m01 e3
        have h10 := congrArg Mat3.m10 e3
        dsimp [applyTensor, matMul3, matTranspose3, linCombRels, relMatAdd, relMatScale, matScale3,
               sklyaninF1, sklyaninF2, sklyaninF3] at h01 h10
        simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul,
                   CommField.zero_add, CommField.add_zero] at h01 h10
        have hd01 : CommField.mul d0 d1 ≠ CommField.zero := CommField.mul_ne_zero hd0 hd1
        have hq : CommField.mul (CommField.mul d0 d1) (CommField.mul q q') = CommField.mul (CommField.mul d0 d1) CommField.one := by
          have hl : CommField.mul (CommField.mul d0 d1) (CommField.mul q q') = CommField.mul (CommField.mul d0 (CommField.mul q d1)) q' := by ac_rfl
          have hr : CommField.mul (CommField.mul d0 d1) CommField.one = CommField.mul d1 d0 := by rw [CommField.mul_one, CommField.mul_comm]
          rw [hl, h01, hr, h10]
        exact Or.inr (CommField.mul_left_cancel hd01 hq)
      · have f1 : applyTensor RegimeII.perm23 (sklyaninF1 K CommField.one q CommField.zero) =
            sklyaninF1 K q CommField.one CommField.zero := by
          ext <;> dsimp [applyTensor, RegimeII.perm23, matTranspose3, matMul3, sklyaninF1] <;>
            simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
        rw [f1] at e1
        have h12 := congrArg Mat3.m12 e1
        have h21 := congrArg Mat3.m21 e1
        dsimp [applyTensor, matMul3, matTranspose3, linCombRels, relMatAdd, relMatScale, matScale3,
               sklyaninF1, sklyaninF2, sklyaninF3] at h12 h21
        simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul,
                   CommField.zero_add, CommField.add_zero] at h12 h21
        have hd12 : CommField.mul d1 d2 ≠ CommField.zero := CommField.mul_ne_zero hd1 hd2
        have hq : CommField.mul (CommField.mul d1 d2) (CommField.mul q q') = CommField.mul (CommField.mul d1 d2) CommField.one := by
          have hl : CommField.mul (CommField.mul d1 d2) (CommField.mul q q') = CommField.mul (CommField.mul d1 (CommField.mul q d2)) q' := by ac_rfl
          have hr : CommField.mul (CommField.mul d1 d2) CommField.one = CommField.mul d2 d1 := by rw [CommField.mul_one, CommField.mul_comm]
          rw [hl, h12, hr, h21]
        exact Or.inr (CommField.mul_left_cancel hd12 hq)
      · have f2 : applyTensor RegimeII.perm13 (sklyaninF2 K CommField.one q CommField.zero) =
            sklyaninF2 K q CommField.one CommField.zero := by
          ext <;> dsimp [applyTensor, RegimeII.perm13, matTranspose3, matMul3, sklyaninF2] <;>
            simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
        rw [f2] at e2
        have h20 := congrArg Mat3.m20 e2
        have h02 := congrArg Mat3.m02 e2
        dsimp [applyTensor, matMul3, matTranspose3, linCombRels, relMatAdd, relMatScale, matScale3,
               sklyaninF1, sklyaninF2, sklyaninF3] at h20 h02
        simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul,
                   CommField.zero_add, CommField.add_zero] at h20 h02
        have hd20 : CommField.mul d2 d0 ≠ CommField.zero := CommField.mul_ne_zero hd2 hd0
        have hq : CommField.mul (CommField.mul d2 d0) (CommField.mul q q') = CommField.mul (CommField.mul d2 d0) CommField.one := by
          have hl : CommField.mul (CommField.mul d2 d0) (CommField.mul q q') = CommField.mul (CommField.mul d2 (CommField.mul q d0)) q' := by ac_rfl
          have hr : CommField.mul (CommField.mul d2 d0) CommField.one = CommField.mul d0 d2 := by rw [CommField.mul_one, CommField.mul_comm]
          rw [hl, h20, hr, h02]
        exact Or.inr (CommField.mul_left_cancel hd20 hq)
      · have f1 : applyTensor RegimeII.perm123 (sklyaninF1 K CommField.one q CommField.zero) =
            sklyaninF3 K CommField.one q CommField.zero := by
          ext <;> dsimp [applyTensor, RegimeII.perm123, matTranspose3, matMul3, sklyaninF1, sklyaninF3] <;>
            simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
        rw [f1] at e1
        have h01 := congrArg Mat3.m01 e1
        have h10 := congrArg Mat3.m10 e1
        dsimp [applyTensor, matMul3, matTranspose3, linCombRels, relMatAdd, relMatScale, matScale3,
               sklyaninF1, sklyaninF2, sklyaninF3] at h01 h10
        simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul,
                   CommField.zero_add, CommField.add_zero] at h01 h10
        have hd01 : CommField.mul d0 d1 ≠ CommField.zero := CommField.mul_ne_zero hd0 hd1
        have hmul : CommField.mul (CommField.mul d0 d1) q' = CommField.mul (CommField.mul d0 d1) q := by
          have hl : CommField.mul (CommField.mul d0 d1) q' = CommField.mul C.m02 q' := by rw [← h01]
          have hr : CommField.mul (CommField.mul d0 d1) q = CommField.mul d1 (CommField.mul q d0) := by ac_rfl
          rw [hl, hr, h10]
        exact Or.inl (CommField.mul_left_cancel hd01 hmul)
      · have f1 : applyTensor RegimeII.perm132 (sklyaninF1 K CommField.one q CommField.zero) =
            sklyaninF2 K CommField.one q CommField.zero := by
          ext <;> dsimp [applyTensor, RegimeII.perm132, matTranspose3, matMul3, sklyaninF1, sklyaninF2] <;>
            simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
        rw [f1] at e1
        have h20 := congrArg Mat3.m20 e1
        have h02 := congrArg Mat3.m02 e1
        dsimp [applyTensor, matMul3, matTranspose3, linCombRels, relMatAdd, relMatScale, matScale3,
               sklyaninF1, sklyaninF2, sklyaninF3] at h20 h02
        simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul,
                   CommField.zero_add, CommField.add_zero] at h20 h02
        have hd20 : CommField.mul d2 d0 ≠ CommField.zero := CommField.mul_ne_zero hd2 hd0
        have hmul : CommField.mul (CommField.mul d2 d0) q' = CommField.mul (CommField.mul d2 d0) q := by
          have hl : CommField.mul (CommField.mul d2 d0) q' = CommField.mul C.m01 q' := by rw [← h20]
          have hr : CommField.mul (CommField.mul d2 d0) q = CommField.mul d0 (CommField.mul q d2) := by ac_rfl
          rw [hl, hr, h02]
        exact Or.inl (CommField.mul_left_cancel hd20 hmul)
    rcases hcol0 with ⟨z10, z20⟩ | ⟨z00, z20⟩ | ⟨z00, z10⟩ <;>
    rcases hcol1 with ⟨w11, w21⟩ | ⟨w01, w21⟩ | ⟨w01, w11⟩ <;>
    rcases hcol2 with ⟨u12, u22⟩ | ⟨u02, u22⟩ | ⟨u02, u12⟩
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · apply perm_step M.m00 M.m11 M.m22 RegimeII.permId (Or.inl rfl)
      ext <;> dsimp [matMul3, RegimeII.permId, matId3] <;> simp [z10, z20, w01, w21, u02, u12, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · apply perm_step M.m00 M.m21 M.m12 RegimeII.perm23 (Or.inr (Or.inr (Or.inl rfl)))
      ext <;> dsimp [matMul3, RegimeII.perm23] <;> simp [z10, z20, u02, u22, w01, w11, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · apply perm_step M.m10 M.m01 M.m22 RegimeII.perm12 (Or.inr (Or.inl rfl))
      ext <;> dsimp [matMul3, RegimeII.perm12, matSwapXY] <;> simp [w11, w21, z00, z20, u02, u12, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
    · apply perm_step M.m10 M.m21 M.m02 RegimeII.perm123 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      ext <;> dsimp [matMul3, RegimeII.perm123] <;> simp [u12, u22, z00, z20, w01, w11, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · apply perm_step M.m20 M.m01 M.m12 RegimeII.perm132 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      ext <;> dsimp [matMul3, RegimeII.perm132] <;> simp [w11, w21, u02, u22, z00, z10, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · apply perm_step M.m20 M.m11 M.m02 RegimeII.perm13 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      ext <;> dsimp [matMul3, RegimeII.perm13] <;> simp [u12, u22, w01, w21, z00, z10, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
  · rintro (rfl | hqq')
    · exact gradedIso_refl _ _ _
    · have hswap := gradedIso_swap (K := K) CommField.one q CommField.zero
      have hsc := gradedIso_scale (K := K) (p := q) (q := CommField.one) (r := CommField.zero) (CommField.inv_ne_zero hq0)
      have h1 : CommField.mul (CommField.inv q) q = CommField.one := CommField.inv_mul hq0
      have h2 : CommField.mul (CommField.inv q) CommField.one = q' := by
        rw [CommField.mul_one]
        have hh : CommField.mul q (CommField.inv q) = CommField.mul q q' := by
          rw [CommField.mul_comm, h1, hqq']
        exact CommField.mul_left_cancel hq0 hh
      have h3 : CommField.mul (CommField.inv q) CommField.zero = CommField.zero := CommField.mul_zero _
      rw [h1, h2, h3] at hsc
      exact RegimeII.gradedIso_trans hswap hsc

/-! ### Intermediate Stratum (p+q+r = 0, r ≠ 0) in Characteristic 3 -/

theorem not_gradedIso_01m1_1qp {K : Type} [CommField K] (h3 : Char3 K)
    {q : K} (hq0 : q ≠ CommField.zero) (hq1 : CommField.add CommField.one q ≠ CommField.zero) :
    ¬ GradedIso K CommField.zero CommField.one (CommField.neg CommField.one)
        CommField.one q (CommField.neg (CommField.add CommField.one q)) := by
  rintro ⟨M, C, hM, hC, e1, e2, e3⟩
  have hcub := RegimeII.gradedIso_pointCubic M C e1 e2 e3 CommField.one CommField.zero CommField.zero
  have hsum : CommField.add (CommField.add (CommField.mul (CommField.zero : K) (CommField.mul CommField.zero CommField.zero))
                                           (CommField.mul CommField.one (CommField.mul CommField.one CommField.one)))
                            (CommField.mul (CommField.neg CommField.one) (CommField.mul (CommField.neg CommField.one) (CommField.neg CommField.one))) = CommField.zero := by
    simp [CommField.zero_mul, CommField.mul_one, CommField.zero_add, CommField.mul_neg, CommField.neg_neg, CommField.add_neg]
  have hLHS : RegimeII.pointCubic CommField.zero CommField.one (CommField.neg CommField.one)
      (matVec3 M CommField.one CommField.zero CommField.zero).1
      (matVec3 M CommField.one CommField.zero CommField.zero).2.1
      (matVec3 M CommField.one CommField.zero CommField.zero).2.2 = CommField.zero := by
    dsimp [RegimeII.pointCubic]
    rw [hsum, CommField.zero_mul, CommField.zero_mul]
    simp only [CommField.zero_mul, CommField.sub, CommField.neg_zero, CommField.add_zero]
  dsimp only at hcub
  rw [hLHS, CommField.mul_zero] at hcub
  have hRHS : RegimeII.pointCubic CommField.one q (CommField.neg (CommField.add CommField.one q))
      CommField.one CommField.zero CommField.zero =
      CommField.mul q (CommField.add CommField.one q) := by
    dsimp [RegimeII.pointCubic]
    let env : Nat → K := fun _ => q
    simpa [env, PolyRefl.eval, CommField.ofInt_one, CommField.ofInt_zero] using
      PolyRefl.eq_of_norm3_eq h3 env
        (e1 := .sub (.mul (.add (.add (.mul (.const 1) (.mul (.const 1) (.const 1)))
                                       (.mul (.var 0) (.mul (.var 0) (.var 0))))
                                 (.mul (.neg (.add (.const 1) (.var 0)))
                                       (.mul (.neg (.add (.const 1) (.var 0))) (.neg (.add (.const 1) (.var 0))))))
                          (.mul (.const 1) (.mul (.const 0) (.const 0))))
                     (.mul (.mul (.const 1) (.mul (.var 0) (.neg (.add (.const 1) (.var 0)))))
                           (.add (.add (.mul (.const 1) (.mul (.const 1) (.const 1)))
                                       (.mul (.const 0) (.mul (.const 0) (.const 0))))
                                 (.mul (.const 0) (.mul (.const 0) (.const 0))))))
        (e2 := .mul (.var 0) (.add (.const 1) (.var 0))) rfl
  rw [hRHS] at hcub
  exact CommField.mul_ne_zero (CommField.mul_ne_zero hq0 hq1) hC hcub.symm

private def relMatAddNeg {K : Type} [CommField K] (A B : RelMat K) : RelMat K :=
  ⟨CommField.sub A.m00 B.m00, CommField.sub A.m01 B.m01, CommField.sub A.m02 B.m02,
   CommField.sub A.m10 B.m10, CommField.sub A.m11 B.m11, CommField.sub A.m12 B.m12,
   CommField.sub A.m20 B.m20, CommField.sub A.m21 B.m21, CommField.sub A.m22 B.m22⟩

private theorem applyTensor_relMatAdd {K : Type} [CommField K] (M A B : Mat3 K) :
    applyTensor M (relMatAdd A B) = relMatAdd (applyTensor M A) (applyTensor M B) := by
  ext <;> dsimp [applyTensor, relMatAdd, matMul3, matTranspose3] <;>
    simp only [CommField.left_distrib, CommField.right_distrib] <;> ac_rfl

private theorem applyTensor_relMatAddNeg {K : Type} [CommField K] (M A B : Mat3 K) :
    applyTensor M (relMatAddNeg A B) = relMatAddNeg (applyTensor M A) (applyTensor M B) := by
  ext <;> dsimp [applyTensor, relMatAddNeg, matMul3, matTranspose3, CommField.sub] <;>
    simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_neg, CommField.neg_mul, CommField.neg_add_distrib] <;> ac_rfl

private theorem applyTensor_transpose {K : Type} [CommField K] (M A : Mat3 K) :
    matTranspose3 (applyTensor M A) = applyTensor M (matTranspose3 A) := by
  ext <;> dsimp [applyTensor, matTranspose3, matMul3] <;>
    simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_assoc] <;> ac_rfl

private theorem relMatAdd_transpose_linComb {K : Type} [CommField K] (c0 c1 c2 : K) (A0 A1 A2 : Mat3 K) :
    relMatAdd (relMatAdd (relMatScale c0 A0) (relMatAdd (relMatScale c1 A1) (relMatScale c2 A2)))
              (matTranspose3 (relMatAdd (relMatScale c0 A0) (relMatAdd (relMatScale c1 A1) (relMatScale c2 A2)))) =
    relMatAdd (relMatScale c0 (relMatAdd A0 (matTranspose3 A0)))
      (relMatAdd (relMatScale c1 (relMatAdd A1 (matTranspose3 A1))) (relMatScale c2 (relMatAdd A2 (matTranspose3 A2)))) := by
  ext <;> dsimp [relMatAdd, relMatScale, matScale3, matTranspose3] <;>
    simp only [CommField.left_distrib] <;> ac_rfl

private theorem relMatAddNeg_transpose_linComb {K : Type} [CommField K] (c0 c1 c2 : K) (A0 A1 A2 : Mat3 K) :
    relMatAddNeg (relMatAdd (relMatScale c0 A0) (relMatAdd (relMatScale c1 A1) (relMatScale c2 A2)))
                 (matTranspose3 (relMatAdd (relMatScale c0 A0) (relMatAdd (relMatScale c1 A1) (relMatScale c2 A2)))) =
    relMatAdd (relMatScale c0 (relMatAddNeg A0 (matTranspose3 A0)))
      (relMatAdd (relMatScale c1 (relMatAddNeg A1 (matTranspose3 A1))) (relMatScale c2 (relMatAddNeg A2 (matTranspose3 A2)))) := by
  ext <;> dsimp [relMatAdd, relMatAddNeg, relMatScale, matScale3, matTranspose3, CommField.sub] <;>
    simp only [CommField.left_distrib, CommField.mul_neg, CommField.neg_add_distrib] <;> ac_rfl

private def matS0_0 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.one, CommField.zero, CommField.zero, CommField.zero, CommField.zero, CommField.one, CommField.zero, CommField.one, CommField.zero⟩
private def matS0_1 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.zero, CommField.one, CommField.zero, CommField.one, CommField.zero, CommField.one, CommField.zero, CommField.zero⟩
private def matS0_2 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.one, CommField.zero, CommField.one, CommField.zero, CommField.zero, CommField.zero, CommField.zero, CommField.one⟩

private def matK0_0 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.zero, CommField.zero, CommField.zero, CommField.zero, CommField.one, CommField.zero, CommField.neg CommField.one, CommField.zero⟩
private def matK0_1 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.zero, CommField.neg CommField.one, CommField.zero, CommField.zero, CommField.zero, CommField.one, CommField.zero, CommField.zero⟩
private def matK0_2 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.one, CommField.zero, CommField.neg CommField.one, CommField.zero, CommField.zero, CommField.zero, CommField.zero, CommField.zero⟩

private def matSp0 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.zero, CommField.one, CommField.zero, CommField.one, CommField.one, CommField.one, CommField.one, CommField.zero⟩
private def matSp1 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.zero, CommField.one, CommField.zero, CommField.one, CommField.zero, CommField.one, CommField.zero, CommField.zero⟩
private def matSp2 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.zero, CommField.one, CommField.zero, CommField.one, CommField.ofInt 2, CommField.one, CommField.ofInt 2, CommField.one⟩

private def matKp0 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.one, CommField.one, CommField.ofInt 2, CommField.zero, CommField.one, CommField.ofInt 2, CommField.ofInt 2, CommField.zero⟩
private def matKp1 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.one, CommField.ofInt 2, CommField.ofInt 2, CommField.zero, CommField.zero, CommField.one, CommField.zero, CommField.zero⟩
private def matKp2 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.zero, CommField.one, CommField.zero, CommField.ofInt 2, CommField.zero, CommField.zero, CommField.zero, CommField.zero, CommField.zero⟩

private def matPsum0 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.one, CommField.zero, CommField.zero, CommField.one, CommField.one, CommField.zero, CommField.one, CommField.ofInt 2, CommField.one⟩
private def matPinvSum0 {K : Type} [CommField K] : Mat3 K :=
  ⟨CommField.one, CommField.zero, CommField.zero, CommField.ofInt 2, CommField.one, CommField.zero, CommField.one, CommField.one, CommField.one⟩

private theorem matMul3_assoc' {K : Type} [CommField K] (A B C : Mat3 K) :
    matMul3 (matMul3 A B) C = matMul3 A (matMul3 B C) := by
  ext <;> dsimp [matMul3] <;> simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_assoc] <;> ac_rfl

private theorem char3_sum0_elim_norm :
    let D := PolyRefl.Expr.var 0; let F := PolyRefl.Expr.var 1
    let N01 := PolyRefl.Expr.var 2; let N02 := PolyRefl.Expr.var 3; let N12 := PolyRefl.Expr.var 4
    let AL := PolyRefl.Expr.var 5
    let B0_12 := PolyRefl.Expr.add (.add (.mul D N12) (.mul N01 F)) (.mul D F)
    let B0_22 := PolyRefl.Expr.add (.add (.mul (.const 2) (.mul N02 F)) (.mul N12 N12)) (.mul (.const 2) (.mul N12 F))
    let c00 := PolyRefl.Expr.add B0_12 B0_22
    let B1_12 := PolyRefl.Expr.add (.mul D N12) (.mul N01 F)
    let B1_22 := PolyRefl.Expr.add (.mul (.const 2) (.mul N02 F)) (.mul N12 N12)
    let c10 := PolyRefl.Expr.add B1_12 B1_22
    let B2_12 := PolyRefl.Expr.add (.add (.mul D N12) (.mul N01 F)) (.mul (.const 2) (.mul D F))
    let B2_22 := PolyRefl.Expr.add (.add (.add (.mul (.const 2) (.mul N02 F)) (.mul N12 N12)) (.mul N12 F)) (.mul F F)
    let c20 := PolyRefl.Expr.add B2_12 B2_22
    let D0_12 := PolyRefl.Expr.add (.mul N01 (.add N12 F)) (.mul D (.add (.mul (.const 2) N02) F))
    let D1_12 := PolyRefl.Expr.add (.mul N01 (.add N12 (.mul (.const 2) F))) (.mul D (.mul (.const 2) N02))
    let D2_12 := PolyRefl.Expr.add (.mul N01 N12) (.mul D (.mul (.const 2) N02))
    let eq00 := PolyRefl.Expr.sub D0_12 (.mul AL c00)
    let eq10 := PolyRefl.Expr.sub D1_12 (.mul AL c10)
    let eq20 := PolyRefl.Expr.sub D2_12 (.mul AL c20)
    let e_df := PolyRefl.Expr.sub (.add eq00 eq20) (.mul (.const 2) eq10)
    let e_01 := PolyRefl.Expr.sub eq00 eq10
    let lhs := PolyRefl.Expr.add (.mul F eq10) (.mul (.add N12 (.mul (.const 2) (.mul F (.add (.const 1) AL)))) e_01)
    let mult := PolyRefl.Expr.add (.add (.mul (.const 2) N02) (.mul N12 (.add (.const 1) AL)))
                                 (.mul F (.add (.const 2) (.mul AL AL)))
    PolyRefl.norm3 (.sub lhs (.mul mult e_df)) =
    PolyRefl.norm3 (.mul (.const 2) (.mul (.mul F (.mul F F)) (.mul AL (.sub (.const 1) (.mul AL AL))))) := by
  rfl

private theorem char3_sum0_elim_eq {K : Type} [CommField K] (h3 : Char3 K) (D F N01 N02 N12 AL : K) :
    let c00 := CommField.add (CommField.add (CommField.add (CommField.mul D N12) (CommField.mul N01 F)) (CommField.mul D F))
                 (CommField.add (CommField.add (CommField.mul (CommField.ofInt 2) (CommField.mul N02 F)) (CommField.mul N12 N12))
                                (CommField.mul (CommField.ofInt 2) (CommField.mul N12 F)))
    let c10 := CommField.add (CommField.add (CommField.mul D N12) (CommField.mul N01 F))
                 (CommField.add (CommField.mul (CommField.ofInt 2) (CommField.mul N02 F)) (CommField.mul N12 N12))
    let c20 := CommField.add (CommField.add (CommField.add (CommField.mul D N12) (CommField.mul N01 F))
                                            (CommField.mul (CommField.ofInt 2) (CommField.mul D F)))
                 (CommField.add (CommField.add (CommField.add (CommField.mul (CommField.ofInt 2) (CommField.mul N02 F)) (CommField.mul N12 N12))
                                               (CommField.mul N12 F)) (CommField.mul F F))
    let d0 := CommField.add (CommField.mul N01 (CommField.add N12 F)) (CommField.mul D (CommField.add (CommField.mul (CommField.ofInt 2) N02) F))
    let d1 := CommField.add (CommField.mul N01 (CommField.add N12 (CommField.mul (CommField.ofInt 2) F)))
                            (CommField.mul D (CommField.mul (CommField.ofInt 2) N02))
    let d2 := CommField.add (CommField.mul N01 N12) (CommField.mul D (CommField.mul (CommField.ofInt 2) N02))
    let eq00 := CommField.sub d0 (CommField.mul AL c00)
    let eq10 := CommField.sub d1 (CommField.mul AL c10)
    let eq20 := CommField.sub d2 (CommField.mul AL c20)
    let e_df := CommField.sub (CommField.add eq00 eq20) (CommField.mul (CommField.ofInt 2) eq10)
    let e_01 := CommField.sub eq00 eq10
    let lhs := CommField.add (CommField.mul F eq10)
                 (CommField.mul (CommField.add N12 (CommField.mul (CommField.ofInt 2) (CommField.mul F (CommField.add CommField.one AL)))) e_01)
    let mult := CommField.add (CommField.add (CommField.mul (CommField.ofInt 2) N02) (CommField.mul N12 (CommField.add CommField.one AL)))
                  (CommField.mul F (CommField.add (CommField.ofInt 2) (CommField.mul AL AL)))
    CommField.sub lhs (CommField.mul mult e_df) =
    CommField.mul (CommField.ofInt 2) (CommField.mul (CommField.mul F (CommField.mul F F)) (CommField.mul AL (CommField.sub CommField.one (CommField.mul AL AL)))) := by
  let env : Nat → K := fun i => match i with | 0 => D | 1 => F | 2 => N01 | 3 => N02 | 4 => N12 | _ => AL
  simpa [env, PolyRefl.eval, CommField.ofInt_one] using PolyRefl.eq_of_norm3_eq h3 env char3_sum0_elim_norm

private theorem char3_hm20_norm :
    let X := PolyRefl.Expr.var 0; let Y := PolyRefl.Expr.var 1; let Z := PolyRefl.Expr.var 2
    let e2 := PolyRefl.Expr.add (.add (.mul X (.add (.add (.mul (.const 0) X) (.mul (.const 0) Y)) (.mul (.const 1) Z)))
                                      (.mul Y (.add (.add (.mul (.const 0) X) (.mul (.const 1) Y)) (.mul (.const 2) Z))))
                                (.mul Z (.add (.add (.mul (.const 1) X) (.mul (.const 2) Y)) (.mul (.const 1) Z)))
    let e1 := PolyRefl.Expr.add (.add (.mul X (.add (.add (.mul (.const 0) X) (.mul (.const 0) Y)) (.mul (.const 1) Z)))
                                      (.mul Y (.add (.add (.mul (.const 0) X) (.mul (.const 1) Y)) (.mul (.const 0) Z))))
                                (.mul Z (.add (.add (.mul (.const 1) X) (.mul (.const 0) Y)) (.mul (.const 0) Z)))
    let e0 := PolyRefl.Expr.add (.add (.mul X (.add (.add (.mul (.const 0) X) (.mul (.const 0) Y)) (.mul (.const 1) Z)))
                                      (.mul Y (.add (.add (.mul (.const 0) X) (.mul (.const 1) Y)) (.mul (.const 1) Z))))
                                (.mul Z (.add (.add (.mul (.const 1) X) (.mul (.const 1) Y)) (.mul (.const 0) Z)))
    PolyRefl.norm3 (.sub (.sub e2 e1) (.mul (.const 2) (.sub e0 e1))) = PolyRefl.norm3 (.mul Z Z) := by
  rfl

theorem char3_sum0_iso_iff {K : Type} [CommField K] (h3 : Char3 K) {q q' : K}
    (hq0 : q ≠ CommField.zero) (hqn1 : q ≠ CommField.one) (hqm1 : CommField.add CommField.one q ≠ CommField.zero)
    (hq0' : q' ≠ CommField.zero) (hqn1' : q' ≠ CommField.one) (hqm1' : CommField.add CommField.one q' ≠ CommField.zero) :
    GradedIso K CommField.one q (CommField.neg (CommField.add CommField.one q))
                CommField.one q' (CommField.neg (CommField.add CommField.one q')) ↔
      (q' = q ∨ CommField.mul q q' = CommField.one) := by
  constructor
  · intro h
    rcases h with ⟨M, C, hM, hC, e1, e2, e3⟩
    let s := CommField.add CommField.one q
    let d := CommField.sub CommField.one q
    let s' := CommField.add CommField.one q'
    let d' := CommField.sub CommField.one q'
    have hd_nz : d ≠ CommField.zero := fun h0 => hqn1 (CommField.eq_of_sub_eq_zero h0).symm
    have hd'_nz : d' ≠ CommField.zero := fun h0 => hqn1' (CommField.eq_of_sub_eq_zero h0).symm
    have hF_sym : ∀ (x : K),
        relMatAdd (sklyaninF1 K CommField.one x (CommField.neg (CommField.add CommField.one x)))
                  (matTranspose3 (sklyaninF1 K CommField.one x (CommField.neg (CommField.add CommField.one x)))) =
          relMatScale (CommField.add CommField.one x) matS0_0 ∧
        relMatAdd (sklyaninF2 K CommField.one x (CommField.neg (CommField.add CommField.one x)))
                  (matTranspose3 (sklyaninF2 K CommField.one x (CommField.neg (CommField.add CommField.one x)))) =
          relMatScale (CommField.add CommField.one x) matS0_1 ∧
        relMatAdd (sklyaninF3 K CommField.one x (CommField.neg (CommField.add CommField.one x)))
                  (matTranspose3 (sklyaninF3 K CommField.one x (CommField.neg (CommField.add CommField.one x)))) =
          relMatScale (CommField.add CommField.one x) matS0_2 := by
      intro x
      have hc : CommField.add (CommField.neg (CommField.add CommField.one x))
                              (CommField.neg (CommField.add CommField.one x)) = CommField.add CommField.one x := by
        let env : Nat → K := fun _ => x
        simpa [env, PolyRefl.eval, CommField.ofInt_one] using
          PolyRefl.eq_of_norm3_eq h3 env
            (e1 := .add (.neg (.add (.const 1) (.var 0))) (.neg (.add (.const 1) (.var 0))))
            (e2 := .add (.const 1) (.var 0)) rfl
      refine ⟨?_, ?_, ?_⟩ <;>
      · ext <;> dsimp [relMatAdd, relMatScale, matScale3, matTranspose3, sklyaninF1, sklyaninF2, sklyaninF3,
                        matS0_0, matS0_1, matS0_2] <;>
          simp [CommField.zero_add, CommField.add_zero, CommField.mul_zero, CommField.mul_one, hc] <;>
          try exact CommField.add_comm x CommField.one
    have hF_skew : ∀ (x : K),
        relMatAddNeg (sklyaninF1 K CommField.one x (CommField.neg (CommField.add CommField.one x)))
                     (matTranspose3 (sklyaninF1 K CommField.one x (CommField.neg (CommField.add CommField.one x)))) =
          relMatScale (CommField.sub CommField.one x) matK0_0 ∧
        relMatAddNeg (sklyaninF2 K CommField.one x (CommField.neg (CommField.add CommField.one x)))
                     (matTranspose3 (sklyaninF2 K CommField.one x (CommField.neg (CommField.add CommField.one x)))) =
          relMatScale (CommField.sub CommField.one x) matK0_1 ∧
        relMatAddNeg (sklyaninF3 K CommField.one x (CommField.neg (CommField.add CommField.one x)))
                     (matTranspose3 (sklyaninF3 K CommField.one x (CommField.neg (CommField.add CommField.one x)))) =
          relMatScale (CommField.sub CommField.one x) matK0_2 := by
      intro x
      have hc : CommField.sub x CommField.one = CommField.mul (CommField.sub CommField.one x) (CommField.neg CommField.one) := by
        let e : Nat → K := fun _ => x
        simpa [e, PolyRefl.eval, CommField.ofInt_one] using
          PolyRefl.eq_of_norm_eq e (e1 := .sub (.var 0) (.const 1)) (e2 := .mul (.sub (.const 1) (.var 0)) (.neg (.const 1))) rfl
      have h1 : CommField.sub CommField.one x = CommField.mul (CommField.sub CommField.one x) CommField.one := (CommField.mul_one _).symm
      have hz : CommField.sub (CommField.neg (CommField.add CommField.one x))
                              (CommField.neg (CommField.add CommField.one x)) = CommField.zero := by
        dsimp [CommField.sub]; exact CommField.add_neg _
      have hz0 : CommField.sub (CommField.zero : K) CommField.zero = CommField.zero := by
        dsimp [CommField.sub]; rw [CommField.neg_zero, CommField.add_zero]
      refine ⟨?_, ?_, ?_⟩ <;>
      · ext <;> dsimp [relMatAddNeg, relMatScale, matScale3, matTranspose3, sklyaninF1, sklyaninF2, sklyaninF3,
                        matK0_0, matK0_1, matK0_2] <;>
          (try rw [CommField.mul_zero]) <;>
          first | exact hz | exact hz0 | exact h1 | exact hc
    -- Extract symmetric and skew parts of e1, e2, e3
    let lam := CommField.div s' s
    let C' := matScale3 lam C
    let al := CommField.div (CommField.div d' s') (CommField.div d s)
    have hlam_nz : lam ≠ CommField.zero := CommField.mul_ne_zero hqm1' (CommField.inv_ne_zero hqm1)
    have hal_nz : al ≠ CommField.zero :=
      CommField.mul_ne_zero (CommField.mul_ne_zero hd'_nz (CommField.inv_ne_zero hqm1'))
        (CommField.inv_ne_zero (CommField.mul_ne_zero hd_nz (CommField.inv_ne_zero hqm1)))
    let linS (c0 c1 c2 : K) : Mat3 K :=
      relMatAdd (relMatScale c0 matS0_0) (relMatAdd (relMatScale c1 matS0_1) (relMatScale c2 matS0_2))
    let linK (c0 c1 c2 : K) : Mat3 K :=
      relMatAdd (relMatScale c0 matK0_0) (relMatAdd (relMatScale c1 matK0_1) (relMatScale c2 matK0_2))
    have hs_eq : applyTensor M matS0_0 = linS C'.m00 C'.m01 C'.m02 ∧
                 applyTensor M matS0_1 = linS C'.m10 C'.m11 C'.m12 ∧
                 applyTensor M matS0_2 = linS C'.m20 C'.m21 C'.m22 := by
      have step : ∀ (c0 c1 c2 : K) (Fi : Mat3 K) (Si : Mat3 K)
          (ei : applyTensor M Fi = linCombRels c0 c1 c2 CommField.one q' (CommField.neg (CommField.add CommField.one q')))
          (hsF : relMatAdd Fi (matTranspose3 Fi) = relMatScale s Si),
          applyTensor M Si = linS (CommField.mul lam c0) (CommField.mul lam c1) (CommField.mul lam c2) := by
        intro c0 c1 c2 Fi Si ei hsF
        have h0 := congrArg (fun X => relMatAdd X (matTranspose3 X)) ei
        rw [applyTensor_transpose, ← applyTensor_relMatAdd, hsF] at h0
        have hL : applyTensor M (relMatScale s Si) = relMatScale s (applyTensor M Si) := by
          ext <;> dsimp [applyTensor, relMatScale, matScale3, matMul3, matTranspose3] <;>
            simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_assoc] <;> ac_rfl
        rw [hL] at h0
        dsimp [linCombRels] at h0
        rw [relMatAdd_transpose_linComb, (hF_sym q').1, (hF_sym q').2.1, (hF_sym q').2.2] at h0
        have hR : relMatAdd (relMatScale c0 (relMatScale s' matS0_0))
                    (relMatAdd (relMatScale c1 (relMatScale s' matS0_1)) (relMatScale c2 (relMatScale s' matS0_2))) =
                  relMatScale s' (linS c0 c1 c2) := by
          ext <;> dsimp [relMatAdd, relMatScale, matScale3, linS] <;>
            simp only [CommField.left_distrib] <;> ac_rfl
        rw [hR] at h0
        have h1 := congrArg (relMatScale (CommField.inv s)) h0
        have hiss : ∀ A : Mat3 K, relMatScale (CommField.inv s) (relMatScale s A) = A := by
          intro A; ext <;> dsimp [relMatScale, matScale3] <;> rw [← CommField.mul_assoc, CommField.inv_mul hqm1, CommField.one_mul]
        rw [hiss] at h1
        rw [h1]
        ext <;> dsimp [relMatScale, matScale3, linS, relMatAdd, lam, CommField.div] <;>
          simp only [CommField.left_distrib] <;> ac_rfl
      refine ⟨step _ _ _ _ _ e1 (hF_sym q).1, step _ _ _ _ _ e2 (hF_sym q).2.1, step _ _ _ _ _ e3 (hF_sym q).2.2⟩
    have hk_eq : applyTensor M matK0_0 = relMatScale al (linK C'.m00 C'.m01 C'.m02) ∧
                 applyTensor M matK0_1 = relMatScale al (linK C'.m10 C'.m11 C'.m12) ∧
                 applyTensor M matK0_2 = relMatScale al (linK C'.m20 C'.m21 C'.m22) := by
      have step : ∀ (c0 c1 c2 : K) (Fi : Mat3 K) (Ki : Mat3 K)
          (ei : applyTensor M Fi = linCombRels c0 c1 c2 CommField.one q' (CommField.neg (CommField.add CommField.one q')))
          (hkF : relMatAddNeg Fi (matTranspose3 Fi) = relMatScale d Ki),
          applyTensor M Ki = relMatScale al (linK (CommField.mul lam c0) (CommField.mul lam c1) (CommField.mul lam c2)) := by
        intro c0 c1 c2 Fi Ki ei hkF
        have h0 := congrArg (fun X => relMatAddNeg X (matTranspose3 X)) ei
        rw [applyTensor_transpose, ← applyTensor_relMatAddNeg, hkF] at h0
        have hL : applyTensor M (relMatScale d Ki) = relMatScale d (applyTensor M Ki) := by
          ext <;> dsimp [applyTensor, relMatScale, matScale3, matMul3, matTranspose3] <;>
            simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_assoc] <;> ac_rfl
        rw [hL] at h0
        dsimp [linCombRels] at h0
        rw [relMatAddNeg_transpose_linComb, (hF_skew q').1, (hF_skew q').2.1, (hF_skew q').2.2] at h0
        have hR : relMatAdd (relMatScale c0 (relMatScale d' matK0_0))
                    (relMatAdd (relMatScale c1 (relMatScale d' matK0_1)) (relMatScale c2 (relMatScale d' matK0_2))) =
                  relMatScale d' (linK c0 c1 c2) := by
          ext <;> dsimp [relMatAdd, relMatScale, matScale3, linK] <;>
            simp only [CommField.left_distrib] <;> ac_rfl
        rw [hR] at h0
        have h1 := congrArg (relMatScale (CommField.inv d)) h0
        have hidd : ∀ A : Mat3 K, relMatScale (CommField.inv d) (relMatScale d A) = A := by
          intro A; ext <;> dsimp [relMatScale, matScale3] <;> rw [← CommField.mul_assoc, CommField.inv_mul hd_nz, CommField.one_mul]
        rw [hidd] at h1
        rw [h1]
        have hs's : CommField.mul (CommField.inv s') s' = CommField.one := CommField.inv_mul hqm1'
        have hdinv : CommField.inv (CommField.mul d (CommField.inv s)) = CommField.mul s (CommField.inv d) := by
          apply CommField.mul_left_cancel (CommField.mul_ne_zero hd_nz (CommField.inv_ne_zero hqm1))
          rw [CommField.mul_inv _ (CommField.mul_ne_zero hd_nz (CommField.inv_ne_zero hqm1))]
          have : CommField.mul (CommField.mul d (CommField.inv s)) (CommField.mul s (CommField.inv d)) =
              CommField.mul (CommField.mul (CommField.inv s) s) (CommField.mul d (CommField.inv d)) := by ac_rfl
          rw [this, CommField.inv_mul hqm1, CommField.mul_inv d hd_nz, CommField.mul_one]
        have key_eq : ∀ t : K, CommField.mul (CommField.inv d) (CommField.mul d' t) =
            CommField.mul al (CommField.mul lam t) := by
          intro t; dsimp [al, lam, CommField.div]; rw [hdinv]
          have lhs_eq : CommField.mul (CommField.mul (CommField.mul d' (CommField.inv s')) (CommField.mul s (CommField.inv d)))
                                      (CommField.mul (CommField.mul s' (CommField.inv s)) t) =
              CommField.mul (CommField.mul (CommField.inv s') s')
                (CommField.mul (CommField.mul s (CommField.inv s)) (CommField.mul (CommField.inv d) (CommField.mul d' t))) := by ac_rfl
          rw [lhs_eq, hs's, CommField.mul_inv s hqm1, CommField.one_mul, CommField.one_mul]
        ext <;> dsimp [relMatScale, matScale3, linK, relMatAdd] <;>
          simp only [CommField.left_distrib, key_eq, CommField.mul_assoc]
      refine ⟨step _ _ _ _ _ e1 (hF_skew q).1, step _ _ _ _ _ e2 (hF_skew q).2.1, step _ _ _ _ _ e3 (hF_skew q).2.2⟩
    -- Conjugate by P = matPsum0, N = Pinv * M * P!
    let P : Mat3 K := matPsum0
    let Pinv : Mat3 K := matPinvSum0
    let N : Mat3 K := matMul3 Pinv (matMul3 M P)
    have hPPinv : matMul3 P Pinv = matId3 := by
      let env0 : Nat → K := fun _ => CommField.zero
      have hz0 : CommField.add (CommField.add CommField.one (CommField.ofInt 2)) (CommField.zero : K) = CommField.zero := by
        simpa [env0, PolyRefl.eval, CommField.ofInt_zero, CommField.ofInt_one] using
          PolyRefl.eq_of_norm3_eq h3 env0 (e1 := .add (.add (.const 1) (.const 2)) (.const 0)) (e2 := .const 0) rfl
      have hz1 : CommField.add (CommField.add CommField.one (CommField.mul (CommField.ofInt 2) (CommField.ofInt 2))) CommField.one = (CommField.zero : K) := by
        simpa [env0, PolyRefl.eval, CommField.ofInt_zero, CommField.ofInt_one] using
          PolyRefl.eq_of_norm3_eq h3 env0 (e1 := .add (.add (.const 1) (.mul (.const 2) (.const 2))) (.const 1)) (e2 := .const 0) rfl
      have hz2 : CommField.add CommField.one (CommField.ofInt 2) = (CommField.zero : K) := by
        simpa [env0, PolyRefl.eval, CommField.ofInt_zero, CommField.ofInt_one] using
          PolyRefl.eq_of_norm3_eq h3 env0 (e1 := .add (.const 1) (.const 2)) (e2 := .const 0) rfl
      have hz3 : CommField.add (CommField.ofInt 2) CommField.one = (CommField.zero : K) := by
        rw [CommField.add_comm]; exact hz2
      ext <;> dsimp [matMul3, P, Pinv, matPsum0, matPinvSum0, matId3] <;>
        simp only [CommField.one_mul, CommField.mul_one, CommField.zero_mul, CommField.mul_zero,
                   CommField.zero_add, CommField.add_zero] <;>
        first | rfl | exact hz0 | exact hz1 | exact hz2 | exact hz3
    have hMP : matMul3 M P = matMul3 P N := by
      dsimp [N]; rw [← matMul3_assoc', hPPinv]
      ext <;> dsimp [matMul3, matId3] <;> simp [CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    have hdetP : det3 P = CommField.one := by
      let env : Nat → K := fun _ => CommField.zero
      simpa [det3, P, matPsum0, env, PolyRefl.eval, CommField.ofInt_one, CommField.ofInt_zero] using
        PolyRefl.eq_of_norm3_eq h3 env
          (e1 := .add (.sub (.mul (.const 1) (.sub (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 2))))
                             (.mul (.const 0) (.sub (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 1)))))
                       (.mul (.const 0) (.sub (.mul (.const 1) (.const 2)) (.mul (.const 1) (.const 1)))))
          (e2 := .const 1) rfl
    have hdetPinv : det3 Pinv = CommField.one := by
      let env : Nat → K := fun _ => CommField.zero
      simpa [det3, Pinv, matPinvSum0, env, PolyRefl.eval, CommField.ofInt_one, CommField.ofInt_zero] using
        PolyRefl.eq_of_norm3_eq h3 env
          (e1 := .add (.sub (.mul (.const 1) (.sub (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 1))))
                             (.mul (.const 0) (.sub (.mul (.const 2) (.const 1)) (.mul (.const 0) (.const 1)))))
                       (.mul (.const 0) (.sub (.mul (.const 2) (.const 1)) (.mul (.const 1) (.const 1)))))
          (e2 := .const 1) rfl
    have hdetN : det3 N ≠ CommField.zero := by
      dsimp [N]; rw [RegimeII.det3_mul, RegimeII.det3_mul, hdetP, hdetPinv, CommField.one_mul, CommField.mul_one]; exact hM
    have mod3_eq : ∀ a b : Int, a % 3 = b % 3 → (CommField.ofInt a : K) = CommField.ofInt b := by
      intro a b hab; rw [← PolyRefl.ofInt_mod3 h3 a, ← PolyRefl.ofInt_mod3 h3 b, hab]
    have hP_S0 : applyTensor P matS0_0 = matSp0 ∧ applyTensor P matS0_1 = matSp1 ∧ applyTensor P matS0_2 = matSp2 := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · ext <;> dsimp [applyTensor, matMul3, matTranspose3, P, matPsum0, matS0_0, matS0_1, matS0_2, matSp0, matSp1, matSp2] <;>
        · simp only [← CommField.ofInt_zero, ← CommField.ofInt_one, ← CommField.ofInt_mul, ← CommField.ofInt_add]
          apply mod3_eq; decide
    have hP_K0 : applyTensor P matK0_0 = matKp0 ∧ applyTensor P matK0_1 = matKp1 ∧ applyTensor P matK0_2 = matKp2 := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · ext <;> dsimp [applyTensor, matMul3, matTranspose3, P, matPsum0, matK0_0, matK0_1, matK0_2, matKp0, matKp1, matKp2] <;>
        · simp only [← CommField.ofInt_zero, ← CommField.ofInt_one, ← CommField.ofInt_neg,
                     ← CommField.ofInt_mul, ← CommField.ofInt_add]
          apply mod3_eq; decide
    let linSp (c0 c1 c2 : K) : Mat3 K :=
      relMatAdd (relMatScale c0 matSp0) (relMatAdd (relMatScale c1 matSp1) (relMatScale c2 matSp2))
    let linKp (c0 c1 c2 : K) : Mat3 K :=
      relMatAdd (relMatScale c0 matKp0) (relMatAdd (relMatScale c1 matKp1) (relMatScale c2 matKp2))
    have applyTensor_relMatScale : ∀ (X : Mat3 K) (c : K) (A : Mat3 K),
        applyTensor X (relMatScale c A) = relMatScale c (applyTensor X A) := by
      intro X c A
      ext <;> dsimp [applyTensor, relMatScale, matScale3, matMul3, matTranspose3] <;>
        simp only [CommField.left_distrib, CommField.right_distrib, CommField.mul_assoc] <;> ac_rfl
    have hP_linS : ∀ c0 c1 c2 : K, applyTensor P (linS c0 c1 c2) = linSp c0 c1 c2 := by
      intro c0 c1 c2
      dsimp [linS, linSp]
      rw [applyTensor_relMatAdd, applyTensor_relMatAdd, applyTensor_relMatScale,
          applyTensor_relMatScale, applyTensor_relMatScale, hP_S0.1, hP_S0.2.1, hP_S0.2.2]
    have hP_linK : ∀ c0 c1 c2 : K, applyTensor P (linK c0 c1 c2) = linKp c0 c1 c2 := by
      intro c0 c1 c2
      dsimp [linK, linKp]
      rw [applyTensor_relMatAdd, applyTensor_relMatAdd, applyTensor_relMatScale,
          applyTensor_relMatScale, applyTensor_relMatScale, hP_K0.1, hP_K0.2.1, hP_K0.2.2]
    have hNS0 : applyTensor N matSp0 = linSp C'.m00 C'.m01 C'.m02 := by
      rw [← hP_S0.1, RegimeII.applyTensor_comp, ← hMP, ← RegimeII.applyTensor_comp, hs_eq.1, hP_linS]
    have hNS1 : applyTensor N matSp1 = linSp C'.m10 C'.m11 C'.m12 := by
      rw [← hP_S0.2.1, RegimeII.applyTensor_comp, ← hMP, ← RegimeII.applyTensor_comp, hs_eq.2.1, hP_linS]
    have hNS2 : applyTensor N matSp2 = linSp C'.m20 C'.m21 C'.m22 := by
      rw [← hP_S0.2.2, RegimeII.applyTensor_comp, ← hMP, ← RegimeII.applyTensor_comp, hs_eq.2.2, hP_linS]
    have hNK0 : applyTensor N matKp0 = relMatScale al (linKp C'.m00 C'.m01 C'.m02) := by
      rw [← hP_K0.1, RegimeII.applyTensor_comp, ← hMP, ← RegimeII.applyTensor_comp, hk_eq.1, applyTensor_relMatScale, hP_linK]
    have hNK1 : applyTensor N matKp1 = relMatScale al (linKp C'.m10 C'.m11 C'.m12) := by
      rw [← hP_K0.2.1, RegimeII.applyTensor_comp, ← hMP, ← RegimeII.applyTensor_comp, hk_eq.2.1, applyTensor_relMatScale, hP_linK]
    have hNK2 : applyTensor N matKp2 = relMatScale al (linKp C'.m20 C'.m21 C'.m22) := by
      rw [← hP_K0.2.2, RegimeII.applyTensor_comp, ← hMP, ← RegimeII.applyTensor_comp, hk_eq.2.2, applyTensor_relMatScale, hP_linK]
    -- Show N is upper triangular (N.m10 = 0, N.m20 = 0, N.m21 = 0)
    have h_linSp_z : ∀ c0 c1 c2 : K, (linSp c0 c1 c2).m00 = CommField.zero ∧ (linSp c0 c1 c2).m01 = CommField.zero := by
      intro c0 c1 c2
      dsimp [linSp, relMatAdd, relMatScale, matScale3, matSp0, matSp1, matSp2]
      simp [CommField.mul_zero, CommField.add_zero]
    have hn_00_0 := congrArg Mat3.m00 hNS0
    have hn_00_1 := congrArg Mat3.m00 hNS1
    have hn_00_2 := congrArg Mat3.m00 hNS2
    have hn_01_1 := congrArg Mat3.m01 hNS1
    rw [(h_linSp_z _ _ _).1] at hn_00_0 hn_00_1 hn_00_2
    rw [(h_linSp_z _ _ _).2] at hn_01_1
    have hm20_sq : CommField.mul N.m20 N.m20 = CommField.zero := by
      have hdiff := congrArg (fun x => x) (CommField.sub_eq_zero_iff.mpr (hn_00_2.trans hn_00_1.symm))
      -- In char 3: (N^T Sp2 N)_00 - (N^T Sp1 N)_00 - 2*((N^T Sp0 N)_00 - (N^T Sp1 N)_00) = N.m20^2!
      have hcomb : CommField.sub (CommField.sub (applyTensor N matSp2).m00 (applyTensor N matSp1).m00)
          (CommField.mul (CommField.ofInt 2) (CommField.sub (applyTensor N matSp0).m00 (applyTensor N matSp1).m00)) =
          CommField.mul N.m20 N.m20 := by
        dsimp [applyTensor, matMul3, matTranspose3, matSp0, matSp1, matSp2]
        let env : Nat → K := fun i => match i with | 0 => N.m00 | 1 => N.m10 | _ => N.m20
        simpa [env, PolyRefl.eval, CommField.ofInt_zero, CommField.ofInt_one] using
          PolyRefl.eq_of_norm3_eq h3 env char3_hm20_norm
      rw [← hcomb, hn_00_0, hn_00_1, hn_00_2]; simp [CommField.sub, CommField.neg_zero, CommField.add_zero, CommField.mul_zero]
    have hm20 : N.m20 = CommField.zero := (CommField.mul_eq_zero hm20_sq).elim id id
    have hm10_sq : CommField.mul N.m10 N.m10 = CommField.zero := by
      rw [← hn_00_1]
      dsimp [applyTensor, matMul3, matTranspose3, matSp1]
      rw [hm20]; simp [CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero, CommField.mul_one, CommField.one_mul]
    have hm10 : N.m10 = CommField.zero := (CommField.mul_eq_zero hm10_sq).elim id id
    have hm00_nz : N.m00 ≠ CommField.zero := by
      intro hm00; apply hdetN; dsimp [det3, CommField.sub]; rw [hm00, hm10, hm20]; simp [CommField.zero_mul, CommField.mul_zero, CommField.neg_zero, CommField.add_zero]
    have hm21 : N.m21 = CommField.zero := by
      dsimp [applyTensor, matMul3, matTranspose3, matSp1] at hn_01_1
      rw [hm10, hm20] at hn_01_1
      simp only [CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero, CommField.mul_one, CommField.one_mul] at hn_01_1
      exact (CommField.mul_eq_zero hn_01_1).resolve_left hm00_nz
    have hm22_nz : N.m22 ≠ CommField.zero := by
      intro hm22; apply hdetN; dsimp [det3, CommField.sub]; rw [hm10, hm20, hm21, hm22]; simp [CommField.zero_mul, CommField.mul_zero, CommField.neg_zero, CommField.add_zero]
    -- Now read off C'_{i0} from hNS0, hNS1, hNS2 and D_{i0} from hNK0, hNK1, hNK2, and apply char3_sum0_elim_eq!
    have get_c0 : ∀ (A : Mat3 K) (c0 c1 c2 : K), A = linSp c0 c1 c2 →
        c0 = CommField.add A.m12 A.m22 := by
      intro A c0 c1 c2 hA
      have h12 := congrArg Mat3.m12 hA
      have h22 := congrArg Mat3.m22 hA
      dsimp [linSp, relMatAdd, relMatScale, matScale3, matSp0, matSp1, matSp2] at h12 h22
      rw [h12, h22]
      have h_3c2 : CommField.add (CommField.mul c2 (CommField.ofInt 2)) c2 = CommField.zero := by
        let env : Nat → K := fun _ => c2
        simpa [env, PolyRefl.eval, CommField.ofInt_zero] using
          PolyRefl.eq_of_norm3_eq h3 env (e1 := .add (.mul (.var 0) (.const 2)) (.var 0)) (e2 := .const 0) rfl
      simp only [CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero]
      rw [CommField.add_assoc, h_3c2, CommField.add_zero]
    have get_d0 : ∀ (A : Mat3 K) (d0 d1 d2 : K), A = relMatScale al (linKp d0 d1 d2) →
        A.m12 = CommField.mul al d0 := by
      intro A d0 d1 d2 hA
      have h12 := congrArg Mat3.m12 hA
      dsimp [relMatScale, matScale3, linKp, relMatAdd, matKp0, matKp1, matKp2] at h12
      rw [h12]; simp [CommField.mul_one, CommField.mul_zero, CommField.add_zero]
    have hc00 := get_c0 _ _ _ _ hNS0
    have hc10 := get_c0 _ _ _ _ hNS1
    have hc20 := get_c0 _ _ _ _ hNS2
    have hd00 := get_d0 _ _ _ _ hNK0
    have hd10 := get_d0 _ _ _ _ hNK1
    have hd20 := get_d0 _ _ _ _ hNK2
    have h_two : ∀ t : K, CommField.add t t = CommField.mul (CommField.ofInt 2) t := by
      intro t
      let env : Nat → K := fun _ => t
      simpa [env, PolyRefl.eval] using
        PolyRefl.eq_of_norm_eq env (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const 2) (.var 0)) rfl
    have heq00 : CommField.sub (CommField.add (CommField.mul N.m01 (CommField.add N.m12 N.m22))
                                             (CommField.mul N.m11 (CommField.add (CommField.mul (CommField.ofInt 2) N.m02) N.m22)))
        (CommField.mul al (CommField.add
          (CommField.add (CommField.add (CommField.mul N.m11 N.m12) (CommField.mul N.m01 N.m22)) (CommField.mul N.m11 N.m22))
          (CommField.add (CommField.add (CommField.mul (CommField.ofInt 2) (CommField.mul N.m02 N.m22)) (CommField.mul N.m12 N.m12))
                         (CommField.mul (CommField.ofInt 2) (CommField.mul N.m12 N.m22))))) = CommField.zero := by
      have s1 : (applyTensor N matSp0).m12 = CommField.add (CommField.add (CommField.mul N.m11 N.m12) (CommField.mul N.m01 N.m22)) (CommField.mul N.m11 N.m22) := by
        dsimp [applyTensor, matMul3, matTranspose3, matSp0]; rw [hm21]
        simp only [CommField.zero_mul, CommField.mul_zero, CommField.zero_add, CommField.add_zero, CommField.one_mul, CommField.mul_one, CommField.left_distrib]
        ac_rfl
      have s2 : (applyTensor N matSp0).m22 = CommField.add (CommField.add (CommField.mul (CommField.ofInt 2) (CommField.mul N.m02 N.m22)) (CommField.mul N.m12 N.m12))
          (CommField.mul (CommField.ofInt 2) (CommField.mul N.m12 N.m22)) := by
        dsimp [applyTensor, matMul3, matTranspose3, matSp0]
        simp only [CommField.zero_mul, CommField.mul_zero, CommField.zero_add, CommField.add_zero, CommField.one_mul, CommField.mul_one, CommField.left_distrib]
        have h1 : CommField.add (CommField.mul N.m02 N.m22) (CommField.mul N.m22 N.m02) = CommField.mul (CommField.ofInt 2) (CommField.mul N.m02 N.m22) := by
          rw [CommField.mul_comm N.m22 N.m02]; exact h_two _
        have h2 : CommField.add (CommField.mul N.m12 N.m22) (CommField.mul N.m22 N.m12) = CommField.mul (CommField.ofInt 2) (CommField.mul N.m12 N.m22) := by
          rw [CommField.mul_comm N.m22 N.m12]; exact h_two _
        have ha : CommField.add (CommField.add (CommField.mul N.m02 N.m22) (CommField.add (CommField.mul N.m12 N.m12) (CommField.mul N.m12 N.m22)))
                                (CommField.add (CommField.mul N.m22 N.m02) (CommField.mul N.m22 N.m12)) =
            CommField.add (CommField.add (CommField.add (CommField.mul N.m02 N.m22) (CommField.mul N.m22 N.m02)) (CommField.mul N.m12 N.m12))
                          (CommField.add (CommField.mul N.m12 N.m22) (CommField.mul N.m22 N.m12)) := by ac_rfl
        rw [ha, h1, h2]
      have s3 : (applyTensor N matKp0).m12 = CommField.add (CommField.mul N.m01 (CommField.add N.m12 N.m22))
          (CommField.mul N.m11 (CommField.add (CommField.mul (CommField.ofInt 2) N.m02) N.m22)) := by
        dsimp [applyTensor, matMul3, matTranspose3, matKp0]; rw [hm21]
        simp only [CommField.zero_mul, CommField.mul_zero, CommField.zero_add, CommField.add_zero, CommField.one_mul, CommField.mul_one, CommField.left_distrib]
      rw [← s1, ← s2, ← s3, ← hc00, ← hd00]; dsimp [CommField.sub]; exact CommField.add_neg _
    have heq10 : CommField.sub (CommField.add (CommField.mul N.m01 (CommField.add N.m12 (CommField.mul (CommField.ofInt 2) N.m22)))
                                             (CommField.mul N.m11 (CommField.mul (CommField.ofInt 2) N.m02)))
        (CommField.mul al (CommField.add
          (CommField.add (CommField.mul N.m11 N.m12) (CommField.mul N.m01 N.m22))
          (CommField.add (CommField.mul (CommField.ofInt 2) (CommField.mul N.m02 N.m22)) (CommField.mul N.m12 N.m12)))) = CommField.zero := by
      have s1 : (applyTensor N matSp1).m12 = CommField.add (CommField.mul N.m11 N.m12) (CommField.mul N.m01 N.m22) := by
        dsimp [applyTensor, matMul3, matTranspose3, matSp1]; rw [hm21]
        simp only [CommField.zero_mul, CommField.mul_zero, CommField.zero_add, CommField.add_zero, CommField.one_mul, CommField.mul_one, CommField.left_distrib]
        ac_rfl
      have s2 : (applyTensor N matSp1).m22 = CommField.add (CommField.mul (CommField.ofInt 2) (CommField.mul N.m02 N.m22)) (CommField.mul N.m12 N.m12) := by
        dsimp [applyTensor, matMul3, matTranspose3, matSp1]
        simp only [CommField.zero_mul, CommField.mul_zero, CommField.zero_add, CommField.add_zero, CommField.one_mul, CommField.mul_one, CommField.left_distrib]
        have h1 : CommField.add (CommField.mul N.m02 N.m22) (CommField.mul N.m22 N.m02) = CommField.mul (CommField.ofInt 2) (CommField.mul N.m02 N.m22) := by
          rw [CommField.mul_comm N.m22 N.m02]; exact h_two _
        have ha : CommField.add (CommField.add (CommField.mul N.m02 N.m22) (CommField.mul N.m12 N.m12)) (CommField.mul N.m22 N.m02) =
            CommField.add (CommField.add (CommField.mul N.m02 N.m22) (CommField.mul N.m22 N.m02)) (CommField.mul N.m12 N.m12) := by ac_rfl
        rw [ha, h1]
      have s3 : (applyTensor N matKp1).m12 = CommField.add (CommField.mul N.m01 (CommField.add N.m12 (CommField.mul (CommField.ofInt 2) N.m22)))
          (CommField.mul N.m11 (CommField.mul (CommField.ofInt 2) N.m02)) := by
        dsimp [applyTensor, matMul3, matTranspose3, matKp1]; rw [hm21]
        simp only [CommField.zero_mul, CommField.mul_zero, CommField.zero_add, CommField.add_zero, CommField.one_mul, CommField.mul_one, CommField.left_distrib]
      rw [← s1, ← s2, ← s3, ← hc10, ← hd10]; dsimp [CommField.sub]; exact CommField.add_neg _
    have heq20 : CommField.sub (CommField.add (CommField.mul N.m01 N.m12) (CommField.mul N.m11 (CommField.mul (CommField.ofInt 2) N.m02)))
        (CommField.mul al (CommField.add
          (CommField.add (CommField.add (CommField.mul N.m11 N.m12) (CommField.mul N.m01 N.m22))
                         (CommField.mul (CommField.ofInt 2) (CommField.mul N.m11 N.m22)))
          (CommField.add (CommField.add (CommField.add (CommField.mul (CommField.ofInt 2) (CommField.mul N.m02 N.m22)) (CommField.mul N.m12 N.m12))
                                        (CommField.mul N.m12 N.m22))
                         (CommField.mul N.m22 N.m22)))) = CommField.zero := by
      have s1 : (applyTensor N matSp2).m12 = CommField.add (CommField.add (CommField.mul N.m11 N.m12) (CommField.mul N.m01 N.m22))
          (CommField.mul (CommField.ofInt 2) (CommField.mul N.m11 N.m22)) := by
        dsimp [applyTensor, matMul3, matTranspose3, matSp2]; rw [hm21]
        simp only [CommField.zero_mul, CommField.mul_zero, CommField.zero_add, CommField.add_zero, CommField.one_mul, CommField.mul_one, CommField.left_distrib]
        ac_rfl
      have s2 : (applyTensor N matSp2).m22 = CommField.add (CommField.add (CommField.add (CommField.mul (CommField.ofInt 2) (CommField.mul N.m02 N.m22)) (CommField.mul N.m12 N.m12))
          (CommField.mul N.m12 N.m22)) (CommField.mul N.m22 N.m22) := by
        dsimp [applyTensor, matMul3, matTranspose3, matSp2]
        simp only [CommField.zero_mul, CommField.mul_zero, CommField.zero_add, CommField.add_zero, CommField.one_mul, CommField.mul_one, CommField.left_distrib]
        -- Look: N.m22*(N.m02 + 2*N.m12 + N.m22) + N.m12*(N.m12 + 2*N.m22) + N.m02*N.m22
        -- Wait: in char 3, 2 + 2 = 1 mod 3! Let's use PolyRefl.eq_of_norm3_eq cleanly!
        let env5 : Nat → K := fun i => match i with | 0 => N.m02 | 1 => N.m12 | _ => N.m22
        have h_s2 : CommField.add (CommField.add (CommField.mul N.m02 N.m22)
                                                (CommField.add (CommField.mul N.m12 N.m12) (CommField.mul N.m12 (CommField.mul (CommField.ofInt 2) N.m22))))
                                  (CommField.add (CommField.add (CommField.mul N.m22 N.m02) (CommField.mul N.m22 (CommField.mul (CommField.ofInt 2) N.m12)))
                                                (CommField.mul N.m22 N.m22)) =
            CommField.add (CommField.add (CommField.add (CommField.mul (CommField.ofInt 2) (CommField.mul N.m02 N.m22)) (CommField.mul N.m12 N.m12))
                                         (CommField.mul N.m12 N.m22))
                          (CommField.mul N.m22 N.m22) := by
          simpa [env5, PolyRefl.eval] using
            PolyRefl.eq_of_norm3_eq h3 env5
              (e1 := .add (.add (.mul (.var 0) (.var 2)) (.add (.mul (.var 1) (.var 1)) (.mul (.var 1) (.mul (.const 2) (.var 2)))))
                          (.add (.add (.mul (.var 2) (.var 0)) (.mul (.var 2) (.mul (.const 2) (.var 1)))) (.mul (.var 2) (.var 2))))
              (e2 := .add (.add (.add (.mul (.const 2) (.mul (.var 0) (.var 2))) (.mul (.var 1) (.var 1))) (.mul (.var 1) (.var 2))) (.mul (.var 2) (.var 2))) rfl
        rw [← h_s2]
      have s3 : (applyTensor N matKp2).m12 = CommField.add (CommField.mul N.m01 N.m12) (CommField.mul N.m11 (CommField.mul (CommField.ofInt 2) N.m02)) := by
        dsimp [applyTensor, matMul3, matTranspose3, matKp2]; rw [hm21]
        simp only [CommField.zero_mul, CommField.mul_zero, CommField.zero_add, CommField.add_zero, CommField.one_mul, CommField.mul_one, CommField.left_distrib]
      rw [← s1, ← s2, ← s3, ← hc20, ← hd20]; dsimp [CommField.sub]; exact CommField.add_neg _
    have hid := char3_sum0_elim_eq h3 N.m11 N.m22 N.m01 N.m02 N.m12 al
    dsimp only at hid
    have hid0 : CommField.mul (CommField.ofInt 2)
        (CommField.mul (CommField.mul N.m22 (CommField.mul N.m22 N.m22))
                       (CommField.mul al (CommField.sub CommField.one (CommField.mul al al)))) = CommField.zero := by
      rw [← hid, heq00, heq10, heq20]
      simp [CommField.sub, CommField.neg_zero, CommField.add_zero, CommField.mul_zero, CommField.zero_mul]
    have h1al2 : CommField.sub CommField.one (CommField.mul al al) = CommField.zero :=
      (CommField.mul_eq_zero ((CommField.mul_eq_zero ((CommField.mul_eq_zero hid0).resolve_left (char3_charNe2 h3))).resolve_left
        (CommField.mul_ne_zero hm22_nz (CommField.mul_ne_zero hm22_nz hm22_nz)))).resolve_left hal_nz
    have hal2 : CommField.mul al al = CommField.one := (CommField.eq_of_sub_eq_zero h1al2).symm
    have hsq : CommField.mul (CommField.sub al CommField.one) (CommField.add al CommField.one) = CommField.zero := by
      have hre : CommField.mul (CommField.sub al CommField.one) (CommField.add al CommField.one) =
          CommField.sub (CommField.mul al al) CommField.one := by
        let e : Nat → K := fun _ => al
        simpa [e, PolyRefl.eval, CommField.ofInt_one] using
          PolyRefl.eq_of_norm_eq e (e1 := .mul (.sub (.var 0) (.const 1)) (.add (.var 0) (.const 1)))
            (e2 := .sub (.mul (.var 0) (.var 0)) (.const 1)) rfl
      rw [hre, hal2]; dsimp [CommField.sub]; exact CommField.add_neg _
    cases CommField.mul_eq_zero hsq with
    | inl hm1 =>
      have hal1 := CommField.eq_of_sub_eq_zero hm1
      have hdiv : CommField.div d' s' = CommField.div d s := by
        dsimp [al, CommField.div] at hal1
        have h := congrArg (fun x => CommField.mul x (CommField.div d s)) hal1
        dsimp [CommField.div] at h
        rw [CommField.mul_assoc, CommField.inv_mul (CommField.mul_ne_zero hd_nz (CommField.inv_ne_zero hqm1)),
            CommField.mul_one, CommField.one_mul] at h
        exact h
      -- (1-q')/(1+q') = (1-q)/(1+q) => q' = q
      have hcross : CommField.mul (CommField.sub CommField.one q') (CommField.add CommField.one q) =
          CommField.mul (CommField.sub CommField.one q) (CommField.add CommField.one q') := by
        dsimp [CommField.div, d, s, d', s'] at hdiv
        have h := congrArg (fun x => CommField.mul (CommField.mul x s') s) hdiv
        have hl : CommField.mul (CommField.mul (CommField.mul d' (CommField.inv s')) s') s = CommField.mul d' s := by
          rw [CommField.mul_assoc d' (CommField.inv s') s', CommField.inv_mul hqm1', CommField.mul_one]
        have hr : CommField.mul (CommField.mul (CommField.mul d (CommField.inv s)) s') s = CommField.mul d s' := by
          have : CommField.mul (CommField.mul (CommField.mul d (CommField.inv s)) s') s =
              CommField.mul d (CommField.mul (CommField.mul (CommField.inv s) s) s') := by ac_rfl
          rw [this, CommField.inv_mul hqm1, CommField.one_mul]
        rw [hl, hr] at h; exact h
      have hqdiff : CommField.mul (CommField.ofInt 2) (CommField.sub q q') = CommField.zero := by
        have hs := CommField.sub_eq_zero_iff.mpr hcross
        let e : Nat → K := fun i => match i with | 0 => q | _ => q'
        have hre : CommField.sub (CommField.mul (CommField.sub CommField.one q') (CommField.add CommField.one q))
                                 (CommField.mul (CommField.sub CommField.one q) (CommField.add CommField.one q')) =
                   CommField.mul (CommField.ofInt 2) (CommField.sub q q') := by
          simpa [e, PolyRefl.eval, CommField.ofInt_one] using
            PolyRefl.eq_of_norm_eq e
              (e1 := .sub (.mul (.sub (.const 1) (.var 1)) (.add (.const 1) (.var 0)))
                           (.mul (.sub (.const 1) (.var 0)) (.add (.const 1) (.var 1))))
              (e2 := .mul (.const 2) (.sub (.var 0) (.var 1))) rfl
        rw [← hre]; exact hs
      exact Or.inl (CommField.eq_of_sub_eq_zero ((CommField.mul_eq_zero hqdiff).resolve_left (char3_charNe2 h3))).symm
    | inr hp1 =>
      have halm1 : al = CommField.neg CommField.one :=
        (CommField.neg_eq_of_add_eq_zero (by rw [CommField.add_comm]; exact hp1)).symm
      have hdiv : CommField.div d' s' = CommField.neg (CommField.div d s) := by
        dsimp [al, CommField.div] at halm1
        have h := congrArg (fun x => CommField.mul x (CommField.div d s)) halm1
        dsimp [CommField.div] at h
        rw [CommField.mul_assoc, CommField.inv_mul (CommField.mul_ne_zero hd_nz (CommField.inv_ne_zero hqm1)),
            CommField.mul_one, CommField.neg_mul, CommField.one_mul] at h
        exact h
      have hcross : CommField.mul (CommField.sub CommField.one q') (CommField.add CommField.one q) =
          CommField.neg (CommField.mul (CommField.sub CommField.one q) (CommField.add CommField.one q')) := by
        dsimp [CommField.div, d, s, d', s'] at hdiv
        have h := congrArg (fun x => CommField.mul (CommField.mul x s') s) hdiv
        have hl : CommField.mul (CommField.mul (CommField.mul d' (CommField.inv s')) s') s = CommField.mul d' s := by
          rw [CommField.mul_assoc d' (CommField.inv s') s', CommField.inv_mul hqm1', CommField.mul_one]
        have hr : CommField.mul (CommField.mul (CommField.neg (CommField.mul d (CommField.inv s))) s') s =
            CommField.neg (CommField.mul d s') := by
          rw [CommField.neg_mul, CommField.neg_mul]
          congr 1
          have : CommField.mul (CommField.mul (CommField.mul d (CommField.inv s)) s') s =
              CommField.mul d (CommField.mul (CommField.mul (CommField.inv s) s) s') := by ac_rfl
          rw [this, CommField.inv_mul hqm1, CommField.one_mul]
        rw [hl, hr] at h; exact h
      have hqprod : CommField.mul (CommField.ofInt 2) (CommField.sub CommField.one (CommField.mul q q')) = CommField.zero := by
        have hs : CommField.add (CommField.mul (CommField.sub CommField.one q') (CommField.add CommField.one q))
                                (CommField.mul (CommField.sub CommField.one q) (CommField.add CommField.one q')) = CommField.zero := by
          rw [hcross, CommField.add_comm, CommField.add_neg]
        let e : Nat → K := fun i => match i with | 0 => q | _ => q'
        have hre : CommField.add (CommField.mul (CommField.sub CommField.one q') (CommField.add CommField.one q))
                                 (CommField.mul (CommField.sub CommField.one q) (CommField.add CommField.one q')) =
                   CommField.mul (CommField.ofInt 2) (CommField.sub CommField.one (CommField.mul q q')) := by
          simpa [e, PolyRefl.eval, CommField.ofInt_one] using
            PolyRefl.eq_of_norm_eq e
              (e1 := .add (.mul (.sub (.const 1) (.var 1)) (.add (.const 1) (.var 0)))
                           (.mul (.sub (.const 1) (.var 0)) (.add (.const 1) (.var 1))))
              (e2 := .mul (.const 2) (.sub (.const 1) (.mul (.var 0) (.var 1)))) rfl
        rw [← hre]; exact hs
      exact Or.inr (CommField.eq_of_sub_eq_zero ((CommField.mul_eq_zero hqprod).resolve_left (char3_charNe2 h3))).symm
  · rintro (rfl | hqq')
    · exact gradedIso_refl _ _ _
    · have hswap := gradedIso_swap (K := K) CommField.one q (CommField.neg (CommField.add CommField.one q))
      have hsc := gradedIso_scale (K := K) (p := q) (q := CommField.one)
        (r := CommField.neg (CommField.add CommField.one q)) (CommField.inv_ne_zero hq0)
      have h1 : CommField.mul (CommField.inv q) q = CommField.one := CommField.inv_mul hq0
      have h2 : CommField.mul (CommField.inv q) CommField.one = q' := by
        rw [CommField.mul_one]
        have hh : CommField.mul q (CommField.inv q) = CommField.mul q q' := by
          rw [CommField.mul_comm, h1, hqq']
        exact CommField.mul_left_cancel hq0 hh
      have h2' : CommField.mul (CommField.inv q) CommField.one = q' := h2
      have h3r : CommField.mul (CommField.inv q) (CommField.neg (CommField.add CommField.one q)) =
          CommField.neg (CommField.add CommField.one q') := by
        rw [CommField.mul_neg, CommField.left_distrib, h1, h2', CommField.add_comm q' CommField.one]
      rw [h1, h2, h3r] at hsc
      exact RegimeII.gradedIso_trans hswap hsc

/-! ### Main Stratum Classification in Characteristic 3 -/

private theorem char3_sum_cube_norm :
    PolyRefl.norm3 (.mul (.add (.add (.var 0) (.var 1)) (.const 1))
                         (.mul (.add (.add (.var 0) (.var 1)) (.const 1))
                               (.add (.add (.var 0) (.var 1)) (.const 1)))) =
    PolyRefl.norm3 (.add (.add (.mul (.var 0) (.mul (.var 0) (.var 0)))
                               (.mul (.var 1) (.mul (.var 1) (.var 1))))
                         (.const 1)) := by
  rfl

private theorem char3_cubic_diff_norm :
    let P := PolyRefl.Expr.var 0; let Q := PolyRefl.Expr.var 1
    let V0 := PolyRefl.Expr.var 2; let V1 := PolyRefl.Expr.var 3; let V2 := PolyRefl.Expr.var 4
    let U0 := PolyRefl.Expr.var 5; let U1 := PolyRefl.Expr.var 6; let U2 := PolyRefl.Expr.var 7
    let pc (x y z : PolyRefl.Expr) : PolyRefl.Expr :=
      .sub (.mul (.add (.add (.mul P (.mul P P)) (.mul Q (.mul Q Q))) (.const 1)) (.mul x (.mul y z)))
           (.mul (.mul P Q) (.add (.add (.mul x (.mul x x)) (.mul y (.mul y y))) (.mul z (.mul z z))))
    PolyRefl.norm3 (.sub (.sub (pc (.add V0 U0) (.add V1 U1) (.add V2 U2))
                               (pc (.sub V0 U0) (.sub V1 U1) (.sub V2 U2)))
                         (.mul (.const 2) (pc U0 U1 U2))) =
    PolyRefl.norm3 (.mul (.mul (.const 2)
                               (.add (.add (.mul P (.mul P P)) (.mul Q (.mul Q Q))) (.const 1)))
                         (.add (.add (.mul (.mul V0 V1) U2) (.mul (.mul V0 U1) V2)) (.mul (.mul U0 V1) V2))) := by
  rfl

theorem gradedIso_diag_only_any {K : Type} [CommField K] (hnc : NoCubeRoot1 K)
    {x y a' b' d0 d1 d2 : K}
    (hx_ne : x ≠ CommField.zero ∨ y ≠ CommField.zero)
    (hd0 : d0 ≠ CommField.zero) (hd1 : d1 ≠ CommField.zero) (hd2 : d2 ≠ CommField.zero)
    (C : Mat3 K)
    (e1 : applyTensor ⟨d0, CommField.zero, CommField.zero, CommField.zero, d1, CommField.zero, CommField.zero, CommField.zero, d2⟩
                      (sklyaninF1 K x y CommField.one) = linCombRels C.m00 C.m01 C.m02 a' b' CommField.one)
    (e2 : applyTensor ⟨d0, CommField.zero, CommField.zero, CommField.zero, d1, CommField.zero, CommField.zero, CommField.zero, d2⟩
                      (sklyaninF2 K x y CommField.one) = linCombRels C.m10 C.m11 C.m12 a' b' CommField.one)
    (e3 : applyTensor ⟨d0, CommField.zero, CommField.zero, CommField.zero, d1, CommField.zero, CommField.zero, CommField.zero, d2⟩
                      (sklyaninF3 K x y CommField.one) = linCombRels C.m20 C.m21 C.m22 a' b' CommField.one) :
    a' = x ∧ b' = y := by
  have c00 := congrArg Mat3.m00 e1
  have c11 := congrArg Mat3.m11 e2
  have c22 := congrArg Mat3.m22 e3
  dsimp [applyTensor, matMul3, matTranspose3, linCombRels, relMatAdd, relMatScale, matScale3,
         sklyaninF1, sklyaninF2, sklyaninF3] at c00 c11 c22
  simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at c00 c11 c22
  have e1_12 := congrArg Mat3.m12 e1; have e1_21 := congrArg Mat3.m21 e1
  have e2_20 := congrArg Mat3.m20 e2; have e2_02 := congrArg Mat3.m02 e2
  have e3_01 := congrArg Mat3.m01 e3; have e3_10 := congrArg Mat3.m10 e3
  dsimp [applyTensor, matMul3, matTranspose3, linCombRels, relMatAdd, relMatScale, matScale3,
         sklyaninF1, sklyaninF2, sklyaninF3] at e1_12 e1_21 e2_20 e2_02 e3_01 e3_10
  simp only [CommField.one_mul, CommField.mul_one, CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero] at e1_12 e1_21 e2_20 e2_02 e3_01 e3_10
  rw [← c00] at e1_12 e1_21
  rw [← c11] at e2_20 e2_02
  rw [← c22] at e3_01 e3_10
  cases hx_ne with
  | inl hx =>
    have ha' : a' ≠ CommField.zero := by
      intro ha0; rw [ha0, CommField.mul_zero] at e1_12
      exact hx ((CommField.mul_eq_zero ((CommField.mul_eq_zero e1_12).resolve_left hd1)).resolve_right hd2)
    have h01 : CommField.mul (CommField.mul x (CommField.mul d2 a'))
                             (CommField.sub (CommField.mul d1 (CommField.mul d1 d1)) (CommField.mul d0 (CommField.mul d0 d0))) = CommField.zero := by
      have p1 : CommField.mul (CommField.mul d1 (CommField.mul x d2)) (CommField.mul (CommField.mul d1 d1) a') =
                CommField.mul (CommField.mul (CommField.mul d0 d0) a') (CommField.mul d2 (CommField.mul x d0)) := by
        rw [e1_12, e2_20]
      let env : Nat → K := fun i => match i with | 0 => x | 1 => d0 | 2 => d1 | 3 => d2 | _ => a'
      have hre : CommField.sub (CommField.mul (CommField.mul d1 (CommField.mul x d2)) (CommField.mul (CommField.mul d1 d1) a'))
                               (CommField.mul (CommField.mul (CommField.mul d0 d0) a') (CommField.mul d2 (CommField.mul x d0))) =
                 CommField.mul (CommField.mul x (CommField.mul d2 a'))
                               (CommField.sub (CommField.mul d1 (CommField.mul d1 d1)) (CommField.mul d0 (CommField.mul d0 d0))) :=
        PolyRefl.eq_of_norm_eq env
          (e1 := .sub (.mul (.mul (.var 2) (.mul (.var 0) (.var 3))) (.mul (.mul (.var 2) (.var 2)) (.var 4)))
                       (.mul (.mul (.mul (.var 1) (.var 1)) (.var 4)) (.mul (.var 3) (.mul (.var 0) (.var 1)))))
          (e2 := .mul (.mul (.var 0) (.mul (.var 3) (.var 4)))
                      (.sub (.mul (.var 2) (.mul (.var 2) (.var 2))) (.mul (.var 1) (.mul (.var 1) (.var 1))))) rfl
      rw [← hre]; exact CommField.sub_eq_zero_iff.mpr p1
    have hd10 : d1 = d0 := cube_eq_cube_of_noCubeRoot1 hnc
      (CommField.eq_of_sub_eq_zero ((CommField.mul_eq_zero h01).resolve_left (CommField.mul_ne_zero hx (CommField.mul_ne_zero hd2 ha'))))
    have h02 : CommField.mul (CommField.mul x (CommField.mul d1 a'))
                             (CommField.sub (CommField.mul d2 (CommField.mul d2 d2)) (CommField.mul d0 (CommField.mul d0 d0))) = CommField.zero := by
      have p1 : CommField.mul (CommField.mul d1 (CommField.mul x d2)) (CommField.mul (CommField.mul d2 d2) a') =
                CommField.mul (CommField.mul (CommField.mul d0 d0) a') (CommField.mul d0 (CommField.mul x d1)) := by
        rw [e1_12, e3_01]
      let env : Nat → K := fun i => match i with | 0 => x | 1 => d0 | 2 => d1 | 3 => d2 | _ => a'
      have hre : CommField.sub (CommField.mul (CommField.mul d1 (CommField.mul x d2)) (CommField.mul (CommField.mul d2 d2) a'))
                               (CommField.mul (CommField.mul (CommField.mul d0 d0) a') (CommField.mul d0 (CommField.mul x d1))) =
                 CommField.mul (CommField.mul x (CommField.mul d1 a'))
                               (CommField.sub (CommField.mul d2 (CommField.mul d2 d2)) (CommField.mul d0 (CommField.mul d0 d0))) :=
        PolyRefl.eq_of_norm_eq env
          (e1 := .sub (.mul (.mul (.var 2) (.mul (.var 0) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 4)))
                       (.mul (.mul (.mul (.var 1) (.var 1)) (.var 4)) (.mul (.var 1) (.mul (.var 0) (.var 2)))))
          (e2 := .mul (.mul (.var 0) (.mul (.var 2) (.var 4)))
                      (.sub (.mul (.var 3) (.mul (.var 3) (.var 3))) (.mul (.var 1) (.mul (.var 1) (.var 1))))) rfl
      rw [← hre]; exact CommField.sub_eq_zero_iff.mpr p1
    have hd20 : d2 = d0 := cube_eq_cube_of_noCubeRoot1 hnc
      (CommField.eq_of_sub_eq_zero ((CommField.mul_eq_zero h02).resolve_left (CommField.mul_ne_zero hx (CommField.mul_ne_zero hd1 ha'))))
    rw [hd10, hd20] at e1_12 e1_21
    have hxa : CommField.mul (CommField.mul d0 d0) x = CommField.mul (CommField.mul d0 d0) a' := by
      rw [← e1_12]; ac_rfl
    have hyb : CommField.mul (CommField.mul d0 d0) y = CommField.mul (CommField.mul d0 d0) b' := by
      rw [← e1_21]; ac_rfl
    exact ⟨(CommField.mul_left_cancel (CommField.mul_ne_zero hd0 hd0) hxa).symm,
           (CommField.mul_left_cancel (CommField.mul_ne_zero hd0 hd0) hyb).symm⟩
  | inr hy =>
    have hb' : b' ≠ CommField.zero := by
      intro hb0; rw [hb0, CommField.mul_zero] at e1_21
      exact hy ((CommField.mul_eq_zero ((CommField.mul_eq_zero e1_21).resolve_left hd2)).resolve_right hd1)
    have h01 : CommField.mul (CommField.mul y (CommField.mul d2 b'))
                             (CommField.sub (CommField.mul d1 (CommField.mul d1 d1)) (CommField.mul d0 (CommField.mul d0 d0))) = CommField.zero := by
      have p1 : CommField.mul (CommField.mul d2 (CommField.mul y d1)) (CommField.mul (CommField.mul d1 d1) b') =
                CommField.mul (CommField.mul (CommField.mul d0 d0) b') (CommField.mul d0 (CommField.mul y d2)) := by
        rw [e1_21, e2_02]
      let env : Nat → K := fun i => match i with | 0 => y | 1 => d0 | 2 => d1 | 3 => d2 | _ => b'
      have hre : CommField.sub (CommField.mul (CommField.mul d2 (CommField.mul y d1)) (CommField.mul (CommField.mul d1 d1) b'))
                               (CommField.mul (CommField.mul (CommField.mul d0 d0) b') (CommField.mul d0 (CommField.mul y d2))) =
                 CommField.mul (CommField.mul y (CommField.mul d2 b'))
                               (CommField.sub (CommField.mul d1 (CommField.mul d1 d1)) (CommField.mul d0 (CommField.mul d0 d0))) :=
        PolyRefl.eq_of_norm_eq env
          (e1 := .sub (.mul (.mul (.var 3) (.mul (.var 0) (.var 2))) (.mul (.mul (.var 2) (.var 2)) (.var 4)))
                       (.mul (.mul (.mul (.var 1) (.var 1)) (.var 4)) (.mul (.var 1) (.mul (.var 0) (.var 3)))))
          (e2 := .mul (.mul (.var 0) (.mul (.var 3) (.var 4)))
                      (.sub (.mul (.var 2) (.mul (.var 2) (.var 2))) (.mul (.var 1) (.mul (.var 1) (.var 1))))) rfl
      rw [← hre]; exact CommField.sub_eq_zero_iff.mpr p1
    have hd10 : d1 = d0 := cube_eq_cube_of_noCubeRoot1 hnc
      (CommField.eq_of_sub_eq_zero ((CommField.mul_eq_zero h01).resolve_left (CommField.mul_ne_zero hy (CommField.mul_ne_zero hd2 hb'))))
    have h02 : CommField.mul (CommField.mul y (CommField.mul d1 b'))
                             (CommField.sub (CommField.mul d2 (CommField.mul d2 d2)) (CommField.mul d0 (CommField.mul d0 d0))) = CommField.zero := by
      have p1 : CommField.mul (CommField.mul d2 (CommField.mul y d1)) (CommField.mul (CommField.mul d2 d2) b') =
                CommField.mul (CommField.mul (CommField.mul d0 d0) b') (CommField.mul d1 (CommField.mul y d0)) := by
        rw [e1_21, e3_10]
      let env : Nat → K := fun i => match i with | 0 => y | 1 => d0 | 2 => d1 | 3 => d2 | _ => b'
      have hre : CommField.sub (CommField.mul (CommField.mul d2 (CommField.mul y d1)) (CommField.mul (CommField.mul d2 d2) b'))
                               (CommField.mul (CommField.mul (CommField.mul d0 d0) b') (CommField.mul d1 (CommField.mul y d0))) =
                 CommField.mul (CommField.mul y (CommField.mul d1 b'))
                               (CommField.sub (CommField.mul d2 (CommField.mul d2 d2)) (CommField.mul d0 (CommField.mul d0 d0))) :=
        PolyRefl.eq_of_norm_eq env
          (e1 := .sub (.mul (.mul (.var 3) (.mul (.var 0) (.var 2))) (.mul (.mul (.var 3) (.var 3)) (.var 4)))
                       (.mul (.mul (.mul (.var 1) (.var 1)) (.var 4)) (.mul (.var 2) (.mul (.var 0) (.var 1)))))
          (e2 := .mul (.mul (.var 0) (.mul (.var 2) (.var 4)))
                      (.sub (.mul (.var 3) (.mul (.var 3) (.var 3))) (.mul (.var 1) (.mul (.var 1) (.var 1))))) rfl
      rw [← hre]; exact CommField.sub_eq_zero_iff.mpr p1
    have hd20 : d2 = d0 := cube_eq_cube_of_noCubeRoot1 hnc
      (CommField.eq_of_sub_eq_zero ((CommField.mul_eq_zero h02).resolve_left (CommField.mul_ne_zero hy (CommField.mul_ne_zero hd1 hb'))))
    rw [hd10, hd20] at e1_12 e1_21
    have hxa : CommField.mul (CommField.mul d0 d0) x = CommField.mul (CommField.mul d0 d0) a' := by
      rw [← e1_12]; ac_rfl
    have hyb : CommField.mul (CommField.mul d0 d0) y = CommField.mul (CommField.mul d0 d0) b' := by
      rw [← e1_21]; ac_rfl
    exact ⟨(CommField.mul_left_cancel (CommField.mul_ne_zero hd0 hd0) hxa).symm,
           (CommField.mul_left_cancel (CommField.mul_ne_zero hd0 hd0) hyb).symm⟩

theorem char3_M1_iso_iff {K : Type} [CommField K] (h3 : Char3 K) (a b a' b' : K)
    (hs1 : CommField.add (CommField.add a b) CommField.one ≠ CommField.zero)
    (hs2 : CommField.add (CommField.add a' b') CommField.one ≠ CommField.zero)
    (hne1 : ¬ (a = CommField.zero ∧ b = CommField.zero))
    (hne2 : ¬ (a' = CommField.zero ∧ b' = CommField.zero)) :
    GradedIso K a b CommField.one a' b' CommField.one ↔
      ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) := by
  constructor
  · intro h
    rcases h with ⟨M, C, hM, hC, e1, e2, e3⟩
    have hcub := RegimeII.gradedIso_pointCubic M C e1 e2 e3
    have char3_sum_cube : ∀ x y : K,
        CommField.mul (CommField.add (CommField.add x y) CommField.one)
          (CommField.mul (CommField.add (CommField.add x y) CommField.one) (CommField.add (CommField.add x y) CommField.one)) =
        CommField.add (CommField.add (CommField.mul x (CommField.mul x x)) (CommField.mul y (CommField.mul y y))) CommField.one := by
      intro x y
      let env : Nat → K := fun i => match i with | 0 => x | _ => y
      simpa [env, PolyRefl.eval, CommField.ofInt_one] using PolyRefl.eq_of_norm3_eq h3 env char3_sum_cube_norm
    have hs1_cub : CommField.add (CommField.add (CommField.mul a (CommField.mul a a))
                                               (CommField.mul b (CommField.mul b b)))
                                 CommField.one ≠ CommField.zero := by
      rw [← char3_sum_cube a b]
      exact CommField.mul_ne_zero hs1 (CommField.mul_ne_zero hs1 hs1)
    have hs2_cub : CommField.add (CommField.add (CommField.mul a' (CommField.mul a' a'))
                                               (CommField.mul b' (CommField.mul b' b')))
                                 CommField.one ≠ CommField.zero := by
      rw [← char3_sum_cube a' b']
      exact CommField.mul_ne_zero hs2 (CommField.mul_ne_zero hs2 hs2)
    have hdiff_id : ∀ x y v0 v1 v2 u0 u1 u2 : K,
        CommField.sub (CommField.sub (RegimeII.pointCubic x y CommField.one (CommField.add v0 u0) (CommField.add v1 u1) (CommField.add v2 u2))
                                     (RegimeII.pointCubic x y CommField.one (CommField.sub v0 u0) (CommField.sub v1 u1) (CommField.sub v2 u2)))
                      (CommField.mul (CommField.ofInt 2) (RegimeII.pointCubic x y CommField.one u0 u1 u2)) =
        CommField.mul (CommField.mul (CommField.ofInt 2)
                        (CommField.add (CommField.add (CommField.mul x (CommField.mul x x)) (CommField.mul y (CommField.mul y y))) CommField.one))
                      (CommField.add (CommField.add (CommField.mul (CommField.mul v0 v1) u2) (CommField.mul (CommField.mul v0 u1) v2))
                                     (CommField.mul (CommField.mul u0 v1) v2)) := by
      intro x y v0 v1 v2 u0 u1 u2
      dsimp [RegimeII.pointCubic]
      let env : Nat → K := fun i => match i with
        | 0 => x | 1 => y | 2 => v0 | 3 => v1 | 4 => v2 | 5 => u0 | 6 => u1 | _ => u2
      simpa [env, PolyRefl.eval, CommField.ofInt_one, CommField.mul_one, CommField.one_mul] using
        PolyRefl.eq_of_norm3_eq h3 env char3_cubic_diff_norm
    have hlin_add : ∀ v0 v1 v2 u0 u1 u2 : K,
        matVec3 M (CommField.add v0 u0) (CommField.add v1 u1) (CommField.add v2 u2) =
        (CommField.add (matVec3 M v0 v1 v2).1 (matVec3 M u0 u1 u2).1,
         CommField.add (matVec3 M v0 v1 v2).2.1 (matVec3 M u0 u1 u2).2.1,
         CommField.add (matVec3 M v0 v1 v2).2.2 (matVec3 M u0 u1 u2).2.2) := by
      intro v0 v1 v2 u0 u1 u2
      dsimp [matVec3]; simp only [CommField.left_distrib]; refine Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (by ac_rfl))
    have hlin_sub : ∀ v0 v1 v2 u0 u1 u2 : K,
        matVec3 M (CommField.sub v0 u0) (CommField.sub v1 u1) (CommField.sub v2 u2) =
        (CommField.sub (matVec3 M v0 v1 v2).1 (matVec3 M u0 u1 u2).1,
         CommField.sub (matVec3 M v0 v1 v2).2.1 (matVec3 M u0 u1 u2).2.1,
         CommField.sub (matVec3 M v0 v1 v2).2.2 (matVec3 M u0 u1 u2).2.2) := by
      intro v0 v1 v2 u0 u1 u2
      dsimp [matVec3, CommField.sub]; simp only [CommField.left_distrib, CommField.mul_neg, CommField.neg_add_distrib]
      refine Prod.ext (by ac_rfl) (Prod.ext (by ac_rfl) (by ac_rfl))
    have hform : ∀ v0 v1 v2 u0 u1 u2 : K,
        let w := matVec3 M v0 v1 v2
        let y := matVec3 M u0 u1 u2
        CommField.mul (det3 M) (CommField.mul (CommField.mul (CommField.ofInt 2)
          (CommField.add (CommField.add (CommField.mul a (CommField.mul a a)) (CommField.mul b (CommField.mul b b))) CommField.one))
          (CommField.add (CommField.add (CommField.mul (CommField.mul w.1 w.2.1) y.2.2) (CommField.mul (CommField.mul w.1 y.2.1) w.2.2))
                         (CommField.mul (CommField.mul y.1 w.2.1) w.2.2))) =
        CommField.mul (det3 C) (CommField.mul (CommField.mul (CommField.ofInt 2)
          (CommField.add (CommField.add (CommField.mul a' (CommField.mul a' a')) (CommField.mul b' (CommField.mul b' b'))) CommField.one))
          (CommField.add (CommField.add (CommField.mul (CommField.mul v0 v1) u2) (CommField.mul (CommField.mul v0 u1) v2))
                         (CommField.mul (CommField.mul u0 v1) v2))) := by
      intro v0 v1 v2 u0 u1 u2 w y
      rw [← hdiff_id a b w.1 w.2.1 w.2.2 y.1 y.2.1 y.2.2, ← hdiff_id a' b' v0 v1 v2 u0 u1 u2]
      have ha_eq := hcub (CommField.add v0 u0) (CommField.add v1 u1) (CommField.add v2 u2)
      have hs_eq := hcub (CommField.sub v0 u0) (CommField.sub v1 u1) (CommField.sub v2 u2)
      have hu_eq := hcub u0 u1 u2
      rw [hlin_add] at ha_eq
      rw [hlin_sub] at hs_eq
      dsimp [CommField.sub] at ha_eq hs_eq ⊢
      have hm2 : ∀ t : K, CommField.mul (det3 M) (CommField.mul (CommField.ofInt 2) t) =
          CommField.mul (CommField.ofInt 2) (CommField.mul (det3 M) t) := fun t => by ac_rfl
      have hc2 : ∀ t : K, CommField.mul (det3 C) (CommField.mul (CommField.ofInt 2) t) =
          CommField.mul (CommField.ofInt 2) (CommField.mul (det3 C) t) := fun t => by ac_rfl
      simp only [CommField.left_distrib, CommField.mul_neg]
      rw [hm2, ha_eq, hs_eq, hu_eq]
      simp only [CommField.right_distrib, CommField.neg_mul, CommField.mul_comm _ (det3 C)]
      ac_rfl
    have surj : ∀ y0 y1 y2 : K, ∃ u0 u1 u2 : K, matVec3 M u0 u1 u2 = (y0, y1, y2) := by
      intro y0 y1 y2
      let u := matVec3 (adj3 M) (CommField.mul (CommField.inv (det3 M)) y0)
                                (CommField.mul (CommField.inv (det3 M)) y1)
                                (CommField.mul (CommField.inv (det3 M)) y2)
      refine ⟨u.1, u.2.1, u.2.2, ?_⟩
      dsimp [u]; rw [matVec3_mul, matMul3_adj3_right]
      dsimp [matVec3, matScale3, matId3]
      simp only [CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero, CommField.mul_one,
                 ← CommField.mul_assoc, CommField.mul_inv (det3 M) hM, CommField.one_mul]
    have col_sparse : ∀ v0 v1 v2 : K,
        ((v0 = CommField.zero ∧ v1 = CommField.zero) ∨
         (v0 = CommField.zero ∧ v2 = CommField.zero) ∨
         (v1 = CommField.zero ∧ v2 = CommField.zero)) →
        let w := matVec3 M v0 v1 v2
        (w.2.1 = CommField.zero ∧ w.2.2 = CommField.zero) ∨
        (w.1 = CommField.zero ∧ w.2.2 = CommField.zero) ∨
        (w.1 = CommField.zero ∧ w.2.1 = CommField.zero) := by
      intro v0 v1 v2 hv w
      have hv_zero : ∀ u0 u1 u2 : K,
          CommField.add (CommField.add (CommField.mul (CommField.mul v0 v1) u2) (CommField.mul (CommField.mul v0 u1) v2))
                        (CommField.mul (CommField.mul u0 v1) v2) = CommField.zero := by
        intro u0 u1 u2
        rcases hv with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
        · simp [h0, h1, CommField.zero_mul, CommField.mul_zero, CommField.add_zero]
        · simp [h0, h2, CommField.zero_mul, CommField.mul_zero, CommField.add_zero]
        · simp [h1, h2, CommField.zero_mul, CommField.mul_zero, CommField.add_zero]
      have hw_zero : ∀ y0 y1 y2 : K,
          CommField.add (CommField.add (CommField.mul (CommField.mul w.1 w.2.1) y2) (CommField.mul (CommField.mul w.1 y1) w.2.2))
                        (CommField.mul (CommField.mul y0 w.2.1) w.2.2) = CommField.zero := by
        intro y0 y1 y2
        rcases surj y0 y1 y2 with ⟨u0, u1, u2, hu⟩
        have hf := hform v0 v1 v2 u0 u1 u2
        rw [hv_zero, CommField.mul_zero, CommField.mul_zero, hu] at hf
        exact (CommField.mul_eq_zero ((CommField.mul_eq_zero hf).resolve_left hM)).resolve_left
          (CommField.mul_ne_zero (char3_charNe2 h3) hs1_cub)
      have hw12 : CommField.mul w.2.1 w.2.2 = CommField.zero := by
        have h := hw_zero CommField.one CommField.zero CommField.zero
        simpa [CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero, CommField.one_mul] using h
      have hw02 : CommField.mul w.1 w.2.2 = CommField.zero := by
        have h := hw_zero CommField.zero CommField.one CommField.zero
        simpa [CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero, CommField.mul_one] using h
      have hw01 : CommField.mul w.1 w.2.1 = CommField.zero := by
        have h := hw_zero CommField.zero CommField.zero CommField.one
        simpa [CommField.mul_zero, CommField.zero_mul, CommField.zero_add, CommField.add_zero, CommField.mul_one] using h
      cases CommField.mul_eq_zero hw01 with
      | inl hw0 =>
        cases CommField.mul_eq_zero hw12 with
        | inl hw1 => exact Or.inr (Or.inr ⟨hw0, hw1⟩)
        | inr hw2 => exact Or.inr (Or.inl ⟨hw0, hw2⟩)
      | inr hw1 =>
        cases CommField.mul_eq_zero hw02 with
        | inl hw0 => exact Or.inr (Or.inr ⟨hw0, hw1⟩)
        | inr hw2 => exact Or.inl ⟨hw1, hw2⟩
    have hcol0 := col_sparse CommField.one CommField.zero CommField.zero (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hcol1 := col_sparse CommField.zero CommField.one CommField.zero (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hcol2 := col_sparse CommField.zero CommField.zero CommField.one (Or.inl ⟨rfl, rfl⟩)
    dsimp [matVec3] at hcol0 hcol1 hcol2
    simp only [CommField.mul_one, CommField.mul_zero, CommField.zero_add, CommField.add_zero] at hcol0 hcol1 hcol2
    have r0_nz : ¬ (M.m00 = CommField.zero ∧ M.m01 = CommField.zero ∧ M.m02 = CommField.zero) := by
      rintro ⟨z0, z1, z2⟩; apply hM; dsimp [det3, CommField.sub]; rw [z0, z1, z2]; simp
    have r1_nz : ¬ (M.m10 = CommField.zero ∧ M.m11 = CommField.zero ∧ M.m12 = CommField.zero) := by
      rintro ⟨z0, z1, z2⟩; apply hM; dsimp [det3, CommField.sub]; rw [z0, z1, z2]; simp
    have r2_nz : ¬ (M.m20 = CommField.zero ∧ M.m21 = CommField.zero ∧ M.m22 = CommField.zero) := by
      rintro ⟨z0, z1, z2⟩; apply hM; dsimp [det3, CommField.sub]; rw [z0, z1, z2]; simp
    have hab_ne : a ≠ CommField.zero ∨ b ≠ CommField.zero := by
      apply Classical.byContradiction; intro h0; apply hne1
      exact ⟨Classical.byContradiction fun ha => h0 (Or.inl ha), Classical.byContradiction fun hb => h0 (Or.inr hb)⟩
    have hnc := char3_noCubeRoot1 h3
    have diag_step : ∀ (d0 d1 d2 : K) (P : Mat3 K), RegimeII.IsPermMat3 P →
        M = matMul3 P ⟨d0, CommField.zero, CommField.zero, CommField.zero, d1, CommField.zero, CommField.zero, CommField.zero, d2⟩ →
        (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
      intro d0 d1 d2 P hP hMP
      let D : Mat3 K := ⟨d0, CommField.zero, CommField.zero, CommField.zero, d1, CommField.zero, CommField.zero, CommField.zero, d2⟩
      have hdetD : det3 D ≠ CommField.zero := by
        intro hd; apply hM; rw [hMP, RegimeII.det3_mul, hd, CommField.mul_zero]
      rw [det3_diag] at hdetD
      have hd0 : d0 ≠ CommField.zero := fun h0 => hdetD (by rw [h0, CommField.zero_mul])
      have hd1 : d1 ≠ CommField.zero := fun h0 => hdetD (by rw [h0, CommField.zero_mul, CommField.mul_zero])
      have hd2 : d2 ≠ CommField.zero := fun h0 => hdetD (by rw [h0, CommField.mul_zero, CommField.mul_zero])
      rw [hMP, ← RegimeII.applyTensor_comp] at e1 e2 e3
      rcases RegimeII.permMat3_F_action a b hP with
        ⟨_, f1, f2, f3⟩ | ⟨_, f1, f2, f3⟩ | ⟨_, f1, f2, f3⟩ |
        ⟨_, f1, f2, f3⟩ | ⟨_, f1, f2, f3⟩ | ⟨_, f1, f2, f3⟩
      · rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
        exact Or.inl (gradedIso_diag_only_any hnc hab_ne hd0 hd1 hd2 C e1 e2 e3)
      · rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
        let C' : Mat3 K := ⟨C.m10, C.m11, C.m12, C.m00, C.m01, C.m02, C.m20, C.m21, C.m22⟩
        exact Or.inr (gradedIso_diag_only_any hnc hab_ne.symm hd0 hd1 hd2 C' e2 e1 e3)
      · rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
        let C' : Mat3 K := ⟨C.m00, C.m01, C.m02, C.m20, C.m21, C.m22, C.m10, C.m11, C.m12⟩
        exact Or.inr (gradedIso_diag_only_any hnc hab_ne.symm hd0 hd1 hd2 C' e1 e3 e2)
      · rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
        let C' : Mat3 K := ⟨C.m20, C.m21, C.m22, C.m10, C.m11, C.m12, C.m00, C.m01, C.m02⟩
        exact Or.inr (gradedIso_diag_only_any hnc hab_ne.symm hd0 hd1 hd2 C' e3 e2 e1)
      · rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
        let C' : Mat3 K := ⟨C.m10, C.m11, C.m12, C.m20, C.m21, C.m22, C.m00, C.m01, C.m02⟩
        exact Or.inl (gradedIso_diag_only_any hnc hab_ne hd0 hd1 hd2 C' e2 e3 e1)
      · rw [f1] at e1; rw [f2] at e2; rw [f3] at e3
        let C' : Mat3 K := ⟨C.m20, C.m21, C.m22, C.m00, C.m01, C.m02, C.m10, C.m11, C.m12⟩
        exact Or.inl (gradedIso_diag_only_any hnc hab_ne hd0 hd1 hd2 C' e3 e1 e2)
    rcases hcol0 with ⟨z10, z20⟩ | ⟨z00, z20⟩ | ⟨z00, z10⟩ <;>
    rcases hcol1 with ⟨w11, w21⟩ | ⟨w01, w21⟩ | ⟨w01, w11⟩ <;>
    rcases hcol2 with ⟨u12, u22⟩ | ⟨u02, u22⟩ | ⟨u02, u12⟩
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · apply diag_step M.m00 M.m11 M.m22 RegimeII.permId (Or.inl rfl)
      ext <;> dsimp [matMul3, RegimeII.permId, matId3] <;> simp [z10, z20, w01, w21, u02, u12, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · apply diag_step M.m00 M.m21 M.m12 RegimeII.perm23 (Or.inr (Or.inr (Or.inl rfl)))
      ext <;> dsimp [matMul3, RegimeII.perm23] <;> simp [z10, z20, u02, u22, w01, w11, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · apply diag_step M.m10 M.m01 M.m22 RegimeII.perm12 (Or.inr (Or.inl rfl))
      ext <;> dsimp [matMul3, RegimeII.perm12, matSwapXY] <;> simp [w11, w21, z00, z20, u02, u12, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · exact absurd ⟨z20, w21, u22⟩ r2_nz
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
    · apply diag_step M.m10 M.m21 M.m02 RegimeII.perm123 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      ext <;> dsimp [matMul3, RegimeII.perm123] <;> simp [u12, u22, z00, z20, w01, w11, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · apply diag_step M.m20 M.m01 M.m12 RegimeII.perm132 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      ext <;> dsimp [matMul3, RegimeII.perm132] <;> simp [w11, w21, u02, u22, z00, z10, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · apply diag_step M.m20 M.m11 M.m02 RegimeII.perm13 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      ext <;> dsimp [matMul3, RegimeII.perm13] <;> simp [u12, u22, w01, w21, z00, z10, CommField.one_mul, CommField.zero_mul, CommField.zero_add, CommField.add_zero]
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
    · exact absurd ⟨z10, w11, u12⟩ r1_nz
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
    · exact absurd ⟨z00, w01, u02⟩ r0_nz
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact gradedIso_refl _ _ _
    · exact gradedIso_swap _ _ _

end RegimeI
