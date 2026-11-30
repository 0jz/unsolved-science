import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-!
# An equality-only generic-group lower bound for discrete logarithms

Opaque handles can be combined by the group operation and compared for
equality. The algorithm can choose operations adaptively. Equality tests
are free in the cost model, and the output is an explicit field element.
-/

namespace GenericDLog

/-- The register count is part of the type. An oracle call adds a register
at position zero; the old indices shift by one. A branch compares handles,
and a leaf returns its fixed numerical guess. -/
inductive Program (R : Type*) : ℕ → Type _
  | halt {n : ℕ} (guess : R) : Program R n
  | query {n : ℕ} (subtract : Bool) (i j : Fin n)
      (next : Program R (n + 1)) : Program R n
  | test {n : ℕ} (i j : Fin n) (equal unequal : Program R n) : Program R n

variable {R A : Type*} {n : ℕ}

/-- Maximum group-oracle calls on a path; equality tests have zero cost. -/
def budget : {n : ℕ} → Program R n → ℕ
  | _, .halt _ => 0
  | _, .query _ _ _ next => budget next + 1
  | _, .test _ _ equal unequal => max (budget equal) (budget unequal)

def combine [Add A] [Sub A] (subtract : Bool) (a b : A) : A :=
  if subtract then a - b else a + b

/-- The canonical hidden values determine all permitted oracle observations. -/
def run [Add A] [Sub A] [DecidableEq A] : {n : ℕ} → Program R n → (Fin n → A) → R
  | _, .halt guess, _ => guess
  | _, .query subtract i j next, r => run next (Fin.cons (combine subtract (r i) (r j)) r)
  | _, .test i j equal unequal, r =>
      if r i = r j then run equal r else run unequal r

/-- Entire register history along the run. Every produced register stays available. -/
def trace [Add A] [Sub A] [DecidableEq A] : {n : ℕ} → Program R n → (Fin n → A) → List A
  | _, .halt _, r => List.ofFn r
  | _, .query subtract i j next, r => trace next (Fin.cons (combine subtract (r i) (r j)) r)
  | _, .test i j equal unequal, r =>
      if r i = r j then trace equal r else trace unequal r

lemma mem_trace [Add A] [Sub A] [DecidableEq A]
    (program : Program R n) (r : Fin n → A) (i : Fin n) :
    r i ∈ trace program r := by
  induction program with
  | halt guess => simp [trace, List.mem_ofFn]
  | query subtract j k next ih =>
      simpa only [trace, Fin.cons_succ] using
        ih (Fin.cons (combine subtract (r j) (r k)) r) i.succ
  | test j k equal unequal he hu =>
      by_cases h : r j = r k
      · simpa [trace, h] using he r i
      · simpa [trace, h] using hu r i

lemma trace_length [Add A] [Sub A] [DecidableEq A]
    (program : Program R n) (r : Fin n → A) :
    (trace program r).length ≤ n + budget program := by
  induction program with
  | halt guess => simp [trace, budget]
  | @query n subtract i j next ih =>
      have h := ih (Fin.cons (combine subtract (r i) (r j)) r)
      simp only [trace, budget]
      omega
  | @test n i j equal unequal he hu =>
      by_cases h : r i = r j
      · simpa [trace, budget, h] using
          (he r).trans (Nat.add_le_add_left (le_max_left (budget equal) (budget unequal)) n)
      · simpa [trace, budget, h] using
          (hu r).trans (Nat.add_le_add_left (le_max_right (budget equal) (budget unequal)) n)

section Field

variable [Field R] [DecidableEq R]

/-- The pair is the constant and linear coefficient of the hidden exponent. -/
abbrev Form (R : Type*) := R × R

def eval (x : R) (a : Form R) : R := a.1 + a.2 * x

omit [DecidableEq R] in
lemma eval_combine (x : R) (b : Bool) (a c : Form R) :
    eval x (combine b a c) = combine b (eval x a) (eval x c) := by
  cases b <;> simp [combine, eval] <;> ring

/-- If evaluation identifies no distinct forms in the symbolic history,
even adaptive equality tests follow the same path in the two executions. -/
lemma run_eval_eq (program : Program R n) (r : Fin n → Form R) (x : R)
    (injectiveOnTrace : ∀ a ∈ trace program r, ∀ b ∈ trace program r,
      eval x a = eval x b → a = b) :
    run program (fun i => eval x (r i)) = run program r := by
  induction program with
  | halt guess => rfl
  | @query m subtract i j next ih =>
      let newRegisters : Fin (m + 1) → Form R := Fin.cons (combine subtract (r i) (r j)) r
      have hRegisters :
          Fin.cons (combine subtract (eval x (r i)) (eval x (r j)))
            (fun k => eval x (r k)) = fun k => eval x (newRegisters k) := by
        funext k
        refine Fin.cases ?_ (fun j => ?_) k
        · simp [newRegisters, eval_combine]
        · simp [newRegisters]
      simp only [run, hRegisters]
      exact ih newRegisters injectiveOnTrace
  | test i j equal unequal he hu =>
      have hTest : eval x (r i) = eval x (r j) ↔ r i = r j :=
        ⟨injectiveOnTrace _ (mem_trace _ _ _) _ (mem_trace _ _ _), congrArg (eval x)⟩
      by_cases h : r i = r j
      · have hi : ∀ a ∈ trace equal r, ∀ b ∈ trace equal r,
            eval x a = eval x b → a = b := by simpa [trace, h] using injectiveOnTrace
        simpa [run, hTest, h] using he r hi
      · have hi : ∀ a ∈ trace unequal r, ∀ b ∈ trace unequal r,
            eval x a = eval x b → a = b := by simpa [trace, h] using injectiveOnTrace
        simpa [run, hTest, h] using hu r hi

omit [DecidableEq R] in
/-- Two different affine forms can agree at no more than one field element. -/
lemma collision_unique {a b : Form R} (hne : a ≠ b) {x y : R}
    (hx : eval x a = eval x b) (hy : eval y a = eval y b) : x = y := by
  unfold eval at hx hy
  have h : (a.2 - b.2) * (x - y) = 0 := by linear_combination hx - hy
  rcases mul_eq_zero.mp h with hCoeff | hInput
  · have hb : a.2 = b.2 := sub_eq_zero.mp hCoeff
    rw [hb] at hx
    exact (hne (Prod.ext (add_right_cancel hx) hb)).elim
  · exact sub_eq_zero.mp hInput

variable [Fintype R]

def pairCollisions (a b : Form R) : Finset R :=
  (Finset.univ : Finset R).filter fun x => a ≠ b ∧ eval x a = eval x b

lemma pairCollisions_card (a b : Form R) : (pairCollisions a b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [pairCollisions, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact collision_unique hx.1 hx.2 hy.2

def collisions (forms : Finset (Form R)) : Finset R :=
  (forms.product forms).biUnion fun ab => pairCollisions ab.1 ab.2

lemma collisions_card (forms : Finset (Form R)) :
    (collisions forms).card ≤ forms.card * forms.card := by
  calc
    (collisions forms).card ≤
        ∑ ab ∈ forms.product forms, (pairCollisions ab.1 ab.2).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ab ∈ forms.product forms, 1 := by
      exact Finset.sum_le_sum fun ab _ => pairCollisions_card ab.1 ab.2
    _ = forms.card * forms.card := by simp

/-- The generator handle encodes 1 and the target handle encodes the hidden x. -/
def inputs : Fin 2 → Form R := ![(1, 0), (0, 1)]

def successes (program : Program R 2) : Finset R :=
  (Finset.univ : Finset R).filter fun x => run program (fun i => eval x (inputs i)) = x

/-- Out of the field elements, at most one collision-free exponent succeeds.
All other successes are among the collision inputs of the single symbolic run. -/
theorem success_card_le (program : Program R 2) :
    (successes program).card ≤ (budget program + 2)^2 + 1 := by
  let history : List (Form R) := trace program inputs
  let forms := history.toFinset
  let guess := run program (inputs (R := R))
  have hSubset : successes program ⊆ insert guess (collisions forms) := by
    intro x hx
    by_cases hCollision : x ∈ collisions forms
    · exact Finset.mem_insert_of_mem hCollision
    · have hInjective : ∀ a ∈ history, ∀ b ∈ history, eval x a = eval x b → a = b := by
        intro a ha b hb hab
        by_contra hne
        apply hCollision
        apply Finset.mem_biUnion.mpr
        exact ⟨(a, b), by simpa [forms] using And.intro ha hb, by
          simp [pairCollisions, hne, hab]⟩
      have hRun := run_eval_eq program inputs x hInjective
      have hSuccess : run program (fun i => eval x (inputs i)) = x :=
        (Finset.mem_filter.mp hx).2
      exact Finset.mem_insert.mpr (Or.inl (hSuccess.symm.trans hRun))
  have hForms : forms.card ≤ budget program + 2 := by
    exact (List.toFinset_card_le history).trans (by
      simpa [history, Nat.add_comm] using trace_length program inputs)
  calc
    (successes program).card ≤ (insert guess (collisions forms)).card :=
      Finset.card_le_card hSubset
    _ ≤ (collisions forms).card + 1 := Finset.card_insert_le _ _
    _ ≤ forms.card * forms.card + 1 := Nat.add_le_add_right (collisions_card forms) _
    _ ≤ (budget program + 2)^2 + 1 := by
      simpa only [pow_two] using Nat.add_le_add_right (Nat.mul_le_mul hForms hForms) 1

/-- A uniform choice among finitely many coin strings obeys the same bound
after summing successful inputs over the corresponding deterministic trees. -/
theorem finite_coin_success_bound {Coins : Type*} [Fintype Coins]
    (program : Coins → Program R 2) (q : ℕ) (hBudget : ∀ c, budget (program c) ≤ q) :
    (∑ c, (successes (program c)).card) ≤ Fintype.card Coins * ((q + 2)^2 + 1) := by
  calc
    (∑ c, (successes (program c)).card) ≤ ∑ _c : Coins, ((q + 2)^2 + 1) := by
      apply Finset.sum_le_sum
      intro c _
      apply (success_card_le (program c)).trans
      have h : budget (program c) + 2 ≤ q + 2 := Nat.add_le_add_right (hBudget c) 2
      simpa only [pow_two] using Nat.add_le_add_right (Nat.mul_le_mul h h) 1
    _ = _ := by simp

end Field

/-- For a prime-order cyclic group, success on half the possible exponents
requires p ≤ 2((q+2)²+1), hence order √p group operations. -/
theorem prime_half_success (p : ℕ) [Fact p.Prime] (program : Program (ZMod p) 2)
    (hHalf : p ≤ 2 * (successes program).card) :
    p ≤ 2 * ((budget program + 2)^2 + 1) :=
  hHalf.trans (Nat.mul_le_mul_left 2 (success_card_le program))

/-- The same half-success barrier holds when a uniform finite coin source
chooses the adaptive program and the group-query budget holds for every seed. -/
theorem prime_randomized_half_success (p : ℕ) [Fact p.Prime]
    {Coins : Type*} [Fintype Coins] [Nonempty Coins] (program : Coins → Program (ZMod p) 2)
    (q : ℕ) (hBudget : ∀ c, budget (program c) ≤ q)
    (hHalf : Fintype.card Coins * p ≤ 2 * ∑ c, (successes (program c)).card) :
    p ≤ 2 * ((q + 2)^2 + 1) := by
  have hBound := hHalf.trans (Nat.mul_le_mul_left 2 (finite_coin_success_bound program q hBudget))
  have hBound' : Fintype.card Coins * p ≤ Fintype.card Coins * (2 * ((q + 2)^2 + 1)) := by
    simpa only [Nat.mul_left_comm 2] using hBound
  exact Nat.le_of_mul_le_mul_left hBound' Fintype.card_pos

end GenericDLog
