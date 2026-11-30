import Mathlib

/-!
# ARXM-30104: a finite semigroup cannot answer Problem 6.16 (Otto conjugacy)

Source: *Answering Five Open Problems Involving Semigroup Conjugacy*,
arXiv:2411.16284 (2024).  Its Section 4 answers Problem 6.16 of
Araújo–Kinyon–Konieczny–Malheiro (*Four notions of conjugacy for abstract
semigroups*, Proc. Roy. Soc. Edinburgh A 147 (2017), arXiv:1503.00915) with an
**infinite** semigroup, and the closing list of open problems asks:

> Is there a finite semigroup for which `∼o` is a congruence and `S/∼o` is not
> cancelative?

Here Otto's conjugacy is `a ∼o b ⟺ ∃ g h ∈ S, a g = g b ∧ b h = h a`.

**Answer (formalized here): no.**  More precisely, for every *periodic*
semigroup (every element has an idempotent power; in particular every finite
semigroup), if `∼o` is a congruence then `S/∼o` is cancellative, and in fact a
group.  The proof uses two elementary facts:

* any two idempotents are `∼o`-conjugate (`e (ef) = (ef) f`, `f (fe) = (fe) e`);
* every `a` is `∼o`-conjugate to `e a`, where `e` is an idempotent power of `a`
  (witnesses `g = h = e`).

Main declarations:

* `OttoConj.otto` — Otto's relation; `otto_refl/symm/trans`;
* `OttoConj.periodic_quotient_cancellative` / `finite_quotient_cancellative` —
  cancellation in `S/∼o`, stated elementwise;
* `OttoConj.ottoCon` — `∼o` as a Mathlib `Con S` when it is a congruence, and
  `ottoQuotient_left_cancel`, `ottoQuotient_right_cancel`,
  `ottoQuotient_isGroup` — the statements for the genuine quotient semigroup;
* `OttoConj.no_finite_counterexample` — the negative answer to the problem.
-/

namespace OttoConj

section General

variable {S : Type*} [Semigroup S]

/-- Otto's conjugacy relation: `a ∼o b` iff `a g = g b` and `b h = h a` for some
`g h ∈ S`. -/
def otto (a b : S) : Prop := (∃ g : S, a * g = g * b) ∧ (∃ h : S, b * h = h * a)

theorem otto_refl (a : S) : otto a a := ⟨⟨a, rfl⟩, ⟨a, rfl⟩⟩

theorem otto_symm {a b : S} (h : otto a b) : otto b a := ⟨h.2, h.1⟩

theorem otto_trans {a b c : S} (h₁ : otto a b) (h₂ : otto b c) : otto a c := by
  obtain ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ := h₁
  obtain ⟨⟨g', hg'⟩, ⟨h', hh'⟩⟩ := h₂
  refine ⟨⟨g * g', ?_⟩, ⟨h' * h, ?_⟩⟩
  · calc a * (g * g') = (a * g) * g' := (mul_assoc _ _ _).symm
      _ = (g * b) * g' := by rw [hg]
      _ = g * (b * g') := mul_assoc _ _ _
      _ = g * (g' * c) := by rw [hg']
      _ = (g * g') * c := (mul_assoc _ _ _).symm
  · calc c * (h' * h) = (c * h') * h := (mul_assoc _ _ _).symm
      _ = (h' * b) * h := by rw [hh']
      _ = h' * (b * h) := mul_assoc _ _ _
      _ = h' * (h * a) := by rw [hh]
      _ = (h' * h) * a := (mul_assoc _ _ _).symm

/-- `∼o` is a congruence (compatible with multiplication on both sides). -/
def OttoIsCongruence (S : Type*) [Semigroup S] : Prop :=
  ∀ a b c d : S, otto a b → otto c d → otto (a * c) (b * d)

/-- Cancellativity of `S/∼o`, stated on representatives: `[x][y] = [x][z] → [y] = [z]`
and `[y][x] = [z][x] → [y] = [z]`. -/
def QuotientCancellative (S : Type*) [Semigroup S] : Prop :=
  (∀ x y z : S, otto (x * y) (x * z) → otto y z) ∧
    (∀ x y z : S, otto (y * x) (z * x) → otto y z)

/-- Two idempotents are always Otto-conjugate. -/
theorem otto_of_idem {e f : S} (he : e * e = e) (hf : f * f = f) : otto e f := by
  refine ⟨⟨e * f, ?_⟩, ⟨f * e, ?_⟩⟩
  · rw [← mul_assoc, he, mul_assoc, hf]
  · rw [← mul_assoc, hf, mul_assoc, he]

/-- If `e` is an idempotent commuting with `a`, then `a ∼o e a`. -/
theorem otto_mul_idem {a e : S} (he : e * e = e) (hae : a * e = e * a) : otto a (e * a) := by
  refine ⟨⟨e, ?_⟩, ⟨e, ?_⟩⟩
  · rw [← mul_assoc, he, hae]
  · rw [mul_assoc, hae, ← mul_assoc, he]

/-- `pw a n = a ^ (n + 1)` (semigroups have no unit, so we index from `a¹`). -/
def pw (a : S) : ℕ → S
  | 0 => a
  | n + 1 => pw a n * a

theorem pw_add (a : S) (m n : ℕ) : pw a (m + n + 1) = pw a m * pw a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show pw a (m + n + 1) * a = pw a m * (pw a n * a)
    rw [ih, mul_assoc]

theorem pw_comm (a : S) (m n : ℕ) : pw a m * pw a n = pw a n * pw a m := by
  rw [← pw_add, ← pw_add, Nat.add_comm m n]

/-- A semigroup is *periodic* if every element has an idempotent power. -/
def IsPeriodic (S : Type*) [Semigroup S] : Prop :=
  ∀ a : S, ∃ N : ℕ, pw a N * pw a N = pw a N

/-- Every finite semigroup is periodic. -/
theorem isPeriodic_of_finite [Finite S] : IsPeriodic S := by
  intro a
  obtain ⟨i₀, j₀, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (pw a)
  -- wlog `i < j`
  obtain ⟨i, j, hij, hpij⟩ : ∃ i j : ℕ, i < j ∧ pw a i = pw a j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i₀, j₀, h, heq⟩
    · exact ⟨j₀, i₀, h, heq.symm⟩
  obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  -- one period
  have hstep : ∀ r : ℕ, pw a (i + (d + 1) + r + 1) = pw a (i + r + 1) := by
    intro r
    rw [pw_add, pw_add, ← hpij]
  -- many periods
  have hper : ∀ t r : ℕ, pw a (i + t * (d + 1) + r + 1) = pw a (i + r + 1) := by
    intro t
    induction t with
    | zero => intro r; simp
    | succ t ih =>
      intro r
      have e : i + (t + 1) * (d + 1) + r + 1 = i + (d + 1) + (t * (d + 1) + r) + 1 := by ring
      rw [e, hstep, ← ih r]
      congr 1
      ring
  -- choose `N + 1 = (i + 2) * (d + 1)`
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show i + 2 ≤ (i + 2) * (d + 1) by nlinarith)
  refine ⟨i + r + 1, ?_⟩
  rw [← pw_add]
  have e : i + r + 1 + (i + r + 1) + 1 = i + (i + 2) * (d + 1) + r + 1 := by rw [hr]; ring
  rw [e, hper]

/-- In a periodic semigroup every element `a` has an idempotent `e` commuting with
`a` and an element `a'` with `a' a = a a' = e`. -/
theorem exists_idem_inv (hP : IsPeriodic S) (a : S) :
    ∃ e a' : S, e * e = e ∧ a * e = e * a ∧ a' * a = e ∧ a * a' = e := by
  obtain ⟨N, hN⟩ := hP a
  -- replace `N` by `M = 2N+1 ≥ 1`, still idempotent
  have hM : pw a (N + N + 1) * pw a (N + N + 1) = pw a (N + N + 1) := by
    rw [pw_add, hN]; exact hN
  refine ⟨pw a (N + N + 1), pw a (N + N), hM, ?_, rfl, ?_⟩
  · exact pw_comm a 0 (N + N + 1)
  · exact pw_comm a 0 (N + N)

/-- **Main theorem.** In a periodic semigroup (e.g. any finite semigroup), if Otto
conjugacy is a congruence then `S/∼o` is (left and right) cancellative. -/
theorem periodic_quotient_cancellative (hP : IsPeriodic S) (hc : OttoIsCongruence S) :
    QuotientCancellative S := by
  -- every `y` is conjugate to `e y` and to `y e` for *every* idempotent `e`
  have key : ∀ (y e : S), e * e = e → otto y (e * y) ∧ otto y (y * e) := by
    intro y e he
    obtain ⟨f, _, hf, hyf, _, _⟩ := exists_idem_inv hP y
    have h1 : otto y (f * y) := otto_mul_idem hf hyf
    have hfe : otto f e := otto_of_idem hf he
    have h2 : otto (f * y) (e * y) := hc _ _ _ _ hfe (otto_refl y)
    have h3 : otto (y * f) (y * e) := hc _ _ _ _ (otto_refl y) hfe
    refine ⟨otto_trans h1 h2, otto_trans ?_ h3⟩
    rw [hyf]; exact h1
  constructor
  · intro x y z hxyz
    obtain ⟨e, x', he, _, hx'x, _⟩ := exists_idem_inv hP x
    have h : otto (x' * (x * y)) (x' * (x * z)) := hc _ _ _ _ (otto_refl x') hxyz
    rw [← mul_assoc, ← mul_assoc, hx'x] at h
    exact otto_trans (key y e he).1 (otto_trans h (otto_symm (key z e he).1))
  · intro x y z hxyz
    obtain ⟨e, x', he, _, _, hxx'⟩ := exists_idem_inv hP x
    have h : otto ((y * x) * x') ((z * x) * x') := hc _ _ _ _ hxyz (otto_refl x')
    rw [mul_assoc, mul_assoc, hxx'] at h
    exact otto_trans (key y e he).2 (otto_trans h (otto_symm (key z e he).2))

/-- Finite case. -/
theorem finite_quotient_cancellative [Finite S] (hc : OttoIsCongruence S) :
    QuotientCancellative S :=
  periodic_quotient_cancellative isPeriodic_of_finite hc

/-! ### The genuine quotient semigroup `S/∼o` -/

/-- When `∼o` is a congruence it is a Mathlib congruence `Con S`. -/
def ottoCon (hc : OttoIsCongruence S) : Con S where
  r := otto
  iseqv := ⟨otto_refl, otto_symm, otto_trans⟩
  mul' := fun h₁ h₂ => hc _ _ _ _ h₁ h₂

theorem ottoQuotient_left_cancel (hP : IsPeriodic S) (hc : OttoIsCongruence S)
    (a b c : (ottoCon hc).Quotient) : a * b = a * c → b = c := by
  refine Con.induction_on a (fun x => ?_)
  refine Con.induction_on b (fun y => ?_)
  refine Con.induction_on c (fun z => ?_)
  intro h
  rw [← Con.coe_mul, ← Con.coe_mul, Con.eq] at h
  exact (Con.eq _).2 ((periodic_quotient_cancellative hP hc).1 x y z h)

theorem ottoQuotient_right_cancel (hP : IsPeriodic S) (hc : OttoIsCongruence S)
    (a b c : (ottoCon hc).Quotient) : b * a = c * a → b = c := by
  refine Con.induction_on a (fun x => ?_)
  refine Con.induction_on b (fun y => ?_)
  refine Con.induction_on c (fun z => ?_)
  intro h
  rw [← Con.coe_mul, ← Con.coe_mul, Con.eq] at h
  exact (Con.eq _).2 ((periodic_quotient_cancellative hP hc).2 x y z h)

/-- Stronger: for a nonempty periodic semigroup, `S/∼o` is a group (it has a
two-sided identity and two-sided inverses). -/
theorem ottoQuotient_isGroup [Nonempty S] (hP : IsPeriodic S) (hc : OttoIsCongruence S) :
    ∃ ε : (ottoCon hc).Quotient, (∀ q, ε * q = q ∧ q * ε = q) ∧
      ∀ q, ∃ q', q' * q = ε ∧ q * q' = ε := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨e, _, he, _, _, _⟩ := exists_idem_inv hP s
  have key : ∀ y : S, otto y (e * y) ∧ otto y (y * e) := by
    intro y
    obtain ⟨f, _, hf, hyf, _, _⟩ := exists_idem_inv hP y
    have h1 : otto y (f * y) := otto_mul_idem hf hyf
    have hfe : otto f e := otto_of_idem hf he
    refine ⟨otto_trans h1 (hc _ _ _ _ hfe (otto_refl y)), otto_trans ?_
      (hc _ _ _ _ (otto_refl y) hfe)⟩
    rw [hyf]; exact h1
  refine ⟨(e : (ottoCon hc).Quotient), ?_, ?_⟩
  · intro q
    refine Con.induction_on q (fun y => ?_)
    constructor
    · rw [← Con.coe_mul, Con.eq]; exact otto_symm (key y).1
    · rw [← Con.coe_mul, Con.eq]; exact otto_symm (key y).2
  · intro q
    refine Con.induction_on q (fun y => ?_)
    obtain ⟨f, y', hf, _, hy'y, hyy'⟩ := exists_idem_inv hP y
    refine ⟨(y' : (ottoCon hc).Quotient), ?_, ?_⟩
    · rw [← Con.coe_mul, Con.eq, hy'y]; exact otto_of_idem hf he
    · rw [← Con.coe_mul, Con.eq, hyy']; exact otto_of_idem hf he

end General

/-! ### Answer to the open problem -/

/-- **Negative answer.** There is no finite semigroup for which `∼o` is a congruence
and `S/∼o` is not cancellative. -/
theorem no_finite_counterexample :
    ¬ ∃ (S : Type) (_ : Semigroup S), Finite S ∧ OttoIsCongruence S ∧ ¬ QuotientCancellative S := by
  rintro ⟨S, _, hfin, hc, hnc⟩
  exact hnc (finite_quotient_cancellative hc)

/-- The same answer phrased with the genuine quotient semigroup. -/
theorem finite_ottoQuotient_cancel {S : Type*} [Semigroup S] [Finite S]
    (hc : OttoIsCongruence S) :
    (∀ a b c : (ottoCon hc).Quotient, a * b = a * c → b = c) ∧
      (∀ a b c : (ottoCon hc).Quotient, b * a = c * a → b = c) :=
  ⟨ottoQuotient_left_cancel isPeriodic_of_finite hc,
    ottoQuotient_right_cancel isPeriodic_of_finite hc⟩

end OttoConj

#print axioms OttoConj.no_finite_counterexample
#print axioms OttoConj.finite_ottoQuotient_cancel
#print axioms OttoConj.ottoQuotient_isGroup
#print axioms OttoConj.periodic_quotient_cancellative
