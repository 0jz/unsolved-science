import Mathlib

/-!
# ARXM-30104, Problem 9.4: no finite semigroup has a non-cancellative `S / ∼_o`

Source: Trevor Jack, "Answering Five Open Problems Involving Semigroup Conjugacy",
arXiv:2411.16284 (v1, 25 Nov 2024), Section 9 "Open Problems", Problem 9.4
(the fourth problem of that section), verbatim:

  "Is there a finite semigroup for which $\sim_o$ is a congruence and
   $S / \sim_o$ is not cancelative?"

(In the body of the paper, Section "Noncancellative Quotient Example": "We define such an
example that has infinite size and we leave as an open question whether a finite example
exists."  The question goes back to Problem 6.16 of Araújo–Kinyon–Konieczny–Malheiro,
"Four notions of conjugacy for abstract semigroups", arXiv:1503.00915.)

Definitions used by the paper (Section "Preliminaries"):
* Otto's conjugacy: `a ∼_o b ⇔ ag = gb and bh = ha for some g, h ∈ S`.
* "A relation `∼` on a semigroup `S` is a congruence if for every `a,b,c,d ∈ S`,
  `a ∼ b` and `c ∼ d` implies that `ac ∼ bd`."
* `S / ∼_o` is the quotient semigroup; "cancelative" = left and right cancellative.

Answer: **No.**  If `S` is finite and `∼_o` is a congruence, then `S / ∼_o` is
cancellative (in fact a group).  Idea: all idempotents of `S` are `∼_o`-related
(`e(ef) = (ef)f`, `f(fe) = (fe)e`), and `x ∼_o e x` whenever `e` is an idempotent power
of `x`.  If `ac ∼_o ad`, multiply on the left by `u` with `ua = e` idempotent (a power
of `a`) to get `ec ∼_o ed`; then `c ∼_o e' c ∼_o e c ∼_o e d ∼_o e'' d ∼_o d`.

Reading choices:
* `∼_o` is formalised exactly as in arXiv:2411.16284 (`g, h ∈ S`) as `OConj`.
  The original AKKM paper allows `g, h ∈ S¹`; the theorem `no_finite_example_withOne`
  covers that reading as well.  The core lemma `cancel_of_congruence` is proved for any
  congruence (equivalence + compatibility) containing `OConj`, so it applies to both.
* The quotient is Mathlib's `Con.Quotient`, and "cancellative" is `IsCancelMul`.
-/

namespace ARXM30104

variable {S : Type*} [Semigroup S]

/-- Otto's conjugacy `a ∼_o b`: `a g = g b` and `b h = h a` for some `g, h ∈ S`. -/
def OConj (a b : S) : Prop :=
  (∃ g : S, a * g = g * b) ∧ (∃ h : S, b * h = h * a)

/-- The `S¹` variant used by Araújo–Kinyon–Konieczny–Malheiro. -/
def OConj1 (a b : S) : Prop :=
  (∃ g : WithOne S, (a : WithOne S) * g = g * b) ∧ (∃ h : WithOne S, (b : WithOne S) * h = h * a)

theorem oConj_equivalence : Equivalence (OConj (S := S)) where
  refl a := ⟨⟨a, rfl⟩, ⟨a, rfl⟩⟩
  symm := fun ⟨h1, h2⟩ => ⟨h2, h1⟩
  trans := by
    rintro a b c ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ ⟨⟨g', hg'⟩, ⟨h', hh'⟩⟩
    refine ⟨⟨g * g', ?_⟩, ⟨h' * h, ?_⟩⟩
    · rw [← mul_assoc, hg, mul_assoc, hg', mul_assoc]
    · rw [← mul_assoc, hh', mul_assoc, hh, mul_assoc]

theorem oConj1_equivalence : Equivalence (OConj1 (S := S)) where
  refl a := ⟨⟨a, rfl⟩, ⟨a, rfl⟩⟩
  symm := fun ⟨h1, h2⟩ => ⟨h2, h1⟩
  trans := by
    rintro a b c ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ ⟨⟨g', hg'⟩, ⟨h', hh'⟩⟩
    refine ⟨⟨g * g', ?_⟩, ⟨h' * h, ?_⟩⟩
    · rw [← mul_assoc, hg, mul_assoc, hg', mul_assoc]
    · rw [← mul_assoc, hh', mul_assoc, hh, mul_assoc]

theorem oConj1_of_oConj {a b : S} (h : OConj a b) : OConj1 a b := by
  obtain ⟨⟨g, hg⟩, ⟨k, hk⟩⟩ := h
  exact ⟨⟨g, by rw [← WithOne.coe_mul, ← WithOne.coe_mul, hg]⟩,
    ⟨k, by rw [← WithOne.coe_mul, ← WithOne.coe_mul, hk]⟩⟩

/-- Positive powers inside the semigroup: `spow a n = a ^ (n + 1)`. -/
def spow (a : S) : ℕ → S
  | 0 => a
  | n + 1 => spow a n * a

theorem coe_spow (a : S) (n : ℕ) : ((spow a n : S) : WithOne S) = (a : WithOne S) ^ (n + 1) := by
  induction n with
  | zero => simp [spow]
  | succ n ih => rw [spow, WithOne.coe_mul, ih, pow_succ (a : WithOne S) (n + 1)]

/-- In a finite semigroup every element has an idempotent power `e = a ^ N` with `N ≥ 2`;
we record `u = a ^ (N - 1)` with `u a = a u = e`. -/
theorem exists_idem_power [Finite S] (a : S) :
    ∃ u e : S, u * a = e ∧ a * u = e ∧ e * e = e ∧ a * e = e * a := by
  set x : WithOne S := (a : WithOne S)
  -- pigeonhole on the positive powers `spow a n = a ^ (n + 1)` inside the finite `S`
  obtain ⟨i, j, hij, hs⟩ := Finite.exists_ne_map_eq_of_infinite (spow a)
  have hpow : x ^ (i + 1) = x ^ (j + 1) := by
    rw [← coe_spow, ← coe_spow, hs]
  -- reduce to i < j
  have key : ∃ i k : ℕ, 0 < k ∧ x ^ (i + k) = x ^ i := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i + 1, j - i, by omega,
        by rw [show i + 1 + (j - i) = j + 1 by omega]; exact hpow.symm⟩
    · exact ⟨j + 1, i - j, by omega,
        by rw [show j + 1 + (i - j) = i + 1 by omega]; exact hpow⟩
  obtain ⟨i, k, hk, hik⟩ := key
  have step : ∀ m, i ≤ m → x ^ (m + k) = x ^ m := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show i + d + k = d + (i + k) by ring, pow_add, hik, ← pow_add, Nat.add_comm d i]
  have iter : ∀ m, i ≤ m → ∀ t, x ^ (m + t * k) = x ^ m := by
    intro m hm t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show m + (t + 1) * k = (m + t * k) + k by ring, step _ (by omega), ih]
  set N := (i + 2) * k with hN
  have hN2 : 2 ≤ N := by nlinarith
  have hNi : i ≤ N := by nlinarith
  refine ⟨spow a (N - 2), spow a (N - 1), ?_, ?_, ?_, ?_⟩ <;>
    apply WithOne.coe_injective <;> simp only [WithOne.coe_mul, coe_spow]
  · rw [← pow_succ]; congr 1; omega
  · rw [← pow_succ']; congr 1; omega
  · rw [← pow_add, show N - 1 + 1 + (N - 1 + 1) = N + (i + 2) * k by omega,
      show N - 1 + 1 = N by omega]
    exact iter N hNi (i + 2)
  · rw [← pow_succ', ← pow_succ]

theorem oConj_idem {e f : S} (he : e * e = e) (hf : f * f = f) : OConj e f :=
  ⟨⟨e * f, by rw [← mul_assoc, he, mul_assoc, hf]⟩,
   ⟨f * e, by rw [← mul_assoc, hf, mul_assoc, he]⟩⟩

theorem oConj_mul_idem {c e : S} (he : e * e = e) (hc : c * e = e * c) : OConj c (e * c) :=
  ⟨⟨e, by rw [hc, ← mul_assoc, he]⟩, ⟨e, by rw [mul_assoc, hc, ← mul_assoc, he]⟩⟩

/-- Core lemma: in a finite semigroup, every congruence `R` containing `∼_o` is
cancellative. -/
theorem cancel_of_congruence [Finite S] (R : S → S → Prop) (hR : Equivalence R)
    (hcong : ∀ a b c d : S, R a b → R c d → R (a * c) (b * d))
    (hsub : ∀ a b : S, OConj a b → R a b) (a c d : S) :
    (R (a * c) (a * d) → R c d) ∧ (R (c * a) (d * a) → R c d) := by
  obtain ⟨u, e, hua, hau, he, -⟩ := exists_idem_power a
  obtain ⟨-, e₁, -, -, he₁, hc₁⟩ := exists_idem_power c
  obtain ⟨-, e₂, -, -, he₂, hd₂⟩ := exists_idem_power d
  -- c ∼ e₁ c and d ∼ e₂ d (also with the factor on the right)
  have hc : R c (e₁ * c) := hsub _ _ (oConj_mul_idem he₁ hc₁)
  have hd : R d (e₂ * d) := hsub _ _ (oConj_mul_idem he₂ hd₂)
  have hee₁ : R e e₁ := hsub _ _ (oConj_idem he he₁)
  have hee₂ : R e e₂ := hsub _ _ (oConj_idem he he₂)
  constructor
  · intro h
    have h1 : R (e * c) (e * d) := by
      have := hcong u u _ _ (hR.refl u) h
      simpa only [← mul_assoc, hua] using this
    have h2 : R (e₁ * c) (e * c) := hcong _ _ _ _ (hR.symm hee₁) (hR.refl c)
    have h3 : R (e * d) (e₂ * d) := hcong _ _ _ _ hee₂ (hR.refl d)
    exact hR.trans hc (hR.trans h2 (hR.trans h1 (hR.trans h3 (hR.symm hd))))
  · intro h
    have h1 : R (c * e) (d * e) := by
      have := hcong _ _ u u h (hR.refl u)
      simpa only [mul_assoc, hau] using this
    have h2 : R (c * e₁) (c * e) := hcong _ _ _ _ (hR.refl c) (hR.symm hee₁)
    have h3 : R (d * e) (d * e₂) := hcong _ _ _ _ (hR.refl d) hee₂
    rw [hc₁] at h2
    rw [hd₂] at h3
    exact hR.trans hc (hR.trans h2 (hR.trans h1 (hR.trans h3 (hR.symm hd))))

/-- The congruence `∼_o`, given the hypothesis that it is compatible with multiplication. -/
def oCon (S : Type*) [Semigroup S]
    (h : ∀ a b c d : S, OConj a b → OConj c d → OConj (a * c) (b * d)) : Con S where
  r := OConj
  iseqv := oConj_equivalence
  mul' := fun h1 h2 => h _ _ _ _ h1 h2

/-- The same for the `S¹` reading. -/
def oCon1 (S : Type*) [Semigroup S]
    (h : ∀ a b c d : S, OConj1 a b → OConj1 c d → OConj1 (a * c) (b * d)) : Con S where
  r := OConj1
  iseqv := oConj1_equivalence
  mul' := fun h1 h2 => h _ _ _ _ h1 h2

theorem isCancelMul_quotient [Finite S] (C : Con S) (hsub : ∀ a b : S, OConj a b → C a b) :
    IsCancelMul C.Quotient := by
  have core := cancel_of_congruence (fun x y => C x y) C.iseqv
    (fun _ _ _ _ h1 h2 => C.mul h1 h2) hsub
  have h_left : ∀ x y z : C.Quotient, x * y = x * z → y = z := by
    intro x y z
    refine Con.induction_on x (fun a => ?_)
    refine Con.induction_on y (fun c => ?_)
    refine Con.induction_on z (fun d => ?_)
    intro h
    rw [← Con.coe_mul, ← Con.coe_mul, Con.eq] at h
    exact (Con.eq C).2 ((core a c d).1 h)
  have h_right : ∀ x y z : C.Quotient, y * x = z * x → y = z := by
    intro x y z
    refine Con.induction_on x (fun a => ?_)
    refine Con.induction_on y (fun c => ?_)
    refine Con.induction_on z (fun d => ?_)
    intro h
    rw [← Con.coe_mul, ← Con.coe_mul, Con.eq] at h
    exact (Con.eq C).2 ((core a c d).2 h)
  exact { mul_left_cancel := fun x y z h => h_left x y z h
          mul_right_cancel := fun x y z h => h_right x y z h }

/-- **Answer to Problem 9.4 of arXiv:2411.16284: no.**  There is no finite semigroup `S`
for which `∼_o` is a congruence and `S / ∼_o` is not cancellative. -/
theorem no_finite_example :
    ¬ ∃ (S : Type) (_ : Semigroup S) (_ : Finite S)
      (h : ∀ a b c d : S, OConj a b → OConj c d → OConj (a * c) (b * d)),
      ¬ IsCancelMul (oCon S h).Quotient := by
  rintro ⟨S, _, _, h, hnot⟩
  exact hnot (isCancelMul_quotient (oCon S h) (fun _ _ hab => hab))

/-- Universe-polymorphic positive form. -/
theorem finite_quotient_cancel {S : Type*} [Semigroup S] [Finite S]
    (h : ∀ a b c d : S, OConj a b → OConj c d → OConj (a * c) (b * d)) :
    IsCancelMul (oCon S h).Quotient :=
  isCancelMul_quotient (oCon S h) (fun _ _ hab => hab)

/-- The same answer for the `S¹` reading of `∼_o` (Araújo–Kinyon–Konieczny–Malheiro). -/
theorem no_finite_example_withOne :
    ¬ ∃ (S : Type) (_ : Semigroup S) (_ : Finite S)
      (h : ∀ a b c d : S, OConj1 a b → OConj1 c d → OConj1 (a * c) (b * d)),
      ¬ IsCancelMul (oCon1 S h).Quotient := by
  rintro ⟨S, _, _, h, hnot⟩
  exact hnot (isCancelMul_quotient (oCon1 S h) (fun _ _ hab => oConj1_of_oConj hab))

end ARXM30104
