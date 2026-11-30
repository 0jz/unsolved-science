import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Tactic.Ring

open scoped BigOperators
open MvPolynomial

namespace HarbourneCounterexample

abbrev K := ZMod 3
abbrev R := MvPolynomial (Fin 3) K
abbrev S := Polynomial K

/-- Normalized points in the affine chart and on the line at infinity. -/
abbrev Point := (K × K) ⊕ Option K

def omitted : Point := Sum.inl (0, 0)

abbrev Included := {p : Point // p ≠ omitted}

def coord : Point → Fin 3 → K
  | Sum.inl (a, b) => ![a, b, 1]
  | Sum.inr (some b) => ![1, b, 0]
  | Sum.inr none => ![0, 1, 0]

noncomputable def evalLine (p : Point) : R →+* S :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (coord p i) * Polynomial.X)

noncomputable def pointIdeal (p : Point) : Ideal R := RingHom.ker (evalLine p)

noncomputable def I : Ideal R := ⨅ p : Included, pointIdeal p.val

theorem pointIdeal_prime (p : Point) : (pointIdeal p).IsPrime :=
  RingHom.ker_isPrime (evalLine p)

theorem I_radical : I.IsRadical :=
  Ideal.isRadical_iInf _ fun p => (pointIdeal_prime p.val).isRadical

/-- The nine lines avoiding [0:0:1], parametrized by their first two coefficients. -/
noncomputable def line (a : K × K) : R :=
  C a.1 * X 0 + C a.2 * X 1 + X 2

def incident (p : Point) (a : K × K) : Prop :=
  a.1 * coord p 0 + a.2 * coord p 1 + coord p 2 = 0

instance (p : Point) (a : K × K) : Decidable (incident p a) :=
  inferInstanceAs (Decidable (_ = (0 : K)))

theorem incidence_count (p : Included) :
    (Finset.univ.filter (incident p.val)).card = 3 := by
  revert p
  decide

@[simp] theorem evalLine_C (p : Point) (c : K) :
    evalLine p (C c) = Polynomial.C c := by
  simp [evalLine]

@[simp] theorem evalLine_X (p : Point) (i : Fin 3) :
    evalLine p (X i) = Polynomial.C (coord p i) * Polynomial.X := by
  simp [evalLine]

theorem eval_line (p : Point) (a : K × K) :
    evalLine p (line a) =
      Polynomial.C (a.1 * coord p 0 + a.2 * coord p 1 + coord p 2) * Polynomial.X := by
  simp [line, add_mul, mul_assoc]

noncomputable def witness : R := ∏ a : K × K, line a

theorem witness_in_pointCube (p : Included) : witness ∈ pointIdeal p.val ^ 3 := by
  classical
  let hits := Finset.univ.filter (incident p.val)
  have hh : ∀ a ∈ hits, line a ∈ pointIdeal p.val := by
    intro a ha
    have hi := (Finset.mem_filter.mp ha).2
    change evalLine p.val (line a) = 0
    rw [eval_line, hi, map_zero, zero_mul]
  have hp : (∏ a ∈ hits, line a) ∈ pointIdeal p.val ^ 3 := by
    have hcount : hits.card = 3 := incidence_count p
    simpa only [Finset.prod_const, hcount] using
      (Ideal.prod_mem_prod (I := fun _ : K × K => pointIdeal p.val) hh)
  have hsub : hits ⊆ (Finset.univ : Finset (K × K)) := Finset.subset_univ _
  rw [witness, ← Finset.prod_sdiff hsub]
  exact Ideal.mul_mem_left _ _ hp

theorem eval_witness : evalLine omitted witness = (Polynomial.X : S)^9 := by
  simp only [witness, map_prod, eval_line]
  have h (a : K × K) :
      Polynomial.C (a.1 * coord omitted 0 + a.2 * coord omitted 1 + coord omitted 2) *
        Polynomial.X = (Polynomial.X : S) := by
    simp [omitted, coord]
  simp only [h, Finset.prod_const, Finset.card_univ]
  rfl

/-- The coefficient multiplier of a monomial restricted to a projective line. -/
def pointMonomial (p : Point) (i j k : ℕ) : K :=
  coord p 0 ^ i * coord p 1 ^ j * coord p 2 ^ k

/-- The affine sum of moments is zero through degree 3. In degree 4 its
only nonzero moment is cancelled by the sum at infinity. -/
theorem low_moments (i j k : Fin 5) :
    i.val + j.val + k.val ≤ 4 →
    (∑ p : K × K, pointMonomial (.inl p) i j k) +
      (if i.val + j.val + k.val = 4 then
         ∑ p : Option K, pointMonomial (.inr p) i j k else 0) = 0 := by
  revert i j k
  decide

theorem eval_monomial_coeff (p : Point) (d : Fin 3 →₀ ℕ) (a : K) (n : ℕ) :
    (evalLine p (monomial d a)).coeff n =
      if n = d 0 + d 1 + d 2 then a * pointMonomial p (d 0) (d 1) (d 2) else 0 := by
  simp only [evalLine, MvPolynomial.coe_eval₂Hom, eval₂_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fin.prod_univ_three]
  have hprod : (Polynomial.C (coord p 0) * Polynomial.X) ^ d 0 *
      (Polynomial.C (coord p 1) * Polynomial.X) ^ d 1 *
      (Polynomial.C (coord p 2) * Polynomial.X) ^ d 2 =
      Polynomial.C (pointMonomial p (d 0) (d 1) (d 2)) *
        Polynomial.X ^ (d 0 + d 1 + d 2) := by
    simp only [pointMonomial, map_mul, map_pow, pow_add, mul_pow]
    ac_rfl
  rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]

theorem low_coeff_sum (f : R) {n : ℕ} (hn : n < 5) :
    (∑ p : K × K, (evalLine (.inl p) f).coeff n) +
      (if n = 4 then ∑ p : Option K, (evalLine (.inr p) f).coeff n else 0) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    simp only [eval_monomial_coeff]
    split_ifs with he h4
    · simp only [← Finset.mul_sum, ← mul_add]
      have h := low_moments ⟨d 0, by omega⟩ ⟨d 1, by omega⟩ ⟨d 2, by omega⟩ (by
        dsimp
        omega)
      dsimp at h
      rw [ite_eq_left (by omega)] at h
      rw [h, mul_zero]
    · simp only [← Finset.mul_sum, add_zero]
      have h := low_moments ⟨d 0, by omega⟩ ⟨d 1, by omega⟩ ⟨d 2, by omega⟩ (by
        dsimp
        omega)
      dsimp at h
      rw [ite_eq_right (by omega), add_zero] at h
      rw [h, mul_zero]
    · simp
    · simp
  | add f g hf hg =>
    simp only [map_add, Polynomial.coeff_add, Finset.sum_add_distrib]
    by_cases h : n = 4 <;> simp only [h, ite_true, ite_false] at hf hg ⊢
    · rw [add_add_add_comm, hf, hg, add_zero]
    · simpa using congrArg₂ (· + ·) hf hg

theorem eval_I_dvd (f : R) (hf : f ∈ I) : (Polynomial.X : S)^5 ∣ evalLine omitted f := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  intro n hn
  have vanish (p : Point) (hp : p ≠ omitted) : evalLine p f = 0 :=
    (Ideal.mem_iInf.mp hf ⟨p, hp⟩ : f ∈ pointIdeal p)
  have hinf : (∑ p : Option K, (evalLine (.inr p) f).coeff n) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    rw [vanish _ (by simp [omitted]), Polynomial.coeff_zero]
  have haff :
      (∑ p : K × K, (evalLine (.inl p) f).coeff n) = (evalLine omitted f).coeff n := by
    apply Finset.sum_eq_single (0, 0)
    · intro p _ hp
      rw [vanish _ (fun h => hp (Sum.inl.inj h)), Polynomial.coeff_zero]
    · simp
  simpa [haff, hinf] using low_coeff_sum f hn

theorem eval_square_dvd (f : R) (hf : f ∈ I ^ 2) :
    (Polynomial.X : S)^10 ∣ evalLine omitted f := by
  let T : S := Polynomial.X
  have hmap : Ideal.map (evalLine omitted) I ≤ Ideal.span ({T^5} : Set S) := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    exact Ideal.mem_span_singleton.mpr (eval_I_dvd f hf)
  have hpow : Ideal.map (evalLine omitted) (I ^ 2) ≤ Ideal.span ({T^10} : Set S) := by
    rw [Ideal.map_pow]
    exact (pow_le_pow_left' hmap 2).trans (by rw [Ideal.span_singleton_pow, ← pow_mul])
  exact Ideal.mem_span_singleton.mp (hpow (Ideal.mem_map_of_mem (evalLine omitted) hf))

theorem witness_not_in_square : witness ∉ I ^ 2 := by
  intro h
  have hw := eval_square_dvd witness h
  rw [eval_witness, Polynomial.X_pow_dvd_iff] at hw
  simpa using hw 9 (by decide)

/-- In the chosen normalized representative, this coordinate is one. -/
def pivot : Point → Fin 3
  | .inl _ => 2
  | .inr (some _) => 0
  | .inr none => 1

theorem coord_pivot (p : Point) : coord p (pivot p) = 1 := by
  revert p
  decide

noncomputable def linearDifference (p : Point) (i : Fin 3) : R :=
  X i - C (coord p i) * X (pivot p)

theorem eval_linearDifference (p q : Point) (i : Fin 3) :
    evalLine p (linearDifference q i) =
      Polynomial.C (coord p i - coord q i * coord p (pivot q)) * Polynomial.X := by
  simp [linearDifference, sub_mul, mul_assoc]

theorem linearDifference_mem (p : Point) (i : Fin 3) :
    linearDifference p i ∈ pointIdeal p := by
  change evalLine p (linearDifference p i) = 0
  simp [eval_linearDifference, coord_pivot]

noncomputable def substitute (p : Point) (s : Finset (Fin 3)) : R →+* R :=
  MvPolynomial.eval₂Hom C (fun i =>
    if i ∈ s then C (coord p i) * X (pivot p) else X i)

@[simp] theorem substitute_C (p : Point) (s : Finset (Fin 3)) (c : K) :
    substitute p s (C c) = C c := by
  simp [substitute]

@[simp] theorem substitute_X (p : Point) (s : Finset (Fin 3)) (i : Fin 3) :
    substitute p s (X i) = if i ∈ s then C (coord p i) * X (pivot p) else X i := by
  simp [substitute]

theorem ker_substitute (p : Point) (s : Finset (Fin 3)) (hp : pivot p ∉ s) :
    RingHom.ker (substitute p s) =
      Ideal.span (↑(s.image (linearDifference p)) : Set R) := by
  classical
  let J := Ideal.span (↑(s.image (linearDifference p)) : Set R)
  have hmem (i : Fin 3) (hi : i ∈ s) : linearDifference p i ∈ J :=
    Ideal.subset_span (Finset.mem_image_of_mem _ hi)
  apply le_antisymm
  · have hcomp : (Ideal.Quotient.mk J).comp (substitute p s) = Ideal.Quotient.mk J := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro i
        by_cases hi : i ∈ s
        · simp only [RingHom.comp_apply, substitute_X, ite_eq_left hi]
          apply (sub_eq_zero.mp ?_).symm
          rw [← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i hi)
        · simp [hi]
    intro f hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← hcomp]
    change Ideal.Quotient.mk J (substitute p s f) = 0
    change substitute p s f = 0 at hf
    rw [hf, map_zero]
  · apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    change substitute p s (linearDifference p i) = 0
    simp [linearDifference, hi, hp]

theorem pointIdeal_eq_span (p : Point) :
    pointIdeal p =
      Ideal.span (↑((Finset.univ.erase (pivot p)).image (linearDifference p)) : Set R) := by
  classical
  refine le_antisymm ?_ ?_
  · let s := Finset.univ.erase (pivot p)
    have hc : (Polynomial.eval₂RingHom C (X (pivot p))).comp (evalLine p) =
        substitute p s := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro i
        by_cases hi : i = pivot p
        · subst i
          simp [s, coord_pivot]
        · simp [s, hi]
    intro f hf
    change f ∈ Ideal.span (↑(s.image (linearDifference p)) : Set R)
    rw [← ker_substitute p s (Finset.notMem_erase _ _)]
    change evalLine p f = 0 at hf
    change substitute p s f = 0
    rw [← hc, RingHom.comp_apply, hf, map_zero]
  · apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact linearDifference_mem p i

theorem linearDifference_ne_zero (p : Point) (i : Fin 3) (hi : i ≠ pivot p) :
    linearDifference p i ≠ 0 := by
  intro h
  have h' := congrArg (MvPolynomial.eval fun j : Fin 3 => if j = i then (1 : K) else 0) h
  simp [linearDifference, hi.symm] at h'

theorem two_other_coordinates (j : Fin 3) :
    ∃ i k : Fin 3, i ≠ j ∧ k ≠ j ∧ k ≠ i := by
  revert j
  decide

theorem pointIdeal_height (p : Point) : (pointIdeal p).height = 2 := by
  classical
  have := pointIdeal_prime p
  refine le_antisymm ?_ ?_
  · have hmin : pointIdeal p ∈
        (Ideal.span (↑((Finset.univ.erase (pivot p)).image (linearDifference p)) : Set R)).minimalPrimes := by
      rw [← pointIdeal_eq_span]
      exact ⟨⟨inferInstance, le_rfl⟩, fun _ h _ => h.2⟩
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans ?_
    have hcard := Finset.card_image_le (s := Finset.univ.erase (pivot p))
      (f := linearDifference p)
    exact_mod_cast (hcard.trans (by simp))
  · obtain ⟨i, k, hi, hk, hki⟩ := two_other_coordinates (pivot p)
    let J := RingHom.ker (substitute p {i})
    have : J.IsPrime := RingHom.ker_isPrime _
    have hJ : J = Ideal.span ({linearDifference p i} : Set R) := by
      simpa [hi.symm] using ker_substitute p {i} (by simpa using hi.symm)
    have hbot : (⊥ : Ideal R) < J := by
      refine bot_lt_iff_ne_bot.mpr ?_
      intro h
      have hm : linearDifference p i ∈ J := hJ ▸ Ideal.subset_span (Set.mem_singleton _)
      rw [h, Ideal.mem_bot] at hm
      exact linearDifference_ne_zero p i hi hm
    have hlt : J < pointIdeal p := by
      refine lt_of_le_not_ge ?_ ?_
      · rw [hJ, Ideal.span_le]
        simpa using linearDifference_mem p i
      · intro h
        have hm := h (linearDifference_mem p k)
        change substitute p {i} (linearDifference p k) = 0 at hm
        exact linearDifference_ne_zero p k hk (by
          simpa [linearDifference, hki, hi.symm] using hm)
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hbot
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    calc
      (2 : ℕ∞) = (⊥ : Ideal R).height + 1 + 1 := by simp [one_add_one_eq_two]
      _ ≤ J.height + 1 := add_le_add h1 le_rfl
      _ ≤ (pointIdeal p).height := h2

theorem I_le_pointIdeal (p : Included) : I ≤ pointIdeal p.val := iInf_le _ p

theorem prod_pointIdeals_le_I : (∏ p : Included, pointIdeal p.val) ≤ I := by
  classical
  apply le_iInf
  intro p
  exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ p))

theorem minimalPrime_is_pointIdeal {Q : Ideal R} (hq : Q ∈ I.minimalPrimes) :
    ∃ p : Included, Q = pointIdeal p.val := by
  classical
  obtain ⟨p, _, hp⟩ := hq.isPrime.prod_le.mp (prod_pointIdeals_le_I.trans hq.1.2)
  exact ⟨p, le_antisymm (hq.2 ⟨pointIdeal_prime p.val, I_le_pointIdeal p⟩ hp) hp⟩

theorem I_minimalPrimes_nonempty : Nonempty I.minimalPrimes := by
  let p : Included := ⟨.inr none, by decide⟩
  apply Ideal.nonempty_minimalPrimes
  intro h
  exact (pointIdeal_prime p.val).ne_top (top_unique (h ▸ I_le_pointIdeal p))

theorem separating_coordinate (p q : Point) (h : p ≠ q) :
    ∃ i : Fin 3, coord p i - coord q i * coord p (pivot q) ≠ 0 := by
  revert p q
  decide

theorem pointIdeal_separation (p q : Included) (h : p ≠ q) :
    ∃ f : R, f ∈ pointIdeal q.val ∧ f ∉ pointIdeal p.val := by
  obtain ⟨i, hi⟩ := separating_coordinate p.val q.val (fun h' => h (Subtype.ext h'))
  refine ⟨linearDifference q.val i, linearDifference_mem q.val i, ?_⟩
  change evalLine p.val (linearDifference q.val i) ≠ 0
  rw [eval_linearDifference]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hi) Polynomial.X_ne_zero

theorem witness_saturated_at_point (p : Included) :
    ∃ s ∉ pointIdeal p.val, s * witness ∈ I ^ 3 := by
  classical
  have hchoose (q : Included) :
      ∃ g : R, g ∈ pointIdeal q.val ^ 3 ∧
        (q ≠ p → g ∉ pointIdeal p.val) ∧ (q = p → g = witness) := by
    by_cases h : q = p
    · subst q
      exact ⟨witness, witness_in_pointCube p, fun hn => (hn rfl).elim, fun _ => rfl⟩
    · obtain ⟨f, hf, hnot⟩ := pointIdeal_separation p q (Ne.symm h)
      exact ⟨f ^ 3, Ideal.pow_mem_pow hf _, fun _ => by
        intro hpow
        exact hnot ((pointIdeal_prime p.val).mem_of_pow_mem _ hpow), fun he => (h he).elim⟩
  choose g hg using hchoose
  let s := ∏ q ∈ Finset.univ.erase p, g q
  refine ⟨s, ?_, ?_⟩
  · have := pointIdeal_prime p.val
    intro h
    obtain ⟨q, hq, hmem⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact (hg q).2.1 (Finset.ne_of_mem_erase hq) hmem
  · have h := Ideal.prod_mem_prod
      (s := Finset.univ) (I := fun q : Included => pointIdeal q.val ^ 3)
      (x := g) (fun q _ => (hg q).1)
    rw [Finset.prod_pow] at h
    have heq : (∏ q, g q) = s * witness := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p), (hg p).2.2 rfl]
    rw [← heq]
    exact (pow_le_pow_left' prod_pointIdeals_le_I 3) h

/-- Symbolic powers of a radical ideal are the intersection of the contractions
of its ordinary powers localized at each minimal prime. -/
noncomputable def symbolicPower {A : Type*} [CommRing A] (J : Ideal A) (n : ℕ) : Ideal A :=
  ⨅ Q : J.minimalPrimes,
    letI : Q.val.IsPrime := Q.property.isPrime
    let loc := algebraMap A (Localization.AtPrime Q.val)
    Ideal.comap loc (Ideal.map loc (J ^ n))

theorem witness_mem_symbolicCube : witness ∈ symbolicPower I 3 := by
  apply Ideal.mem_iInf.mpr
  intro Q
  have : Q.val.IsPrime := Q.property.isPrime
  let A := Localization.AtPrime Q.val
  change algebraMap R A witness ∈ Ideal.map (algebraMap R A) (I ^ 3)
  obtain ⟨p, hp⟩ := minimalPrime_is_pointIdeal Q.property
  obtain ⟨s, hs, hw⟩ := witness_saturated_at_point p
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.val.primeCompl A _ _).mpr
  exact ⟨s, by simpa only [Ideal.mem_primeCompl_iff, hp] using hs, hw⟩

/-- Counterexample at big height two, ordinary exponent two, and symbolic
exponent three, the threshold 2 * 2 - (2 - 1). -/
theorem harbourne_containment_false :
    ∃ (J : Ideal R) (f : R),
      J.IsRadical ∧ Nonempty J.minimalPrimes ∧
      (∀ Q ∈ J.minimalPrimes, Q.height = 2) ∧
      f ∈ symbolicPower J 3 ∧ f ∉ J ^ 2 := by
  refine ⟨I, witness, I_radical, I_minimalPrimes_nonempty, ?_,
    witness_mem_symbolicCube, witness_not_in_square⟩
  intro Q hq
  obtain ⟨p, rfl⟩ := minimalPrime_is_pointIdeal hq
  exact pointIdeal_height p.val

/-- The homogeneous maximal ideal at the origin of affine three-space. -/
noncomputable def originIdeal : Ideal R := RingHom.ker MvPolynomial.constantCoeff

instance originIdeal_maximal : originIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective MvPolynomial.constantCoeff (fun a => ⟨C a, by simp⟩)

abbrev LocalRing := Localization.AtPrime originIdeal

noncomputable def localize : R →+* LocalRing := algebraMap R LocalRing

noncomputable def localIdeal : Ideal LocalRing := I.map localize

theorem evalLine_constantCoeff (p : Point) (f : R) :
    (evalLine p f).coeff 0 = MvPolynomial.constantCoeff f := by
  have h : Polynomial.constantCoeff.comp (evalLine p) = MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext <;> simp
  exact DFunLike.congr_fun h f

theorem pointIdeal_le_origin (p : Point) : pointIdeal p ≤ originIdeal := by
  intro f hf
  change MvPolynomial.constantCoeff f = 0
  change evalLine p f = 0 at hf
  rw [← evalLine_constantCoeff p, hf, Polynomial.coeff_zero]

theorem localRing_dim : ringKrullDim LocalRing = 3 := by
  have hdim : ringKrullDim R = 3 := by simp
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height originIdeal LocalRing]
  apply le_antisymm
  · have h := Ideal.height_le_ringKrullDim_of_ne_top originIdeal_maximal.ne_top
    simpa only [hdim] using h
  · have := pointIdeal_prime omitted
    have hlt : pointIdeal omitted < originIdeal := by
      apply lt_of_le_not_ge (pointIdeal_le_origin omitted)
      intro h
      have hmem : X (pivot omitted) ∈ originIdeal := by
        change MvPolynomial.constantCoeff (X (pivot omitted) : R) = 0
        simp
      have heq : evalLine omitted (X (pivot omitted)) = 0 := h hmem
      simp [coord_pivot] at heq
    have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [pointIdeal_height, show (2 : ℕ∞) + 1 = 3 by decide] at h
    exact WithBot.coe_le_coe.mpr h

theorem localIdeal_radical : localIdeal.IsRadical := by
  apply Ideal.radical_eq_iff.mp
  change (I.map (algebraMap R LocalRing)).radical = _
  rw [← IsLocalization.map_radical originIdeal.primeCompl, I_radical.radical]
  rfl

theorem localIdeal_minimalPrimes_nonempty : Nonempty localIdeal.minimalPrimes := by
  apply Ideal.nonempty_minimalPrimes
  apply (IsLocalization.map_algebraMap_ne_top_iff_disjoint originIdeal.primeCompl LocalRing I).mpr
  have hI : I ≤ originIdeal :=
    (I_le_pointIdeal ⟨.inr none, by decide⟩).trans (pointIdeal_le_origin _)
  exact Set.disjoint_left.mpr (fun _ hs hi => hs (hI hi))

theorem under_mem_minimalPrimes {Q : Ideal LocalRing} (hq : Q ∈ localIdeal.minimalPrimes) :
    Q.under R ∈ I.minimalPrimes := by
  change Q ∈ (I.map (algebraMap R LocalRing)).minimalPrimes at hq
  rwa [IsLocalization.minimalPrimes_map originIdeal.primeCompl LocalRing] at hq

theorem localIdeal_big_height {Q : Ideal LocalRing} (hq : Q ∈ localIdeal.minimalPrimes) :
    Q.height = 2 := by
  obtain ⟨p, hp⟩ := minimalPrime_is_pointIdeal (under_mem_minimalPrimes hq)
  rw [← IsLocalization.height_under originIdeal.primeCompl Q, hp, pointIdeal_height]

theorem localize_witness_mem_symbolicCube : localize witness ∈ symbolicPower localIdeal 3 := by
  apply Ideal.mem_iInf.mpr
  intro Q
  have : Q.val.IsPrime := Q.property.isPrime
  let A := Localization.AtPrime Q.val
  change algebraMap LocalRing A (localize witness) ∈
    Ideal.map (algebraMap LocalRing A) (localIdeal ^ 3)
  obtain ⟨p, hp⟩ := minimalPrime_is_pointIdeal (under_mem_minimalPrimes Q.property)
  obtain ⟨s, hs, hw⟩ := witness_saturated_at_point p
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.val.primeCompl A _ _).mpr
  refine ⟨localize s, ?_, ?_⟩
  · change s ∉ Q.val.under R
    rwa [hp]
  · have hmap := Ideal.mem_map_of_mem localize hw
    rwa [map_mul, Ideal.map_pow] at hmap

theorem localized_witness_not_in_square : localize witness ∉ localIdeal ^ 2 := by
  intro h
  have hmap : algebraMap R LocalRing witness ∈ (I ^ 2).map (algebraMap R LocalRing) := by
    rw [Ideal.map_pow]
    exact h
  obtain ⟨s, hs, hw⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff originIdeal.primeCompl LocalRing _ _).mp hmap
  have hdvd := eval_square_dvd (s * witness) hw
  rw [map_mul, eval_witness, Polynomial.X_pow_dvd_iff] at hdvd
  have hc := hdvd 9 (by decide)
  have hzero : MvPolynomial.constantCoeff s = 0 := by
    rw [← evalLine_constantCoeff omitted, ← Polynomial.coeff_mul_X_pow _ 9 0]
    exact hc
  exact hs hzero

/-- A negative answer to Problem 2.8.2(4) for n = 3, e = r = 2, m = 3.
The right-hand side has maximal-ideal exponent 1. -/
theorem local_symbolic_containment_false :
    IsRegularLocalRing LocalRing ∧ ringKrullDim LocalRing = 3 ∧
    ∃ (J : Ideal LocalRing) (f : LocalRing),
      J.IsRadical ∧ Nonempty J.minimalPrimes ∧
      (∀ Q ∈ J.minimalPrimes, Q.height = 2) ∧
      f ∈ symbolicPower J 3 ∧ f ∉ (IsLocalRing.maximalIdeal LocalRing)^1 * J^2 := by
  exact ⟨inferInstance, localRing_dim, localIdeal, localize witness, localIdeal_radical,
    localIdeal_minimalPrimes_nonempty, fun _ hq => localIdeal_big_height hq,
    localize_witness_mem_symbolicCube,
    fun h => localized_witness_not_in_square (Ideal.mul_le_right h)⟩

end HarbourneCounterexample
