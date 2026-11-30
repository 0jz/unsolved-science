import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity

/-!
Banakh, arXiv:1111.1015v1, Question 7.7.
Also Question 4.3 in arXiv:0901.3356v2.
Central symmetry in a multiplicative group is the involution x ↦ g * x⁻¹ * g.
-/

namespace OddGroupSymmetry

open Finset
open scoped BigOperators

variable {G : Type*} [Group G]

def reflection (g x : G) : G := g * x⁻¹ * g

theorem reflection_involutive (g : G) : Function.Involutive (reflection g) := by
  intro x
  unfold reflection
  group

variable [Fintype G]

private theorem square_bijective (hodd : Odd (Fintype.card G)) :
    Function.Bijective (fun x : G => x ^ 2) := by
  apply Nat.Coprime.pow_left_bijective
  simpa only [Nat.card_eq_fintype_card] using hodd.coprime_two_right

private theorem reflection_eq_iff_square (g x y : G) :
    reflection g x = y ↔ (x⁻¹ * g) ^ 2 = x⁻¹ * y := by
  have h : (x⁻¹ * g) ^ 2 = x⁻¹ * reflection g x := by
    rw [pow_two, reflection]
    group
  rw [h, mul_left_cancel_iff]

private theorem reflection_fixed (hodd : Odd (Fintype.card G)) (g x : G) :
    reflection g x = x ↔ x = g := by
  constructor
  · intro hx
    have h := (reflection_eq_iff_square g x x).mp hx
    have : x⁻¹ * g = 1 := (square_bijective hodd).injective (by simpa using h)
    exact inv_mul_eq_one.mp this
  · rintro rfl
    simp [reflection]

private theorem existsUnique_center (hodd : Odd (Fintype.card G)) (x y : G) :
    ∃! g, reflection g x = y := by
  obtain ⟨z, hz⟩ := (square_bijective hodd).surjective (x⁻¹ * y)
  refine ⟨x * z, (reflection_eq_iff_square _ _ _).mpr ?_, ?_⟩
  · simpa using hz
  · intro g hg
    have h : x⁻¹ * g = z := (square_bijective hodd).injective
      (((reflection_eq_iff_square _ _ _).mp hg).trans hz.symm)
    simpa using congrArg (x * ·) h

variable [DecidableEq G]

def slice (A : Finset G) (g : G) : Finset G := A.filter (fun x => reflection g x ∈ A)

omit [Fintype G] in
private theorem reflection_mem_slice {A : Finset G} {g x : G} (hx : x ∈ slice A g) :
    reflection g x ∈ slice A g := by
  simp only [slice, mem_filter] at hx ⊢
  exact ⟨hx.2, by simpa only [reflection_involutive g x] using hx.1⟩

private theorem sum_card_slice (hodd : Odd (Fintype.card G)) (A : Finset G) :
    ∑ g : G, (slice A g).card = A.card ^ 2 := by
  rw [← Finset.card_sigma, pow_two, ← Finset.card_product]
  refine Finset.card_bij (fun p _ => (p.2, reflection p.1 p.2)) ?_ ?_ ?_
  · intro p hp
    simpa [slice] using hp
  · intro p _ q _ hpq
    have hx : p.2 = q.2 := congrArg Prod.fst hpq
    have hy : reflection p.1 p.2 = reflection q.1 q.2 := congrArg Prod.snd hpq
    obtain ⟨g, _, hu⟩ := existsUnique_center hodd p.2 (reflection p.1 p.2)
    have hq : reflection q.1 p.2 = reflection p.1 p.2 :=
      (congrArg (reflection q.1) hx).trans hy.symm
    exact Sigma.ext ((hu p.1 rfl).trans (hu q.1 hq).symm) (heq_of_eq hx)
  · intro p hp
    obtain ⟨g, hg, _⟩ := existsUnique_center hodd p.1 p.2
    exact ⟨⟨g, p.1⟩, by simpa [slice, hg] using hp, by simp [hg]⟩

/-- Count the pairs away from the center in the field of two elements. -/
private theorem slice_parity (hodd : Odd (Fintype.card G)) (A : Finset G) (g : G) :
    ((slice A g).card : ZMod 2) = if g ∈ A then 1 else 0 := by
  have hfix : reflection g g = g := (reflection_fixed hodd g g).mpr rfl
  have hsum : ∑ _x ∈ (slice A g).erase g, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ => reflection g x) (fun _ _ => by decide)
      (fun x hx _ => ?_) (fun x hx => ?_) (fun x _ => reflection_involutive g x)
    · exact fun h => (mem_erase.mp hx).1 ((reflection_fixed hodd g x).mp h)
    · refine mem_erase.mpr ⟨?_, reflection_mem_slice (mem_of_mem_erase hx)⟩
      intro heq
      exact (mem_erase.mp hx).1 ((reflection_involutive g x).symm.trans
        ((congrArg (reflection g) heq).trans hfix))
  have hzero : (((slice A g).erase g).card : ZMod 2) = 0 := by simpa using hsum
  have hmem : g ∈ slice A g ↔ g ∈ A := by simp [slice, hfix]
  by_cases hg : g ∈ A
  · rw [ite_eq_left hg, ← Finset.card_erase_add_one (hmem.mpr hg), Nat.cast_add, hzero]
    simp
  · simpa only [ite_eq_right hg, Finset.erase_eq_of_notMem (mt hmem.mp hg)] using hzero

private theorem exists_large_slice (hodd : Odd (Fintype.card G))
    {r : ℕ} (hr : 1 < r) (A : Finset G) (hA : Fintype.card G ≤ r * A.card) :
    ∃ g : G, Fintype.card G < r ^ 2 * (slice A g).card := by
  by_contra! hbound
  have hn : 0 < Fintype.card G := Fintype.card_pos
  have htotal : Fintype.card G ^ 2 ≤ ∑ g : G, r ^ 2 * (slice A g).card := calc
    Fintype.card G ^ 2 ≤ (r * A.card) ^ 2 := Nat.pow_le_pow_left hA 2
    _ = ∑ g : G, r ^ 2 * (slice A g).card := by
      rw [← Finset.mul_sum, sum_card_slice hodd, mul_pow]
  have heq : ∀ g : G, r ^ 2 * (slice A g).card = Fintype.card G := by
    intro g
    by_contra hne
    have hlt := Finset.sum_lt_sum (s := (univ : Finset G))
      (fun x _ => hbound x) ⟨g, mem_univ _, lt_of_le_of_ne (hbound g) hne⟩
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hlt
    rw [pow_two (Fintype.card G)] at htotal
    exact (not_lt_of_ge htotal) hlt
  have hne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, mul_zero] at hA
    omega
  obtain ⟨a, ha⟩ := hne
  have hproper : ∃ b : G, b ∉ A := by
    by_contra! h
    have hfull : A = univ := Finset.eq_univ_of_forall h
    have hga := heq a
    simp [hfull, slice] at hga
    have hlt : Fintype.card G < r ^ 2 * Fintype.card G := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow (by decide) hr) hn
    omega
  obtain ⟨b, hb⟩ := hproper
  have hcard : (slice A a).card = (slice A b).card := by
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < r ^ 2) ((heq a).trans (heq b).symm)
  have hpa := slice_parity hodd A a
  rw [ite_eq_left ha, hcard, slice_parity hodd A b, ite_eq_right hb] at hpa
  exact zero_ne_one hpa

/-- Every r-coloring attains a strictly greater relative size than 1/r². -/
theorem question_7_7 {r : ℕ} (hr : 1 < r) (hodd : Odd (Fintype.card G))
    (color : G → Fin r) :
    ∃ (g : G) (i : Fin r) (S : Finset G),
      (∀ x ∈ S, color x = i) ∧
      (∀ x : G, x ∈ S ↔ reflection g x ∈ S) ∧
      Fintype.card G < r ^ 2 * S.card := by
  let A (i : Fin r) := (univ : Finset G).filter (fun x => color x = i)
  have hsum : Fintype.card G = ∑ i : Fin r, (A i).card := by
    simpa [A] using (Finset.card_eq_sum_card_fiberwise
      (s := (univ : Finset G)) (t := (univ : Finset (Fin r))) (f := color)
      (fun x _ => mem_univ (color x)))
  obtain ⟨i, hi⟩ : ∃ i : Fin r, Fintype.card G ≤ r * (A i).card := by
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
      (Fin.pos_iff_nonempty.mp (by omega : 0 < r))) (fun i _ => h i)
    rw [← Finset.mul_sum, ← hsum] at hlt
    simpa using hlt
  obtain ⟨g, hg⟩ := exists_large_slice hodd hr (A i) hi
  refine ⟨g, i, slice (A i) g, ?_, ?_, hg⟩
  · intro x hx
    exact (mem_filter.mp (mem_filter.mp hx).1).2
  · intro x
    exact ⟨reflection_mem_slice, fun hx => by
      simpa only [reflection_involutive g x] using reflection_mem_slice hx⟩

end OddGroupSymmetry
