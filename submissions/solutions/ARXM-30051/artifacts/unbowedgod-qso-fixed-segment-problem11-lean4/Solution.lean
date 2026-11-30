import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace ARXM30051

open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev TypeIndex := Fin 6

def block (i : TypeIndex) : ℕ := i.val / 3

def successor (i : TypeIndex) : ℕ := 3 * block i + (i.val + 1) % 3

def third (i j : TypeIndex) : ℕ := 3 * block i + (3 - i.val % 3 - j.val % 3)

def weight (i j k : TypeIndex) : ℚ :=
  if block i = block j then
    if k.val = (if i = j then successor i else third i j) then 1 else 0
  else
    (if k.val = successor i then 1/2 else 0) +
    (if k.val = successor j then 1/2 else 0)

def leftQ (i : TypeIndex) : ℚ := if block i = 0 then 1/3 else 0

def rightQ (i : TypeIndex) : ℚ := if block i = 1 then 1/3 else 0

def mixQ (x y : TypeIndex → ℚ) (k : TypeIndex) : ℚ :=
  ∑ i, ∑ j, weight i j k * x i * y j

theorem weight_nonneg : ∀ i j k, 0 ≤ weight i j k := by decide +kernel

theorem weight_symm : ∀ i j k, weight i j k = weight j i k := by decide +kernel

theorem weight_sum : ∀ i j, ∑ k, weight i j k = 1 := by decide +kernel

theorem weight_no_parent : ∀ i j, weight i j i = 0 ∧ weight i j j = 0 := by decide +kernel

theorem leftQ_nonneg : ∀ i, 0 ≤ leftQ i := by decide +kernel

theorem rightQ_nonneg : ∀ i, 0 ≤ rightQ i := by decide +kernel

theorem leftQ_sum : ∑ i, leftQ i = 1 := by decide +kernel

theorem rightQ_sum : ∑ i, rightQ i = 1 := by decide +kernel

theorem mixQ_left : ∀ k, mixQ leftQ leftQ k = leftQ k := by decide +kernel

theorem mixQ_right : ∀ k, mixQ rightQ rightQ k = rightQ k := by decide +kernel

theorem mixQ_cross : ∀ k,
    mixQ leftQ rightQ k + mixQ rightQ leftQ k = leftQ k + rightQ k := by decide +kernel

noncomputable def coeff (i j k : TypeIndex) : ℝ := weight i j k

noncomputable def left (i : TypeIndex) : ℝ := leftQ i

noncomputable def right (i : TypeIndex) : ℝ := rightQ i

def Simplex (x : TypeIndex → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

def IsStrictlyNonVolterra (p : TypeIndex → TypeIndex → TypeIndex → ℝ) : Prop :=
  (∀ i j k, 0 ≤ p i j k) ∧
  (∀ i j k, p i j k = p j i k) ∧
  (∀ i j, ∑ k, p i j k = 1) ∧
  (∀ i j k, k = i ∨ k = j → p i j k = 0)

noncomputable def applyQSO (p : TypeIndex → TypeIndex → TypeIndex → ℝ)
    (x : TypeIndex → ℝ) (k : TypeIndex) : ℝ :=
  ∑ i, ∑ j, p i j k * x i * x j

theorem coeff_valid : IsStrictlyNonVolterra coeff := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k
    change 0 ≤ (weight i j k : ℝ)
    exact_mod_cast weight_nonneg i j k
  · intro i j k
    change (weight i j k : ℝ) = (weight j i k : ℝ)
    exact_mod_cast weight_symm i j k
  · intro i j
    change (∑ k, (weight i j k : ℝ)) = 1
    exact_mod_cast weight_sum i j
  · intro i j k hk
    rcases hk with hk | hk
    · subst k
      change (weight i j i : ℝ) = 0
      exact_mod_cast (weight_no_parent i j).1
    · subst k
      change (weight i j j : ℝ) = 0
      exact_mod_cast (weight_no_parent i j).2

theorem sends_simplex_to_simplex
    (p : TypeIndex → TypeIndex → TypeIndex → ℝ) (hp : IsStrictlyNonVolterra p)
    (x : TypeIndex → ℝ) (hx : Simplex x) : Simplex (applyQSO p x) := by
  constructor
  · intro k
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp.1 i j k) (hx.1 i)) (hx.1 j)
  · calc
      (∑ k, applyQSO p x k) = ∑ i, ∑ j, ∑ k, p i j k * (x i * x j) := by
        simp only [applyQSO, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, x i * x j := by
        simp only [← Finset.sum_mul, hp.2.2.1, one_mul]
      _ = (∑ i, x i) * ∑ j, x j := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      _ = 1 := by rw [hx.2, one_mul]

noncomputable def line (t : ℝ) (k : TypeIndex) : ℝ :=
  t * left k + (1 - t) * right k

theorem line_in_simplex (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Simplex (line t) := by
  refine ⟨fun k => ?_, ?_⟩
  · apply add_nonneg (mul_nonneg h0 _) (mul_nonneg (sub_nonneg.mpr h1) _)
    · change 0 ≤ (leftQ k : ℝ)
      exact_mod_cast leftQ_nonneg k
    · change 0 ≤ (rightQ k : ℝ)
      exact_mod_cast rightQ_nonneg k
  · have hleft : ∑ k, left k = 1 := by
      change (∑ k, (leftQ k : ℝ)) = 1
      exact_mod_cast leftQ_sum
    have hright : ∑ k, right k = 1 := by
      change (∑ k, (rightQ k : ℝ)) = 1
      exact_mod_cast rightQ_sum
    simp only [line, Finset.sum_add_distrib, ← Finset.mul_sum, hleft, hright]
    ring

noncomputable def mix (x y : TypeIndex → ℝ) (k : TypeIndex) : ℝ :=
  ∑ i, ∑ j, coeff i j k * x i * y j

theorem cast_mixQ (x y : TypeIndex → ℚ) (k : TypeIndex) :
    (mixQ x y k : ℝ) = mix (fun i => x i) (fun i => y i) k := by
  simp only [mixQ, mix, coeff, Rat.cast_sum, Rat.cast_mul]

theorem line_fixed (t : ℝ) : applyQSO coeff (line t) = line t := by
  funext k
  have hleft : mix left left k = left k :=
    (cast_mixQ leftQ leftQ k).symm.trans
      (congrArg (fun q : ℚ => (q : ℝ)) (mixQ_left k))
  have hright : mix right right k = right k :=
    (cast_mixQ rightQ rightQ k).symm.trans
      (congrArg (fun q : ℚ => (q : ℝ)) (mixQ_right k))
  have hcross : mix left right k + mix right left k = left k + right k := by
    calc
      _ = (mixQ leftQ rightQ k : ℝ) + (mixQ rightQ leftQ k : ℝ) :=
        congrArg₂ (· + ·) (cast_mixQ leftQ rightQ k).symm (cast_mixQ rightQ leftQ k).symm
      _ = ((leftQ k + rightQ k : ℚ) : ℝ) := by rw [← Rat.cast_add, mixQ_cross]
      _ = _ := Rat.cast_add _ _
  calc
    applyQSO coeff (line t) k =
        t^2 * mix left left k + (1-t)^2 * mix right right k +
        t*(1-t) * (mix left right k + mix right left k) := by
      simp only [applyQSO, mix, line, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    _ = line t k := by rw [hleft, hright, hcross, line]; ring

theorem line_injective : Function.Injective line := by
  intro t s h
  have hv := congrFun h (0 : TypeIndex)
  have hleft : left 0 = 1/3 := by norm_num [left, leftQ, block]
  have hright : right 0 = 0 := by norm_num [right, rightQ, block]
  simp only [line, hleft, hright, mul_zero, add_zero] at hv
  linarith

/-- A strictly non-Volterra QSO on the five-dimensional simplex fixes a line segment. -/
theorem problem11_fixed_segment :
    ∃ (p : TypeIndex → TypeIndex → TypeIndex → ℝ) (f : ℝ → TypeIndex → ℝ),
      IsStrictlyNonVolterra p ∧ Function.Injective f ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Simplex (f t) ∧ applyQSO p (f t) = f t :=
  ⟨coeff, line, coeff_valid, line_injective, fun t ht =>
    ⟨line_in_simplex t ht.1 ht.2, line_fixed t⟩⟩

/-- Negative answer to Problem 11, since Theorem 6 asserts uniqueness of the fixed point. -/
theorem problem11_counterexample :
    ∃ (p : TypeIndex → TypeIndex → TypeIndex → ℝ),
      IsStrictlyNonVolterra p ∧
      (∀ x, Simplex x → Simplex (applyQSO p x)) ∧
      ∃ x y, Simplex x ∧ Simplex y ∧ x ≠ y ∧
        applyQSO p x = x ∧ applyQSO p y = y :=
  ⟨coeff, coeff_valid, fun x => sends_simplex_to_simplex coeff coeff_valid x,
   line 0, line 1, line_in_simplex 0 (by norm_num) (by norm_num),
   line_in_simplex 1 (by norm_num) (by norm_num),
   fun h => zero_ne_one (line_injective h), line_fixed 0, line_fixed 1⟩

end ARXM30051
