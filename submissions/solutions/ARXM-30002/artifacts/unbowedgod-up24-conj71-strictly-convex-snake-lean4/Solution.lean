import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# UP24 Conjecture 7.1
A strictly convex even majorant with a degree-six snake whose Chebyshev
coefficient at index zero is negative.
-/

namespace UP24Snake

open Set Polynomial

noncomputable def majorant (x : ℝ) : ℝ :=
  3354 + 3354 * x ^ 2 + 15960 * max 0 (|x| - 2 / 5)

noncomputable def snake : ℝ[X] :=
  C 254375 * X ^ 6 - C 325600 * X ^ 4 + C 90863 * X ^ 2 - C 3354

private theorem snake_eval (x : ℝ) :
    snake.eval x = 254375 * x ^ 6 - 325600 * x ^ 4 + 90863 * x ^ 2 - 3354 := by
  simp [snake]

theorem majorant_continuous : Continuous majorant := by
  unfold majorant
  fun_prop

theorem majorant_even : Function.Even majorant := by
  intro x
  simp [majorant]

theorem majorant_pos (x : ℝ) : 0 < majorant x := by
  unfold majorant
  positivity

theorem majorant_strictConvex : StrictConvexOn ℝ univ majorant := by
  have habs : ConvexOn ℝ (univ : Set ℝ) (fun x : ℝ => |x|) := by
    convert (convexOn_univ_norm (E := ℝ)) using 1
  have hshift : ConvexOn ℝ (univ : Set ℝ) (fun x : ℝ => |x| - 2 / 5) := by
    convert habs.add_const (-(2 / 5 : ℝ)) using 1
  have hhinge : ConvexOn ℝ (univ : Set ℝ) (fun x : ℝ => max 0 (|x| - 2 / 5)) :=
    (convexOn_const (0 : ℝ) convex_univ).sup hshift
  have hscaled : ConvexOn ℝ (univ : Set ℝ)
      (fun x : ℝ => 15960 * max 0 (|x| - 2 / 5)) := by
    simpa only [smul_eq_mul] using hhinge.smul (show (0 : ℝ) ≤ 15960 by norm_num)
  have hsq : StrictConvexOn ℝ (univ : Set ℝ) (fun x : ℝ => x ^ 2) :=
    (show Even (2 : ℕ) from ⟨1, by decide⟩).strictConvexOn_pow (by decide)
  have hquad : StrictConvexOn ℝ (univ : Set ℝ) (fun x : ℝ => 3354 * x ^ 2) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have h := mul_lt_mul_of_pos_left (hsq.2 hx hy hxy ha hb hab)
      (show (0 : ℝ) < 3354 by norm_num)
    simpa only [smul_eq_mul, mul_add, mul_left_comm (3354 : ℝ)] using h
  convert (hquad.add_const 3354).add_convexOn hscaled using 1
  funext x
  simp only [majorant, Pi.add_apply, add_comm (3354 : ℝ)]

private theorem bound_nonneg {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |snake.eval x| ≤ majorant x := by
  rw [abs_le, snake_eval]
  unfold majorant
  rw [abs_of_nonneg hx]
  by_cases hsmall : x ≤ 2 / 5
  · rw [max_eq_left (show x - 2 / 5 ≤ 0 by linarith), mul_zero, add_zero]
    have hz : 0 ≤ 4 / 25 - x ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 2 / 5 - x by linarith)
        (show 0 ≤ 2 / 5 + x by positivity)]
    let z : ℝ := 4 / 25 - x ^ 2
    change 0 ≤ z at hz
    have hup : 0 ≤ (2 - 5 * x) * (5 * x + 2) *
        (10175 * z ^ 2 + 8140 * z + 2853 / 25) := by
      have hf : 0 ≤ 2 - 5 * x := by linarith
      positivity
    have hlo : 0 ≤ x ^ 2 * (254375 * z ^ 2 + 244200 * z + 48633) := by
      positivity
    dsimp [z] at hup hlo
    constructor
    · linear_combination hlo
    · linear_combination hup
  · have hz' : 0 ≤ x - 2 / 5 := by linarith
    rw [max_eq_right hz']
    let z : ℝ := x - 2 / 5
    have hz : 0 ≤ z := hz'
    have hup : 0 ≤ (1 - x) * (5 * x - 2) *
        (50875 * z ^ 4 + 152625 * z ^ 3 + 148555 * z ^ 2 + 50061 * z + 22796 / 5) := by
      have hleft : 0 ≤ 1 - x := by linarith
      have hright : 0 ≤ 5 * x - 2 := by linarith
      positivity
    have hlo : 0 ≤ (5 * x - 4) ^ 2 *
        (10175 * z ^ 4 + 32560 * z ^ 3 + 35816 * z ^ 2 + (78144 / 5) * z + 48633 / 25) := by
      positivity
    dsimp [z] at hup hlo
    constructor
    · linear_combination hlo
    · linear_combination hup

theorem snake_bound {x : ℝ} (hx : x ∈ Icc (-1) 1) : |snake.eval x| ≤ majorant x := by
  have he : snake.eval |x| = snake.eval x := by
    rw [snake_eval, snake_eval]
    rw [(show Even (6 : ℕ) from ⟨3, by decide⟩).pow_abs,
      (show Even (4 : ℕ) from ⟨2, by decide⟩).pow_abs,
      (show Even (2 : ℕ) from ⟨1, by decide⟩).pow_abs]
  have hm : majorant |x| = majorant x := by simp [majorant, sq_abs]
  rw [← he, ← hm]
  exact bound_nonneg (abs_nonneg x) (abs_le.mpr ⟨hx.1, hx.2⟩)

noncomputable def nodes : Fin 7 → ℝ := ![1, 4 / 5, 2 / 5, 0, -(2 / 5), -(4 / 5), -1]

theorem nodes_strictAnti : StrictAnti nodes := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  fin_cases i <;> norm_num [nodes, Fin.succ, Fin.castSucc]

theorem nodes_mem (i : Fin 7) : nodes i ∈ Icc (-1) 1 := by
  fin_cases i <;> norm_num [nodes]

theorem alternation (i : Fin 7) :
    snake.eval (nodes i) = (-1 : ℝ) ^ i.val * majorant (nodes i) := by
  fin_cases i <;> norm_num [nodes, snake_eval, majorant, max_def]

theorem snake_degree : snake.natDegree = 6 := by
  unfold snake
  compute_degree!

private theorem T_two : Chebyshev.T ℝ 2 = C 2 * X ^ 2 - 1 := by
  rw [Chebyshev.T_two, C_ofNat]

private theorem T_three : Chebyshev.T ℝ 3 = C 4 * X ^ 3 - C 3 * X := by
  calc
    _ = 2 * X * Chebyshev.T ℝ 2 - Chebyshev.T ℝ 1 := Chebyshev.T_add_two ℝ 1
    _ = _ := by simp only [T_two, Chebyshev.T_one, C_ofNat]; ring

private theorem T_four : Chebyshev.T ℝ 4 = C 8 * X ^ 4 - C 8 * X ^ 2 + 1 := by
  calc
    _ = 2 * X * Chebyshev.T ℝ 3 - Chebyshev.T ℝ 2 := Chebyshev.T_add_two ℝ 2
    _ = _ := by simp only [T_three, T_two, C_ofNat]; ring

private theorem T_five : Chebyshev.T ℝ 5 = C 16 * X ^ 5 - C 20 * X ^ 3 + C 5 * X := by
  calc
    _ = 2 * X * Chebyshev.T ℝ 4 - Chebyshev.T ℝ 3 := Chebyshev.T_add_two ℝ 3
    _ = _ := by simp only [T_four, T_three, C_ofNat]; ring

private theorem T_six : Chebyshev.T ℝ 6 = C 32 * X ^ 6 - C 48 * X ^ 4 + C 18 * X ^ 2 - 1 := by
  calc
    _ = 2 * X * Chebyshev.T ℝ 5 - Chebyshev.T ℝ 4 := Chebyshev.T_add_two ℝ 4
    _ = _ := by simp only [T_five, T_four, C_ofNat]; ring

theorem forced_constant_coefficient (a : Fin 7 → ℝ)
    (ha : snake = ∑ i : Fin 7, C (a i) * Chebyshev.T ℝ (i.val : ℤ)) :
    a 0 = -(8485 / 16) := by
  let constantPart (q : ℝ[X]) := q.coeff 0 + q.coeff 2 / 2 +
    3 * q.coeff 4 / 8 + 5 * q.coeff 6 / 16
  have h := congrArg constantPart ha
  simp only [constantPart, snake, Fin.sum_univ_succ] at h
  norm_num [Chebyshev.T_zero, Chebyshev.T_one, T_two, T_three, T_four, T_five,
    T_six, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
    coeff_one] at h
  linarith

theorem no_nonnegative_chebyshev_expansion :
    ¬ ∃ a : Fin 7 → ℝ, (∀ i, 0 ≤ a i) ∧
      snake = ∑ i : Fin 7, C (a i) * Chebyshev.T ℝ (i.val : ℤ) := by
  rintro ⟨a, hnonneg, hexpansion⟩
  have hc := forced_constant_coefficient a hexpansion
  linarith [hnonneg 0]

/-- A counterexample even with a positive, strictly convex majorant. -/
theorem conjecture_7_1_counterexample :
    ∃ (μ : ℝ → ℝ) (p : ℝ[X]) (t : Fin 7 → ℝ),
      Continuous μ ∧ Function.Even μ ∧ (∀ x, 0 < μ x) ∧
      StrictConvexOn ℝ (Icc (-1) 1) μ ∧ p.natDegree = 6 ∧
      (∀ x ∈ Icc (-1) 1, |p.eval x| ≤ μ x) ∧
      StrictAnti t ∧ (∀ i, t i ∈ Icc (-1) 1) ∧
      (∀ i, p.eval (t i) = (-1 : ℝ) ^ i.val * μ (t i)) ∧
      ¬ ∃ a : Fin 7 → ℝ, (∀ i, 0 ≤ a i) ∧
        p = ∑ i : Fin 7, C (a i) * Chebyshev.T ℝ (i.val : ℤ) := by
  exact ⟨majorant, snake, nodes, majorant_continuous, majorant_even, majorant_pos,
    majorant_strictConvex.subset (subset_univ _) (convex_Icc _ _), snake_degree,
    fun _ hx => snake_bound hx, nodes_strictAnti, nodes_mem, alternation,
    no_nonnegative_chebyshev_expansion⟩

end UP24Snake
