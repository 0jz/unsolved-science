import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
Problem 8: the algebraic ellipse transport, the finite-gap pigeonhole step,
and the trigonometric close-pair estimate. The write-up explains angular
parameterization, cyclic ordering, and the regular-polygon sharpness argument.
-/

namespace EllipseInequality

open scoped BigOperators

theorem small_gap {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) (total : ℝ)
    (hsum : ∑ i, g i = total) : ∃ i, g i ≤ total / (n : ℝ) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  by_contra h
  push_neg at h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : (∑ _i : Fin n, total / (n : ℝ)) < ∑ i, g i := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact Finset.univ_nonempty
    · intro i hi
      exact h i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  rw [mul_div_cancel₀ total (ne_of_gt hnR), hsum] at hh
  exact (lt_irrefl total) hh

theorem normalized_pair_identity (s t : ℝ) :
    (Real.cos s + Real.cos t)^2 + (Real.sin s + Real.sin t)^2 =
      2 + 2 * Real.cos (t - s) := by
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq t]

theorem close_pair_bound {delta c : ℝ}
    (hd : 0 ≤ delta) (hc : c ≤ Real.pi) (hdc : delta ≤ c) :
    2 + 2 * Real.cos c ≤ 2 + 2 * Real.cos delta := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi hd hc hdc
  linarith

theorem half_angle_value (t : ℝ) : 2 + 2 * Real.cos (2*t) = 4 * (Real.cos t)^2 := by
  rw [Real.cos_two_mul]
  ring

theorem ellipse_transfer (a b x y c : ℝ) (hb : 0 ≤ b) (hab : b ≤ a)
    (hpair : c ≤ x^2 + y^2) :
    b^2*c ≤ (a*x)^2 + (b*y)^2 := by
  have ha : 0 ≤ a := le_trans hb hab
  have hsq : b^2 ≤ a^2 := by nlinarith
  have hx : 0 ≤ (a^2-b^2)*x^2 := mul_nonneg (by linarith) (sq_nonneg x)
  have hp : b^2*c ≤ b^2*(x^2+y^2) := mul_le_mul_of_nonneg_left hpair (sq_nonneg b)
  nlinarith

theorem ellipse_close_pair (a b s t delta c : ℝ)
    (hb : 0 ≤ b) (hab : b ≤ a) (hd : 0 ≤ delta)
    (hc : c ≤ Real.pi) (hdc : delta ≤ c)
    (hcos : Real.cos (t-s) = Real.cos delta) :
    b^2*(2+2*Real.cos c) ≤
      (a*(Real.cos s+Real.cos t))^2 + (b*(Real.sin s+Real.sin t))^2 := by
  apply ellipse_transfer a b _ _ _ hb hab
  rw [normalized_pair_identity, hcos]
  exact close_pair_bound hd hc hdc

/- A cyclic angular encoding of any n>=2 distinct ellipse points has exactly
   these hypotheses. Its construction by ordering the eccentric angles is
   proved in the accompanying mathematical write-up. -/
theorem ellipse_cyclic_bound {n : ℕ} (hn : 2 ≤ n)
    (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a)
    (theta gap : Fin n → ℝ) (next : Fin n → Fin n)
    (hdistinct : ∀ i, next i ≠ i) (hnonneg : ∀ i, 0 ≤ gap i)
    (htotal : ∑ i, gap i = 2*Real.pi)
    (hangle : ∀ i, Real.cos (theta (next i)-theta i) = Real.cos (gap i)) :
    ∃ i, next i ≠ i ∧
      4*b^2*(Real.cos (Real.pi/(n : ℝ)))^2 ≤
        (a*(Real.cos (theta i)+Real.cos (theta (next i))))^2 +
        (b*(Real.sin (theta i)+Real.sin (theta (next i))))^2 := by
  have hn0 : 0 < n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨i, hi⟩ := small_gap hn0 gap (2*Real.pi) htotal
  have hc : 2*Real.pi/(n : ℝ) ≤ Real.pi := by
    apply (div_le_iff₀ hnp).2
    nlinarith [Real.pi_pos]
  have h := ellipse_close_pair a b (theta i) (theta (next i))
    (gap i) (2*Real.pi/(n : ℝ)) hb hab (hnonneg i) hc hi (hangle i)
  have hhalf : 2*Real.pi/(n : ℝ) = 2*(Real.pi/(n : ℝ)) := by ring
  rw [hhalf, half_angle_value] at h
  refine ⟨i, hdistinct i, ?_⟩
  nlinarith

end EllipseInequality
