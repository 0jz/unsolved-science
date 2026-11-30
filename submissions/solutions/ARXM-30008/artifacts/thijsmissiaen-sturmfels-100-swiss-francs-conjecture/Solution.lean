import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Resolution of Sturmfels's 100 Swiss Francs Conjecture (ARXM-30008)

We prove the 100 Swiss Francs Conjecture from Section 3 of Bernd Sturmfels,
*Open Problems in Algebraic Statistics* (arXiv:0707.4558v2, 2007):

Over all strictly positive 4 × 4 real matrices `P = (p_{ij})` of rank at most 2,
the likelihood function
  `L(P) = (∏_i p_{ii})^4 * (∏_{i ≠ j} p_{ij})^2 * (∑_{i,j} p_{ij})^{-40}`
achieves its global maximum at
  `P_hat = (1/40) * [[3, 3, 2, 2], [3, 3, 2, 2], [2, 2, 3, 3], [2, 2, 3, 3]]`.

The conjecture was first resolved by Mingfu Zhu, Guangran Jiang, and Shuhong Gao
(*Solving the 100 Swiss Francs Problem*, arXiv:0809.4627, Math. Comput. Sci. 2011)
using Lagrange multipliers, symmetry reductions, and polynomial system solving.
Here we give a completely elementary, self-contained, calculus-free algebraic proof:
1. Nonnegative rank-2 factorization via extremal row ratios;
2. Balanced rescaling into `(r, s, u, v)` coordinates with `∑ r_i = ∑ s_j = 1` and `∑ r_i u_i = 0`;
3. Decoupling of `s_j` and `r_i(1 + v̄ u_i)` by 4-variable AM-GM;
4. Normalization `δ_j = v_j - v̄` with `∑ δ_j = 0`, `∑ δ_j^2 = 4`;
5. Linear-weight 5-variable AM-GM with weights `c_{ij} = δ_i^2 + 4 - δ_i δ_j > 0`,
   eliminating all `t_i` simultaneously;
6. Exact symmetric-polynomial reduction to two variables `(q, u) = (e_3^2, 1 - e_4)`
   satisfying `0 ≤ u ≤ 4/3` and `0 ≤ q ≤ 16/9 * u ≤ 2u`, where a direct termwise
   comparison closes the inequality with positive margin.
-/

namespace Sturmfels100CHF

open scoped BigOperators
open Matrix Finset

/-! ## Problem definitions -/

/-- The likelihood function `L(P) = (∏_i p_{ii})^4 (∏_{i ≠ j} p_{ij})^2 (∑_{i,j} p_{ij})^{-40}`
from Section 3 of Sturmfels (2007). -/
noncomputable def likelihood (P : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (∏ i : Fin 4, P i i) ^ 4 *
  (∏ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2), P p.1 p.2) ^ 2 *
  (∑ i : Fin 4, ∑ j : Fin 4, P i j) ^ (-40 : ℤ)

/-- The conjectured global maximizer `P_hat = (1/40) * [[3,3,2,2],[3,3,2,2],[2,2,3,3],[2,2,3,3]]`. -/
noncomputable def P_hat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if (i.val < 2) = (j.val < 2) then (3 : ℝ) / 40 else (2 : ℝ) / 40

lemma P_hat_pos : ∀ i j : Fin 4, 0 < P_hat i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [P_hat]

lemma P_hat_sum : ∑ i : Fin 4, ∑ j : Fin 4, P_hat i j = 1 := by
  simp [Fin.sum_univ_four, P_hat]
  norm_num

/-- Helper splitting the full 4×4 product into diagonal and off-diagonal parts. -/
lemma prod_diag_mul_offdiag (f : Fin 4 → Fin 4 → ℝ) :
    (∏ i : Fin 4, f i i) *
    (∏ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2), f p.1 p.2) =
    ∏ i : Fin 4, ∏ j : Fin 4, f i j := by
  have hprod : ∏ i : Fin 4, ∏ j : Fin 4, f i j =
      ∏ p : Fin 4 × Fin 4, f p.1 p.2 :=
    (Fintype.prod_prod_type (fun p : Fin 4 × Fin 4 => f p.1 p.2)).symm
  have hpart :
      (Finset.univ : Finset (Fin 4 × Fin 4)) =
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 = p.2)) ∪
      (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)) := by
    ext p; simp [em]
  have hdisj :
      Disjoint (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 = p.2))
               (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)) := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h2 h1
  have hdiag :
      ∏ i : Fin 4, f i i =
      ∏ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 = p.2), f p.1 p.2 := by
    refine Finset.prod_bij (fun i _ => (i, i)) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i1 _ i2 _ h; simpa using h
    · intro p hp; simp at hp; exact ⟨p.1, Finset.mem_univ _, by ext <;> simp [hp]⟩
    · intro i _; rfl
  rw [hdiag, ← Finset.prod_union hdisj, ← hpart, ← hprod]

lemma likelihood_P_hat : likelihood P_hat = (3 : ℝ) ^ 24 * 2 ^ 16 / 40 ^ 40 := by
  unfold likelihood
  have hsum : ∑ i : Fin 4, ∑ j : Fin 4, P_hat i j = 1 := P_hat_sum
  rw [hsum]
  have h_off :
      ∏ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2), P_hat p.1 p.2 =
      ((3 : ℝ) / 40) ^ 4 * ((2 : ℝ) / 40) ^ 8 := by
    have hprod_all := prod_diag_mul_offdiag (fun i j => P_hat i j)
    have hdiag : ∏ i : Fin 4, P_hat i i = ((3 : ℝ) / 40) ^ 4 := by
      simp [P_hat]; norm_num
    have hall : ∏ i : Fin 4, ∏ j : Fin 4, P_hat i j = ((3 : ℝ) / 40) ^ 8 * ((2 : ℝ) / 40) ^ 8 := by
      simp [Fin.prod_univ_four, P_hat]; norm_num
    rw [hdiag, hall] at hprod_all
    have hne : ((3 : ℝ) / 40) ^ 4 ≠ 0 := by norm_num
    apply mul_left_cancel₀ hne
    rw [hprod_all]; ring
  rw [h_off]
  simp [P_hat]
  norm_num

lemma P_hat_rank_eq_two : P_hat.rank = 2 := by
  have hcol0 : P_hat.mulVecLin (Pi.single (0 : Fin 4) 1) = fun i => P_hat i 0 := by
    ext i; simp [Matrix.mulVec_single]
  have hcol2 : P_hat.mulVecLin (Pi.single (2 : Fin 4) 1) = fun i => P_hat i 2 := by
    ext i; simp [Matrix.mulVec_single]
  let v0 : Fin 4 → ℝ := fun i => P_hat i 0
  let v2 : Fin 4 → ℝ := fun i => P_hat i 2
  have hle : LinearMap.range P_hat.mulVecLin ≤ Submodule.span ℝ ({v0, v2} : Set (Fin 4 → ℝ)) := by
    rintro y ⟨x, rfl⟩
    have hx : P_hat.mulVecLin x = (x 0 + x 1) • v0 + (x 2 + x 3) • v2 := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, v0, v2, P_hat] <;> ring
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hge : Submodule.span ℝ ({v0, v2} : Set (Fin 4 → ℝ)) ≤ LinearMap.range P_hat.mulVecLin := by
    rw [Submodule.span_le]
    intro w hw
    rcases hw with rfl | rfl
    · exact ⟨Pi.single 0 1, hcol0⟩
    · exact ⟨Pi.single 2 1, hcol2⟩
  have heq : LinearMap.range P_hat.mulVecLin = Submodule.span ℝ ({v0, v2} : Set (Fin 4 → ℝ)) :=
    le_antisymm hle hge
  rw [Matrix.rank, heq]
  have hli : LinearIndependent ℝ ![v0, v2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_fun hg 0
    have h2 := congr_fun hg 2
    simp [Fin.sum_univ_two, v0, v2, P_hat] at h0 h2
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by linarith
    fin_cases i
    · exact hg0
    · exact hg1
  have hset : ({v0, v2} : Set (Fin 4 → ℝ)) = Set.range ![v0, v2] := by
    ext w; simp [or_comm]
  rw [hset, finrank_span_eq_card hli]
  simp

/-! ## Elementary AM-GM inequalities (calculus-free) -/

lemma am_gm_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := by
    have : (a + b) ^ 2 - 4 * a * b = (a - b) ^ 2 := by ring
    linarith [sq_nonneg (a - b)]
  have h2 : 4 * c * d ≤ (c + d) ^ 2 := by
    have : (c + d) ^ 2 - 4 * c * d = (c - d) ^ 2 := by ring
    linarith [sq_nonneg (c - d)]
  have h3 : 4 * (a + b) * (c + d) ≤ (a + b + c + d) ^ 2 := by
    have : (a + b + c + d) ^ 2 - 4 * (a + b) * (c + d) = ((a + b) - (c + d)) ^ 2 := by ring
    linarith [sq_nonneg ((a + b) - (c + d))]
  have h12 : (4 * a * b) * (4 * c * d) ≤ (a + b) ^ 2 * (c + d) ^ 2 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h3sq : (4 * (a + b) * (c + d)) ^ 2 ≤ ((a + b + c + d) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  linarith [show 256 * (a * b * c * d) = 16 * ((4 * a * b) * (4 * c * d)) by ring,
            show (4 * (a + b) * (c + d)) ^ 2 = 16 * ((a + b) ^ 2 * (c + d) ^ 2) by ring,
            show ((a + b + c + d) ^ 2) ^ 2 = (a + b + c + d) ^ 4 by ring]

lemma am_gm_eight {x1 x2 x3 x4 x5 x6 x7 x8 : ℝ}
    (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4)
    (h5 : 0 ≤ x5) (h6 : 0 ≤ x6) (h7 : 0 ≤ x7) (h8 : 0 ≤ x8) :
    8 ^ 8 * (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8) ≤
      (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) ^ 8 := by
  have ha := am_gm_four h1 h2 h3 h4
  have hb := am_gm_four h5 h6 h7 h8
  set A := x1 + x2 + x3 + x4
  set B := x5 + x6 + x7 + x8
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hab : 256 * (x1 * x2 * x3 * x4) * (256 * (x5 * x6 * x7 * x8)) ≤ A ^ 4 * B ^ 4 :=
    mul_le_mul ha hb (by positivity) (by positivity)
  have hAB : 4 * (A * B) ≤ (A + B) ^ 2 := by
    have : (A + B) ^ 2 - 4 * (A * B) = (A - B) ^ 2 := by ring
    linarith [sq_nonneg (A - B)]
  have hAB4 : (4 * (A * B)) ^ 4 ≤ ((A + B) ^ 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hAB 4
  calc 8 ^ 8 * (x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8)
      = 256 * (256 * (x1 * x2 * x3 * x4) * (256 * (x5 * x6 * x7 * x8))) := by ring
    _ ≤ 256 * (A ^ 4 * B ^ 4) := mul_le_mul_of_nonneg_left hab (by norm_num)
    _ = (4 * (A * B)) ^ 4 := by ring
    _ ≤ ((A + B) ^ 2) ^ 4 := hAB4
    _ = (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) ^ 8 := by
        rw [← pow_mul]; congr 1; dsimp [A, B]; ring

lemma am_gm_five {x1 x2 x3 x4 x5 : ℝ}
    (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) :
    3125 * (x1 * x2 * x3 * x4 * x5) ≤ (x1 + x2 + x3 + x4 + x5) ^ 5 := by
  set S := x1 + x2 + x3 + x4 + x5
  have hS : 0 ≤ S := by positivity
  rcases hS.eq_or_lt with hS0 | hSpos
  · have hx1 : x1 = 0 := by linarith
    rw [hx1, ← hS0]; norm_num
  · set A := S / 5
    have hA : 0 < A := by positivity
    have h8 := am_gm_eight h1 h2 h3 h4 h5 hA.le hA.le hA.le
    have hsum : x1 + x2 + x3 + x4 + x5 + A + A + A = 8 * A := by
      dsimp [A, S]; ring
    rw [hsum] at h8
    have h8' : 8 ^ 8 * A ^ 3 * (x1 * x2 * x3 * x4 * x5) ≤ 8 ^ 8 * A ^ 3 * A ^ 5 := by
      linarith [show (8 * A) ^ 8 = 8 ^ 8 * A ^ 3 * A ^ 5 by ring,
                show 8 ^ 8 * (x1 * x2 * x3 * x4 * x5 * A * A * A) =
                     8 ^ 8 * A ^ 3 * (x1 * x2 * x3 * x4 * x5) by ring]
    have hmul : x1 * x2 * x3 * x4 * x5 ≤ A ^ 5 :=
      le_of_mul_le_mul_left h8' (by positivity)
    have hA5 : 3125 * A ^ 5 = S ^ 5 := by dsimp [A]; ring
    linarith

/-! ## Part A: Core bivariate polynomial inequality in `(q, u)` -/

/-- Reduced resultant polynomial `res_qr(q, r) / 256`. -/
def resRed (q r : ℝ) : ℝ :=
  339738624 + 80216064 * r + 8863744 * r ^ 2 + 1077248 * r ^ 3 +
  82176 * r ^ 4 + 3584 * r ^ 5 + 256 * r ^ 6 +
  q * (2064384 + 2732032 * r + 668032 * r ^ 2 + 30880 * r ^ 3 - 288 * r ^ 4) +
  q ^ 2 * (246784 + 63360 * r + 1512 * r ^ 2 - 27 * r ^ 3) +
  1728 * q ^ 3

lemma monom_bound {q u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 4 / 3) (hq0 : 0 ≤ q) (hq1 : q ≤ 2 * u)
    (a b : ℕ) (hab : 1 ≤ a + b) :
    q ^ a * u ^ b ≤ 2 ^ a * (4 / 3 : ℝ) ^ (a + b - 1) * u := by
  have hqa : q ^ a ≤ (2 * u) ^ a := pow_le_pow_left₀ hq0 hq1 a
  have h1 : q ^ a * u ^ b ≤ 2 ^ a * u ^ (a + b) := by
    calc q ^ a * u ^ b
        ≤ (2 * u) ^ a * u ^ b := mul_le_mul_of_nonneg_right hqa (by positivity)
      _ = 2 ^ a * u ^ (a + b) := by rw [mul_pow, mul_assoc, ← pow_add]
  have h2 : u ^ (a + b) = u ^ (a + b - 1) * u := by
    conv_lhs => rw [show a + b = (a + b - 1) + 1 by omega, pow_succ]
  have h3 : u ^ (a + b - 1) ≤ (4 / 3 : ℝ) ^ (a + b - 1) :=
    pow_le_pow_left₀ hu0 hu1 (a + b - 1)
  calc q ^ a * u ^ b
      ≤ 2 ^ a * (u ^ (a + b - 1) * u) := by rwa [h2] at h1
    _ ≤ 2 ^ a * ((4 / 3 : ℝ) ^ (a + b - 1) * u) := by
        gcongr
    _ = 2 ^ a * (4 / 3 : ℝ) ^ (a + b - 1) * u := by ring

lemma poly_ineq_qu {q u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 4 / 3) (hq0 : 0 ≤ q) (hq1 : q ≤ 2 * u) :
    ((36 - u) ^ 2 + 5 * q) ^ 5 ≤ 8503056 * resRed q (1 - u) := by
  have hdiff :
      8503056 * resRed q (1 - u) - ((36 - u) ^ 2 + 5 * q) ^ 5 =
        (152339935002624 * u
         + 426649337856 * u ^ 4 + 1824062976 * u ^ 6 + 5598720 * u ^ 7 + 360 * u ^ 9
         + 4929595697664 * q * u ^ 2 + 65318400 * q * u ^ 5 + 7200 * q * u ^ 7
         + 2105603254224 * q ^ 2 + 5869313136 * q ^ 2 * u ^ 2 + 462862512 * q ^ 2 * u ^ 3
         + 54000 * q ^ 2 * u ^ 5
         + 12593760768 * q ^ 3 + 233280000 * q ^ 3 * u + 180000 * q ^ 3 * u ^ 3
         + 225000 * q ^ 4 * u)
        - (19571449982976 * (q ^ 0 * u ^ 2)
         + 2899474071552 * (q ^ 0 * u ^ 3)
         + 28298170368 * (q ^ 0 * u ^ 5)
         + 58320 * (q ^ 0 * u ^ 8)
         + 1 * (q ^ 0 * u ^ 10)
         + 23803114844160 * (q ^ 1 * u ^ 0)
         + 19696342869504 * (q ^ 1 * u ^ 1)
         + 168126202368 * (q ^ 1 * u ^ 3)
         + 5388208128 * (q ^ 1 * u ^ 4)
         + 907200 * (q ^ 1 * u ^ 6)
         + 25 * (q ^ 1 * u ^ 8)
         + 473078857968 * (q ^ 2 * u ^ 1)
         + 4860000 * (q ^ 2 * u ^ 4)
         + 250 * (q ^ 2 * u ^ 6)
         + 9720000 * (q ^ 3 * u ^ 2)
         + 1250 * (q ^ 3 * u ^ 4)
         + 4050000 * (q ^ 4 * u ^ 0)
         + 3125 * (q ^ 4 * u ^ 2)
         + 3125 * (q ^ 5 * u ^ 0)) := by
    unfold resRed; ring
  have hpos_extra :
      0 ≤ 426649337856 * u ^ 4 + 1824062976 * u ^ 6 + 5598720 * u ^ 7 + 360 * u ^ 9
        + 4929595697664 * q * u ^ 2 + 65318400 * q * u ^ 5 + 7200 * q * u ^ 7
        + 2105603254224 * q ^ 2 + 5869313136 * q ^ 2 * u ^ 2 + 462862512 * q ^ 2 * u ^ 3
        + 54000 * q ^ 2 * u ^ 5
        + 12593760768 * q ^ 3 + 233280000 * q ^ 3 * u + 180000 * q ^ 3 * u ^ 3
        + 225000 * q ^ 4 * u := by positivity
  have hneg :
      19571449982976 * (q ^ 0 * u ^ 2)
      + 2899474071552 * (q ^ 0 * u ^ 3)
      + 28298170368 * (q ^ 0 * u ^ 5)
      + 58320 * (q ^ 0 * u ^ 8)
      + 1 * (q ^ 0 * u ^ 10)
      + 23803114844160 * (q ^ 1 * u ^ 0)
      + 19696342869504 * (q ^ 1 * u ^ 1)
      + 168126202368 * (q ^ 1 * u ^ 3)
      + 5388208128 * (q ^ 1 * u ^ 4)
      + 907200 * (q ^ 1 * u ^ 6)
      + 25 * (q ^ 1 * u ^ 8)
      + 473078857968 * (q ^ 2 * u ^ 1)
      + 4860000 * (q ^ 2 * u ^ 4)
      + 250 * (q ^ 2 * u ^ 6)
      + 9720000 * (q ^ 3 * u ^ 2)
      + 1250 * (q ^ 3 * u ^ 4)
      + 4050000 * (q ^ 4 * u ^ 0)
      + 3125 * (q ^ 4 * u ^ 2)
      + 3125 * (q ^ 5 * u ^ 0) ≤
      (2670291133150299136 / 19683 : ℝ) * u := by
    have b02 := monom_bound hu0 hu1 hq0 hq1 0 2 (by omega)
    have b03 := monom_bound hu0 hu1 hq0 hq1 0 3 (by omega)
    have b05 := monom_bound hu0 hu1 hq0 hq1 0 5 (by omega)
    have b08 := monom_bound hu0 hu1 hq0 hq1 0 8 (by omega)
    have b010 := monom_bound hu0 hu1 hq0 hq1 0 10 (by omega)
    have b10 := monom_bound hu0 hu1 hq0 hq1 1 0 (by omega)
    have b11 := monom_bound hu0 hu1 hq0 hq1 1 1 (by omega)
    have b13 := monom_bound hu0 hu1 hq0 hq1 1 3 (by omega)
    have b14 := monom_bound hu0 hu1 hq0 hq1 1 4 (by omega)
    have b16 := monom_bound hu0 hu1 hq0 hq1 1 6 (by omega)
    have b18 := monom_bound hu0 hu1 hq0 hq1 1 8 (by omega)
    have b21 := monom_bound hu0 hu1 hq0 hq1 2 1 (by omega)
    have b24 := monom_bound hu0 hu1 hq0 hq1 2 4 (by omega)
    have b26 := monom_bound hu0 hu1 hq0 hq1 2 6 (by omega)
    have b32 := monom_bound hu0 hu1 hq0 hq1 3 2 (by omega)
    have b34 := monom_bound hu0 hu1 hq0 hq1 3 4 (by omega)
    have b40 := monom_bound hu0 hu1 hq0 hq1 4 0 (by omega)
    have b42 := monom_bound hu0 hu1 hq0 hq1 4 2 (by omega)
    have b50 := monom_bound hu0 hu1 hq0 hq1 5 0 (by omega)
    calc 19571449982976 * (q ^ 0 * u ^ 2)
          + 2899474071552 * (q ^ 0 * u ^ 3)
          + 28298170368 * (q ^ 0 * u ^ 5)
          + 58320 * (q ^ 0 * u ^ 8)
          + 1 * (q ^ 0 * u ^ 10)
          + 23803114844160 * (q ^ 1 * u ^ 0)
          + 19696342869504 * (q ^ 1 * u ^ 1)
          + 168126202368 * (q ^ 1 * u ^ 3)
          + 5388208128 * (q ^ 1 * u ^ 4)
          + 907200 * (q ^ 1 * u ^ 6)
          + 25 * (q ^ 1 * u ^ 8)
          + 473078857968 * (q ^ 2 * u ^ 1)
          + 4860000 * (q ^ 2 * u ^ 4)
          + 250 * (q ^ 2 * u ^ 6)
          + 9720000 * (q ^ 3 * u ^ 2)
          + 1250 * (q ^ 3 * u ^ 4)
          + 4050000 * (q ^ 4 * u ^ 0)
          + 3125 * (q ^ 4 * u ^ 2)
          + 3125 * (q ^ 5 * u ^ 0)
        ≤ 19571449982976 * (2 ^ 0 * (4 / 3 : ℝ) ^ (0 + 2 - 1) * u)
          + 2899474071552 * (2 ^ 0 * (4 / 3 : ℝ) ^ (0 + 3 - 1) * u)
          + 28298170368 * (2 ^ 0 * (4 / 3 : ℝ) ^ (0 + 5 - 1) * u)
          + 58320 * (2 ^ 0 * (4 / 3 : ℝ) ^ (0 + 8 - 1) * u)
          + 1 * (2 ^ 0 * (4 / 3 : ℝ) ^ (0 + 10 - 1) * u)
          + 23803114844160 * (2 ^ 1 * (4 / 3 : ℝ) ^ (1 + 0 - 1) * u)
          + 19696342869504 * (2 ^ 1 * (4 / 3 : ℝ) ^ (1 + 1 - 1) * u)
          + 168126202368 * (2 ^ 1 * (4 / 3 : ℝ) ^ (1 + 3 - 1) * u)
          + 5388208128 * (2 ^ 1 * (4 / 3 : ℝ) ^ (1 + 4 - 1) * u)
          + 907200 * (2 ^ 1 * (4 / 3 : ℝ) ^ (1 + 6 - 1) * u)
          + 25 * (2 ^ 1 * (4 / 3 : ℝ) ^ (1 + 8 - 1) * u)
          + 473078857968 * (2 ^ 2 * (4 / 3 : ℝ) ^ (2 + 1 - 1) * u)
          + 4860000 * (2 ^ 2 * (4 / 3 : ℝ) ^ (2 + 4 - 1) * u)
          + 250 * (2 ^ 2 * (4 / 3 : ℝ) ^ (2 + 6 - 1) * u)
          + 9720000 * (2 ^ 3 * (4 / 3 : ℝ) ^ (3 + 2 - 1) * u)
          + 1250 * (2 ^ 3 * (4 / 3 : ℝ) ^ (3 + 4 - 1) * u)
          + 4050000 * (2 ^ 4 * (4 / 3 : ℝ) ^ (4 + 0 - 1) * u)
          + 3125 * (2 ^ 4 * (4 / 3 : ℝ) ^ (4 + 2 - 1) * u)
          + 3125 * (2 ^ 5 * (4 / 3 : ℝ) ^ (5 + 0 - 1) * u) := by
          gcongr
      _ = (2670291133150299136 / 19683 : ℝ) * u := by ring
  linarith [hdiff, hpos_extra, hneg, hu0]

/-! ## Part B: Symmetric polynomial identities and core `δ`-inequality -/

/-- Auxiliary symmetric pair product of a cubic `A0 + A1 x + A2 x^2 + A3 x^3` at two roots
with sum `s` and product `p`. -/
def gPair (s p A0 A1 A2 A3 : ℝ) : ℝ :=
  A0 ^ 2 + A0 * A1 * s + A1 ^ 2 * p + A0 * A2 * (s ^ 2 - 2 * p) +
  A1 * A2 * s * p + A2 ^ 2 * p ^ 2 + A0 * A3 * (s ^ 3 - 3 * s * p) +
  A1 * A3 * p * (s ^ 2 - 2 * p) + A2 * A3 * s * p ^ 2 + A3 ^ 2 * p ^ 3

lemma cubic_pair_eq (u v A0 A1 A2 A3 : ℝ) :
    (A0 + A1 * u + A2 * u ^ 2 + A3 * u ^ 3) * (A0 + A1 * v + A2 * v ^ 2 + A3 * v ^ 3) =
      gPair (u + v) (u * v) A0 A1 A2 A3 := by
  unfold gPair; ring

lemma gPair_prod_eq_resRed (s p1 : ℝ) :
    let p2 := s ^ 2 - 2 - p1
    let e3 := s * (p2 - p1)
    let r := p1 * p2
    gPair s p1 (64 - 28 * r) (28 * e3) (112 - 4 * r) (3 * e3) *
    gPair (-s) p2 (64 - 28 * r) (28 * e3) (112 - 4 * r) (3 * e3) =
      resRed (e3 ^ 2) r := by
  intro p2 e3 r
  set S := s ^ 2
  set q := e3 ^ 2
  set A0 := 64 - 28 * r
  set A2 := 112 - 4 * r
  set c0 := A0 ^ 2 + A0 * A2 * S
  set c1 := 784 * q - 2 * A0 * A2 + 84 * q * S
  set c2 := A2 ^ 2 - 168 * q
  set c3 := 9 * q
  set d0 := 28 * A0 + 3 * A0 * S
  set d1 := 28 * A2 - 9 * A0
  set d2 := 3 * A2
  have hg1 : gPair s p1 A0 (28 * e3) A2 (3 * e3) =
      (c0 + c1 * p1 + c2 * p1 ^ 2 + c3 * p1 ^ 3) +
      s * e3 * (d0 + d1 * p1 + d2 * p1 ^ 2) := by
    unfold gPair; dsimp [S, q, c0, c1, c2, c3, d0, d1, d2]; ring
  have hg2 : gPair (-s) p2 A0 (28 * e3) A2 (3 * e3) =
      (c0 + c1 * p2 + c2 * p2 ^ 2 + c3 * p2 ^ 3) -
      s * e3 * (d0 + d1 * p2 + d2 * p2 ^ 2) := by
    unfold gPair; dsimp [S, q, c0, c1, c2, c3, d0, d1, d2]; ring
  rw [hg1, hg2]
  set m1 := S - 2
  set m2 := m1 ^ 2 - 2 * r
  set m3 := m1 ^ 3 - 3 * r * m1
  have hp_sum : p1 + p2 = m1 := by dsimp [p2, m1, S]; ring
  have hp_prod : p1 * p2 = r := rfl
  have hEE :
      (c0 + c1 * p1 + c2 * p1 ^ 2 + c3 * p1 ^ 3) *
      (c0 + c1 * p2 + c2 * p2 ^ 2 + c3 * p2 ^ 3) =
      c0 ^ 2 + c0 * c1 * m1 + c1 ^ 2 * r + c0 * c2 * m2 + c1 * c2 * r * m1 +
      c2 ^ 2 * r ^ 2 + c0 * c3 * m3 + c1 * c3 * r * m2 + c2 * c3 * r ^ 2 * m1 + c3 ^ 2 * r ^ 3 := by
    rw [← hp_sum, ← hp_prod]; dsimp [m2, m3]; rw [← hp_sum, ← hp_prod]; ring
  have hOO :
      (d0 + d1 * p1 + d2 * p1 ^ 2) * (d0 + d1 * p2 + d2 * p2 ^ 2) =
      d0 ^ 2 + d0 * d1 * m1 + d1 ^ 2 * r + d0 * d2 * m2 + d1 * d2 * r * m1 + d2 ^ 2 * r ^ 2 := by
    rw [← hp_sum, ← hp_prod]; dsimp [m2]; rw [← hp_sum, ← hp_prod]; ring
  have hOE :
      (d0 + d1 * p1 + d2 * p1 ^ 2) * (c0 + c1 * p2 + c2 * p2 ^ 2 + c3 * p2 ^ 3) -
      (c0 + c1 * p1 + c2 * p1 ^ 2 + c3 * p1 ^ 3) * (d0 + d1 * p2 + d2 * p2 ^ 2) =
      (p2 - p1) *
        ((d0 * c1 - d1 * c0) + (d0 * c2 - d2 * c0) * m1 + d0 * c3 * (m1 ^ 2 - r) +
         (d1 * c2 - d2 * c1) * r + d1 * c3 * r * m1 + d2 * c3 * r ^ 2) := by
    rw [← hp_sum, ← hp_prod]; ring
  have hprod_split :
      ((c0 + c1 * p1 + c2 * p1 ^ 2 + c3 * p1 ^ 3) + s * e3 * (d0 + d1 * p1 + d2 * p1 ^ 2)) *
      ((c0 + c1 * p2 + c2 * p2 ^ 2 + c3 * p2 ^ 3) - s * e3 * (d0 + d1 * p2 + d2 * p2 ^ 2)) =
      (c0 + c1 * p1 + c2 * p1 ^ 2 + c3 * p1 ^ 3) * (c0 + c1 * p2 + c2 * p2 ^ 2 + c3 * p2 ^ 3) -
      S * q * ((d0 + d1 * p1 + d2 * p1 ^ 2) * (d0 + d1 * p2 + d2 * p2 ^ 2)) +
      s * e3 * ((d0 + d1 * p1 + d2 * p1 ^ 2) * (c0 + c1 * p2 + c2 * p2 ^ 2 + c3 * p2 ^ 3) -
                (c0 + c1 * p1 + c2 * p1 ^ 2 + c3 * p1 ^ 3) * (d0 + d1 * p2 + d2 * p2 ^ 2)) := by
    dsimp [S, q]; ring
  rw [hprod_split, hEE, hOO, hOE]
  have hse3 : s * e3 * (p2 - p1) = q := by dsimp [q, e3]; ring
  have hq_rel : q - S * ((S - 2) ^ 2 - 4 * r) = 0 := by
    dsimp [q, e3, S, r, p2]; ring
  rw [show s * e3 * ((p2 - p1) *
        ((d0 * c1 - d1 * c0) + (d0 * c2 - d2 * c0) * m1 + d0 * c3 * (m1 ^ 2 - r) +
         (d1 * c2 - d2 * c1) * r + d1 * c3 * r * m1 + d2 * c3 * r ^ 2)) =
      q * ((d0 * c1 - d1 * c0) + (d0 * c2 - d2 * c0) * m1 + d0 * c3 * (m1 ^ 2 - r) +
         (d1 * c2 - d2 * c1) * r + d1 * c3 * r * m1 + d2 * c3 * r ^ 2) by
    rw [← mul_assoc, hse3]]
  dsimp [c0, c1, c2, c3, d0, d1, d2, A0, A2, m1, m2, m3]
  unfold resRed
  linear_combination
    (-89915392 + 1824768 * q - 1728 * q ^ 2 + 48971776 * r - 819072 * r * q
     - 4558848 * r ^ 2 + 9072 * r ^ 2 * q + 154624 * r ^ 3 - 1792 * r ^ 4) * hq_rel

lemma prod_c_eq_resRed {δ : Fin 4 → ℝ}
    (h1 : ∑ j : Fin 4, δ j = 0) (h2 : ∑ j : Fin 4, (δ j) ^ 2 = 4) :
    let e3 := δ 0 * δ 1 * δ 2 + δ 0 * δ 1 * δ 3 + δ 0 * δ 2 * δ 3 + δ 1 * δ 2 * δ 3
    let r := δ 0 * δ 1 * δ 2 * δ 3
    ∏ i : Fin 4, ∏ j : Fin 4, ((δ i) ^ 2 + 4 - δ i * δ j) = 256 * resRed (e3 ^ 2) r := by
  intro e3 r
  simp only [Fin.sum_univ_four] at h1 h2
  have he2 : δ 0 * δ 1 + δ 0 * δ 2 + δ 0 * δ 3 + δ 1 * δ 2 + δ 1 * δ 3 + δ 2 * δ 3 = -2 := by
    linear_combination ((δ 0 + δ 1 + δ 2 + δ 3) * h1 - h2) / 2
  have hinner : ∀ x : ℝ,
      ∏ j : Fin 4, (x ^ 2 + 4 - x * δ j) =
        (x ^ 2 + 4) ^ 4 - 2 * x ^ 2 * (x ^ 2 + 4) ^ 2 - e3 * x ^ 3 * (x ^ 2 + 4) + r * x ^ 4 := by
    intro x
    simp only [Fin.prod_univ_four]
    dsimp [e3, r]
    linear_combination
      -(x * (x ^ 2 + 4) ^ 3) * h1 + (x ^ 2 * (x ^ 2 + 4) ^ 2) * he2
  have hroot : ∀ i : Fin 4, (δ i) ^ 4 - 2 * (δ i) ^ 2 - e3 * δ i + r = 0 := by
    intro i
    have hzero : ∏ j : Fin 4, (δ i - δ j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    simp only [Fin.prod_univ_four] at hzero
    dsimp [e3, r]
    linear_combination hzero + (δ i) ^ 3 * h1 - (δ i) ^ 2 * he2
  have hrow : ∀ i : Fin 4,
      ∏ j : Fin 4, ((δ i) ^ 2 + 4 - δ i * δ j) =
        4 * ((64 - 28 * r) + 28 * e3 * δ i + (112 - 4 * r) * (δ i) ^ 2 + 3 * e3 * (δ i) ^ 3) := by
    intro i
    rw [hinner (δ i)]
    linear_combination ((δ i) ^ 4 + 16 * (δ i) ^ 2 + 112) * hroot i
  simp only [Fin.prod_univ_four, hrow]
  set s := δ 0 + δ 1
  set p1 := δ 0 * δ 1
  set p2 := δ 2 * δ 3
  have hs23 : δ 2 + δ 3 = -s := by dsimp [s]; linarith
  have hp2 : p2 = s ^ 2 - 2 - p1 := by
    dsimp [s, p1, p2]
    linear_combination he2 - (δ 0 + δ 1) * h1
  have he3_eq : e3 = s * (p2 - p1) := by
    dsimp [e3, s, p1, p2]
    linear_combination (δ 0 * δ 1) * h1
  have hr_eq : r = p1 * p2 := by dsimp [r, p1, p2]; ring
  have hpair01 := cubic_pair_eq (δ 0) (δ 1) (64 - 28 * r) (28 * e3) (112 - 4 * r) (3 * e3)
  have hpair23 := cubic_pair_eq (δ 2) (δ 3) (64 - 28 * r) (28 * e3) (112 - 4 * r) (3 * e3)
  have hmain := gPair_prod_eq_resRed s p1
  dsimp only at hmain
  rw [← hp2, ← he3_eq, ← hr_eq] at hmain
  have hprod :
      ((64 - 28 * r) + 28 * e3 * δ 0 + (112 - 4 * r) * (δ 0) ^ 2 + 3 * e3 * (δ 0) ^ 3) *
      ((64 - 28 * r) + 28 * e3 * δ 1 + (112 - 4 * r) * (δ 1) ^ 2 + 3 * e3 * (δ 1) ^ 3) *
      (((64 - 28 * r) + 28 * e3 * δ 2 + (112 - 4 * r) * (δ 2) ^ 2 + 3 * e3 * (δ 2) ^ 3) *
       ((64 - 28 * r) + 28 * e3 * δ 3 + (112 - 4 * r) * (δ 3) ^ 2 + 3 * e3 * (δ 3) ^ 3)) =
      resRed (e3 ^ 2) r := by
    rw [hpair01, hpair23, hs23]
    exact hmain
  linarith [show (4 * ((64 - 28 * r) + 28 * e3 * δ 0 + (112 - 4 * r) * (δ 0) ^ 2 + 3 * e3 * (δ 0) ^ 3)) *
                 (4 * ((64 - 28 * r) + 28 * e3 * δ 1 + (112 - 4 * r) * (δ 1) ^ 2 + 3 * e3 * (δ 1) ^ 3)) *
                 (4 * ((64 - 28 * r) + 28 * e3 * δ 2 + (112 - 4 * r) * (δ 2) ^ 2 + 3 * e3 * (δ 2) ^ 3)) *
                 (4 * ((64 - 28 * r) + 28 * e3 * δ 3 + (112 - 4 * r) * (δ 3) ^ 2 + 3 * e3 * (δ 3) ^ 3)) =
                 256 * (((64 - 28 * r) + 28 * e3 * δ 0 + (112 - 4 * r) * (δ 0) ^ 2 + 3 * e3 * (δ 0) ^ 3) *
                        ((64 - 28 * r) + 28 * e3 * δ 1 + (112 - 4 * r) * (δ 1) ^ 2 + 3 * e3 * (δ 1) ^ 3) *
                        (((64 - 28 * r) + 28 * e3 * δ 2 + (112 - 4 * r) * (δ 2) ^ 2 + 3 * e3 * (δ 2) ^ 3) *
                         ((64 - 28 * r) + 28 * e3 * δ 3 + (112 - 4 * r) * (δ 3) ^ 2 + 3 * e3 * (δ 3) ^ 3))) by ring]

lemma prod_sq_add_five {δ : Fin 4 → ℝ}
    (h1 : ∑ j : Fin 4, δ j = 0) (h2 : ∑ j : Fin 4, (δ j) ^ 2 = 4) :
    let e3 := δ 0 * δ 1 * δ 2 + δ 0 * δ 1 * δ 3 + δ 0 * δ 2 * δ 3 + δ 1 * δ 2 * δ 3
    let r := δ 0 * δ 1 * δ 2 * δ 3
    ∏ i : Fin 4, ((δ i) ^ 2 + 5) = (35 + r) ^ 2 + 5 * e3 ^ 2 := by
  intro e3 r
  simp only [Fin.sum_univ_four] at h1 h2
  simp only [Fin.prod_univ_four]
  have he2 : δ 0 * δ 1 + δ 0 * δ 2 + δ 0 * δ 3 + δ 1 * δ 2 + δ 1 * δ 3 + δ 2 * δ 3 = -2 := by
    linear_combination ((δ 0 + δ 1 + δ 2 + δ 3) * h1 - h2) / 2
  set s := δ 0 + δ 1
  set p1 := δ 0 * δ 1
  set p2 := δ 2 * δ 3
  have hs23 : δ 2 + δ 3 = -s := by dsimp [s]; linarith
  have hp2 : p2 = s ^ 2 - 2 - p1 := by
    dsimp [s, p1, p2]; linear_combination he2 - (δ 0 + δ 1) * h1
  have hpair1 : ((δ 0) ^ 2 + 5) * ((δ 1) ^ 2 + 5) = (p1 - 5) ^ 2 + 5 * s ^ 2 := by
    dsimp [s, p1]; ring
  have hpair2 : ((δ 2) ^ 2 + 5) * ((δ 3) ^ 2 + 5) = (p2 - 5) ^ 2 + 5 * s ^ 2 := by
    have : (δ 2 + δ 3) ^ 2 = s ^ 2 := by rw [hs23]; ring
    dsimp [p2]; linear_combination 5 * this
  have he3_eq : e3 = s * (p2 - p1) := by
    dsimp [e3, s, p1, p2]; linear_combination (δ 0 * δ 1) * h1
  have hr_eq : r = p1 * p2 := by dsimp [r, p1, p2]; ring
  rw [mul_assoc, hpair1, hpair2, he3_eq, hr_eq, hp2]
  ring

lemma bounds_from_delta {δ : Fin 4 → ℝ}
    (h1 : ∑ j : Fin 4, δ j = 0) (h2 : ∑ j : Fin 4, (δ j) ^ 2 = 4) :
    let e3 := δ 0 * δ 1 * δ 2 + δ 0 * δ 1 * δ 3 + δ 0 * δ 2 * δ 3 + δ 1 * δ 2 * δ 3
    let u := 1 - δ 0 * δ 1 * δ 2 * δ 3
    0 ≤ u ∧ u ≤ 4 / 3 ∧ 0 ≤ e3 ^ 2 ∧ e3 ^ 2 ≤ 2 * u := by
  intro e3 u
  simp only [Fin.sum_univ_four] at h1 h2
  let a := δ 0 + δ 1
  let b := δ 0 + δ 2
  let c := δ 0 + δ 3
  have hsum_sq : a ^ 2 + b ^ 2 + c ^ 2 = 4 := by
    dsimp [a, b, c]; linear_combination h2 + (2 * δ 0) * h1
  have he3_abc : e3 = a * b * c := by
    dsimp [e3, a, b, c]; linear_combination -((δ 0) ^ 2) * h1
  have hu_abc : 4 * u = a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2 := by
    have hd0 : δ 0 = (a + b + c) / 2 := by dsimp [a, b, c]; linarith
    have hd1 : δ 1 = (a - b - c) / 2 := by dsimp [a, b, c]; linarith
    have hd2 : δ 2 = (-a + b - c) / 2 := by dsimp [a, b, c]; linarith
    have hd3 : δ 3 = (-a - b + c) / 2 := by dsimp [a, b, c]; linarith
    have h_e4 : 16 * (δ 0 * δ 1 * δ 2 * δ 3) =
        a ^ 4 + b ^ 4 + c ^ 4 - 2 * a ^ 2 * b ^ 2 - 2 * a ^ 2 * c ^ 2 - 2 * b ^ 2 * c ^ 2 := by
      rw [hd0, hd1, hd2, hd3]; ring
    have hsq16 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 = 16 := by rw [hsum_sq]; norm_num
    dsimp [u]
    linarith [h_e4, hsq16,
      show 16 * (1 - δ 0 * δ 1 * δ 2 * δ 3) + 16 * (δ 0 * δ 1 * δ 2 * δ 3) = 16 by ring,
      show (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 -
           (a ^ 4 + b ^ 4 + c ^ 4 - 2 * a ^ 2 * b ^ 2 - 2 * a ^ 2 * c ^ 2 - 2 * b ^ 2 * c ^ 2) =
           4 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) by ring]
  have hu0 : 0 ≤ u := by nlinarith [sq_nonneg (a * b), sq_nonneg (a * c), sq_nonneg (b * c)]
  have hu1 : u ≤ 4 / 3 := by
    have hsq : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 + (c ^ 2 - a ^ 2) ^ 2 := by positivity
    have hsq16 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 = 16 := by rw [hsum_sq]; norm_num
    have hid : 16 - 12 * u = ((a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 + (c ^ 2 - a ^ 2) ^ 2) / 2 := by
      linarith [hsq16, hu_abc,
        show (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 3 * (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) =
             ((a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 + (c ^ 2 - a ^ 2) ^ 2) / 2 by ring]
    linarith
  have hq0 : 0 ≤ e3 ^ 2 := sq_nonneg e3
  have hq1 : e3 ^ 2 ≤ 2 * u := by
    have hsq : 0 ≤ a ^ 2 * (b ^ 2 - c ^ 2) ^ 2 + b ^ 2 * (c ^ 2 - a ^ 2) ^ 2 +
        c ^ 2 * (a ^ 2 - b ^ 2) ^ 2 := by positivity
    have hid : 16 * u - 9 * e3 ^ 2 =
        a ^ 2 * (b ^ 2 - c ^ 2) ^ 2 + b ^ 2 * (c ^ 2 - a ^ 2) ^ 2 + c ^ 2 * (a ^ 2 - b ^ 2) ^ 2 := by
      rw [he3_abc]
      have hmul : (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) =
          16 * u := by rw [hsum_sq, ← hu_abc]; ring
      linarith [hmul,
        show (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) -
             9 * (a * b * c) ^ 2 =
             a ^ 2 * (b ^ 2 - c ^ 2) ^ 2 + b ^ 2 * (c ^ 2 - a ^ 2) ^ 2 +
             c ^ 2 * (a ^ 2 - b ^ 2) ^ 2 by ring]
    linarith
  exact ⟨hu0, hu1, hq0, hq1⟩

lemma core_delta_ineq {δ t : Fin 4 → ℝ}
    (h1 : ∑ j : Fin 4, δ j = 0) (h2 : ∑ j : Fin 4, (δ j) ^ 2 = 4)
    (hpos : ∀ i j : Fin 4, 0 < 1 + t i * δ j) :
    ∏ i : Fin 4, ((1 + t i * δ i) * ∏ j : Fin 4, (1 + t i * δ j)) ≤
      (6 / 5 : ℝ) ^ 12 * (4 / 5) ^ 8 := by
  let c : Fin 4 → Fin 4 → ℝ := fun i j => (δ i) ^ 2 + 4 - δ i * δ j
  have hc_pos : ∀ i j : Fin 4, 0 < c i j := by
    intro i j
    dsimp [c]
    by_cases hij : i = j
    · subst hij; ring_nf; norm_num
    · have hle : (δ i) ^ 2 + (δ j) ^ 2 ≤ 4 := by
        have hsub : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ => sq_nonneg (δ k))
        rw [Finset.sum_pair hij, h2] at hsum_le
        exact hsum_le
      nlinarith [sq_nonneg (δ i - δ j)]
  have hrow_amgm : ∀ i : Fin 4,
      5 ^ 5 * (4 * ∏ j : Fin 4, c i j) *
        ((1 + t i * δ i) * ∏ j : Fin 4, (1 + t i * δ j)) ≤
      (4 * ((δ i) ^ 2 + 5)) ^ 5 := by
    intro i
    have hx0 : 0 ≤ c i i * (1 + t i * δ i) := mul_nonneg (hc_pos i i).le (hpos i i).le
    have hxj : ∀ j : Fin 4, 0 ≤ c i j * (1 + t i * δ j) := fun j =>
      mul_nonneg (hc_pos i j).le (hpos i j).le
    have ham := am_gm_five hx0 (hxj 0) (hxj 1) (hxj 2) (hxj 3)
    have hsum_eq :
        c i i * (1 + t i * δ i) +
        c i 0 * (1 + t i * δ 0) + c i 1 * (1 + t i * δ 1) +
        c i 2 * (1 + t i * δ 2) + c i 3 * (1 + t i * δ 3) =
        4 * ((δ i) ^ 2 + 5) := by
      simp only [Fin.sum_univ_four] at h1 h2
      dsimp [c]
      linear_combination ((δ i) ^ 2 * t i + 4 * t i - δ i) * h1 - (δ i * t i) * h2
    have hcii : c i i = 4 := by dsimp [c]; ring
    have hprod_eq :
        c i i * (1 + t i * δ i) *
        (c i 0 * (1 + t i * δ 0)) * (c i 1 * (1 + t i * δ 1)) *
        (c i 2 * (1 + t i * δ 2)) * (c i 3 * (1 + t i * δ 3)) =
        (4 * ∏ j : Fin 4, c i j) * ((1 + t i * δ i) * ∏ j : Fin 4, (1 + t i * δ j)) := by
      simp only [Fin.prod_univ_four, hcii]; ring
    rw [hsum_eq, hprod_eq] at ham
    linarith
  have hprod_amgm :
      ∏ i : Fin 4, (5 ^ 5 * (4 * ∏ j : Fin 4, c i j) *
        ((1 + t i * δ i) * ∏ j : Fin 4, (1 + t i * δ j))) ≤
      ∏ i : Fin 4, (4 * ((δ i) ^ 2 + 5)) ^ 5 := by
    have hprod_fin4_le : ∀ {f g : Fin 4 → ℝ}, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) →
        ∏ i : Fin 4, f i ≤ ∏ i : Fin 4, g i := by
      intro f g hf hfg
      have hg : ∀ i, 0 ≤ g i := fun i => (hf i).trans (hfg i)
      simp only [Fin.prod_univ_four]
      exact mul_le_mul
        (mul_le_mul
          (mul_le_mul (hfg 0) (hfg 1) (hf 1) (hg 0))
          (hfg 2) (hf 2) (mul_nonneg (hg 0) (hg 1)))
        (hfg 3) (hf 3) (mul_nonneg (mul_nonneg (hg 0) (hg 1)) (hg 2))
    refine hprod_fin4_le (fun i => ?_) hrow_amgm
    have h1' : 0 ≤ ∏ j : Fin 4, c i j := Finset.prod_nonneg (fun j _ => (hc_pos i j).le)
    have h2' : 0 ≤ ∏ j : Fin 4, (1 + t i * δ j) := Finset.prod_nonneg (fun j _ => (hpos i j).le)
    have h3' : 0 ≤ 1 + t i * δ i := (hpos i i).le
    positivity
  have hLHS_simp :
      ∏ i : Fin 4, (5 ^ 5 * (4 * ∏ j : Fin 4, c i j) *
        ((1 + t i * δ i) * ∏ j : Fin 4, (1 + t i * δ j))) =
      5 ^ 20 * 4 ^ 4 * (∏ i : Fin 4, ∏ j : Fin 4, c i j) *
        (∏ i : Fin 4, ((1 + t i * δ i) * ∏ j : Fin 4, (1 + t i * δ j))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hRHS_simp :
      ∏ i : Fin 4, (4 * ((δ i) ^ 2 + 5)) ^ 5 =
      4 ^ 20 * (∏ i : Fin 4, ((δ i) ^ 2 + 5)) ^ 5 := by
    rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, mul_pow]
    ring
  rw [hLHS_simp, hRHS_simp] at hprod_amgm
  set e3 := δ 0 * δ 1 * δ 2 + δ 0 * δ 1 * δ 3 + δ 0 * δ 2 * δ 3 + δ 1 * δ 2 * δ 3
  set r := δ 0 * δ 1 * δ 2 * δ 3
  set u := 1 - r
  have h_res : ∏ i : Fin 4, ∏ j : Fin 4, c i j = 256 * resRed (e3 ^ 2) r :=
    prod_c_eq_resRed h1 h2
  have h_five : ∏ i : Fin 4, ((δ i) ^ 2 + 5) = (36 - u) ^ 2 + 5 * e3 ^ 2 := by
    have h := prod_sq_add_five h1 h2
    dsimp only at h
    rw [h]; dsimp [u]; ring
  have ⟨hu0, hu1, hq0, hq1⟩ := bounds_from_delta h1 h2
  have hpoly : ((36 - u) ^ 2 + 5 * e3 ^ 2) ^ 5 ≤ 8503056 * resRed (e3 ^ 2) r := by
    have := poly_ineq_qu hu0 hu1 hq0 hq1
    rwa [show 1 - u = r by dsimp [u]; ring] at this
  have hC_pos : 0 < ∏ i : Fin 4, ∏ j : Fin 4, c i j :=
    Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => hc_pos i j))
  have hconst_eq :
      (4 : ℝ) ^ 20 * 8503056 = 5 ^ 20 * 4 ^ 4 * 256 * ((6 / 5 : ℝ) ^ 12 * (4 / 5) ^ 8) := by
    norm_num
  have h_step :
      5 ^ 20 * 4 ^ 4 * (∏ i : Fin 4, ∏ j : Fin 4, c i j) *
        (∏ i : Fin 4, ((1 + t i * δ i) * ∏ j : Fin 4, (1 + t i * δ j))) ≤
      5 ^ 20 * 4 ^ 4 * (∏ i : Fin 4, ∏ j : Fin 4, c i j) *
        ((6 / 5 : ℝ) ^ 12 * (4 / 5) ^ 8) := by
    calc 5 ^ 20 * 4 ^ 4 * (∏ i : Fin 4, ∏ j : Fin 4, c i j) *
           (∏ i : Fin 4, ((1 + t i * δ i) * ∏ j : Fin 4, (1 + t i * δ j)))
        ≤ 4 ^ 20 * (∏ i : Fin 4, ((δ i) ^ 2 + 5)) ^ 5 := hprod_amgm
      _ = 4 ^ 20 * ((36 - u) ^ 2 + 5 * e3 ^ 2) ^ 5 := by rw [h_five]
      _ ≤ 4 ^ 20 * (8503056 * resRed (e3 ^ 2) r) :=
          mul_le_mul_of_nonneg_left hpoly (by norm_num)
      _ = ((4 : ℝ) ^ 20 * 8503056) * resRed (e3 ^ 2) r := by ring
      _ = (5 ^ 20 * 4 ^ 4 * 256 * ((6 / 5 : ℝ) ^ 12 * (4 / 5) ^ 8)) * resRed (e3 ^ 2) r := by
          rw [hconst_eq]
      _ = 5 ^ 20 * 4 ^ 4 * (256 * resRed (e3 ^ 2) r) * ((6 / 5 : ℝ) ^ 12 * (4 / 5) ^ 8) := by ring
      _ = 5 ^ 20 * 4 ^ 4 * (∏ i : Fin 4, ∏ j : Fin 4, c i j) * ((6 / 5 : ℝ) ^ 12 * (4 / 5) ^ 8) := by
          rw [← h_res]
  exact le_of_mul_le_mul_left h_step (by positivity)

/-! ## Part C: From nonnegative factorization to the likelihood bound -/

/-- Helper rewriting the product over `i ≠ j` together with diagonal squares as a row-wise product. -/
lemma prod_diag_offdiag_eq (f : Fin 4 → Fin 4 → ℝ) :
    (∏ i : Fin 4, f i i) ^ 2 *
    (∏ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2), f p.1 p.2) =
    ∏ i : Fin 4, (f i i * ∏ j : Fin 4, f i j) := by
  calc (∏ i : Fin 4, f i i) ^ 2 *
         (∏ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2), f p.1 p.2)
      = (∏ i : Fin 4, f i i) * ((∏ i : Fin 4, f i i) *
         ∏ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2), f p.1 p.2) := by
          ring
    _ = (∏ i : Fin 4, f i i) * (∏ i : Fin 4, ∏ j : Fin 4, f i j) := by rw [prod_diag_mul_offdiag f]
    _ = ∏ i : Fin 4, (f i i * ∏ j : Fin 4, f i j) := by rw [Finset.prod_mul_distrib]

/-- Square-root reduction of `likelihood P ≤ likelihood P_hat`. -/
lemma likelihood_le_of_half_bound (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hpos : ∀ i j : Fin 4, 0 < P i j)
    (hhalf :
      (∏ i : Fin 4, (P i i * ∏ j : Fin 4, P i j)) ≤
        ((3 : ℝ) ^ 12 * 2 ^ 8 / 40 ^ 20) * (∑ i : Fin 4, ∑ j : Fin 4, P i j) ^ 20) :
    likelihood P ≤ likelihood P_hat := by
  rw [likelihood_P_hat]
  unfold likelihood
  set S := ∑ i : Fin 4, ∑ j : Fin 4, P i j
  have hS : 0 < S := Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => hpos i j) Finset.univ_nonempty) Finset.univ_nonempty
  have hnum_eq :
      (∏ i : Fin 4, P i i) ^ 4 *
      (∏ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2), P p.1 p.2) ^ 2 =
      (∏ i : Fin 4, (P i i * ∏ j : Fin 4, P i j)) ^ 2 := by
    rw [← prod_diag_offdiag_eq P]; ring
  rw [hnum_eq, zpow_neg]
  have hnonneg : 0 ≤ ∏ i : Fin 4, (P i i * ∏ j : Fin 4, P i j) :=
    Finset.prod_nonneg (fun i _ => mul_nonneg (hpos i i).le
      (Finset.prod_nonneg (fun j _ => (hpos i j).le)))
  have hsq :
      (∏ i : Fin 4, (P i i * ∏ j : Fin 4, P i j)) ^ 2 ≤
        (((3 : ℝ) ^ 12 * 2 ^ 8 / 40 ^ 20) * S ^ 20) ^ 2 :=
    pow_le_pow_left₀ hnonneg hhalf 2
  have hS40 : 0 < S ^ 40 := pow_pos hS 40
  calc (∏ i : Fin 4, (P i i * ∏ j : Fin 4, P i j)) ^ 2 * (S ^ (40 : ℤ))⁻¹
      = (∏ i : Fin 4, (P i i * ∏ j : Fin 4, P i j)) ^ 2 * (S ^ 40)⁻¹ := by norm_cast
    _ ≤ (((3 : ℝ) ^ 12 * 2 ^ 8 / 40 ^ 20) * S ^ 20) ^ 2 * (S ^ 40)⁻¹ :=
        mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hS40.le)
    _ = ((3 : ℝ) ^ 24 * 2 ^ 16 / 40 ^ 40) * (S ^ 40 * (S ^ 40)⁻¹) := by ring
    _ = (3 : ℝ) ^ 24 * 2 ^ 16 / 40 ^ 40 := by rw [mul_inv_cancel₀ hS40.ne', mul_one]

/-- Rank-1 case: `P i j = a i * c j` with `a i > 0`, `c j > 0`. -/
lemma rank_one_ineq (P : Matrix (Fin 4) (Fin 4) ℝ)
    (a c : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) (hc : ∀ j, 0 < c j)
    (hP : ∀ i j, P i j = a i * c j) :
    likelihood P ≤ likelihood P_hat := by
  have hpos : ∀ i j, 0 < P i j := fun i j => by rw [hP]; exact mul_pos (ha i) (hc j)
  apply likelihood_le_of_half_bound P hpos
  have hprod :
      ∏ i : Fin 4, (P i i * ∏ j : Fin 4, P i j) =
        (∏ i : Fin 4, a i) ^ 5 * (∏ j : Fin 4, c j) ^ 5 := by
    simp only [hP, Fin.prod_univ_four]; ring
  have hsum :
      ∑ i : Fin 4, ∑ j : Fin 4, P i j = (∑ i : Fin 4, a i) * (∑ j : Fin 4, c j) := by
    simp only [hP, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hprod, hsum]
  have hpa : 0 ≤ ∏ i : Fin 4, a i := Finset.prod_nonneg (fun i _ => (ha i).le)
  have hpc : 0 ≤ ∏ j : Fin 4, c j := Finset.prod_nonneg (fun j _ => (hc j).le)
  have hsa : 0 ≤ ∑ i : Fin 4, a i := Finset.sum_nonneg (fun i _ => (ha i).le)
  have hsc : 0 ≤ ∑ j : Fin 4, c j := Finset.sum_nonneg (fun j _ => (hc j).le)
  have ham_a : 256 * (∏ i : Fin 4, a i) ≤ (∑ i : Fin 4, a i) ^ 4 := by
    simp only [Fin.prod_univ_four, Fin.sum_univ_four]
    exact am_gm_four (ha 0).le (ha 1).le (ha 2).le (ha 3).le
  have ham_c : 256 * (∏ j : Fin 4, c j) ≤ (∑ j : Fin 4, c j) ^ 4 := by
    simp only [Fin.prod_univ_four, Fin.sum_univ_four]
    exact am_gm_four (hc 0).le (hc 1).le (hc 2).le (hc 3).le
  have ha5 : 256 ^ 5 * (∏ i : Fin 4, a i) ^ 5 ≤ (∑ i : Fin 4, a i) ^ 20 := by
    have := pow_le_pow_left₀ (by positivity) ham_a 5
    linarith [show (256 * ∏ i : Fin 4, a i) ^ 5 = 256 ^ 5 * (∏ i : Fin 4, a i) ^ 5 by ring,
              show ((∑ i : Fin 4, a i) ^ 4) ^ 5 = (∑ i : Fin 4, a i) ^ 20 by ring]
  have hc5 : 256 ^ 5 * (∏ j : Fin 4, c j) ^ 5 ≤ (∑ j : Fin 4, c j) ^ 20 := by
    have := pow_le_pow_left₀ (by positivity) ham_c 5
    linarith [show (256 * ∏ j : Fin 4, c j) ^ 5 = 256 ^ 5 * (∏ j : Fin 4, c j) ^ 5 by ring,
              show ((∑ j : Fin 4, c j) ^ 4) ^ 5 = (∑ j : Fin 4, c j) ^ 20 by ring]
  have hmul := mul_le_mul ha5 hc5 (by positivity) (by positivity)
  have hconst : (1 : ℝ) / (256 ^ 5 * 256 ^ 5) ≤ (3 : ℝ) ^ 12 * 2 ^ 8 / 40 ^ 20 := by norm_num
  have hSnonneg : 0 ≤ ((∑ i : Fin 4, a i) * (∑ j : Fin 4, c j)) ^ 20 := by positivity
  calc (∏ i : Fin 4, a i) ^ 5 * (∏ j : Fin 4, c j) ^ 5
      ≤ ((1 : ℝ) / (256 ^ 5 * 256 ^ 5)) * ((∑ i : Fin 4, a i) * (∑ j : Fin 4, c j)) ^ 20 := by
        have hpow : ((∑ i : Fin 4, a i) * (∑ j : Fin 4, c j)) ^ 20 =
            (∑ i : Fin 4, a i) ^ 20 * (∑ j : Fin 4, c j) ^ 20 := mul_pow _ _ 20
        have h1 : (256 ^ 5 * 256 ^ 5 : ℝ) * ((∏ i : Fin 4, a i) ^ 5 * (∏ j : Fin 4, c j) ^ 5) ≤
            ((∑ i : Fin 4, a i) * (∑ j : Fin 4, c j)) ^ 20 := by
          rw [hpow]; linarith [show 256 ^ 5 * (∏ i : Fin 4, a i) ^ 5 * (256 ^ 5 * (∏ j : Fin 4, c j) ^ 5) =
            (256 ^ 5 * 256 ^ 5 : ℝ) * ((∏ i : Fin 4, a i) ^ 5 * (∏ j : Fin 4, c j) ^ 5) by ring]
        linarith
    _ ≤ ((3 : ℝ) ^ 12 * 2 ^ 8 / 40 ^ 20) * ((∑ i : Fin 4, a i) * (∑ j : Fin 4, c j)) ^ 20 :=
        mul_le_mul_of_nonneg_right hconst hSnonneg

/-- Rank-2 nonnegative factorization case: `P i j = a i * c j + b i * d j` with
`a i > 0`, `b i > 0`, `c j ≥ 0`, `d j ≥ 0`, `c j + d j > 0`. -/
lemma factorized_ineq (P : Matrix (Fin 4) (Fin 4) ℝ)
    (a b c d : Fin 4 → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (hcd : ∀ j, 0 < c j + d j)
    (hP : ∀ i j, P i j = a i * c j + b i * d j) :
    likelihood P ≤ likelihood P_hat := by
  have hpos : ∀ i j, 0 < P i j := by
    intro i j; rw [hP]
    have hmin : 0 < min (a i) (b i) := lt_min (ha i) (hb i)
    nlinarith [min_le_left (a i) (b i), min_le_right (a i) (b i), hc j, hd j, hcd j]
  apply likelihood_le_of_half_bound P hpos
  set A := ∑ i : Fin 4, a i
  set B := ∑ i : Fin 4, b i
  have hA : 0 < A := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have hB : 0 < B := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  let a' : Fin 4 → ℝ := fun i => a i / A
  let b' : Fin 4 → ℝ := fun i => b i / B
  let c' : Fin 4 → ℝ := fun j => A * c j
  let d' : Fin 4 → ℝ := fun j => B * d j
  have ha' : ∀ i, 0 < a' i := fun i => div_pos (ha i) hA
  have hb' : ∀ i, 0 < b' i := fun i => div_pos (hb i) hB
  have hc' : ∀ j, 0 ≤ c' j := fun j => mul_nonneg hA.le (hc j)
  have hd' : ∀ j, 0 ≤ d' j := fun j => mul_nonneg hB.le (hd j)
  have hcd' : ∀ j, 0 < c' j + d' j := by
    intro j; dsimp [c', d']
    have hmin : 0 < min A B := lt_min hA hB
    nlinarith [min_le_left A B, min_le_right A B, hc j, hd j, hcd j]
  have hsum_a' : ∑ i : Fin 4, a' i = 1 := by
    dsimp [a']; rw [← Finset.sum_div, div_self hA.ne']
  have hsum_b' : ∑ i : Fin 4, b' i = 1 := by
    dsimp [b']; rw [← Finset.sum_div, div_self hB.ne']
  set S := ∑ j : Fin 4, (c' j + d' j)
  have hS : 0 < S := Finset.sum_pos (fun j _ => hcd' j) Finset.univ_nonempty
  have hsum_P : ∑ i : Fin 4, ∑ j : Fin 4, P i j = S := by
    have hP' : ∀ i j, P i j = a' i * c' j + b' i * d' j := by
      intro i j; rw [hP]; dsimp [a', b', c', d']; field_simp
    calc ∑ i : Fin 4, ∑ j : Fin 4, P i j
        = ∑ i : Fin 4, ∑ j : Fin 4, (a' i * c' j + b' i * d' j) := by simp only [hP']
      _ = (∑ i : Fin 4, a' i) * (∑ j : Fin 4, c' j) +
          (∑ i : Fin 4, b' i) * (∑ j : Fin 4, d' j) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = ∑ j : Fin 4, c' j + ∑ j : Fin 4, d' j := by rw [hsum_a', hsum_b', one_mul, one_mul]
      _ = S := by rw [← Finset.sum_add_distrib]
  -- Define balanced (r, s, u, v) coordinates
  let r : Fin 4 → ℝ := fun i => (a' i + b' i) / 2
  let u : Fin 4 → ℝ := fun i => (a' i - b' i) / (a' i + b' i)
  let s : Fin 4 → ℝ := fun j => (c' j + d' j) / S
  let v : Fin 4 → ℝ := fun j => (c' j - d' j) / (c' j + d' j)
  have hr : ∀ i, 0 < r i := fun i => by dsimp [r]; linarith [ha' i, hb' i]
  have hs : ∀ j, 0 < s j := fun j => div_pos (hcd' j) hS
  have hsum_r : ∑ i : Fin 4, r i = 1 := by
    dsimp [r]; rw [← Finset.sum_div, Finset.sum_add_distrib, hsum_a', hsum_b']; norm_num
  have hsum_ru : ∑ i : Fin 4, r i * u i = 0 := by
    have hru : ∀ i, r i * u i = (a' i - b' i) / 2 := by
      intro i; dsimp [r, u]
      have hab : a' i + b' i ≠ 0 := by linarith [ha' i, hb' i]
      field_simp
    simp only [hru, ← Finset.sum_div, Finset.sum_sub_distrib, hsum_a', hsum_b']
    norm_num
  have hsum_s : ∑ j : Fin 4, s j = 1 := by
    dsimp [s]; rw [← Finset.sum_div, div_self hS.ne']
  have hu_lt : ∀ i, |u i| < 1 := by
    intro i; dsimp [u]
    rw [abs_lt]
    have hab : 0 < a' i + b' i := by linarith [ha' i, hb' i]
    constructor <;> [rw [lt_div_iff₀ hab]; rw [div_lt_iff₀ hab]] <;> linarith [ha' i, hb' i]
  have hv_le : ∀ j, |v j| ≤ 1 := by
    intro j; dsimp [v]
    rw [abs_le]
    have hcdj := hcd' j
    constructor <;> [rw [le_div_iff₀ hcdj]; rw [div_le_iff₀ hcdj]] <;> linarith [hc' j, hd' j]
  have hP_uv : ∀ i j, P i j = S * r i * s j * (1 + u i * v j) := by
    intro i j
    have hP' : P i j = a' i * c' j + b' i * d' j := by
      rw [hP]; dsimp [a', b', c', d']
      have hAne := hA.ne'
      have hBne := hB.ne'
      field_simp
    rw [hP']
    dsimp only [r, s, u, v]
    have hab : a' i + b' i ≠ 0 := by linarith [ha' i, hb' i]
    have hcdj : c' j + d' j ≠ 0 := (hcd' j).ne'
    have hSne := hS.ne'
    field_simp [hab, hcdj, hSne]
    ring
  have huv_pos : ∀ i j, 0 < 1 + u i * v j := by
    intro i j
    have h1 := abs_mul (u i) (v j)
    have h2 : |u i| * |v j| < 1 := by
      calc |u i| * |v j| ≤ |u i| * 1 := mul_le_mul_of_nonneg_left (hv_le j) (abs_nonneg _)
        _ < 1 := by linarith [hu_lt i]
    linarith [neg_abs_le (u i * v j)]
  -- Define v_bar and check 1 + v_bar * u i > 0
  set vbar := (∑ j : Fin 4, v j) / 4
  have hvbar_le : |vbar| ≤ 1 := by
    have h1 : ∀ j : Fin 4, -1 ≤ v j ∧ v j ≤ 1 := fun j => abs_le.mp (hv_le j)
    rw [abs_le]; dsimp [vbar]; simp only [Fin.sum_univ_four]
    constructor <;> linarith [(h1 0).1, (h1 0).2, (h1 1).1, (h1 1).2,
                              (h1 2).1, (h1 2).2, (h1 3).1, (h1 3).2]
  have hvbu_pos : ∀ i, 0 < 1 + vbar * u i := by
    intro i
    have h2 : |vbar| * |u i| < 1 := by
      calc |vbar| * |u i| ≤ 1 * |u i| := mul_le_mul_of_nonneg_right hvbar_le (abs_nonneg _)
        _ < 1 := by linarith [hu_lt i]
    have := abs_mul vbar (u i)
    linarith [neg_abs_le (vbar * u i)]
  -- AM-GM on s_j
  have hs_amgm : (∏ j : Fin 4, s j) ^ 5 ≤ (1 / 4 ^ 20 : ℝ) := by
    have h4 := am_gm_four (hs 0).le (hs 1).le (hs 2).le (hs 3).le
    have hsum_s4 : s 0 + s 1 + s 2 + s 3 = 1 := by simpa [Fin.sum_univ_four] using hsum_s
    rw [hsum_s4] at h4
    have hprod_le : ∏ j : Fin 4, s j ≤ 1 / 256 := by
      simp only [Fin.prod_univ_four]; linarith
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg (fun j _ => (hs j).le)) hprod_le 5
    norm_num at hpow ⊢; exact hpow
  -- AM-GM on r_i * (1 + vbar * u_i)
  have hru_amgm : (∏ i : Fin 4, (r i * (1 + vbar * u i))) ^ 5 ≤ (1 / 4 ^ 20 : ℝ) := by
    have hsum_r1 : ∑ i : Fin 4, r i * (1 + vbar * u i) = 1 := by
      have : ∀ i, r i * (1 + vbar * u i) = r i + vbar * (r i * u i) := fun i => by ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_r, hsum_ru]
      ring
    have h4 := am_gm_four
      (mul_pos (hr 0) (hvbu_pos 0)).le (mul_pos (hr 1) (hvbu_pos 1)).le
      (mul_pos (hr 2) (hvbu_pos 2)).le (mul_pos (hr 3) (hvbu_pos 3)).le
    have hsum4 :
        r 0 * (1 + vbar * u 0) + r 1 * (1 + vbar * u 1) +
        r 2 * (1 + vbar * u 2) + r 3 * (1 + vbar * u 3) = 1 := by
      simpa [Fin.sum_univ_four] using hsum_r1
    rw [hsum4] at h4
    have hprod_le : ∏ i : Fin 4, (r i * (1 + vbar * u i)) ≤ 1 / 256 := by
      simp only [Fin.prod_univ_four]; linarith
    have hpow := pow_le_pow_left₀
      (Finset.prod_nonneg (fun i _ => (mul_pos (hr i) (hvbu_pos i)).le)) hprod_le 5
    norm_num at hpow ⊢; exact hpow
  -- Bound the ratio Φ_norm = ∏_i ((1 + t0_i * δ0_i) * ∏_j (1 + t0_i * δ0_j))
  let δ0 : Fin 4 → ℝ := fun j => v j - vbar
  let t0 : Fin 4 → ℝ := fun i => u i / (1 + vbar * u i)
  have hδ0_sum : ∑ j : Fin 4, δ0 j = 0 := by
    dsimp [δ0, vbar]; simp only [Fin.sum_univ_four]; ring
  have hratio_eq : ∀ i j, (1 + u i * v j) / (1 + vbar * u i) = 1 + t0 i * δ0 j := by
    intro i j
    have hne := (hvbu_pos i).ne'
    have h : (1 + t0 i * δ0 j) * (1 + vbar * u i) = 1 + u i * v j := by
      dsimp only [t0, δ0]
      rw [add_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hne]
      ring
    exact (div_eq_iff hne).mpr h.symm
  have hratio_pos : ∀ i j, 0 < 1 + t0 i * δ0 j := by
    intro i j; rw [← hratio_eq]; exact div_pos (huv_pos i j) (hvbu_pos i)
  have hPhi_le :
      ∏ i : Fin 4, ((1 + t0 i * δ0 i) * ∏ j : Fin 4, (1 + t0 i * δ0 j)) ≤
        (6 / 5 : ℝ) ^ 12 * (4 / 5) ^ 8 := by
    set S2 := ∑ j : Fin 4, (δ0 j) ^ 2
    have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    rcases hS2_nn.eq_or_lt with hS2_0 | hS2_pos
    · have hδ0_zero : ∀ j : Fin 4, δ0 j = 0 := by
        intro j
        have hsq : (δ0 j) ^ 2 = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (δ0 k))).mp hS2_0.symm
          exact this j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hsq
      simp only [hδ0_zero, mul_zero, add_zero, Finset.prod_const_one, mul_one]
      norm_num
    · set κ := 2 / Real.sqrt S2
      have hκ : 0 < κ := div_pos (by norm_num) (Real.sqrt_pos.mpr hS2_pos)
      let δ : Fin 4 → ℝ := fun j => κ * δ0 j
      let t : Fin 4 → ℝ := fun i => t0 i / κ
      have hδ1 : ∑ j : Fin 4, δ j = 0 := by
        dsimp only [δ]; rw [← Finset.mul_sum, hδ0_sum, mul_zero]
      have hδ2 : ∑ j : Fin 4, (δ j) ^ 2 = 4 := by
        dsimp only [δ]
        have : ∀ j, (κ * δ0 j) ^ 2 = κ ^ 2 * (δ0 j) ^ 2 := fun j => mul_pow κ (δ0 j) 2
        simp only [this, ← Finset.mul_sum]
        change κ ^ 2 * S2 = 4
        dsimp only [κ]
        rw [div_pow, Real.sq_sqrt hS2_pos.le]
        have hne := hS2_pos.ne'
        field_simp [hne]; norm_num
      have htδ : ∀ i j, t i * δ j = t0 i * δ0 j := by
        intro i j; dsimp only [t, δ]; field_simp [hκ.ne']
      have hpos' : ∀ i j, 0 < 1 + t i * δ j := by
        intro i j; rw [htδ]; exact hratio_pos i j
      have hcore := core_delta_ineq hδ1 hδ2 hpos'
      simpa only [htδ] using hcore
  -- Assemble the full product identity and conclude
  have hfull_eq :
      ∏ i : Fin 4, (P i i * ∏ j : Fin 4, P i j) =
        S ^ 20 *
        ((∏ i : Fin 4, (r i * (1 + vbar * u i))) ^ 5) *
        ((∏ j : Fin 4, s j) ^ 5) *
        (∏ i : Fin 4, ((1 + t0 i * δ0 i) * ∏ j : Fin 4, (1 + t0 i * δ0 j))) := by
    have h1uv : ∀ i j, 1 + u i * v j = (1 + vbar * u i) * (1 + t0 i * δ0 j) := by
      intro i j
      rw [← hratio_eq i j]
      exact (mul_div_cancel₀ _ (hvbu_pos i).ne').symm
    have hP_split : ∀ i j, P i j = S * (r i * (1 + vbar * u i)) * s j * (1 + t0 i * δ0 j) := by
      intro i j; rw [hP_uv i j, h1uv i j]; ring
    have hrow : ∀ i : Fin 4,
        P i i * ∏ j : Fin 4, P i j =
          S ^ 5 * (r i * (1 + vbar * u i)) ^ 5 * (s i * ∏ j : Fin 4, s j) *
            ((1 + t0 i * δ0 i) * ∏ j : Fin 4, (1 + t0 i * δ0 j)) := by
      intro i
      have hprod_j : ∏ j : Fin 4, P i j =
          S ^ 4 * (r i * (1 + vbar * u i)) ^ 4 * (∏ j : Fin 4, s j) *
            (∏ j : Fin 4, (1 + t0 i * δ0 j)) := by
        simp only [hP_split, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        ring
      rw [hprod_j, hP_split i i]
      ring
    simp only [hrow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow]
    ring
  rw [hfull_eq, hsum_P]
  have h1 : 0 ≤ (∏ i : Fin 4, (r i * (1 + vbar * u i))) ^ 5 :=
    pow_nonneg (Finset.prod_nonneg (fun i _ => (mul_pos (hr i) (hvbu_pos i)).le)) 5
  have h2 : 0 ≤ (∏ j : Fin 4, s j) ^ 5 :=
    pow_nonneg (Finset.prod_nonneg (fun j _ => (hs j).le)) 5
  have h3 : 0 ≤ ∏ i : Fin 4, ((1 + t0 i * δ0 i) * ∏ j : Fin 4, (1 + t0 i * δ0 j)) :=
    Finset.prod_nonneg (fun i _ => mul_nonneg (hratio_pos i i).le
      (Finset.prod_nonneg (fun j _ => (hratio_pos i j).le)))
  calc S ^ 20 * (∏ i : Fin 4, (r i * (1 + vbar * u i))) ^ 5 * (∏ j : Fin 4, s j) ^ 5 *
         (∏ i : Fin 4, ((1 + t0 i * δ0 i) * ∏ j : Fin 4, (1 + t0 i * δ0 j)))
      ≤ S ^ 20 * (1 / 4 ^ 20 : ℝ) * (1 / 4 ^ 20 : ℝ) * ((6 / 5 : ℝ) ^ 12 * (4 / 5) ^ 8) := by
        gcongr
    _ = ((3 : ℝ) ^ 12 * 2 ^ 8 / 40 ^ 20) * S ^ 20 := by ring

/-! ## Part D: Nonnegative rank-2 factorization for positive matrices of rank ≤ 2 -/

lemma rank_le_two_factorization (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hpos : ∀ i j : Fin 4, 0 < P i j) (hrank : P.rank ≤ 2) :
    (∃ a c : Fin 4 → ℝ, (∀ i, 0 < a i) ∧ (∀ j, 0 < c j) ∧ ∀ i j, P i j = a i * c j) ∨
    (∃ a b c d : Fin 4 → ℝ,
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (∀ j, 0 ≤ c j) ∧ (∀ j, 0 ≤ d j) ∧ (∀ j, 0 < c j + d j) ∧
      ∀ i j, P i j = a i * c j + b i * d j) := by
  by_cases hall : ∀ i j : Fin 4, P i j = (P i 0 / P 0 0) * P 0 j
  · left
    refine ⟨fun i => P i 0 / P 0 0, fun j => P 0 j,
      fun i => div_pos (hpos i 0) (hpos 0 0), fun j => hpos 0 j, hall⟩
  · right
    push Not at hall
    rcases hall with ⟨r0, j_ne, hj_ne⟩
    -- Ratios q j = P r0 j / P 0 j are not all equal
    let q : Fin 4 → ℝ := fun j => P r0 j / P 0 j
    have hq_not_const : ∃ j1 j2 : Fin 4, q j1 < q j2 := by
      have hneq : q j_ne ≠ q 0 := by
        dsimp [q]
        intro heq
        apply hj_ne
        have h00 := (hpos 0 0).ne'
        have h0j := (hpos 0 j_ne).ne'
        rw [div_eq_div_iff h0j h00] at heq
        field_simp
        linarith
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · exact ⟨j_ne, 0, hlt⟩
      · exact ⟨0, j_ne, hgt⟩
    -- Pick j_min minimizing q and j_max maximizing q on Fin 4
    obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
    obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
    have hq_lt : q j_min < q j_max := by
      rcases hq_not_const with ⟨j1, j2, hlt⟩
      calc q j_min ≤ q j1 := hj_min j1 (Finset.mem_univ j1)
        _ < q j2 := hlt
        _ ≤ q j_max := hj_max j2 (Finset.mem_univ j2)
    -- Rows 0 and r0 are linearly independent
    have hli : LinearIndependent ℝ ![P 0, P r0] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmin_eq := congr_fun hg j_min
      have hmax_eq := congr_fun hg j_max
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hmin_eq hmax_eq
      have hPr0_min : P r0 j_min = q j_min * P 0 j_min := by
        dsimp [q]; field_simp [(hpos 0 j_min).ne']
      have hPr0_max : P r0 j_max = q j_max * P 0 j_max := by
        dsimp [q]; field_simp [(hpos 0 j_max).ne']
      rw [hPr0_min] at hmin_eq
      rw [hPr0_max] at hmax_eq
      have h1 : g 0 + g 1 * q j_min = 0 := by
        have : (g 0 + g 1 * q j_min) * P 0 j_min = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right (hpos 0 j_min).ne'
      have h2 : g 0 + g 1 * q j_max = 0 := by
        have : (g 0 + g 1 * q j_max) * P 0 j_max = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right (hpos 0 j_max).ne'
      have hg1 : g 1 = 0 := by
        have : g 1 * (q j_max - q j_min) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right (sub_pos.mpr hq_lt).ne'
      have hg0 : g 0 = 0 := by rw [hg1, zero_mul, add_zero] at h1; exact h1
      intro k
      fin_cases k
      · exact hg0
      · exact hg1
    -- Every row P i lies in the range of Pᵀ.mulVecLin, which has finrank ≤ 2
    have hrow_mem : ∀ i : Fin 4, P i ∈ LinearMap.range Pᵀ.mulVecLin := by
      intro i
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      simp
    have hspan_le : Submodule.span ℝ (Set.range ![P 0, P r0]) ≤ LinearMap.range Pᵀ.mulVecLin := by
      rw [Submodule.span_le]
      rintro w ⟨k, rfl⟩
      fin_cases k
      · exact hrow_mem 0
      · exact hrow_mem r0
    have hfinrank_span : Module.finrank ℝ (Submodule.span ℝ (Set.range ![P 0, P r0])) = 2 := by
      rw [finrank_span_eq_card hli]; simp
    have hfinrank_range : Module.finrank ℝ (LinearMap.range Pᵀ.mulVecLin) ≤ 2 := by
      have htr : Pᵀ.rank = P.rank := Matrix.rank_transpose P
      rw [Matrix.rank] at htr
      linarith
    have hspan_eq : Submodule.span ℝ (Set.range ![P 0, P r0]) = LinearMap.range Pᵀ.mulVecLin :=
      Submodule.eq_of_le_of_finrank_le hspan_le (by omega)
    -- Express every row P i as α_i • P 0 + β_i • P r0
    have hrow_comb : ∀ i : Fin 4, ∃ α β : ℝ, ∀ j : Fin 4, P i j = α * P 0 j + β * P r0 j := by
      intro i
      have hmem : P i ∈ Submodule.span ℝ (Set.range ![P 0, P r0]) := hspan_eq ▸ hrow_mem i
      have hset : Set.range ![P 0, P r0] = {P 0, P r0} := by
        ext w; simp [or_comm]
      rw [hset, Submodule.mem_span_pair] at hmem
      rcases hmem with ⟨α, β, hcomb⟩
      exact ⟨α, β, fun j => by simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (congr_fun hcomb j).symm⟩
    choose α β hαβ using hrow_comb
    -- Construct extremal nonnegative basis c, d
    let c : Fin 4 → ℝ := fun j => q j_max * P 0 j - P r0 j
    let d : Fin 4 → ℝ := fun j => P r0 j - q j_min * P 0 j
    have hc_eq : ∀ j, c j = (q j_max - q j) * P 0 j := by
      intro j; dsimp [c, q]; field_simp [(hpos 0 j).ne']
    have hd_eq : ∀ j, d j = (q j - q j_min) * P 0 j := by
      intro j; dsimp [d, q]; field_simp [(hpos 0 j).ne']
    have hc_nn : ∀ j, 0 ≤ c j := fun j => by
      rw [hc_eq]; exact mul_nonneg (sub_nonneg.mpr (hj_max j (Finset.mem_univ j))) (hpos 0 j).le
    have hd_nn : ∀ j, 0 ≤ d j := fun j => by
      rw [hd_eq]; exact mul_nonneg (sub_nonneg.mpr (hj_min j (Finset.mem_univ j))) (hpos 0 j).le
    have hcd_pos : ∀ j, 0 < c j + d j := by
      intro j
      have : c j + d j = (q j_max - q j_min) * P 0 j := by dsimp [c, d]; ring
      rw [this]; exact mul_pos (sub_pos.mpr hq_lt) (hpos 0 j)
    let Δ := q j_max - q j_min
    have hΔ : 0 < Δ := sub_pos.mpr hq_lt
    let a : Fin 4 → ℝ := fun i => (α i + β i * q j_min) / Δ
    let b : Fin 4 → ℝ := fun i => (α i + β i * q j_max) / Δ
    have hfact : ∀ i j, P i j = a i * c j + b i * d j := by
      intro i j
      rw [hαβ i j]
      dsimp [a, b, c, d, Δ]
      have hne := hΔ.ne'
      field_simp
      ring
    have ha_pos : ∀ i, 0 < a i := by
      intro i
      have h := hfact i j_min
      have hd0 : d j_min = 0 := by rw [hd_eq]; ring
      have hc_pos_min : 0 < c j_min := by
        rw [hc_eq]; exact mul_pos hΔ (hpos 0 j_min)
      rw [hd0, mul_zero, add_zero] at h
      have hprod_pos : 0 < a i * c j_min := h ▸ hpos i j_min
      exact pos_of_mul_pos_left hprod_pos hc_pos_min.le
    have hb_pos : ∀ i, 0 < b i := by
      intro i
      have h := hfact i j_max
      have hc0 : c j_max = 0 := by rw [hc_eq]; ring
      have hd_pos_max : 0 < d j_max := by
        rw [hd_eq]; exact mul_pos hΔ (hpos 0 j_max)
      rw [hc0, mul_zero, zero_add] at h
      have hprod_pos : 0 < b i * d j_max := h ▸ hpos i j_max
      exact pos_of_mul_pos_left hprod_pos hd_pos_max.le
    exact ⟨a, b, c, d, ha_pos, hb_pos, hc_nn, hd_nn, hcd_pos, hfact⟩

/-! ## Main Theorem: Resolution of the 100 Swiss Francs Conjecture -/

/-- **Main Theorem (Sturmfels's 100 Swiss Francs Conjecture, ARXM-30008, Section 3).**
The matrix `P_hat = (1/40) * [[3,3,2,2],[3,3,2,2],[2,2,3,3],[2,2,3,3]]` is a strictly positive
4 × 4 probability matrix of rank 2, and it achieves the global maximum of the likelihood function
`L(P) = (∏_i p_{ii})^4 (∏_{i ≠ j} p_{ij})^2 (∑_{i,j} p_{ij})^{-40}` over all strictly positive
4 × 4 real matrices of rank at most 2. -/
theorem sturmfels_100_swiss_francs_conjecture :
    (∀ i j : Fin 4, 0 < P_hat i j) ∧
    (∑ i : Fin 4, ∑ j : Fin 4, P_hat i j = 1) ∧
    P_hat.rank = 2 ∧
    ∀ P : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j : Fin 4, 0 < P i j) → P.rank ≤ 2 →
      likelihood P ≤ likelihood P_hat := by
  refine ⟨P_hat_pos, P_hat_sum, P_hat_rank_eq_two, ?_⟩
  intro P hpos hrank
  rcases rank_le_two_factorization P hpos hrank with
    ⟨a, c, ha, hc, hP⟩ | ⟨a, b, c, d, ha, hb, hc, hd, hcd, hP⟩
  · exact rank_one_ineq P a c ha hc hP
  · exact factorized_ineq P a b c d ha hb hc hd hcd hP

/-- Corollary extending the global maximum bound to all nonnegative 4 × 4 matrices of rank ≤ 2
with positive entry sum. -/
theorem sturmfels_100_swiss_francs_nonneg
    (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hnn : ∀ i j : Fin 4, 0 ≤ P i j)
    (hrank : P.rank ≤ 2) :
    likelihood P ≤ likelihood P_hat := by
  by_cases hpos : ∀ i j : Fin 4, 0 < P i j
  · exact sturmfels_100_swiss_francs_conjecture.2.2.2 P hpos hrank
  · push Not at hpos
    rcases hpos with ⟨i0, j0, hij0⟩
    have hzero : P i0 j0 = 0 := le_antisymm hij0 (hnn i0 j0)
    have hL0 : likelihood P = 0 := by
      unfold likelihood
      by_cases heq : i0 = j0
      · subst heq
        have hdiag : ∏ i : Fin 4, P i i = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) hzero
        rw [hdiag]; norm_num
      · have hoff :
            ∏ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 ≠ p.2), P p.1 p.2 = 0 :=
          Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i0, j0), heq⟩) hzero
        rw [hoff]; norm_num
    rw [hL0, likelihood_P_hat]
    positivity

end Sturmfels100CHF
