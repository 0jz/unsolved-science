/-
ARXC-30071, multireference alignment (MRA) part of
  A. S. Bandeira, Y. Khoo, A. Singer, "Open problem: Tightness of maximum likelihood semidefinite
  relaxations" (COLT 2014, arXiv:1404.2655), last paragraph of Section 2,
and the "in particular" question of Open Problem 10.3 in Bandeira's "Ten Lectures and Forty-Two
Open Problems in the Mathematics of Data Science" (SDP (115)).

Main results (namespace `MRA`), for every `L ≥ 3`, every signal `x`, every sequence of shifts and
every constant noise level `σ > 0`, with i.i.d. standard Gaussian noise and `n → ∞`:
* `mra_sdp_gap`            : a.s. for all large `n` the SDP value strictly exceeds the quasi-MLE value;
* `mra_sdp_not_tight`      : a.s. for all large `n` no optimal SDP solution has rank at most `L`;
* `mra_sdp_tight_prob`     : the probability that the SDP is tight tends to `0`;
* `no_constant_threshold`  : no constant noise threshold gives tightness with probability `→ 1`;
* `mra_sdpB_gap`           : the same gap for the original form (8) of arXiv:1308.5256.
Sanity checks: `whiteNoise_exists`, `exists_optimal`, `integral_feasible`, `tight_iff`.
The threshold of `n` is not made quantitative.  `L` is fixed while `n → ∞`.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.ProperSpace

open Finset Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MRA

variable {L : ℕ} [NeZero L]

/-! ## Part A. Shift algebra, Poincaré inequality and the tree kernel -/

/-- Signals on the cyclic group. -/
abbrev Sig (L : ℕ) := ZMod L → ℝ

/-- Cyclic shift `(R_g y)(k) = y(k - g)`. -/
def shift (g : ZMod L) (y : Sig L) : Sig L := fun k => y (k - g)

/-- Rank-one cost matrix with blocks `C_ij = y_i y_jᵀ`. -/
def cost {n : ℕ} (y : Fin n → Sig L) : Matrix (Fin n × ZMod L) (Fin n × ZMod L) ℝ :=
  Matrix.of fun p q => y p.1 p.2 * y q.1 q.2

/-- Feasible set of the SDP relaxation. -/
structure Feasible {n : ℕ} (X : Matrix (Fin n × ZMod L) (Fin n × ZMod L) ℝ) : Prop where
  psd : X.PosSemidef
  diag : ∀ i k l, X (i, k) (i, l) = if k = l then 1 else 0
  row : ∀ i j k, ∑ l, X (i, k) (j, l) = 1
  circ : ∀ i j k l g, X (i, k + g) (j, l + g) = X (i, k) (j, l)
  nonneg : ∀ p q, 0 ≤ X p q

/-- The SDP objective. -/
def obj {n : ℕ} (y : Fin n → Sig L) (X : Matrix (Fin n × ZMod L) (Fin n × ZMod L) ℝ) : ℝ :=
  (cost y * X).trace

/-! ### Shift algebra -/

omit [NeZero L] in
lemma shift_shift (g h : ZMod L) (u : Sig L) : shift g (shift h u) = shift (g + h) u := by
  funext k; simp only [shift]; congr 1; ring

omit [NeZero L] in
lemma shift_zero (u : Sig L) : shift 0 u = u := by funext k; simp [shift]

omit [NeZero L] in
lemma shift_add (g : ZMod L) (u v : Sig L) : shift g (u + v) = shift g u + shift g v := rfl
omit [NeZero L] in
lemma shift_sub (g : ZMod L) (u v : Sig L) : shift g (u - v) = shift g u - shift g v := rfl
omit [NeZero L] in
lemma shift_smul (g : ZMod L) (c : ℝ) (u : Sig L) : shift g (c • u) = c • shift g u := rfl
omit [NeZero L] in
lemma shift_sum {ι : Type*} (g : ZMod L) (S : Finset ι) (f : ι → Sig L) :
    shift g (∑ i ∈ S, f i) = ∑ i ∈ S, shift g (f i) := by
  funext k; simp [shift, Finset.sum_apply]

lemma ip_shift_left (g : ZMod L) (u v : Sig L) : shift g u ⬝ᵥ v = u ⬝ᵥ shift (-g) v := by
  simp only [dotProduct, shift]
  refine Fintype.sum_equiv (Equiv.subRight g) _ _ fun k => ?_
  simp [Equiv.subRight]

lemma ip_shift_shift (g : ZMod L) (u v : Sig L) : shift g u ⬝ᵥ shift g v = u ⬝ᵥ v := by
  rw [ip_shift_left, shift_shift]; simp [shift_zero]

/-- `D u = u - R_s u`. -/
def D (s : ZMod L) (u : Sig L) : Sig L := u - shift s u

omit [NeZero L] in
lemma D_add (s : ZMod L) (u v : Sig L) : D s (u + v) = D s u + D s v := by
  simp only [D, shift_add]; abel
omit [NeZero L] in
lemma D_sub (s : ZMod L) (u v : Sig L) : D s (u - v) = D s u - D s v := by
  simp only [D, shift_sub]; abel
omit [NeZero L] in
lemma D_smul (s : ZMod L) (c : ℝ) (u : Sig L) : D s (c • u) = c • D s u := by
  simp only [D, shift_smul, smul_sub]
omit [NeZero L] in
lemma D_sum {ι : Type*} (s : ZMod L) (S : Finset ι) (f : ι → Sig L) :
    D s (∑ i ∈ S, f i) = ∑ i ∈ S, D s (f i) := by
  simp only [D, shift_sum, Finset.sum_sub_distrib]
omit [NeZero L] in
lemma D_zero (s : ZMod L) : D s (0 : Sig L) = 0 := by
  funext k; simp [D, shift]

lemma ip_self_nonneg (u : Sig L) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun k _ => mul_self_nonneg (u k)

lemma ip_D_self (s : ZMod L) (u : Sig L) : 2 * (u ⬝ᵥ D s u) = D s u ⬝ᵥ D s u := by
  simp only [D, sub_dotProduct, dotProduct_sub, ip_shift_shift]
  rw [dotProduct_comm (shift s u) u]; ring

lemma ip_le (u v : Sig L) : |u ⬝ᵥ v| ≤ (u ⬝ᵥ u + v ⬝ᵥ v) / 2 := by
  have h1 := ip_self_nonneg (u - v)
  have h2 := ip_self_nonneg (u + v)
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h1 h2
  rw [dotProduct_comm v u] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- Poincaré inequality for `D` on the cyclic group. -/
lemma poincare (s : ZMod L) (U : Sig L) :
    ∃ V : Sig L, shift s V = V ∧ (U - V) ⬝ᵥ (U - V) ≤ (L : ℝ) ^ 2 * (D s U ⬝ᵥ D s U) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  refine ⟨fun k => (L : ℝ)⁻¹ * ∑ j ∈ range L, U (k - j * s), ?_, ?_⟩
  · funext k
    simp only [shift]
    congr 1
    have e : ∀ j : ℕ, U (k - s - (j : ZMod L) * s) = (fun j : ℕ => U (k - (j : ZMod L) * s)) (j + 1) := by
      intro j; simp only [Nat.cast_add, Nat.cast_one]; congr 1; ring
    simp only [e]
    have h1 := Finset.sum_range_succ (fun j : ℕ => U (k - (j : ZMod L) * s)) L
    have h2 := Finset.sum_range_succ' (fun j : ℕ => U (k - (j : ZMod L) * s)) L
    simp only [Nat.cast_zero, zero_mul, sub_zero, ZMod.natCast_self] at h1 h2
    linarith
  · have tele : ∀ (k : ZMod L) (j : ℕ), U k - U (k - j * s) = ∑ i ∈ range j, D s U (k - i * s) := by
      intro k j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ← ih]
        simp only [D, Pi.sub_apply, shift, Nat.cast_add, Nat.cast_one]
        have : k - (j : ZMod L) * s - s = k - ((j : ZMod L) + 1) * s := by ring
        rw [this]; ring
    have pt : ∀ k, (U k - (L : ℝ)⁻¹ * ∑ j ∈ range L, U (k - j * s)) ^ 2
        ≤ L * ∑ i ∈ range L, (D s U (k - i * s)) ^ 2 := by
      intro k
      have e1 : U k - (L : ℝ)⁻¹ * ∑ j ∈ range L, U (k - j * s)
          = (L : ℝ)⁻¹ * ∑ j ∈ range L, (U k - U (k - j * s)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      have e2 : (∑ j ∈ range L, (U k - U (k - j * s))) ^ 2
          ≤ L * ∑ j ∈ range L, (U k - U (k - j * s)) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := range L) (f := fun j : ℕ => U k - U (k - j * s))
      have e3 : ∀ j ∈ range L, (U k - U (k - j * s)) ^ 2 ≤ L * ∑ i ∈ range L, (D s U (k - i * s)) ^ 2 := by
        intro j hj
        rw [tele]
        have h1 : (∑ i ∈ range j, D s U (k - i * s)) ^ 2 ≤ j * ∑ i ∈ range j, (D s U (k - i * s)) ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := range j) (f := fun i : ℕ => D s U (k - i * s))
        have h2 : ∑ i ∈ range j, (D s U (k - i * s)) ^ 2 ≤ ∑ i ∈ range L, (D s U (k - i * s)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Finset.mem_range.mp hj).le) (fun _ _ _ => sq_nonneg _)
        have h3 : (j : ℝ) ≤ L := by exact_mod_cast (Finset.mem_range.mp hj).le
        have h4 : 0 ≤ ∑ i ∈ range j, (D s U (k - i * s)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc _ ≤ _ := h1
          _ ≤ L * ∑ i ∈ range j, (D s U (k - i * s)) ^ 2 := by gcongr
          _ ≤ _ := by gcongr
      have e4 := Finset.sum_le_sum e3
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e4
      rw [e1, mul_pow]
      have : ((L : ℝ)⁻¹) ^ 2 * (∑ j ∈ range L, (U k - U (k - j * s))) ^ 2
          ≤ ((L : ℝ)⁻¹) ^ 2 * (L * (L * (L * ∑ i ∈ range L, (D s U (k - i * s)) ^ 2))) := by
        gcongr
        exact e2.trans (by gcongr)
      refine this.trans (le_of_eq ?_)
      field_simp
    have step : (∑ k, (U k - (L : ℝ)⁻¹ * ∑ j ∈ range L, U (k - j * s)) ^ 2)
        ≤ ∑ k, L * ∑ i ∈ range L, (D s U (k - i * s)) ^ 2 := Finset.sum_le_sum fun k _ => pt k
    have swap : (∑ k, (L : ℝ) * ∑ i ∈ range L, (D s U (k - i * s)) ^ 2)
        = (L : ℝ) ^ 2 * (D s U ⬝ᵥ D s U) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have : ∀ i ∈ range L, (∑ k, (D s U (k - i * s)) ^ 2) = D s U ⬝ᵥ D s U := by
        intro i _
        simp only [dotProduct, ← pow_two]
        exact Fintype.sum_equiv (Equiv.subRight ((i : ZMod L) * s)) _ _ fun k => rfl
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [swap] at step
    refine le_trans (le_of_eq ?_) step
    simp only [dotProduct, Pi.sub_apply, ← pow_two]

/-- The key two-block inequality of the tree kernel. -/
lemma two_block (s : ZMod L) (X Y : Sig L) :
    0 ≤ (L : ℝ) ^ 2 * (D s (Y - X) ⬝ᵥ D s (Y - X)) + 2 * (Y ⬝ᵥ D s X) := by
  obtain ⟨V, hV, hb⟩ := poincare s (Y - X)
  have hV' : V ⬝ᵥ D s X = 0 := by
    have h : V ⬝ᵥ shift s X = V ⬝ᵥ X := by
      have := ip_shift_shift s V X
      rwa [hV] at this
    simp only [D, dotProduct_sub, h, sub_self]
  have h1 : 2 * (Y ⬝ᵥ D s X) = 2 * ((Y - X - V) ⬝ᵥ D s X) + D s X ⬝ᵥ D s X := by
    rw [← ip_D_self s X, sub_dotProduct, sub_dotProduct, hV']; ring
  have h2 := (abs_le.mp (ip_le (Y - X - V) (D s X))).1
  linarith

/-! ### The tree kernel -/

/-- Tree kernel on `k < m < 2^h`: `2^{-level of the lowest common ancestor}`. -/
noncomputable def tk : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | h + 1, m, k =>
    if k < 2 ^ h then (if m < 2 ^ h then tk h m k else (1 / 2) ^ (h + 1))
    else tk h (m - 2 ^ h) (k - 2 ^ h)

lemma tk_nonneg (h m k : ℕ) : 0 ≤ tk h m k := by
  induction h generalizing m k with
  | zero => simp [tk]
  | succ h ih =>
    simp only [tk]; split_ifs
    · exact ih _ _
    · positivity
    · exact ih _ _

lemma tk_le (h m k : ℕ) : tk h m k ≤ 1 := by
  induction h generalizing m k with
  | zero => simp [tk]
  | succ h ih =>
    simp only [tk]; split_ifs
    · exact ih _ _
    · exact pow_le_one₀ (by norm_num) (by norm_num)
    · exact ih _ _

lemma tk_split (h : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ m ∈ range (2 ^ (h + 1)), ∑ k ∈ range m, tk (h + 1) m k * F m k
      = ∑ m ∈ range (2 ^ h), ∑ k ∈ range m, tk h m k * F m k
        + (∑ m ∈ range (2 ^ h), ∑ k ∈ range m, tk h m k * F (2 ^ h + m) (2 ^ h + k)
          + ((1 : ℝ) / 2) ^ (h + 1) * ∑ m ∈ range (2 ^ h), ∑ k ∈ range (2 ^ h), F (2 ^ h + m) k) := by
  have e : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
  rw [e, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => ?_
    have hm' := Finset.mem_range.mp hm
    have hk' := Finset.mem_range.mp hk
    simp only [tk, if_pos hm', if_pos (hk'.trans hm')]
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_range_add, add_comm, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [tk]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp [tk, Finset.mem_range.mp hk]

/-- Positivity of the tree form. -/
lemma tree_psd (s : ZMod L) (h : ℕ) (G : ℕ → Sig L) :
    (L : ℝ) ^ 2 * (1 / 2) ^ h * (D s (∑ m ∈ range (2 ^ h), G m) ⬝ᵥ D s (∑ m ∈ range (2 ^ h), G m))
      ≤ (L : ℝ) ^ 2 * ∑ m ∈ range (2 ^ h), D s (G m) ⬝ᵥ D s (G m)
        + 2 * ∑ m ∈ range (2 ^ h), ∑ k ∈ range m, tk h m k * (G m ⬝ᵥ D s (G k)) := by
  induction h generalizing G with
  | zero => simp [tk]
  | succ h ih =>
    rw [tk_split h (fun m k => G m ⬝ᵥ D s (G k))]
    have e : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    rw [e, Finset.sum_range_add, Finset.sum_range_add]
    set X := ∑ m ∈ range (2 ^ h), G m with hX
    set Y := ∑ m ∈ range (2 ^ h), G (2 ^ h + m) with hY
    have i1 := ih G
    have i2 := ih (fun m => G (2 ^ h + m))
    simp only [← hX, ← hY] at i1 i2
    have cross : (∑ m ∈ range (2 ^ h), ∑ k ∈ range (2 ^ h), G (2 ^ h + m) ⬝ᵥ D s (G k)) = Y ⬝ᵥ D s X := by
      rw [hX, hY, D_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [dotProduct_sum]
    rw [cross]
    have tb := two_block s X Y
    have key : 0 ≤ ((1 : ℝ) / 2) ^ (h + 1) *
        ((L : ℝ) ^ 2 * (D s (Y - X) ⬝ᵥ D s (Y - X)) + 2 * (Y ⬝ᵥ D s X)) :=
      mul_nonneg (by positivity) tb
    have e3 : D s (Y - X) ⬝ᵥ D s (Y - X) =
        2 * (D s X ⬝ᵥ D s X) + 2 * (D s Y ⬝ᵥ D s Y) - D s (X + Y) ⬝ᵥ D s (X + Y) := by
      simp only [D_add, D_sub, sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add]
      ring
    rw [e3] at key
    have p : ((1 : ℝ) / 2) ^ (h + 1) = (1 / 2) ^ h * (1 / 2) := pow_succ _ _
    rw [p] at key ⊢
    nlinarith [i1, i2, key]

/-- Growth of the tree form: the sum beats any multiple of the linear term. -/
lemma tree_sum (h : ℕ) (u : ℕ → ℝ) (u0 : ℝ) (hu0 : 0 ≤ u0) (hu : ∀ m < 2 ^ h, u0 ≤ u m) :
    u0 * (h / 2) * ∑ m ∈ range (2 ^ h), u m
      ≤ 2 * ∑ m ∈ range (2 ^ h), ∑ k ∈ range m, tk h m k * (u m * u k) := by
  induction h generalizing u with
  | zero => simp [tk]
  | succ h ih =>
    rw [tk_split h (fun m k => u m * u k)]
    have e : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    have i1 := ih u (fun m hm => hu m (by omega))
    have i2 := ih (fun m => u (2 ^ h + m)) (fun m hm => hu _ (by omega))
    rw [e, Finset.sum_range_add]
    set X := ∑ m ∈ range (2 ^ h), u m with hX
    set Y := ∑ m ∈ range (2 ^ h), u (2 ^ h + m) with hY
    have cross : (∑ m ∈ range (2 ^ h), ∑ k ∈ range (2 ^ h), u (2 ^ h + m) * u k) = Y * X := by
      rw [hX, hY, Finset.sum_mul_sum]
    rw [cross]
    have lX : (2 : ℝ) ^ h * u0 ≤ X := by
      have := Finset.card_nsmul_le_sum (range (2 ^ h)) u u0
        (fun m hm => hu m (by have := Finset.mem_range.mp hm; omega))
      simpa using this
    have lY : (2 : ℝ) ^ h * u0 ≤ Y := by
      have := Finset.card_nsmul_le_sum (range (2 ^ h)) (fun m => u (2 ^ h + m)) u0
        (fun m hm => hu _ (by have := Finset.mem_range.mp hm; omega))
      simpa using this
    have q : ((1 : ℝ) / 2) ^ (h + 1) * 2 ^ h = 1 / 2 := by
      rw [pow_succ, one_div, inv_pow]; field_simp
    have c0 : 0 ≤ ((1 : ℝ) / 2) ^ (h + 1) := by positivity
    have X0 : 0 ≤ X := le_trans (by positivity) lX
    have Y0 : 0 ≤ Y := le_trans (by positivity) lY
    have k1 : u0 / 2 * Y ≤ ((1 : ℝ) / 2) ^ (h + 1) * (Y * X) := by
      calc u0 / 2 * Y = (((1 : ℝ) / 2) ^ (h + 1) * 2 ^ h) * (Y * u0) := by rw [q]; ring
        _ = ((1 : ℝ) / 2) ^ (h + 1) * (Y * (2 ^ h * u0)) := by ring
        _ ≤ _ := by gcongr
    have k2 : u0 / 2 * X ≤ ((1 : ℝ) / 2) ^ (h + 1) * (Y * X) := by
      calc u0 / 2 * X = (((1 : ℝ) / 2) ^ (h + 1) * 2 ^ h) * (u0 * X) := by rw [q]; ring
        _ = ((1 : ℝ) / 2) ^ (h + 1) * ((2 ^ h * u0) * X) := by ring
        _ ≤ _ := by gcongr
    push_cast
    nlinarith [i1, i2, k1, k2]

/-! ## Part B. The explicit feasible point, and the structure of rank-`L` solutions -/

/-- `X` is an optimal solution of the SDP. -/
def IsOptimal {n : ℕ} (y : Fin n → Sig L) (X : Matrix (Fin n × ZMod L) (Fin n × ZMod L) ℝ) : Prop :=
  Feasible X ∧ ∀ Z, Feasible Z → obj y Z ≤ obj y X

/-- The relaxation is tight: some optimal solution has rank at most `L`. -/
def Tight {n : ℕ} (y : Fin n → Sig L) : Prop :=
  ∃ X, IsOptimal y X ∧ X.rank ≤ L

/-- Value of a shift assignment in the quasi-MLE problem. -/
def mleVal {n : ℕ} (y : Fin n → Sig L) (κ : Fin n → ZMod L) : ℝ :=
  ∑ i, ∑ j, shift (κ i) (y i) ⬝ᵥ shift (κ j) (y j)

lemma mleVal_eq {n : ℕ} (y : Fin n → Sig L) (κ : Fin n → ZMod L) :
    mleVal y κ = (∑ i, shift (κ i) (y i)) ⬝ᵥ (∑ i, shift (κ i) (y i)) := by
  rw [mleVal, sum_dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_sum]

/-- Some feasible point strictly beats every shift assignment. -/
def Gap {n : ℕ} (y : Fin n → Sig L) : Prop :=
  ∃ X, Feasible X ∧ ∀ κ, mleVal y κ < obj y X

/-! ### The explicit feasible point -/

/-- Block-circulant point: block `(i,j)` puts mass `p i j` on shift `s` and `p j i` on shift `-s`. -/
def mk {n : ℕ} (s : ZMod L) (p : Fin n → Fin n → ℝ) :
    Matrix (Fin n × ZMod L) (Fin n × ZMod L) ℝ :=
  Matrix.of fun a b => (1 - p a.1 b.1 - p b.1 a.1) * (if a.2 = b.2 then 1 else 0)
    + p a.1 b.1 * (if a.2 - b.2 = s then 1 else 0) + p b.1 a.1 * (if a.2 - b.2 = -s then 1 else 0)

lemma sum_delta (u v : Sig L) (s : ZMod L) :
    ∑ k, ∑ l, u k * (if k - l = s then (1 : ℝ) else 0) * v l = u ⬝ᵥ shift s v := by
  simp only [dotProduct, shift]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (k - s)]
  · simp
  · intro l _ hl
    have : k - l ≠ s := fun h => hl (by rw [← h]; ring)
    simp [this]
  · simp

lemma mk_form {n : ℕ} (s : ZMod L) (p : Fin n → Fin n → ℝ) (f : Fin n × ZMod L → ℝ) :
    ∑ a, ∑ b, f a * mk s p a b * f b
      = (∑ i, fun k => f (i, k)) ⬝ᵥ (∑ i, fun k => f (i, k))
        - 2 * ∑ i, ∑ j, p i j * ((fun k => f (i, k)) ⬝ᵥ D s (fun k => f (j, k))) := by
  have block : ∀ i j, ∑ k, ∑ l, f (i, k) * mk s p (i, k) (j, l) * f (j, l)
      = (fun k => f (i, k)) ⬝ᵥ (fun k => f (j, k))
        - p i j * ((fun k => f (i, k)) ⬝ᵥ D s (fun k => f (j, k)))
        - p j i * ((fun k => f (j, k)) ⬝ᵥ D s (fun k => f (i, k))) := by
    intro i j
    have h0 := sum_delta (fun k => f (i, k)) (fun k => f (j, k)) 0
    have h1 := sum_delta (fun k => f (i, k)) (fun k => f (j, k)) s
    have h2 := sum_delta (fun k => f (i, k)) (fun k => f (j, k)) (-s)
    rw [← ip_shift_left, dotProduct_comm] at h2
    rw [shift_zero] at h0
    simp only [sub_eq_zero] at h0
    simp only [D, dotProduct_sub]
    rw [dotProduct_comm (fun k => f (j, k)) (fun k => f (i, k)), ← h0, ← h1, ← h2]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [mk, Matrix.of_apply]
    ring
  have e : ∑ a, ∑ b, f a * mk s p a b * f b
      = ∑ i, ∑ j, ∑ k, ∑ l, f (i, k) * mk s p (i, k) (j, l) * f (j, l) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
  rw [e]
  simp only [block, Finset.sum_sub_distrib]
  rw [sum_dotProduct]
  simp only [dotProduct_sum]
  have sw : ∑ i, ∑ j, p j i * ((fun k => f (j, k)) ⬝ᵥ D s (fun k => f (i, k)))
      = ∑ i, ∑ j, p i j * ((fun k => f (i, k)) ⬝ᵥ D s (fun k => f (j, k))) := Finset.sum_comm
  rw [sw]; ring

lemma obj_eq_form {n : ℕ} (y : Fin n → Sig L) (X : Matrix (Fin n × ZMod L) (Fin n × ZMod L) ℝ) :
    obj y X = ∑ b, ∑ a, y b.1 b.2 * X b a * y a.1 a.2 := by
  simp only [obj, Matrix.trace, Matrix.diag, Matrix.mul_apply, cost, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

lemma obj_mk {n : ℕ} (y : Fin n → Sig L) (s : ZMod L) (p : Fin n → Fin n → ℝ) :
    obj y (mk s p) = (∑ i, y i) ⬝ᵥ (∑ i, y i) - 2 * ∑ i, ∑ j, p i j * (y i ⬝ᵥ D s (y j)) := by
  rw [obj_eq_form]
  exact mk_form s p (fun a => y a.1 a.2)

lemma mk_feasible {n : ℕ} (s : ZMod L) (p : Fin n → Fin n → ℝ)
    (h0 : ∀ i, p i i = 0) (hp : ∀ i j, 0 ≤ p i j) (hp2 : ∀ i j, p i j ≤ 1 / 2)
    (hpsd : ∀ f : Fin n → Sig L,
      0 ≤ (∑ i, f i) ⬝ᵥ (∑ i, f i) - 2 * ∑ i, ∑ j, p i j * (f i ⬝ᵥ D s (f j))) :
    Feasible (mk s p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext a b
      simp only [Matrix.conjTranspose_apply, mk, Matrix.of_apply, star_trivial]
      have e1 : (b.2 = a.2) = (a.2 = b.2) := propext eq_comm
      have e2 : (b.2 - a.2 = s) = (a.2 - b.2 = -s) := by
        rw [← neg_sub a.2 b.2]; exact propext neg_eq_iff_eq_neg
      have e3 : (b.2 - a.2 = -s) = (a.2 - b.2 = s) := by
        rw [← neg_sub a.2 b.2]; exact propext neg_inj
      simp only [e1, e2, e3]; ring
    · intro f
      have h := hpsd (fun i k => f (i, k))
      rw [← mk_form s p f] at h
      refine h.trans (le_of_eq ?_)
      simp only [dotProduct, mulVec, star_trivial, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · intro i k l; simp [mk, h0]
  · intro i j k
    simp only [mk, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    have a1 : ∑ l : ZMod L, (if k = l then (1 : ℝ) else 0) = 1 := by simp
    have a2 : ∀ t : ZMod L, ∑ l : ZMod L, (if k - l = t then (1 : ℝ) else 0) = 1 := by
      intro t
      have : ∀ l : ZMod L, (k - l = t) = (l = k - t) := fun l =>
        propext ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
      simp [this]
    rw [a1, a2, a2]; ring
  · intro i j k l g
    simp only [mk, Matrix.of_apply, add_sub_add_right_eq_sub, add_left_inj]
  · intro a b
    simp only [mk, Matrix.of_apply]
    have := hp2 a.1 b.1
    have := hp2 b.1 a.1
    have := hp a.1 b.1
    have := hp b.1 a.1
    refine add_nonneg (add_nonneg (mul_nonneg (by linarith) ?_) (mul_nonneg (by linarith) ?_))
      (mul_nonneg (by linarith) ?_) <;> split_ifs <;> norm_num

/-! ### Feasible points of rank at most `L` are shift assignments -/

lemma rank_le_structure {n : ℕ} (hn : 0 < n) (X : Matrix (Fin n × ZMod L) (Fin n × ZMod L) ℝ)
    (hX : Feasible X) (hr : X.rank ≤ L) :
    ∃ κ : Fin n → ZMod L, ∀ a b, X a b = if a.2 + κ a.1 = b.2 + κ b.1 then 1 else 0 := by
  classical
  let i0 : Fin n := ⟨0, hn⟩
  have symm : ∀ a b, X a b = X b a := fun a b => by
    simpa using congrFun (congrFun hX.psd.1 b) a
  -- restriction of the column space to the block `i0`
  let V := LinearMap.range X.mulVecLin
  let φ : V →ₗ[ℝ] (ZMod L → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (fun k : ZMod L => ((i0, k) : Fin n × ZMod L))).comp V.subtype
  have col : ∀ b, (fun a => X a b) ∈ V := fun b =>
    ⟨Pi.single b 1, by ext a; simp [Matrix.mulVecLin_apply, Matrix.mulVec_single]⟩
  have surj : Function.Surjective φ := by
    intro c
    refine ⟨∑ k, c k • ⟨fun a => X a (i0, k), col (i0, k)⟩, ?_⟩
    ext l
    simp [φ, LinearMap.funLeft, hX.diag]
  have fr : Module.finrank ℝ V = Module.finrank ℝ (ZMod L → ℝ) := by
    apply le_antisymm
    · rw [Module.finrank_fintype_fun_eq_card, ZMod.card]; exact hr
    · exact LinearMap.finrank_le_finrank_of_surjective surj
  have inj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank fr).2 surj
  have expand : ∀ a b, X a b = ∑ k, X (i0, k) b * X a (i0, k) := by
    intro a b
    have : (⟨fun a => X a b, col b⟩ : V) = ∑ k, X (i0, k) b • ⟨fun a => X a (i0, k), col (i0, k)⟩ := by
      apply inj
      ext l
      simp [φ, LinearMap.funLeft, hX.diag]
    have h2 := congrFun (congrArg Subtype.val this) a
    simpa using h2
  -- each row of the block `(i0, j)` is a probability vector of unit Euclidean norm
  have sq : ∀ b, ∑ k, X (i0, k) b * X (i0, k) b = 1 := by
    intro b
    have h := expand b b
    have hd : X b b = 1 := by
      have := hX.diag b.1 b.2 b.2
      simpa using this
    rw [hd] at h
    rw [h]
    exact Finset.sum_congr rfl fun k _ => by rw [symm b (i0, k)]
  have one : ∀ b, ∑ k, X (i0, k) b = 1 := by
    intro b
    rw [← hX.row b.1 i0 b.2]
    exact Finset.sum_congr rfl fun k _ => symm _ _
  have le1 : ∀ k b, X (i0, k) b ≤ 1 := fun k b => by
    rw [← one b]
    exact Finset.single_le_sum (f := fun k => X (i0, k) b) (fun k _ => hX.nonneg _ _) (mem_univ k)
  have zo : ∀ k b, X (i0, k) b * (1 - X (i0, k) b) = 0 := by
    intro k b
    have hs : ∑ k, X (i0, k) b * (1 - X (i0, k) b) = 0 := by
      have : ∀ k, X (i0, k) b * (1 - X (i0, k) b) = X (i0, k) b - X (i0, k) b * X (i0, k) b := by
        intro k; ring
      simp only [this, Finset.sum_sub_distrib, sq, one, sub_self]
    have hnn : ∀ k ∈ univ, 0 ≤ X (i0, k) b * (1 - X (i0, k) b) := fun k _ =>
      mul_nonneg (hX.nonneg _ _) (by linarith [le1 k b])
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs k (mem_univ k)
  have ex : ∀ j : Fin n, ∃ k, X (i0, k) (j, 0) = 1 := by
    intro j
    by_contra hcon
    push Not at hcon
    have : ∀ k, X (i0, k) (j, 0) = 0 := fun k => by
      rcases mul_eq_zero.1 (zo k (j, 0)) with h | h
      · exact h
      · exact absurd (by linarith) (hcon k)
    have h1 := one (j, 0)
    simp [this] at h1
  choose κ hκ using ex
  have zero : ∀ j k, k ≠ κ j → X (i0, k) (j, 0) = 0 := by
    intro j k hk
    have h1 := one (j, 0)
    rw [← Finset.add_sum_erase univ _ (mem_univ (κ j)), hκ] at h1
    have h2 : ∑ k ∈ univ.erase (κ j), X (i0, k) (j, 0) = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hX.nonneg _ _).1 h2 k (by simp [hk])
  have row0 : ∀ k j l, X (i0, k) (j, l) = if k = l + κ j then 1 else 0 := by
    intro k j l
    have h := hX.circ i0 j (k - l) 0 l
    simp only [sub_add_cancel, zero_add] at h
    rw [h]
    split_ifs with hk
    · rw [hk, add_sub_cancel_left]; exact hκ j
    · exact zero j _ fun h' => hk (by rw [← h']; ring)
  refine ⟨κ, fun a b => ?_⟩
  rw [expand a b]
  have e : ∀ k, X (i0, k) b * X a (i0, k) = if k = b.2 + κ b.1 then (if k = a.2 + κ a.1 then 1 else 0) else 0 := by
    intro k
    rw [symm a (i0, k)]
    have h1 := row0 k b.1 b.2
    have h2 := row0 k a.1 a.2
    simp only [Prod.mk.eta] at h1 h2
    rw [h1, h2]; split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq', mem_univ, if_true]
  by_cases h : a.2 + κ a.1 = b.2 + κ b.1
  · simp [h]
  · simp [h, Ne.symm h]

lemma obj_of_rank_le {n : ℕ} (hn : 0 < n) (X : Matrix (Fin n × ZMod L) (Fin n × ZMod L) ℝ)
    (hX : Feasible X) (hr : X.rank ≤ L) :
    ∃ κ : Fin n → ZMod L, ∀ y, obj y X = mleVal y κ := by
  obtain ⟨κ, h⟩ := rank_le_structure hn X hX hr
  refine ⟨κ, fun y => ?_⟩
  rw [obj_eq_form, mleVal, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := sum_delta (y i) (y j) (κ j - κ i)
  rw [ip_shift_left, shift_shift]
  have : -κ i + κ j = κ j - κ i := by ring
  rw [this, ← e]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h]
  have : (k + κ i = l + κ j) = (k - l = κ j - κ i) :=
    propext ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  simp only [this]

lemma Gap.not_tight {n : ℕ} (hn : 0 < n) {y : Fin n → Sig L} (h : Gap y) : ¬ Tight y := by
  rintro ⟨X, ⟨hf, hopt⟩, hr⟩
  obtain ⟨Z, hZ, hgap⟩ := h
  obtain ⟨κ, hκ⟩ := obj_of_rank_le hn X hf hr
  have h1 := hopt Z hZ
  rw [hκ y] at h1
  exact absurd (hgap κ) (not_lt.2 h1)

/-- The gap is invariant under shifting each observation. -/
lemma Gap.shift {n : ℕ} {y : Fin n → Sig L} (h : Gap y) (g : Fin n → ZMod L) :
    Gap (fun i => shift (g i) (y i)) := by
  obtain ⟨X, hX, hgap⟩ := h
  let e : Fin n × ZMod L → Fin n × ZMod L := fun a => (a.1, a.2 - g a.1)
  refine ⟨X.submatrix e e, ⟨hX.psd.submatrix e, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i k l
    simp only [Matrix.submatrix_apply, e, hX.diag, sub_left_inj]
  · intro i j k
    simp only [Matrix.submatrix_apply, e]
    rw [← hX.row i j (k - g i)]
    exact Fintype.sum_equiv (Equiv.subRight (g j)) _ _ fun l => rfl
  · intro i j k l t
    simp only [Matrix.submatrix_apply, e]
    rw [← hX.circ i j (k - g i) (l - g j) t]
    congr 2 <;> · congr 1; ring
  · intro a b; exact hX.nonneg _ _
  · intro κ
    have h1 := hgap (fun i => κ i + g i)
    have e1 : mleVal (fun i => MRA.shift (g i) (y i)) κ = mleVal y (fun i => κ i + g i) := by
      simp only [mleVal, shift_shift]
    have e2 : obj (fun i => MRA.shift (g i) (y i)) (X.submatrix e e) = obj y X := by
      rw [obj_eq_form, obj_eq_form]
      simp only [Fintype.sum_prod_type, Matrix.submatrix_apply, e, MRA.shift]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Fintype.sum_equiv (Equiv.subRight (g i)) _ _ fun k => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Fintype.sum_equiv (Equiv.subRight (g j)) _ _ fun l => rfl
    rw [e1, e2]; exact h1

/-! ## Part C. Deterministic core -/

/-- The constant `b = L² + 1`. -/
def bb (L : ℕ) : ℝ := (L : ℝ) ^ 2 + 1

/-- Weight of cell `m`: `2^m` for the `2^h` active cells and `0` otherwise. -/
def tw (h m : ℕ) : ℝ := if m < 2 ^ h then 2 ^ m else 0

/-- Step size of the perturbation. -/
noncomputable def tau (L h : ℕ) : ℝ := (2 * bb L ^ 2 * ∑ m ∈ range (2 ^ h), tw h m ^ 2)⁻¹

/-- Coefficient kernel: tree kernel below the diagonal, `b` on it, `0` above. -/
noncomputable def alpha (L h m k : ℕ) : ℝ := if k < m then tk h m k else if m = k then bb L else 0

/-- Mass moved to shift `s` by the pair of cells `(m, k)`. -/
noncomputable def pm (L h m k : ℕ) : ℝ :=
  tau L h * (bb L * tw h m ^ 2 - tw h m * tw h k * alpha L h m k)

/-- Weighted cell sums. -/
def Gf {n : ℕ} (h : ℕ) (c : Fin n → ℕ) (f : Fin n → Sig L) (m : ℕ) : Sig L :=
  ∑ i, if c i = m then tw h m • f i else 0

/-- The quadratic form of the perturbation in terms of the cell sums. -/
noncomputable def Nf (h : ℕ) (s : ZMod L) (G : ℕ → Sig L) : ℝ :=
  bb L * ∑ m ∈ range (2 ^ h), D s (G m) ⬝ᵥ D s (G m)
    + 2 * ∑ m ∈ range (2 ^ h), ∑ k ∈ range m, tk h m k * (G m ⬝ᵥ D s (G k))

/-- The linear part of the perturbation. -/
def Qf (h : ℕ) (G : ℕ → Sig L) : Sig L := bb L • ∑ m ∈ range (2 ^ h), tw h m • G m

lemma one_le_bb (L : ℕ) : 1 ≤ bb L := by simp only [bb]; nlinarith [sq_nonneg (L : ℝ)]

lemma tw_nonneg (h m : ℕ) : 0 ≤ tw h m := by simp only [tw]; split_ifs <;> positivity

lemma sum_tw_pos (h : ℕ) : 0 < ∑ m ∈ range (2 ^ h), tw h m ^ 2 := by
  refine Finset.sum_pos (fun m hm => ?_) ⟨0, by simp⟩
  simp only [tw, if_pos (Finset.mem_range.mp hm)]; positivity

lemma tau_pos (L h : ℕ) : 0 < tau L h := by
  have := one_le_bb L
  have := sum_tw_pos h
  simp only [tau]; positivity

lemma tau_mul (L h : ℕ) : tau L h * (bb L ^ 2 * ∑ m ∈ range (2 ^ h), tw h m ^ 2) = 1 / 2 := by
  have h1 := one_le_bb L
  have h2 := sum_tw_pos h
  have h3 : bb L ≠ 0 := by positivity
  simp only [tau]; field_simp

lemma tau_bound (L h m : ℕ) : tau L h * (bb L * tw h m ^ 2) ≤ 1 / 2 := by
  have h1 := one_le_bb L
  rw [← tau_mul L h]
  have h3 : tw h m ^ 2 ≤ ∑ m ∈ range (2 ^ h), tw h m ^ 2 := by
    by_cases hm : m < 2 ^ h
    · exact Finset.single_le_sum (f := fun m => tw h m ^ 2) (fun _ _ => sq_nonneg _) (by simpa using hm)
    · simp only [tw, if_neg hm]; simpa [tw] using (sum_tw_pos h).le
  have h4 := tau_pos L h
  have h5 : bb L * tw h m ^ 2 ≤ bb L ^ 2 * ∑ m ∈ range (2 ^ h), tw h m ^ 2 := by
    have : bb L ≤ bb L ^ 2 := by nlinarith
    have h6 := sq_nonneg (tw h m)
    calc bb L * tw h m ^ 2 ≤ bb L ^ 2 * tw h m ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  gcongr

lemma pm_self (L h m : ℕ) : pm L h m m = 0 := by
  simp only [pm, alpha, lt_irrefl, if_false, if_true]; ring

lemma alpha_nonneg (L h m k : ℕ) : 0 ≤ alpha L h m k := by
  have := one_le_bb L
  simp only [alpha]; split_ifs
  · exact tk_nonneg _ _ _
  · linarith
  · exact le_rfl

lemma pm_nonneg (L h m k : ℕ) : 0 ≤ pm L h m k := by
  have hb := one_le_bb L
  have ht := tw_nonneg h m
  have hk := tw_nonneg h k
  refine mul_nonneg (tau_pos L h).le ?_
  by_cases h1 : k < m
  · by_cases h2 : m < 2 ^ h
    · have hle : tw h k ≤ tw h m := by
        simp only [tw, if_pos h2, if_pos (h1.trans h2)]
        exact pow_le_pow_right₀ (by norm_num) h1.le
      simp only [alpha, if_pos h1]
      have a1 : tw h m * tw h k * tk h m k ≤ tw h m * tw h m * 1 :=
        mul_le_mul (by gcongr) (tk_le _ _ _) (tk_nonneg _ _ _) (by positivity)
      nlinarith [mul_nonneg ht ht]
    · have : tw h m = 0 := by simp only [tw, if_neg h2]
      simp [this]
  · by_cases h2 : m = k
    · subst h2; simp only [alpha, lt_irrefl, if_false, if_true]; nlinarith
    · simp only [alpha, if_neg h1, if_neg h2, mul_zero, sub_zero]; positivity

lemma pm_le (L h m k : ℕ) : pm L h m k ≤ 1 / 2 := by
  refine le_trans ?_ (tau_bound L h m)
  have := mul_nonneg (mul_nonneg (tw_nonneg h m) (tw_nonneg h k)) (alpha_nonneg L h m k)
  have := (tau_pos L h).le
  simp only [pm]
  gcongr
  linarith

lemma sum_cell {n : ℕ} (h : ℕ) (c : Fin n → ℕ) (f : Fin n → Sig L) :
    ∑ i, tw h (c i) ^ 2 • f i = ∑ m ∈ range (2 ^ h), tw h m • Gf h c f m := by
  simp only [Gf, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hm : c i < 2 ^ h
  · rw [Finset.sum_eq_single_of_mem (c i) (by simpa using hm)]
    · rw [if_pos rfl, smul_smul, pow_two]
    · intro m _ hne; rw [if_neg (Ne.symm hne), smul_zero]
  · have : tw h (c i) = 0 := by simp only [tw, if_neg hm]
    rw [this]
    rw [Finset.sum_eq_zero]
    · simp
    · intro m hm'
      have : c i ≠ m := fun e => hm (by rw [e]; simpa using hm')
      rw [if_neg this, smul_zero]

/-- Cell sums of a bilinear kernel form. -/
lemma sum_cell2 {n : ℕ} (h : ℕ) (s : ZMod L) (c : Fin n → ℕ) (f : Fin n → Sig L) :
    ∑ i, ∑ j, tw h (c i) * tw h (c j) * alpha L h (c i) (c j) * (f i ⬝ᵥ D s (f j))
      = ∑ m ∈ range (2 ^ h), ∑ k ∈ range (2 ^ h), alpha L h m k * (Gf h c f m ⬝ᵥ D s (Gf h c f k)) := by
  have one : ∀ (F : ℕ → Sig L → ℝ) (hF : ∀ m, F m 0 = 0) (i : Fin n),
      ∑ m ∈ range (2 ^ h), F m (if c i = m then tw h m • f i else 0)
        = if c i < 2 ^ h then F (c i) (tw h (c i) • f i) else 0 := by
    intro F hF i
    by_cases hm : c i < 2 ^ h
    · rw [if_pos hm, Finset.sum_eq_single_of_mem (c i) (by simpa using hm)]
      · rw [if_pos rfl]
      · intro m _ hne; rw [if_neg (Ne.symm hne), hF]
    · rw [if_neg hm, Finset.sum_eq_zero]
      intro m hm'
      have : c i ≠ m := fun e => hm (by rw [e]; simpa using hm')
      rw [if_neg this, hF]
  have rhs : ∀ m k, alpha L h m k * (Gf h c f m ⬝ᵥ D s (Gf h c f k))
      = ∑ i, ∑ j, alpha L h m k * ((if c i = m then tw h m • f i else 0) ⬝ᵥ
          D s (if c j = k then tw h k • f j else 0)) := by
    intro m k
    simp only [Gf, D_sum, sum_dotProduct, dotProduct_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [rhs]
  have e1 : ∑ m ∈ range (2 ^ h), ∑ k ∈ range (2 ^ h), ∑ i, ∑ j, alpha L h m k *
      ((if c i = m then tw h m • f i else 0) ⬝ᵥ D s (if c j = k then tw h k • f j else 0))
      = ∑ i, ∑ j, ∑ m ∈ range (2 ^ h), ∑ k ∈ range (2 ^ h), alpha L h m k *
      ((if c i = m then tw h m • f i else 0) ⬝ᵥ D s (if c j = k then tw h k • f j else 0)) := by
    rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
  rw [e1]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e2 : ∀ m, ∑ k ∈ range (2 ^ h), alpha L h m k *
      ((if c i = m then tw h m • f i else 0) ⬝ᵥ D s (if c j = k then tw h k • f j else 0))
      = if c j < 2 ^ h then alpha L h m (c j) *
        ((if c i = m then tw h m • f i else 0) ⬝ᵥ D s (tw h (c j) • f j)) else 0 := fun m =>
    one (fun k v => alpha L h m k * ((if c i = m then tw h m • f i else 0) ⬝ᵥ D s v))
      (fun k => by simp [D_zero]) j
  simp only [e2]
  by_cases hj : c j < 2 ^ h
  · simp only [if_pos hj]
    have e3 := one (fun m v => alpha L h m (c j) * (v ⬝ᵥ D s (tw h (c j) • f j))) (fun k => by simp) i
    rw [e3]
    by_cases hi : c i < 2 ^ h
    · rw [if_pos hi, D_smul, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul]; ring
    · have : tw h (c i) = 0 := by simp only [tw, if_neg hi]
      rw [if_neg hi, this]; ring
  · have : tw h (c j) = 0 := by simp only [tw, if_neg hj]
    simp only [if_neg hj, this, Finset.sum_const_zero]; ring

lemma alpha_sum (h : ℕ) (s : ZMod L) (G : ℕ → Sig L) :
    2 * ∑ m ∈ range (2 ^ h), ∑ k ∈ range (2 ^ h), alpha L h m k * (G m ⬝ᵥ D s (G k)) = Nf h s G := by
  have row : ∀ m ∈ range (2 ^ h), ∑ k ∈ range (2 ^ h), alpha L h m k * (G m ⬝ᵥ D s (G k))
      = bb L * (G m ⬝ᵥ D s (G m)) + ∑ k ∈ range m, tk h m k * (G m ⬝ᵥ D s (G k)) := by
    intro m hm
    have hm' := Finset.mem_range.mp hm
    obtain ⟨d, hd⟩ : ∃ d, 2 ^ h = (m + 1) + d := ⟨2 ^ h - (m + 1), by omega⟩
    rw [hd, Finset.sum_range_add, Finset.sum_range_succ]
    have z : ∑ x ∈ range d, alpha L h m (m + 1 + x) * (G m ⬝ᵥ D s (G (m + 1 + x))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have a1 : ¬ (m + 1 + x < m) := by omega
      have a2 : ¬ (m = m + 1 + x) := by omega
      simp only [alpha, if_neg a1, if_neg a2, zero_mul]
    have e : ∑ x ∈ range m, alpha L h m x * (G m ⬝ᵥ D s (G x))
        = ∑ k ∈ range m, tk h m k * (G m ⬝ᵥ D s (G k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [alpha, if_pos (Finset.mem_range.mp hk)]
    have e' : alpha L h m m = bb L := by simp [alpha]
    rw [z, e, e']; ring
  rw [Finset.sum_congr rfl row, Finset.sum_add_distrib, ← Finset.mul_sum, Nf]
  have : ∑ m ∈ range (2 ^ h), D s (G m) ⬝ᵥ D s (G m) = 2 * ∑ m ∈ range (2 ^ h), G m ⬝ᵥ D s (G m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => (ip_D_self s (G m)).symm
  rw [this]; ring

/-- Value of the perturbation form. -/
lemma form_value {n : ℕ} (h : ℕ) (s : ZMod L) (c : Fin n → ℕ) (f : Fin n → Sig L) :
    (∑ i, f i) ⬝ᵥ (∑ i, f i) - 2 * ∑ i, ∑ j, pm L h (c i) (c j) * (f i ⬝ᵥ D s (f j))
      = (∑ i, f i) ⬝ᵥ (∑ i, f i)
        + tau L h * (Nf h s (Gf h c f) - 2 * (Qf h (Gf h c f) ⬝ᵥ D s (∑ i, f i))) := by
  have e1 : ∑ i, ∑ j, pm L h (c i) (c j) * (f i ⬝ᵥ D s (f j))
      = tau L h * (bb L * ∑ i, ∑ j, tw h (c i) ^ 2 * (f i ⬝ᵥ D s (f j))
        - ∑ i, ∑ j, tw h (c i) * tw h (c j) * alpha L h (c i) (c j) * (f i ⬝ᵥ D s (f j))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [pm]; ring
  have e2 : bb L * ∑ i, ∑ j, tw h (c i) ^ 2 * (f i ⬝ᵥ D s (f j))
      = Qf h (Gf h c f) ⬝ᵥ D s (∑ i, f i) := by
    rw [Qf, ← sum_cell, smul_dotProduct, sum_dotProduct, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D_sum, smul_dotProduct, dotProduct_sum, smul_eq_mul, Finset.mul_sum]
  rw [e1, e2, sum_cell2, ← alpha_sum]; ring

lemma form_psd {n : ℕ} (h : ℕ) (s : ZMod L) (c : Fin n → ℕ) (f : Fin n → Sig L) :
    0 ≤ (∑ i, f i) ⬝ᵥ (∑ i, f i) - 2 * ∑ i, ∑ j, pm L h (c i) (c j) * (f i ⬝ᵥ D s (f j)) := by
  rw [form_value]
  set G := Gf h c f with hG
  set S := ∑ i, f i with hS
  set Q := Qf h G with hQ
  set A := ∑ m ∈ range (2 ^ h), D s (G m) ⬝ᵥ D s (G m) with hA
  have hτ := tau_pos L h
  -- N ≥ A
  have hN : A ≤ Nf h s G := by
    have t := tree_psd s h G
    have t0 : 0 ≤ (L : ℝ) ^ 2 * (1 / 2) ^ h *
        (D s (∑ m ∈ range (2 ^ h), G m) ⬝ᵥ D s (∑ m ∈ range (2 ^ h), G m)) :=
      mul_nonneg (by positivity) (ip_self_nonneg _)
    simp only [Nf, bb, ← hA] at *
    linarith
  -- |D Q|² ≤ b² (∑ t²) A
  have hDQ : D s Q ⬝ᵥ D s Q ≤ bb L ^ 2 * (∑ m ∈ range (2 ^ h), tw h m ^ 2) * A := by
    have e : D s Q = bb L • ∑ m ∈ range (2 ^ h), tw h m • D s (G m) := by
      rw [hQ, Qf, D_smul, D_sum]
      simp only [D_smul]
    rw [e, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hA]
    simp only [dotProduct]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := Finset.sum_mul_sq_le_sq_mul_sq (range (2 ^ h)) (fun m => tw h m) (fun m => D s (G m) k)
    simpa [Finset.sum_apply, pow_two] using this
  have hadj : Q ⬝ᵥ D s S = -(shift (-s) (D s Q) ⬝ᵥ S) := by
    simp only [D, dotProduct_sub, shift_sub, sub_dotProduct, shift_shift, neg_add_cancel, shift_zero,
      ip_shift_left, neg_neg]
    ring
  have hcs := ip_le (tau L h • shift (-s) (D s Q)) S
  rw [smul_dotProduct, smul_dotProduct, dotProduct_smul, ip_shift_shift] at hcs
  simp only [smul_eq_mul] at hcs
  have hcs' := (abs_le.mp hcs).1
  have hfin : tau L h * (D s Q ⬝ᵥ D s Q) ≤ A := by
    have h1 : tau L h * (D s Q ⬝ᵥ D s Q)
        ≤ tau L h * (bb L ^ 2 * (∑ m ∈ range (2 ^ h), tw h m ^ 2) * A) := by gcongr
    have h2 := tau_mul L h
    have h3 : 0 ≤ A := Finset.sum_nonneg fun m _ => ip_self_nonneg _
    have h4 : tau L h * (bb L ^ 2 * (∑ m ∈ range (2 ^ h), tw h m ^ 2) * A)
        = (tau L h * (bb L ^ 2 * ∑ m ∈ range (2 ^ h), tw h m ^ 2)) * A := by ring
    rw [h4, h2] at h1
    linarith
  have h5 : tau L h * (tau L h * (D s Q ⬝ᵥ D s Q)) ≤ tau L h * Nf h s G :=
    mul_le_mul_of_nonneg_left (hfin.trans hN) hτ.le
  rw [hadj]
  nlinarith [hcs', h5]

/-- **Deterministic core.** For every assignment of the observations to cells there is an explicit
feasible point of the SDP with the stated value. -/
theorem exists_feasible_value {n : ℕ} (h : ℕ) (s : ZMod L) (c : Fin n → ℕ) (y : Fin n → Sig L) :
    ∃ X, Feasible X ∧ obj y X = (∑ i, y i) ⬝ᵥ (∑ i, y i)
      + tau L h * (Nf h s (Gf h c y) - 2 * (Qf h (Gf h c y) ⬝ᵥ D s (∑ i, y i))) := by
  refine ⟨mk s fun i j => pm L h (c i) (c j), ?_, ?_⟩
  · exact mk_feasible s _ (fun i => pm_self _ _ _) (fun i j => pm_nonneg _ _ _ _)
      (fun i j => pm_le _ _ _ _) (form_psd h s c)
  · rw [obj_mk, form_value]

/-! ## Part D. Support function, optimal labels and the quasi-MLE upper bound -/

/-- `ℓ¹` size of a signal. -/
def n1 (y : Sig L) : ℝ := ∑ k, |y k|

/-- Best correlation of `y` with a shift of `z`. -/
noncomputable def hh (z y : Sig L) : ℝ :=
  univ.sup' ⟨(0 : ZMod L), mem_univ _⟩ fun κ => shift κ z ⬝ᵥ y

lemma le_hh (z y : Sig L) (κ : ZMod L) : shift κ z ⬝ᵥ y ≤ hh z y :=
  Finset.le_sup' (fun κ => shift κ z ⬝ᵥ y) (mem_univ κ)

lemma n1_nonneg (y : Sig L) : 0 ≤ n1 y := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma ip_le_n1 (u y : Sig L) : |u ⬝ᵥ y| ≤ ‖u‖ * n1 y := by
  simp only [dotProduct, n1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm u k) (abs_nonneg _)

lemma norm_shift_le (g : ZMod L) (u : Sig L) : ‖shift g u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun k => norm_le_pi_norm u (k - g)

lemma hh_lip (z z' y : Sig L) : hh z y ≤ hh z' y + ‖z - z'‖ * n1 y := by
  refine Finset.sup'_le _ _ fun κ _ => ?_
  have h1 := le_hh z' y κ
  have h2 := (abs_le.mp (ip_le_n1 (shift κ (z - z')) y)).2
  have h3 : ‖shift κ (z - z')‖ * n1 y ≤ ‖z - z'‖ * n1 y :=
    mul_le_mul_of_nonneg_right (norm_shift_le _ _) (n1_nonneg y)
  rw [shift_sub, sub_dotProduct] at h2
  rw [shift_sub] at h3
  linarith

lemma abs_hh_le (z y : Sig L) : |hh z y| ≤ ‖z‖ * n1 y := by
  rw [abs_le]; constructor
  · have h1 := le_hh z y 0
    rw [shift_zero] at h1
    have h2 := (abs_le.mp (ip_le_n1 z y)).1
    linarith
  · refine Finset.sup'_le _ _ fun κ _ => ?_
    exact (abs_le.mp (ip_le_n1 _ y)).2.trans
      (mul_le_mul_of_nonneg_right (norm_shift_le _ _) (n1_nonneg y))

lemma continuous_ip (u : Sig L) : Continuous fun y : Sig L => u ⬝ᵥ y := by
  simp only [dotProduct]; fun_prop

lemma continuous_hh (z : Sig L) : Continuous (hh z) := by
  unfold hh
  exact Continuous.finset_sup'_apply _ fun κ _ => continuous_ip _

lemma continuous_n1 : Continuous (n1 : Sig L → ℝ) := by unfold n1; fun_prop

/-- If all unit signals have total best correlation at most `U`, every assignment value is `≤ U²`. -/
lemma mleVal_le {n : ℕ} (y : Fin n → Sig L) (U : ℝ)
    (h : ∀ z : Sig L, z ⬝ᵥ z = 1 → ∑ i, hh z (y i) ≤ U) (κ : Fin n → ZMod L) :
    mleVal y κ ≤ U ^ 2 := by
  rw [mleVal_eq]
  set V := ∑ i, shift (κ i) (y i) with hV
  rcases (ip_self_nonneg V).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · set r := Real.sqrt (V ⬝ᵥ V) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 h0
    have hrr : r * r = V ⬝ᵥ V := Real.mul_self_sqrt h0.le
    have hz : (r⁻¹ • V) ⬝ᵥ (r⁻¹ • V) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrr]; field_simp
    have h1 := h _ hz
    have h2 : r ≤ ∑ i, hh (r⁻¹ • V) (y i) := by
      have e : r = (r⁻¹ • V) ⬝ᵥ V := by
        rw [smul_dotProduct, smul_eq_mul, ← hrr]; field_simp
      calc r = (r⁻¹ • V) ⬝ᵥ V := e
        _ = ∑ i, (r⁻¹ • V) ⬝ᵥ shift (κ i) (y i) := by conv_lhs => rw [hV, dotProduct_sum]
        _ ≤ _ := Finset.sum_le_sum fun i _ => by
          have := le_hh (r⁻¹ • V) (y i) (-κ i)
          rwa [ip_shift_left, neg_neg] at this
    have h3 : r ≤ U := h2.trans h1
    rw [← hrr]
    nlinarith

/-! ### A measurable optimal label -/

lemma exists_label (z y : Sig L) : ∃ m : ℕ, ∀ κ, shift κ z ⬝ᵥ y ≤ shift (m : ZMod L) z ⬝ᵥ y := by
  obtain ⟨κ, _, h⟩ := Finset.exists_max_image univ (fun κ => shift κ z ⬝ᵥ y) ⟨(0 : ZMod L), mem_univ _⟩
  exact ⟨κ.val, fun κ' => by rw [ZMod.natCast_zmod_val]; exact h κ' (mem_univ _)⟩

open Classical in
/-- Least optimal label, as a natural number. -/
noncomputable def lab (z y : Sig L) : ℕ := Nat.find (exists_label z y)

lemma lab_spec (z y : Sig L) (κ : ZMod L) : shift κ z ⬝ᵥ y ≤ shift (lab z y : ZMod L) z ⬝ᵥ y := by
  classical exact Nat.find_spec (exists_label z y) κ

lemma measurable_lab (z : Sig L) : Measurable (lab z) := by
  classical
  refine measurable_find (exists_label z) fun m => ?_
  have : {y : Sig L | ∀ κ, shift κ z ⬝ᵥ y ≤ shift (m : ZMod L) z ⬝ᵥ y}
      = ⋂ κ, {y : Sig L | shift κ z ⬝ᵥ y ≤ shift (m : ZMod L) z ⬝ᵥ y} := by
    ext y; simp
  rw [this]
  exact MeasurableSet.iInter fun κ =>
    (isClosed_le (continuous_ip _) (continuous_ip _)).measurableSet

/-- The gauge-fixed observation. -/
noncomputable def gf (z y : Sig L) : Sig L := shift (-(lab z y : ZMod L)) y

lemma hh_eq_lab (z y : Sig L) : hh z y = shift (lab z y : ZMod L) z ⬝ᵥ y :=
  le_antisymm (Finset.sup'_le _ _ fun κ _ => lab_spec z y κ) (le_hh z y _)

lemma ip_gf (z y : Sig L) : z ⬝ᵥ gf z y = hh z y := by
  rw [hh_eq_lab, ip_shift_left, gf]

lemma measurable_gf (z : Sig L) : Measurable (gf z) := by
  refine measurable_pi_iff.2 fun k => ?_
  have h : Measurable fun p : Sig L × ℕ => p.1 (k + (p.2 : ZMod L)) :=
    measurable_from_prod_countable_left fun m =>
      (measurable_pi_apply (k + (m : ZMod L)) : Measurable fun y : Sig L => y (k + (m : ZMod L)))
  have := h.comp (measurable_id.prodMk (measurable_lab z))
  simpa [gf, shift, Function.comp_def] using this

lemma abs_le_n1 (y : Sig L) (k : ZMod L) : |y k| ≤ n1 y :=
  Finset.single_le_sum (f := fun k => |y k|) (fun _ _ => abs_nonneg _) (mem_univ k)

/-! ## Part E. Gaussian law: density lower bound and thin slabs -/

/-- Law of one observation in the gauge of the true shift: independent `N(x_k, v)` coordinates. -/
noncomputable def law (x : Sig L) (v : ℝ≥0) : Measure (Sig L) :=
  Measure.pi fun k => gaussianReal (x k) v

instance (x : Sig L) (v : ℝ≥0) : IsProbabilityMeasure (law x v) := by
  unfold law; infer_instance

lemma law_eq_withDensity (x : Sig L) {v : ℝ≥0} (hv : v ≠ 0) :
    law x v = (volume : Measure (Sig L)).withDensity
      fun y => ENNReal.ofReal (∏ k, gaussianPDFReal (x k) v (y k)) := by
  unfold law
  refine (Measure.pi_eq fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hr : (volume : Measure (Sig L)).restrict (Set.univ.pi s)
      = Measure.pi fun k => (volume : Measure ℝ).restrict (s k) := by
    rw [volume_pi]; exact Measure.restrict_pi_pi _ _
  have hint : Integrable (fun y : Sig L => ∏ k, gaussianPDFReal (x k) v (y k))
      ((volume : Measure (Sig L)).restrict (Set.univ.pi s)) := by
    rw [hr]
    exact Integrable.fintype_prod (f := fun k y => gaussianPDFReal (x k) v y)
      fun k => (integrable_gaussianPDFReal (x k) v).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun y => Finset.prod_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _), hr,
    integral_fintype_prod_eq_prod (fun k y => gaussianPDFReal (x k) v y),
    ENNReal.ofReal_prod_of_nonneg fun k _ => integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _]
  exact Finset.prod_congr rfl fun k _ => (gaussianReal_apply_eq_integral (x k) hv (s k)).symm

/-- On bounded sets the law dominates a positive multiple of Lebesgue measure. -/
lemma law_lower (x : Sig L) {v : ℝ≥0} (hv : v ≠ 0) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Set (Sig L), MeasurableSet S → S ⊆ Metric.closedBall 0 R →
      ENNReal.ofReal c * volume S ≤ law x v S := by
  have hcont : Continuous fun y : Sig L => ∏ k, gaussianPDFReal (x k) v (y k) := by
    unfold gaussianPDFReal; fun_prop
  rcases (Metric.closedBall (0 : Sig L) R).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun S _ hS => ?_⟩
    rw [he] at hS
    simp [Set.subset_empty_iff.1 hS]
  · obtain ⟨y0, _, hmin⟩ := (isCompact_closedBall (0 : Sig L) R).exists_isMinOn hne hcont.continuousOn
    refine ⟨∏ k, gaussianPDFReal (x k) v (y0 k),
      Finset.prod_pos fun k _ => gaussianPDFReal_pos _ _ _ hv, fun S hS hSub => ?_⟩
    rw [law_eq_withDensity x hv, withDensity_apply _ hS, ← setLIntegral_const]
    refine setLIntegral_mono' hS fun y hy => ENNReal.ofReal_le_ofReal (hmin (hSub hy))

lemma law_open_pos (x : Sig L) {v : ℝ≥0} (hv : v ≠ 0) {U : Set (Sig L)} (hU : IsOpen U)
    (hne : U.Nonempty) : law x v U ≠ 0 := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU y hy
  obtain ⟨c, hc, h⟩ := law_lower x hv (‖y‖ + r)
  have hsub : Metric.ball y r ⊆ Metric.closedBall 0 (‖y‖ + r) := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    have : ‖w - y‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
    calc ‖w‖ = ‖y + (w - y)‖ := by rw [add_sub_cancel]
      _ ≤ ‖y‖ + ‖w - y‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have h1 := h _ measurableSet_ball hsub
  have h2 : 0 < ENNReal.ofReal c * volume (Metric.ball y r) :=
    ENNReal.mul_pos (by simpa using hc) (Metric.measure_ball_pos volume y hr).ne'
  exact (h2.trans_le (h1.trans (measure_mono hb))).ne'

lemma integrable_coord (x : Sig L) (v : ℝ≥0) (k : ZMod L) :
    Integrable (fun y : Sig L => y k) (law x v) := by
  have h : Integrable (id : ℝ → ℝ) (gaussianReal (x k) v) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  exact (measurePreserving_eval (fun k => gaussianReal (x k) v) k).integrable_comp_of_integrable h

lemma integrable_n1 (x : Sig L) (v : ℝ≥0) : Integrable n1 (law x v) := by
  unfold n1
  exact integrable_finsetSum _ fun k _ => (integrable_coord x v k).abs

/-! ### Volume of thin slabs -/

/-- Thin slabs near a hyperplane point have volume at least proportional to their thickness. -/
lemma slab (w v : Sig L) (hw : w ≠ 0) (hwv : w ⬝ᵥ v = 0) (r : ℝ) (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ p : ℝ, 0 < p ∧ ∀ m : ℕ,
      ENNReal.ofReal (p / 2 ^ m) ≤ volume (Metric.ball v r ∩
        {y : Sig L | ρ / 2 ^ (m + 1) < w ⬝ᵥ y ∧ w ⬝ᵥ y ≤ ρ / 2 ^ m}) := by
  have hww : 0 < w ⬝ᵥ w := by
    rcases (ip_self_nonneg w).eq_or_lt with h | h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) hw
    · exact h
  set e : Sig L := (w ⬝ᵥ w)⁻¹ • w with he
  have hwe : w ⬝ᵥ e = 1 := by rw [he, dotProduct_smul, smul_eq_mul]; field_simp
  have hene : 0 < ‖e‖ := by
    rw [norm_pos_iff]; intro h; rw [h, dotProduct_zero] at hwe; exact zero_ne_one hwe
  set ρ : ℝ := r / (2 * ‖e‖) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρe : ρ * ‖e‖ = r / 2 := by rw [hρ]; field_simp
  have hcw := continuous_ip w
  -- the reference region
  set H : Set (Sig L) := Metric.ball v (r / 2) ∩ {y | 0 < w ⬝ᵥ y ∧ w ⬝ᵥ y < ρ} with hH
  have hHo : IsOpen H := Metric.isOpen_ball.inter
    ((isOpen_lt continuous_const hcw).and (isOpen_lt hcw continuous_const))
  have hHne : H.Nonempty := by
    refine ⟨v + (ρ / 2) • e, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith
    · have : w ⬝ᵥ (v + (ρ / 2) • e) = ρ / 2 := by
        rw [dotProduct_add, dotProduct_smul, hwv, hwe]; simp
      exact ⟨by rw [this]; positivity, by rw [this]; linarith⟩
  have hHpos : 0 < volume H := hHo.measure_pos volume hHne
  have hHfin : volume H ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hHreal : 0 < (volume H).toReal := ENNReal.toReal_pos hHpos.ne' hHfin
  refine ⟨ρ, hρ0, (volume H).toReal / 2, by positivity, fun m => ?_⟩
  set N : ℕ := 2 ^ (m + 1) with hN
  have hN0 : (0 : ℝ) < N := by rw [hN]; positivity
  set T : Set (Sig L) := Metric.ball v r ∩ {y | ρ / 2 ^ (m + 1) < w ⬝ᵥ y ∧ w ⬝ᵥ y ≤ ρ / 2 ^ m} with hT
  have hNe : (2 : ℝ) ^ (m + 1) = N := by rw [hN]; push_cast; rfl
  -- translates of `T` cover `H`
  have hcover : H ⊆ ⋃ j ∈ range N, (fun y => ((ρ / N) * (1 - (j : ℝ))) • e + y) ⁻¹' T := by
    rintro y ⟨hyb, hy0, hyρ⟩
    -- choose the slab index
    set q := w ⬝ᵥ y with hq
    have hδ : 0 < ρ / N := by positivity
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, (j : ℝ) * (ρ / N) < q ∧ q ≤ ((j : ℝ) + 1) * (ρ / N) := by
      have hc : 0 < ⌈q / (ρ / N)⌉₊ := Nat.ceil_pos.2 (by positivity)
      refine ⟨⌈q / (ρ / N)⌉₊ - 1, ?_, ?_⟩
      · have h1 : ((⌈q / (ρ / N)⌉₊ - 1 : ℕ) : ℝ) = (⌈q / (ρ / N)⌉₊ : ℝ) - 1 := by
          rw [Nat.cast_sub hc]; simp
        have h2 := Nat.ceil_lt_add_one (a := q / (ρ / N)) (by positivity)
        rw [h1, ← lt_div_iff₀ hδ]; linarith
      · have h1 : ((⌈q / (ρ / N)⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈q / (ρ / N)⌉₊ : ℝ) := by
          rw [Nat.cast_sub hc]; simp
        rw [h1, ← div_le_iff₀ hδ]; exact Nat.le_ceil _
    have hjN : j < N := by
      have : (j : ℝ) * (ρ / N) < N * (ρ / N) := by
        have : (N : ℝ) * (ρ / N) = ρ := by field_simp
        rw [this]; exact hj1.trans hyρ
      exact_mod_cast lt_of_mul_lt_mul_right this hδ.le
    simp only [Set.mem_iUnion]
    refine ⟨j, Finset.mem_range.2 hjN, ?_⟩
    have hval : w ⬝ᵥ (((ρ / N) * (1 - (j : ℝ))) • e + y) = (ρ / N) * (1 - j) + q := by
      rw [dotProduct_add, dotProduct_smul, hwe, smul_eq_mul, mul_one]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hyb ⊢
      have h1 : ‖((ρ / N) * (1 - (j : ℝ))) • e‖ ≤ r / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
        have hj' : |1 - (j : ℝ)| ≤ N := by
          have a1 : (j : ℝ) ≤ N := by exact_mod_cast hjN.le
          have a2 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (m + 1))
          have a3 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          rw [abs_le]; constructor <;> linarith
        calc ρ / N * |1 - (j : ℝ)| * ‖e‖ ≤ ρ / N * N * ‖e‖ := by gcongr
          _ = ρ * ‖e‖ := by field_simp
          _ = r / 2 := hρe
      calc ‖((ρ / N) * (1 - (j : ℝ))) • e + y - v‖
          = ‖((ρ / N) * (1 - (j : ℝ))) • e + (y - v)‖ := by rw [add_sub_assoc]
        _ ≤ ‖((ρ / N) * (1 - (j : ℝ))) • e‖ + ‖y - v‖ := norm_add_le _ _
        _ < r := by linarith
    · have h2 : ρ / 2 ^ m = 2 * (ρ / N) := by rw [← hNe, pow_succ]; field_simp
      have e1 : (j : ℝ) * (ρ / N) = ρ / N * j := mul_comm _ _
      constructor
      · rw [hval, hNe]; nlinarith
      · rw [hval, h2]; nlinarith
  have hvol : volume H ≤ N * volume T := by
    calc volume H ≤ volume (⋃ j ∈ range N, (fun y => ((ρ / N) * (1 - (j : ℝ))) • e + y) ⁻¹' T) :=
          measure_mono hcover
      _ ≤ ∑ j ∈ range N, volume ((fun y => ((ρ / N) * (1 - (j : ℝ))) • e + y) ⁻¹' T) :=
          measure_biUnion_finset_le _ _
      _ = ∑ j ∈ range N, volume T :=
          Finset.sum_congr rfl fun j _ => measure_preimage_add _ _ _
      _ = N * volume T := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hTfin : volume T ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hreal : (volume H).toReal ≤ N * (volume T).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hTfin) hvol
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  rw [ENNReal.ofReal_le_iff_le_toReal hTfin]
  have h3 : (volume H).toReal / 2 / 2 ^ m = (volume H).toReal / N := by
    rw [← hNe, pow_succ]; field_simp
  rw [h3, div_le_iff₀ hN0]
  linarith

/-! ## Part F. Population analysis -/

/-- Population objective `F(z) = E max_κ ⟨R_κ z, y⟩`. -/
noncomputable def Fp (x : Sig L) (v : ℝ≥0) (z : Sig L) : ℝ := ∫ y, hh z y ∂(law x v)

lemma integrable_hh (x : Sig L) (v : ℝ≥0) (z : Sig L) : Integrable (hh z) (law x v) :=
  ((integrable_n1 x v).const_mul ‖z‖).mono' (continuous_hh z).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact abs_hh_le z y)

lemma Fp_lip (x : Sig L) (v : ℝ≥0) (z z' : Sig L) :
    Fp x v z ≤ Fp x v z' + ‖z - z'‖ * ∫ y, n1 y ∂(law x v) := by
  rw [Fp, Fp, ← integral_const_mul, ← integral_add (integrable_hh x v z')
    ((integrable_n1 x v).const_mul _)]
  exact integral_mono (integrable_hh x v z)
    ((integrable_hh x v z').add ((integrable_n1 x v).const_mul _)) fun y => hh_lip z z' y

lemma continuous_Fp (x : Sig L) (v : ℝ≥0) : Continuous (Fp x v) := by
  have hM : 0 ≤ ∫ y, n1 y ∂(law x v) := integral_nonneg fun y => n1_nonneg y
  refine (LipschitzWith.of_dist_le_mul (K := (∫ y, n1 y ∂(law x v)).toNNReal) fun z z' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hM, abs_le]
  have h1 := Fp_lip x v z z'
  have h2 := Fp_lip x v z' z
  rw [norm_sub_rev] at h2
  constructor <;> linarith

lemma isCompact_sphere : IsCompact {z : Sig L | z ⬝ᵥ z = 1} := by
  refine (isCompact_closedBall (0 : Sig L) 1).of_isClosed_subset ?_ ?_
  · exact isClosed_eq (by simp only [dotProduct]; fun_prop) continuous_const
  · intro z hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    have hz' : z ⬝ᵥ z = 1 := hz
    have h : z k * z k ≤ 1 := by
      rw [← hz']
      exact Finset.single_le_sum (f := fun k => z k * z k) (fun _ _ => mul_self_nonneg _) (mem_univ k)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith

lemma exists_opt (x : Sig L) (v : ℝ≥0) :
    ∃ z : Sig L, z ⬝ᵥ z = 1 ∧ ∀ z', z' ⬝ᵥ z' = 1 → Fp x v z' ≤ Fp x v z := by
  have hne : {z : Sig L | z ⬝ᵥ z = 1}.Nonempty :=
    ⟨Pi.single 0 1, by
      change (Pi.single 0 1 : Sig L) ⬝ᵥ Pi.single 0 1 = 1
      simp⟩
  obtain ⟨z, hz, hmax⟩ := isCompact_sphere.exists_isMaxOn hne (continuous_Fp x v).continuousOn
  exact ⟨z, hz, fun z' hz' => hmax (show z' ∈ {z : Sig L | z ⬝ᵥ z = 1} from hz')⟩

lemma Fp_nonneg (x : Sig L) (v : ℝ≥0) {z : Sig L} (hz : z ⬝ᵥ z = 1)
    (hopt : ∀ z', z' ⬝ᵥ z' = 1 → Fp x v z' ≤ Fp x v z) : 0 ≤ Fp x v z := by
  have h1 := hopt (-z) (by rw [neg_dotProduct_neg]; exact hz)
  have h2 : 0 ≤ Fp x v z + Fp x v (-z) := by
    rw [Fp, Fp, ← integral_add (integrable_hh x v z) (integrable_hh x v (-z))]
    refine integral_nonneg fun y => ?_
    have a1 := le_hh z y 0
    have a2 := le_hh (-z) y 0
    rw [shift_zero] at a1 a2
    rw [neg_dotProduct] at a2
    simp only [Pi.zero_apply, Pi.add_apply]
    linarith
  linarith

/-- Any measurable selection of optimal shifts has mean `F(z*) z*`. -/
lemma opt_mean (x : Sig L) (v : ℝ≥0) {z : Sig L} (hz : z ⬝ᵥ z = 1)
    (hopt : ∀ z', z' ⬝ᵥ z' = 1 → Fp x v z' ≤ Fp x v z) (Λ : Sig L → Sig L) (hm : Measurable Λ)
    (hs : ∀ y, ∃ κ, Λ y = shift κ y) (hΛ : ∀ y, z ⬝ᵥ Λ y = hh z y) :
    (∀ k, Integrable (fun y => Λ y k) (law x v)) ∧
      (fun k => ∫ y, Λ y k ∂(law x v)) = Fp x v z • z := by
  have hint : ∀ k, Integrable (fun y => Λ y k) (law x v) := fun k =>
    (integrable_n1 x v).mono' ((measurable_pi_apply k).comp hm).aestronglyMeasurable
      (ae_of_all _ fun y => by
        obtain ⟨κ, hκ⟩ := hs y
        rw [Real.norm_eq_abs, hκ]; exact abs_le_n1 y _)
  refine ⟨hint, ?_⟩
  set a : Sig L := fun k => ∫ y, Λ y k ∂(law x v) with ha
  have lin : ∀ u : Sig L, u ⬝ᵥ a = ∫ y, u ⬝ᵥ Λ y ∂(law x v) := by
    intro u
    simp only [dotProduct, ha]
    rw [integral_finsetSum _ fun k _ => (hint k).const_mul _]
    exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
  have hza : z ⬝ᵥ a = Fp x v z := by rw [lin, Fp]; simp only [hΛ]
  have hua : ∀ u : Sig L, u ⬝ᵥ u = 1 → u ⬝ᵥ a ≤ Fp x v z := by
    intro u hu
    refine le_trans ?_ (hopt u hu)
    rw [lin, Fp]
    refine integral_mono ?_ (integrable_hh x v u) fun y => ?_
    · simp only [dotProduct]
      exact integrable_finsetSum _ fun k _ => (hint k).const_mul _
    · obtain ⟨κ, hκ⟩ := hs y
      have := le_hh u y (-κ)
      rw [ip_shift_left, neg_neg] at this
      simp only [hκ]; exact this
  have hF := Fp_nonneg x v hz hopt
  have haa : a ⬝ᵥ a ≤ Fp x v z ^ 2 := by
    rcases (ip_self_nonneg a).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · set r := Real.sqrt (a ⬝ᵥ a) with hr
      have hr0 : 0 < r := Real.sqrt_pos.2 h0
      have hrr : r * r = a ⬝ᵥ a := Real.mul_self_sqrt h0.le
      have h1 := hua (r⁻¹ • a) (by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrr]; field_simp)
      have e : (r⁻¹ • a) ⬝ᵥ a = r := by
        rw [smul_dotProduct, smul_eq_mul, ← hrr]; field_simp
      rw [e] at h1
      rw [← hrr]; nlinarith
  have hzero : (a - Fp x v z • z) ⬝ᵥ (a - Fp x v z • z) = 0 := by
    refine le_antisymm ?_ (ip_self_nonneg _)
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm a z, hza, hz]
    nlinarith
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 hzero)

/-- The optimal direction has trivial stabiliser. -/
lemma nondegenerate (x : Sig L) {v : ℝ≥0} (hv : v ≠ 0) {z : Sig L} (hz : z ⬝ᵥ z = 1)
    (hopt : ∀ z', z' ⬝ᵥ z' = 1 → Fp x v z' ≤ Fp x v z) (s : ZMod L) (hs : s ≠ 0) :
    shift s z ≠ z := by
  classical
  intro hstab
  have g0 := opt_mean x v hz hopt (gf z) (measurable_gf z) (fun y => ⟨_, rfl⟩) (ip_gf z)
  -- one-sided comparison at every coordinate
  have key : ∀ k, ∀ᵐ y ∂(law x v), gf z y (k + s) ≤ gf z y k := by
    intro k
    set B : Set (Sig L) := {y | gf z y k < gf z y (k + s)} with hB
    have hBm : MeasurableSet B := measurableSet_lt
      ((measurable_pi_apply k).comp (measurable_gf z))
      ((measurable_pi_apply (k + s)).comp (measurable_gf z))
    set Λ : Sig L → Sig L := fun y => if y ∈ B then shift (-s) (gf z y) else gf z y with hΛd
    have hshm : Measurable fun y => shift (-s) (gf z y) :=
      measurable_pi_iff.2 fun j => (measurable_pi_apply (j - -s)).comp (measurable_gf z)
    have hΛm : Measurable Λ := Measurable.ite hBm hshm (measurable_gf z)
    have g1 := opt_mean x v hz hopt Λ hΛm
      (fun y => by
        by_cases h : y ∈ B
        · exact ⟨-s + -(lab z y : ZMod L), by simp only [hΛd, if_pos h, gf, shift_shift]⟩
        · exact ⟨-(lab z y : ZMod L), by simp only [hΛd, if_neg h, gf]⟩)
      (fun y => by
        by_cases h : y ∈ B
        · simp only [hΛd, if_pos h]
          rw [← ip_shift_left, hstab, ip_gf]
        · simp only [hΛd, if_neg h]; exact ip_gf z y)
    have heq : ∫ y, Λ y k ∂(law x v) = ∫ y, gf z y k ∂(law x v) := by
      have := g1.2.trans g0.2.symm
      exact congrFun this k
    have hdiff : ∫ y, (Λ y k - gf z y k) ∂(law x v) = 0 := by
      rw [integral_sub (g1.1 k) (g0.1 k), heq, sub_self]
    have hval : ∀ y, Λ y k - gf z y k = if y ∈ B then gf z y (k + s) - gf z y k else 0 := by
      intro y
      by_cases h : y ∈ B
      · simp only [hΛd, if_pos h, shift, sub_neg_eq_add]
      · simp only [hΛd, if_neg h, sub_self]
    have hnn : 0 ≤ fun y => Λ y k - gf z y k := by
      intro y
      simp only [Pi.zero_apply, hval]
      split_ifs with h
      · have h' : gf z y k < gf z y (k + s) := h
        linarith
      · exact le_rfl
    have hae := (integral_eq_zero_iff_of_nonneg hnn ((g1.1 k).sub (g0.1 k))).1 hdiff
    filter_upwards [hae] with y hy
    by_contra hcon
    push Not at hcon
    have hyB : y ∈ B := hcon
    have h1 := hval y
    rw [if_pos hyB] at h1
    have h2 : Λ y k - gf z y k = 0 := hy
    linarith
  -- sum of the differences vanishes, hence equality everywhere
  have all : ∀ᵐ y ∂(law x v), ∀ k, gf z y (k + s) = gf z y k := by
    have h := ae_all_iff.2 key
    filter_upwards [h] with y hy
    have hsum : ∑ k, (gf z y k - gf z y (k + s)) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact (Fintype.sum_equiv (Equiv.addRight s) _ _ fun k => rfl).symm
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.2 (hy k)).1 hsum k (mem_univ k)
    linarith
  have hopen : IsOpen {y : Sig L | y s ≠ y 0} :=
    isOpen_ne_fun (continuous_apply s) (continuous_apply 0)
  have hne : {y : Sig L | y s ≠ y 0}.Nonempty := by
    refine ⟨Pi.single s 1, ?_⟩
    change (Pi.single s 1 : Sig L) s ≠ (Pi.single s 1 : Sig L) 0
    simp [Pi.single_apply, hs.symm]
  refine law_open_pos x hv hopen hne ?_
  rw [← nonpos_iff_eq_zero]
  refine le_trans (measure_mono fun y hy => ?_) (le_of_eq (ae_iff.1 all))
  change ¬ ∀ k, gf z y (k + s) = gf z y k
  intro hall
  have h1 := hall (-(lab z y : ZMod L))
  simp only [gf, shift] at h1
  have e1 : -(lab z y : ZMod L) + s - -(lab z y : ZMod L) = s := by ring
  have e2 : -(lab z y : ZMod L) - -(lab z y : ZMod L) = 0 := by ring
  rw [e1, e2] at h1
  exact hy h1

/-! ### Geometry of a two-label tie -/

lemma one_two_ne (hL : 3 ≤ L) : (1 : ZMod L) ≠ 0 ∧ (2 : ZMod L) ≠ 0 ∧ (2 : ZMod L) ≠ 1 := by
  have h1 : (1 : ZMod L) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 1 L).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd one_pos this
    omega
  have h2 : (2 : ZMod L) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 L).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos this
    omega
  refine ⟨h1, h2, fun h => h1 ?_⟩
  have : (2 : ZMod L) = 1 + 1 := by norm_num
  rw [this] at h
  simpa using h

lemma exists_dir (hL : 3 ≤ L) (s : ZMod L) (hs : s ≠ 0) (w : Sig L) (hw : w ≠ 0) :
    ∃ d : Sig L, w ⬝ᵥ d = 0 ∧ shift s d ≠ d := by
  by_contra hcon
  push Not at hcon
  have hww : w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_self_eq_zero.1 h)
  have key : ∀ f : Sig L, D s f = (w ⬝ᵥ f / w ⬝ᵥ w) • D s w := by
    intro f
    have h0 : w ⬝ᵥ (f - (w ⬝ᵥ f / w ⬝ᵥ w) • w) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; field_simp; ring
    have h1 := hcon _ h0
    have h2 : D s (f - (w ⬝ᵥ f / w ⬝ᵥ w) • w) = 0 := by rw [D, h1, sub_self]
    rw [D_sub, D_smul, sub_eq_zero] at h2
    exact h2
  obtain ⟨n1', n2, n21⟩ := one_two_ne hL
  set q := D s w with hq
  have D0 := key (Pi.single 0 1)
  have D1 := key (Pi.single 1 1)
  set a := w ⬝ᵥ (Pi.single 0 1 : Sig L) / w ⬝ᵥ w with ha
  set b := w ⬝ᵥ (Pi.single 1 1 : Sig L) / w ⬝ᵥ w with hb
  have ev0 : ∀ k, (if k = 0 then (1 : ℝ) else 0) - (if k = s then 1 else 0) = a * q k := by
    intro k
    have := congrFun D0 k
    simp only [D, Pi.sub_apply, shift, Pi.single_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero (a := k)] at this
    exact this
  have ev1 : ∀ k, (if k = 1 then (1 : ℝ) else 0) - (if k = 1 + s then 1 else 0) = b * q k := by
    intro k
    have := congrFun D1 k
    simp only [D, Pi.sub_apply, shift, Pi.single_apply, Pi.smul_apply, smul_eq_mul] at this
    have e : (k - s = 1) = (k = 1 + s) :=
      propext ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    simp only [e] at this
    linarith
  have ha0 : a ≠ 0 := by
    intro h
    have := ev0 0
    simp [h, hs.symm] at this
  have qz : ∀ k, k ≠ 0 → k ≠ s → q k = 0 := by
    intro k h0 h1
    have := ev0 k
    simp only [if_neg h0, if_neg h1, sub_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left ha0
  have q1 : q 1 ≠ 0 := by
    intro h
    have := ev1 1
    have hne : (1 : ZMod L) ≠ 1 + s := fun e => hs (by simpa using e)
    simp [h, hs] at this
  have s1 : (1 : ZMod L) = s := by
    by_contra h
    exact q1 (qz 1 n1' h)
  have q2 : q (1 + s) ≠ 0 := by
    intro h
    have := ev1 (1 + s)
    simp [h, hs] at this
  have e2 : (1 : ZMod L) + s = 2 := by rw [← s1]; norm_num
  rw [e2] at q2
  exact q2 (qz 2 n2 (by rw [← s1]; exact n21))

lemma geometry (hL : 3 ≤ L) {z : Sig L} (hz : z ⬝ᵥ z = 1) (hnd : ∀ s, s ≠ 0 → shift s z ≠ z) :
    ∃ s : ZMod L, s ≠ 0 ∧ ∃ p : Sig L, D s z ⬝ᵥ p = 0 ∧ ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ, 0 < c ∧
      (∀ y ∈ Metric.ball p r, ∀ l, l ≠ 0 → l ≠ s → 0 < D l z ⬝ᵥ y) ∧
      (∀ y ∈ Metric.ball p r, ∀ y' ∈ Metric.ball p r, c ≤ y ⬝ᵥ D s y') := by
  classical
  obtain ⟨n1', _, _⟩ := one_two_ne hL
  -- nearest orbit point
  obtain ⟨s, hsmem, hsmax⟩ := Finset.exists_max_image (univ.erase (0 : ZMod L))
    (fun l => z ⬝ᵥ shift l z) ⟨1, by simp [n1']⟩
  have hs : s ≠ 0 := Finset.ne_of_mem_erase hsmem
  have hmax : ∀ l, l ≠ 0 → z ⬝ᵥ shift l z ≤ z ⬝ᵥ shift s z := fun l hl =>
    hsmax l (by simp [hl])
  have hw : D s z ≠ 0 := fun h => hnd s hs (sub_eq_zero.1 h).symm
  have hlt : z ⬝ᵥ shift s z < 1 := by
    have h1 : 0 < D s z ⬝ᵥ D s z := by
      rcases (ip_self_nonneg (D s z)).eq_or_lt with h | h
      · exact absurd (dotProduct_self_eq_zero.1 h.symm) hw
      · exact h
    rw [← ip_D_self, D, dotProduct_sub, hz] at h1
    linarith
  set v0 : Sig L := z + shift s z with hv0
  have val : ∀ l, D l z ⬝ᵥ v0 = 1 + z ⬝ᵥ shift s z - z ⬝ᵥ shift l z - z ⬝ᵥ shift (-l + s) z := by
    intro l
    simp only [hv0, D, sub_dotProduct, dotProduct_add]
    rw [ip_shift_left l z (shift s z), shift_shift, dotProduct_comm (shift l z) z, hz]; ring
  have v0s : D s z ⬝ᵥ v0 = 0 := by
    rw [val, neg_add_cancel, shift_zero, hz]; ring
  have v0l : ∀ l, l ≠ 0 → l ≠ s → 0 < D l z ⬝ᵥ v0 := by
    intro l h0 h1
    have a1 := hmax l h0
    have a2 := hmax (-l + s) (fun h => h1 (by linear_combination -h))
    rw [val]; linarith
  -- perturb inside the hyperplane to break the remaining symmetry
  obtain ⟨p, hps, hpl, hpne⟩ : ∃ p : Sig L, D s z ⬝ᵥ p = 0 ∧
      (∀ l, l ≠ 0 → l ≠ s → 0 < D l z ⬝ᵥ p) ∧ shift s p ≠ p := by
    by_cases hsym : shift s v0 = v0
    · obtain ⟨d, hd0, hd1⟩ := exists_dir hL s hs (D s z) hw
      have hev : ∀ᶠ θ : ℝ in 𝓝 0, ∀ l, l ≠ 0 → l ≠ s → 0 < D l z ⬝ᵥ (v0 + θ • d) := by
        refine eventually_all.2 fun l => ?_
        by_cases h0 : l = 0
        · exact Eventually.of_forall fun θ h => absurd h0 h
        by_cases h1 : l = s
        · exact Eventually.of_forall fun θ _ h => absurd h1 h
        have hc : Continuous fun θ : ℝ => D l z ⬝ᵥ (v0 + θ • d) := by
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
        have hp : 0 < D l z ⬝ᵥ (v0 + (0 : ℝ) • d) := by rw [zero_smul, add_zero]; exact v0l l h0 h1
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with θ hθ _ _ using hθ
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have hθ := hball (y := ε / 2) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
      refine ⟨v0 + (ε / 2) • d, ?_, hθ, ?_⟩
      · rw [dotProduct_add, dotProduct_smul, v0s, hd0]; simp
      · intro h
        rw [shift_add, shift_smul, hsym, add_right_inj] at h
        exact hd1 (smul_right_injective _ (by positivity : ε / 2 ≠ 0) h)
    · exact ⟨v0, v0s, v0l, hsym⟩
  have hDp : 0 < p ⬝ᵥ D s p := by
    have h1 : 0 < D s p ⬝ᵥ D s p := by
      rcases (ip_self_nonneg (D s p)).eq_or_lt with h | h
      · exact absurd (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h.symm)).symm hpne
      · exact h
    rw [← ip_D_self] at h1; linarith
  have ev1 : ∀ᶠ y in 𝓝 p, ∀ l, l ≠ 0 → l ≠ s → 0 < D l z ⬝ᵥ y := by
    refine eventually_all.2 fun l => ?_
    by_cases h0 : l = 0
    · exact Eventually.of_forall fun θ h => absurd h0 h
    by_cases h1 : l = s
    · exact Eventually.of_forall fun θ _ h => absurd h1 h
    filter_upwards [(continuous_ip (D l z)).continuousAt.eventually (lt_mem_nhds (hpl l h0 h1))]
      with y hy _ _ using hy
  have hc2 : Continuous fun q : Sig L × Sig L => q.1 ⬝ᵥ D s q.2 := by
    simp only [dotProduct, D, shift, Pi.sub_apply]; fun_prop
  have ev2 : ∀ᶠ q : Sig L × Sig L in 𝓝 (p, p), p ⬝ᵥ D s p / 2 < q.1 ⬝ᵥ D s q.2 :=
    hc2.continuousAt.eventually (lt_mem_nhds (show p ⬝ᵥ D s p / 2 < p ⬝ᵥ D s p by linarith))
  obtain ⟨r1, hr1, h1⟩ := Metric.eventually_nhds_iff.1 ev1
  obtain ⟨r2, hr2, h2⟩ := Metric.eventually_nhds_iff.1 ev2
  refine ⟨s, hs, p, hps, min r1 r2, lt_min hr1 hr2, p ⬝ᵥ D s p / 2, by linarith, ?_, ?_⟩
  · intro y hy
    exact h1 ((Metric.mem_ball.1 hy).trans_le (min_le_left _ _))
  · intro y hy y' hy'
    refine (h2 (y := (y, y')) ?_).le
    rw [Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.1 hy).trans_le (min_le_right _ _))
      ((Metric.mem_ball.1 hy').trans_le (min_le_right _ _))

/-! ## Part G. Strict population gap -/

/-- Limit value of the perturbed SDP point, per squared sample size. -/
noncomputable def Phi (h : ℕ) (s : ZMod L) (S : Sig L) (G : ℕ → Sig L) : ℝ :=
  S ⬝ᵥ S + tau L h * (Nf h s G - 2 * (Qf h G ⬝ᵥ D s S))

/-- **Population gap.** The limit of the SDP value strictly exceeds the limit of the quasi-MLE. -/
theorem population_gap (hL : 3 ≤ L) (x : Sig L) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ z : Sig L, z ⬝ᵥ z = 1 ∧ (∀ z', z' ⬝ᵥ z' = 1 → Fp x v z' ≤ Fp x v z) ∧
      ∃ (s : ZMod L) (h : ℕ) (T : ℕ → Set (Sig L)), (∀ m, MeasurableSet (T m)) ∧
        (∀ m k, m ≠ k → Disjoint (T m) (T k)) ∧
        Fp x v z ^ 2 < Phi h s (fun k => ∫ y, gf z y k ∂(law x v))
          (fun m => tw h m • fun k => ∫ y in T m, gf z y k ∂(law x v)) := by
  classical
  obtain ⟨z, hz, hopt⟩ := exists_opt x v
  have hF := Fp_nonneg x v hz hopt
  obtain ⟨s, hs, p, hps, r, hr, c, hc, hgeo1, hgeo2⟩ :=
    geometry hL hz (fun s hs => nondegenerate x hv hz hopt s hs)
  have hw : D s z ≠ 0 := fun h => nondegenerate x hv hz hopt s hs (sub_eq_zero.1 h).symm
  obtain ⟨ρ, hρ, p0, hp0, hslab⟩ := slab (D s z) p hw hps r hr
  obtain ⟨c1, hc1, hlow⟩ := law_lower x hv (‖p‖ + r)
  set T : ℕ → Set (Sig L) := fun m => Metric.ball p r ∩
    {y : Sig L | ρ / 2 ^ (m + 1) < D s z ⬝ᵥ y ∧ D s z ⬝ᵥ y ≤ ρ / 2 ^ m} with hT
  have hcw := continuous_ip (D s z)
  have hTm : ∀ m, MeasurableSet (T m) := fun m =>
    measurableSet_ball.inter <| by
      have e : {y : Sig L | ρ / 2 ^ (m + 1) < D s z ⬝ᵥ y ∧ D s z ⬝ᵥ y ≤ ρ / 2 ^ m}
          = (fun y => D s z ⬝ᵥ y) ⁻¹' Set.Ioc (ρ / 2 ^ (m + 1)) (ρ / 2 ^ m) := by
        ext y; exact Iff.rfl
      rw [e]; exact hcw.measurable measurableSet_Ioc
  have hTball : ∀ m, T m ⊆ Metric.ball p r := fun m => Set.inter_subset_left
  have hTlo : ∀ m, ∀ y ∈ T m, ρ / 2 ^ (m + 1) < D s z ⬝ᵥ y := fun m y hy => hy.2.1
  have hThi : ∀ m, ∀ y ∈ T m, D s z ⬝ᵥ y ≤ ρ / 2 ^ m := fun m y hy => hy.2.2
  have hTdisj : ∀ m k, m ≠ k → Disjoint (T m) (T k) := by
    have key : ∀ m k, m < k → Disjoint (T m) (T k) := by
      intro m k hmk
      refine Set.disjoint_left.2 fun y hy hy' => ?_
      have h1 := hTlo m y hy
      have h2 := hThi k y hy'
      have h3 : ρ / 2 ^ k ≤ ρ / 2 ^ (m + 1) :=
        div_le_div_of_nonneg_left hρ.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith
    intro m k hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key m k h
    · exact (key k m h).symm
  -- on the cells the optimal label is `0`
  have hlab : ∀ m, ∀ y ∈ T m, gf z y = y := by
    intro m y hy
    have h1 := lab_spec z y 0
    rw [shift_zero] at h1
    have h2 : (lab z y : ZMod L) = 0 := by
      by_contra hne
      have : 0 < D (lab z y : ZMod L) z ⬝ᵥ y := by
        by_cases hs' : (lab z y : ZMod L) = s
        · rw [hs']
          exact lt_trans (by positivity) (hTlo m y hy)
        · exact hgeo1 y (hTball m hy) _ hne hs'
      rw [D, sub_dotProduct] at this
      linarith
    rw [gf, h2, neg_zero, shift_zero]
  -- cell probabilities
  set P : ℕ → ℝ := fun m => (law x v).real (T m) with hP
  have hPlow : ∀ m, c1 * p0 / 2 ^ m ≤ P m := by
    intro m
    have hsub : T m ⊆ Metric.closedBall 0 (‖p‖ + r) := by
      intro y hy
      rw [mem_closedBall_zero_iff]
      have : ‖y - p‖ < r := by rw [← dist_eq_norm]; exact hTball m hy
      calc ‖y‖ = ‖p + (y - p)‖ := by rw [add_sub_cancel]
        _ ≤ ‖p‖ + ‖y - p‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have h1 := hlow (T m) (hTm m) hsub
    have h2 : ENNReal.ofReal (c1 * p0 / 2 ^ m) ≤ law x v (T m) := by
      refine le_trans ?_ h1
      rw [mul_div_assoc, ENNReal.ofReal_mul hc1.le]
      exact mul_le_mul_right (hslab m) _
    have h3 := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2
    exact h3
  -- cell first moments
  obtain ⟨hint, hmean⟩ := opt_mean x v hz hopt (gf z) (measurable_gf z) (fun y => ⟨_, rfl⟩) (ip_gf z)
  set e : ℕ → Sig L := fun m k => ∫ y in T m, gf z y k ∂(law x v) with he
  have lin : ∀ (u : Sig L) (m : ℕ), u ⬝ᵥ e m = ∫ y in T m, u ⬝ᵥ gf z y ∂(law x v) := by
    intro u m
    simp only [dotProduct, he]
    rw [integral_finsetSum _ fun k _ => ((hint k).integrableOn.integrable).const_mul _]
    exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
  have hintu : ∀ (u : Sig L) (m : ℕ), IntegrableOn (fun y => u ⬝ᵥ gf z y) (T m) (law x v) := by
    intro u m
    simp only [dotProduct]
    exact (integrable_finsetSum _ fun k _ => (hint k).const_mul _).integrableOn
  have lower : ∀ (u : Sig L) (m : ℕ) (b : ℝ), (∀ y ∈ T m, b ≤ u ⬝ᵥ y) → b * P m ≤ u ⬝ᵥ e m := by
    intro u m b hb
    have h1 : ∫ _ in T m, b ∂(law x v) ≤ ∫ y in T m, u ⬝ᵥ gf z y ∂(law x v) := by
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) (hintu u m) (hTm m) fun y hy => ?_
      rw [hlab m y hy]; exact hb y hy
    rw [setIntegral_const, smul_eq_mul, ← lin] at h1
    rw [mul_comm]; exact h1
  have upper : ∀ (u : Sig L) (m : ℕ) (b : ℝ), (∀ y ∈ T m, u ⬝ᵥ y ≤ b) → u ⬝ᵥ e m ≤ b * P m := by
    intro u m b hb
    have h1 : ∫ y in T m, u ⬝ᵥ gf z y ∂(law x v) ≤ ∫ _ in T m, b ∂(law x v) := by
      refine setIntegral_mono_on (hintu u m) (integrableOn_const (measure_ne_top _ _)) (hTm m) fun y hy => ?_
      rw [hlab m y hy]; exact hb y hy
    rw [setIntegral_const, smul_eq_mul, ← lin] at h1
    rw [mul_comm b]; exact h1
  -- interaction of two cells
  have adj : ∀ a b : Sig L, a ⬝ᵥ D s b = D (-s) a ⬝ᵥ b := by
    intro a b
    simp only [D, dotProduct_sub, sub_dotProduct]
    rw [ip_shift_left, neg_neg]
  have hPnn : ∀ m, 0 ≤ P m := fun m => measureReal_nonneg
  have inter : ∀ m k, c * (P m * P k) ≤ e m ⬝ᵥ D s (e k) := by
    intro m k
    have h1 : ∀ y ∈ T m, c * P k ≤ D s (e k) ⬝ᵥ y := by
      intro y hy
      rw [dotProduct_comm, adj]
      exact lower (D (-s) y) k c fun y' hy' => by
        rw [← adj]; exact hgeo2 y (hTball m hy) y' (hTball k hy')
    have h2 := lower (D s (e k)) m (c * P k) h1
    rw [dotProduct_comm]
    linarith
  -- choose the depth of the tree
  set u0 : ℝ := c1 * p0 with hu0
  have hu0pos : 0 < u0 := by positivity
  obtain ⟨h, hh⟩ := exists_nat_gt (2 * (2 * (bb L * (Fp x v z * ρ))) / (c * u0))
  refine ⟨z, hz, hopt, s, h, T, hTm, hTdisj, ?_⟩
  set u : ℕ → ℝ := fun m => tw h m * P m with hu
  have hulow : ∀ m < 2 ^ h, u0 ≤ u m := by
    intro m hm
    have h1 := hPlow m
    simp only [hu, tw, if_pos hm]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have htree := tree_sum h u u0 hu0pos.le hulow
  set Wu := ∑ m ∈ range (2 ^ h), u m with hSu
  have hWu : 0 < Wu := Finset.sum_pos
    (fun m hm => lt_of_lt_of_le hu0pos (hulow m (Finset.mem_range.mp hm))) ⟨0, by simp⟩
  set G : ℕ → Sig L := fun m => tw h m • e m with hG
  -- lower bound for the quadratic part
  have hN : 2 * ∑ m ∈ range (2 ^ h), ∑ k ∈ range m, tk h m k * (c * (u m * u k)) ≤ Nf h s G := by
    have h1 : 0 ≤ bb L * ∑ m ∈ range (2 ^ h), D s (G m) ⬝ᵥ D s (G m) :=
      mul_nonneg (zero_le_one.trans (one_le_bb L)) (Finset.sum_nonneg fun m _ => ip_self_nonneg _)
    have h2 : ∑ m ∈ range (2 ^ h), ∑ k ∈ range m, tk h m k * (c * (u m * u k))
        ≤ ∑ m ∈ range (2 ^ h), ∑ k ∈ range m, tk h m k * (G m ⬝ᵥ D s (G k)) := by
      refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left ?_ (tk_nonneg _ _ _)
      simp only [hG, D_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hu]
      have h3 := mul_le_mul_of_nonneg_left (inter m k) (mul_nonneg (tw_nonneg h m) (tw_nonneg h k))
      linarith
    rw [Nf]; linarith
  have hN' : c * (u0 * (h / 2) * Wu) ≤ Nf h s G := by
    refine le_trans ?_ hN
    have e1 : 2 * ∑ m ∈ range (2 ^ h), ∑ k ∈ range m, tk h m k * (c * (u m * u k))
        = c * (2 * ∑ m ∈ range (2 ^ h), ∑ k ∈ range m, tk h m k * (u m * u k)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left htree hc.le
  -- upper bound for the linear part
  have hQ : Qf h G ⬝ᵥ D s (Fp x v z • z) ≤ bb L * (Fp x v z * ρ) * Wu := by
    have e1 : Qf h G ⬝ᵥ D s (Fp x v z • z)
        = bb L * ∑ m ∈ range (2 ^ h), tw h m ^ 2 * (Fp x v z * (D s z ⬝ᵥ e m)) := by
      rw [Qf, D_smul, smul_dotProduct, sum_dotProduct, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hG, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm (e m)]; ring
    rw [e1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (one_le_bb L))
    rw [hSu, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    have h1 := upper (D s z) m (ρ / 2 ^ m) (hThi m)
    have h2 : tw h m ^ 2 * (Fp x v z * (D s z ⬝ᵥ e m))
        ≤ tw h m ^ 2 * (Fp x v z * (ρ / 2 ^ m * P m)) := by gcongr
    refine h2.trans (le_of_eq ?_)
    simp only [hu, tw, if_pos hm']
    field_simp
  -- assemble
  have hSS : (Fp x v z • z) ⬝ᵥ (Fp x v z • z) = Fp x v z ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, hz, smul_eq_mul, smul_eq_mul]; ring
  rw [Phi, hmean, hSS]
  have hτ := tau_pos L h
  have hkey : 2 * (bb L * (Fp x v z * ρ) * Wu) < c * (u0 * (h / 2) * Wu) := by
    rw [div_lt_iff₀ (by positivity)] at hh
    have : (2 * (bb L * (Fp x v z * ρ))) * Wu < (c * u0 * (h / 2)) * Wu :=
      mul_lt_mul_of_pos_right (by linarith) hWu
    linarith
  have : 0 < Nf h s G - 2 * (Qf h G ⬝ᵥ D s (Fp x v z • z)) := by linarith
  have := mul_pos hτ this
  linarith

/-! ## Part H. Finite samples and main theorems -/

/-! ### From the population to finite samples -/

/-- Empirical average of `f` over the first `n` observations. -/
noncomputable def avg {Ω : Type*} (Y : ℕ → Ω → Sig L) (f : Sig L → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, f (Y i ω)) / n

lemma lln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Sig L} {v : ℝ≥0} {Y : ℕ → Ω → Sig L} (hY : ∀ i, Measurable (Y i))
    (hlaw : ∀ i, P.map (Y i) = law x v) (hind : Pairwise fun i j => IndepFun (Y i) (Y j) P)
    {f : Sig L → ℝ} (hf : Measurable f) (hint : Integrable f (law x v)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => avg Y f n ω) atTop (𝓝 (∫ y, f y ∂(law x v))) := by
  have hid : ∀ i, IdentDistrib (fun ω => f (Y i ω)) (fun ω => f (Y 0 ω)) P P := fun i =>
    (⟨(hY i).aemeasurable, (hY 0).aemeasurable, by rw [hlaw, hlaw]⟩ :
      IdentDistrib (Y i) (Y 0) P P).comp hf
  have hi0 : Integrable (fun ω => f (Y 0 ω)) P := by
    have : Integrable f (P.map (Y 0)) := by rw [hlaw]; exact hint
    exact this.comp_measurable (hY 0)
  have h := strong_law_ae_real (fun i ω => f (Y i ω)) hi0
    (fun i j hij => (hind hij).comp hf hf) hid
  have e : ∫ ω, f (Y 0 ω) ∂P = ∫ y, f y ∂(law x v) := by
    rw [← hlaw 0, integral_map (hY 0).aemeasurable hf.aestronglyMeasurable]
  rw [e] at h
  exact h

lemma continuous_Phi (h : ℕ) (s : ZMod L) :
    Continuous fun q : Sig L × (ℕ → Sig L) => Phi h s q.1 q.2 := by
  simp only [Phi, Nf, Qf, D, shift, dotProduct, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]
  fun_prop

lemma measurable_Phi {Ω : Type*} [MeasurableSpace Ω] (h : ℕ) (s : ZMod L) {f : Ω → Sig L}
    {g : Ω → ℕ → Sig L} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => Phi h s (f ω) (g ω) := by
  have h1 := (continuous_Phi h s).measurable.comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h1

lemma tendsto_Phi (h : ℕ) (s : ZMod L) {f : ℕ → Sig L} {g : ℕ → ℕ → Sig L} {S : Sig L}
    {G : ℕ → Sig L} (hf : Tendsto f atTop (𝓝 S)) (hg : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun n => Phi h s (f n) (g n)) atTop (𝓝 (Phi h s S G)) := by
  have h1 := ((continuous_Phi h s).tendsto (S, G)).comp (hf.prodMk_nhds hg)
  simpa only [Function.comp_def] using h1

lemma Phi_smul (h : ℕ) (s : ZMod L) (a : ℝ) (S : Sig L) (G : ℕ → Sig L) :
    Phi h s (a • S) (fun m => a • G m) = a ^ 2 * Phi h s S G := by
  have hN : Nf h s (fun m => a • G m) = a ^ 2 * Nf h s G := by
    simp only [Nf, D_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun m _ => by ring
    · exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
  have hQ : Qf h (fun m => a • G m) = a • Qf h G := by
    simp only [Qf, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [smul_smul]; congr 1; ring
  rw [Phi, Phi, hN, hQ, D_smul]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- With i.i.d. observations in the true gauge, the gap holds on measurable events that occur
eventually almost surely. -/
theorem sample_gap (hL : 3 ≤ L) (x : Sig L) {v : ℝ≥0} (hv : v ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → Sig L} (hY : ∀ i, Measurable (Y i)) (hlaw : ∀ i, P.map (Y i) = law x v)
    (hind : Pairwise fun i j => IndepFun (Y i) (Y j) P) :
    ∃ B : ℕ → Set Ω, (∀ n, MeasurableSet (B n)) ∧ (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ B n) ∧
      ∀ n, ∀ ω ∈ B n, 0 < n ∧ Gap (fun i : Fin n => Y i ω) := by
  classical
  obtain ⟨z, hz, hopt, s, h, T, hTm, hTd, hgap⟩ := population_gap hL x hv
  set F := Fp x v z with hFd
  have hF : 0 ≤ F := Fp_nonneg x v hz hopt
  set S : Sig L := fun k => ∫ y, gf z y k ∂(law x v) with hS
  set G : ℕ → Sig L := fun m => tw h m • fun k => ∫ y in T m, gf z y k ∂(law x v) with hG
  set V := Phi h s S G with hV
  -- a safety margin
  set δ : ℝ := min 1 ((V - F ^ 2) / (4 * F + 5)) with hδd
  have hδ : 0 < δ := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hδV : (F + 2 * δ) ^ 2 < V := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ * (4 * F + 5) ≤ V - F ^ 2 := by
      rw [← le_div_iff₀ (by linarith)]; exact min_le_right _ _
    nlinarith
  set M := ∫ y, n1 y ∂(law x v) with hM
  have hM0 : 0 ≤ M := integral_nonneg fun y => n1_nonneg y
  set η := δ / (M + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N, hNsub, hNfin, hNcov⟩ := finite_cover_balls_of_compact (isCompact_sphere (L := L)) hη0
  -- the statistics
  have hgfm : ∀ k, Measurable fun y : Sig L => gf z y k := fun k =>
    (measurable_pi_apply k).comp (measurable_gf z)
  have hgfi : ∀ k, Integrable (fun y : Sig L => gf z y k) (law x v) :=
    (opt_mean x v hz hopt (gf z) (measurable_gf z) (fun y => ⟨_, rfl⟩) (ip_gf z)).1
  set ind : ℕ → ZMod L → Sig L → ℝ := fun m k => (T m).indicator fun y => gf z y k with hindd
  have hindm : ∀ m k, Measurable (ind m k) := fun m k => (hgfm k).indicator (hTm m)
  have hindi : ∀ m k, Integrable (ind m k) (law x v) := fun m k => (hgfi k).indicator (hTm m)
  have hindint : ∀ m k, ∫ y, ind m k y ∂(law x v) = ∫ y in T m, gf z y k ∂(law x v) := fun m k =>
    integral_indicator (hTm m)
  set Sn : ℕ → Ω → Sig L := fun n ω k => avg Y (fun y => gf z y k) n ω with hSn
  set Gn : ℕ → Ω → ℕ → Sig L := fun n ω m => tw h m • fun k => avg Y (ind m k) n ω with hGn
  have havgm : ∀ {f : Sig L → ℝ}, Measurable f → ∀ n, Measurable (avg Y f n) := by
    intro f hf n
    unfold avg
    exact (Finset.measurable_sum _ fun i _ => hf.comp (hY i)).div_const _
  have hΦm : ∀ n, Measurable fun ω => Phi h s (Sn n ω) (Gn n ω) := by
    intro n
    have h1 : Measurable (Sn n) := measurable_pi_iff.2 fun k => havgm (hgfm k) n
    have h2 : Measurable (Gn n) := measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun k =>
      (havgm (hindm m k) n).const_mul (tw h m)
    exact measurable_Phi h s h1 h2
  refine ⟨fun n => {ω | 0 < n ∧ (∀ z' ∈ N, avg Y (hh z') n ω < F + δ) ∧ avg Y n1 n ω < M + 1 ∧
    (F + 2 * δ) ^ 2 < Phi h s (Sn n ω) (Gn n ω)}, ?_, ?_, ?_⟩
  · intro n
    have e0 : {ω | 0 < n ∧ (∀ z' ∈ N, avg Y (hh z') n ω < F + δ) ∧ avg Y n1 n ω < M + 1 ∧
        (F + 2 * δ) ^ 2 < Phi h s (Sn n ω) (Gn n ω)}
        = {_ω | 0 < n} ∩ ({ω | ∀ z' ∈ N, avg Y (hh z') n ω < F + δ} ∩
          ({ω | avg Y n1 n ω < M + 1} ∩
            {ω | (F + 2 * δ) ^ 2 < Phi h s (Sn n ω) (Gn n ω)})) := by
      ext ω; exact Iff.rfl
    beta_reduce
    rw [e0]
    refine MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter ?_
      (MeasurableSet.inter ?_ ?_))
    · have e : {ω | ∀ z' ∈ N, avg Y (hh z') n ω < F + δ}
          = ⋂ z' ∈ N, {ω | avg Y (hh z') n ω < F + δ} := by ext ω; simp
      rw [e]
      exact MeasurableSet.biInter hNfin.countable fun z' _ =>
        measurableSet_lt (havgm (continuous_hh z').measurable n) measurable_const
    · exact measurableSet_lt (havgm continuous_n1.measurable n) measurable_const
    · exact measurableSet_lt measurable_const (hΦm n)
  · have a1 : ∀ᵐ ω ∂P, ∀ k, Tendsto (fun n => avg Y (fun y => gf z y k) n ω) atTop (𝓝 (S k)) :=
      ae_all_iff.2 fun k => lln hY hlaw hind (hgfm k) (hgfi k)
    have a2 : ∀ᵐ ω ∂P, ∀ m k, Tendsto (fun n => avg Y (ind m k) n ω) atTop
        (𝓝 (∫ y in T m, gf z y k ∂(law x v))) :=
      ae_all_iff.2 fun m => ae_all_iff.2 fun k => by
        have := lln hY hlaw hind (hindm m k) (hindi m k)
        rwa [hindint] at this
    have a3 : ∀ᵐ ω ∂P, ∀ z' ∈ N, Tendsto (fun n => avg Y (hh z') n ω) atTop (𝓝 (Fp x v z')) :=
      (ae_ball_iff hNfin.countable).2 fun z' _ =>
        lln hY hlaw hind (continuous_hh z').measurable (integrable_hh x v z')
    have a4 : ∀ᵐ ω ∂P, Tendsto (fun n => avg Y n1 n ω) atTop (𝓝 M) :=
      lln hY hlaw hind continuous_n1.measurable (integrable_n1 x v)
    filter_upwards [a1, a2, a3, a4] with ω h1 h2 h3 h4
    have tS : Tendsto (fun n => Sn n ω) atTop (𝓝 S) := tendsto_pi_nhds.2 h1
    have tG : Tendsto (fun n => Gn n ω) atTop (𝓝 G) := tendsto_pi_nhds.2 fun m =>
      tendsto_pi_nhds.2 fun k => (h2 m k).const_mul (tw h m)
    have tΦ : Tendsto (fun n => Phi h s (Sn n ω) (Gn n ω)) atTop (𝓝 V) :=
      tendsto_Phi h s tS tG
    have e3 : ∀ᶠ n in atTop, ∀ z' ∈ N, avg Y (hh z') n ω < F + δ := by
      refine (Set.Finite.eventually_all hNfin).2 fun z' hz' => ?_
      have : Fp x v z' < F + δ := by
        have := hopt z' (hNsub hz')
        linarith
      exact (h3 z' hz').eventually (gt_mem_nhds this)
    filter_upwards [eventually_gt_atTop 0, e3, h4.eventually (gt_mem_nhds (by linarith : M < M + 1)),
      tΦ.eventually (lt_mem_nhds hδV)] with n b1 b2 b3 b4
    exact ⟨b1, b2, b3, b4⟩
  · rintro n ω ⟨hn, hb2, hb3, hb4⟩
    refine ⟨hn, ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have sumavg : ∀ f : Sig L → ℝ, ∑ i : Fin n, f (Y i ω) = n * avg Y f n ω := by
      intro f
      rw [avg, Fin.sum_univ_eq_sum_range (fun i => f (Y i ω)) n]; field_simp
    -- cells of the observations
    set c : Fin n → ℕ := fun i => if hc : ∃ m, m < 2 ^ h ∧ Y i ω ∈ T m then hc.choose else 2 ^ h with hc
    have hcm : ∀ i, ∀ m < 2 ^ h, (c i = m ↔ Y i ω ∈ T m) := by
      intro i m hm
      by_cases hex : ∃ m, m < 2 ^ h ∧ Y i ω ∈ T m
      · have hci : c i = hex.choose := by simp only [hc, dif_pos hex]
        have hsp := hex.choose_spec
        rw [hci]
        constructor
        · intro e; rw [← e]; exact hsp.2
        · intro hmem
          by_contra hne
          exact Set.disjoint_left.1 (hTd _ _ hne) hsp.2 hmem
      · have hci : c i = 2 ^ h := by simp only [hc, dif_neg hex]
        rw [hci]
        constructor
        · intro e; omega
        · intro hmem; exact absurd ⟨m, hm, hmem⟩ hex
    set y0 : Fin n → Sig L := fun i => gf z (Y i ω) with hy0
    obtain ⟨X, hX, hobj⟩ := exists_feasible_value h s c y0
    have hsumS : ∑ i, y0 i = (n : ℝ) • Sn n ω := by
      ext k
      rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sumavg (fun y => gf z y k)
    have hsumG : Gf h c y0 = fun m => (n : ℝ) • Gn n ω m := by
      funext m
      by_cases hm : m < 2 ^ h
      · ext k
        simp only [Gf, Finset.sum_apply, hGn, Pi.smul_apply, smul_eq_mul]
        have e : ∀ i, (if c i = m then tw h m • y0 i else 0) k = tw h m * ind m k (Y i ω) := by
          intro i
          by_cases hi : Y i ω ∈ T m
          · rw [if_pos ((hcm i m hm).2 hi)]
            simp only [hindd, Set.indicator_of_mem hi, Pi.smul_apply, smul_eq_mul, hy0]
          · rw [if_neg (fun e => hi ((hcm i m hm).1 e))]
            simp only [hindd, Set.indicator_of_notMem hi, Pi.zero_apply, mul_zero]
        rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, sumavg (ind m k)]; ring
      · have ht : tw h m = 0 := by simp only [tw, if_neg hm]
        simp only [Gf, hGn, ht, zero_smul, ite_self, Finset.sum_const_zero, smul_zero]
    have hval : obj y0 X = (n : ℝ) ^ 2 * Phi h s (Sn n ω) (Gn n ω) := by
      rw [hobj, ← Phi_smul, ← hsumG, ← hsumS, Phi]
    -- upper bound on every assignment
    have hU : ∀ z' : Sig L, z' ⬝ᵥ z' = 1 → ∑ i : Fin n, hh z' (Y i ω) ≤ n * (F + 2 * δ) := by
      intro z' hz'
      obtain ⟨w, hwN, hwb⟩ : ∃ w ∈ N, ‖z' - w‖ < η := by
        have := hNcov (show z' ∈ {z : Sig L | z ⬝ᵥ z = 1} from hz')
        simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, exists_prop] at this
        exact this
      have h1 : ∑ i : Fin n, hh z' (Y i ω) ≤ ∑ i : Fin n, (hh w (Y i ω) + η * n1 (Y i ω)) :=
        Finset.sum_le_sum fun i _ => (hh_lip z' w _).trans
          (by have := mul_le_mul_of_nonneg_right hwb.le (n1_nonneg (Y i ω)); linarith)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sumavg (hh w), sumavg n1] at h1
      have h2 := hb2 w hwN
      have h3 : η * avg Y n1 n ω ≤ δ := by
        have : η * avg Y n1 n ω ≤ η * (M + 1) := by gcongr
        have e : η * (M + 1) = δ := by rw [hη]; field_simp
        linarith
      have h4 : (n : ℝ) * avg Y (hh w) n ω + η * (n * avg Y n1 n ω) ≤ n * (F + 2 * δ) := by
        have : (n : ℝ) * avg Y (hh w) n ω + η * (n * avg Y n1 n ω)
            = n * (avg Y (hh w) n ω + η * avg Y n1 n ω) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (by linarith) hn'.le
      linarith
    have hgap0 : Gap y0 := by
      refine ⟨X, hX, fun κ => ?_⟩
      have e : mleVal y0 κ = mleVal (fun i : Fin n => Y i ω)
          (fun i => κ i + -(lab z (Y i ω) : ZMod L)) := by
        simp only [mleVal, hy0, gf, shift_shift]
      rw [e, hval]
      refine lt_of_le_of_lt (mleVal_le _ _ hU _) ?_
      rw [mul_pow]
      exact mul_lt_mul_of_pos_left hb4 (by positivity)
    have hfin := hgap0.shift fun i => (lab z (Y i ω) : ZMod L)
    have e : (fun i : Fin n => shift (lab z (Y i ω) : ZMod L) (y0 i)) = fun i : Fin n => Y i ω := by
      funext i
      simp only [hy0, gf, shift_shift, add_neg_cancel, shift_zero]
    rwa [e] at hfin

/-! ### The multireference alignment model -/

/-- Observation `i`: `y_i = R_{ℓ_i} x + σ ξ_i`. -/
def obs (x : Sig L) (σ : ℝ) (ℓ : ℕ → ZMod L) (ξ : ℕ → Sig L) (i : ℕ) : Sig L :=
  shift (ℓ i) x + σ • ξ i

/-- The first `n` observations at outcome `ω`. -/
def data {Ω : Type*} (x : Sig L) (σ : ℝ) (ℓ : ℕ → ZMod L) (ξ : ℕ → ZMod L → Ω → ℝ) (n : ℕ)
    (ω : Ω) : Fin n → Sig L :=
  fun i => obs x σ ℓ (fun i k => ξ i k ω) i

/-- Standard white Gaussian noise: all coordinates are independent `N(0,1)` variables. -/
structure WhiteNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → ZMod L → Ω → ℝ) : Prop where
  meas : ∀ i k, Measurable (ξ i k)
  law : ∀ i k, P.map (ξ i k) = gaussianReal 0 1
  indep : iIndepFun (fun p : ℕ × ZMod L => ξ p.1 p.2) P

theorem gap_events (hL : 3 ≤ L) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → ZMod L → Ω → ℝ} (hξ : WhiteNoise P ξ)
    (x : Sig L) {σ : ℝ} (hσ : 0 < σ) (ℓ : ℕ → ZMod L) :
    ∃ B : ℕ → Set Ω, (∀ n, MeasurableSet (B n)) ∧ (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ B n) ∧
      ∀ n, ∀ ω ∈ B n, 0 < n ∧ Gap (data x σ ℓ ξ n ω) := by
  classical
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ) with hv
  have hv0 : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := by rw [h]; rfl
    have h2 : σ ^ 2 = 0 := this
    exact (pow_pos hσ 2).ne' h2
  set Y : ℕ → Ω → Sig L := fun i ω k => x k + σ * ξ i (k + ℓ i) ω with hYd
  have hY1 : ∀ i k, Measurable fun ω => Y i ω k := fun i k =>
    ((hξ.meas i (k + ℓ i)).const_mul σ).const_add (x k)
  have hY : ∀ i, Measurable (Y i) := fun i => measurable_pi_iff.2 (hY1 i)
  have hcoord : ∀ i k, P.map (fun ω => Y i ω k) = gaussianReal (x k) v := by
    intro i k
    have e : (fun ω => Y i ω k) = (fun t => x k + t) ∘ (fun t => σ * t) ∘ ξ i (k + ℓ i) := rfl
    rw [e, ← Measure.map_map (measurable_const_add _) ((measurable_const_mul σ).comp (hξ.meas _ _)),
      ← Measure.map_map (measurable_const_mul σ) (hξ.meas _ _), hξ.law,
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    simp [hv]
  have hlaw : ∀ i, P.map (Y i) = law x v := by
    intro i
    have hinj : Function.Injective fun k : ZMod L => ((i, k + ℓ i) : ℕ × ZMod L) := by
      intro a b hab; simpa using hab
    have h1 : iIndepFun (fun k : ZMod L => ξ i (k + ℓ i)) P := hξ.indep.precomp hinj
    have h2 : iIndepFun (fun k : ZMod L => fun ω => Y i ω k) P :=
      h1.comp (fun k t => x k + σ * t) fun k => (measurable_const_mul σ).const_add (x k)
    have h3 := h2.map_fun_eq_pi_map fun k => (hY1 i k).aemeasurable
    have e : Y i = fun ω k => Y i ω k := rfl
    rw [e, h3, law]
    congr 1
    funext k
    exact hcoord i k
  have hind : Pairwise fun i j => IndepFun (Y i) (Y j) P := by
    intro i j hij
    let A : ℕ → Finset (ℕ × ZMod L) := fun i => univ.image fun k : ZMod L => (i, k)
    have hA : ∀ i k, ((i, k) : ℕ × ZMod L) ∈ A i := fun i k => by simp [A]
    have hdis : Disjoint (A i) (A j) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      simp only [A, Finset.mem_image, mem_univ, true_and] at hp hp'
      obtain ⟨k, rfl⟩ := hp
      obtain ⟨k', hk'⟩ := hp'
      exact hij (congrArg Prod.fst hk').symm
    have h := hξ.indep.indepFun_finset (A i) (A j) hdis fun p => hξ.meas p.1 p.2
    let φ : ∀ i, ((A i) → ℝ) → Sig L := fun i u k => x k + σ * u ⟨(i, k + ℓ i), hA i _⟩
    have hφ : ∀ i, Measurable (φ i) := fun i => measurable_pi_iff.2 fun k => by
      have h0 : Measurable fun u : (A i) → ℝ => u ⟨(i, k + ℓ i), hA i _⟩ := measurable_pi_apply _
      exact (h0.const_mul σ).const_add (x k)
    exact h.comp (hφ i) (hφ j)
  obtain ⟨B, hBm, hBae, hB⟩ := sample_gap hL x hv0 hY hlaw hind
  refine ⟨B, hBm, hBae, fun n ω hω => ⟨(hB n ω hω).1, ?_⟩⟩
  have h := (hB n ω hω).2.shift fun i => ℓ i
  have e : (fun i : Fin n => shift (ℓ i) (Y i ω)) = data x σ ℓ ξ n ω := by
    funext i k
    simp only [shift, hYd, data, obs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel]
  rwa [e] at h

/-- **Main theorem.** For every `L ≥ 3`, every signal, every shift sequence and *every* constant
noise level `σ > 0`, almost surely the SDP value strictly exceeds the quasi-MLE value for all
large `n`. -/
theorem mra_sdp_gap (hL : 3 ≤ L) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → ZMod L → Ω → ℝ} (hξ : WhiteNoise P ξ)
    (x : Sig L) {σ : ℝ} (hσ : 0 < σ) (ℓ : ℕ → ZMod L) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Gap (data x σ ℓ ξ n ω) := by
  obtain ⟨B, _, hae, hB⟩ := gap_events hL hξ x hσ ℓ
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with n hn using (hB n ω hn).2

/-- Almost surely, for all large `n`, no optimal solution of the SDP has rank at most `L`. -/
theorem mra_sdp_not_tight (hL : 3 ≤ L) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → ZMod L → Ω → ℝ} (hξ : WhiteNoise P ξ)
    (x : Sig L) {σ : ℝ} (hσ : 0 < σ) (ℓ : ℕ → ZMod L) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ¬ Tight (data x σ ℓ ξ n ω) := by
  obtain ⟨B, _, hae, hB⟩ := gap_events hL hξ x hσ ℓ
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with n hn using (hB n ω hn).2.not_tight (hB n ω hn).1

/-- The probability that the SDP is tight tends to `0` at every constant noise level. -/
theorem mra_sdp_tight_prob (hL : 3 ≤ L) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → ZMod L → Ω → ℝ} (hξ : WhiteNoise P ξ)
    (x : Sig L) {σ : ℝ} (hσ : 0 < σ) (ℓ : ℕ → ZMod L) :
    Tendsto (fun n => P {ω | Tight (data x σ ℓ ξ n ω)}) atTop (𝓝 0) := by
  obtain ⟨B, hBm, hae, hB⟩ := gap_events hL hξ x hσ ℓ
  have h1 : Tendsto (fun n => P (B n)ᶜ) atTop (𝓝 (P ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun n => (hBm n).compl) ?_
    filter_upwards [hae] with ω hω
    filter_upwards [hω] with n hn
    simp [hn]
  rw [measure_empty] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => bot_le)
    fun n => measure_mono fun ω hω hBω => ?_
  exact (hB n ω hBω).2.not_tight (hB n ω hBω).1 hω

/-- No constant threshold: it is impossible that below some `σ₀ > 0` the SDP is tight with
probability tending to one. -/
theorem no_constant_threshold (hL : 3 ≤ L) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → ZMod L → Ω → ℝ} (hξ : WhiteNoise P ξ)
    (x : Sig L) (ℓ : ℕ → ZMod L) :
    ¬ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ < σ₀ →
      Tendsto (fun n => P {ω | Tight (data x σ ℓ ξ n ω)}) atTop (𝓝 1) := by
  rintro ⟨σ₀, h0, h⟩
  have h1 := h (σ₀ / 2) (by positivity) (by linarith)
  have h2 := mra_sdp_tight_prob hL hξ x (by positivity : 0 < σ₀ / 2) ℓ
  exact one_ne_zero (tendsto_nhds_unique h1 h2)

/-! ### Non-vacuity and sanity checks -/

/-- The noise model is realisable. -/
theorem whiteNoise_exists : ∃ ξ : ℕ → ZMod L → ((ℕ × ZMod L) → ℝ) → ℝ,
    WhiteNoise (Measure.infinitePi fun _ : ℕ × ZMod L => gaussianReal 0 1) ξ := by
  refine ⟨fun i k ω => ω (i, k), fun i k => measurable_pi_apply _, fun i k => ?_, ?_⟩
  · exact (measurePreserving_eval_infinitePi (fun _ : ℕ × ZMod L => gaussianReal 0 1) (i, k)).map_eq
  · exact iIndepFun_infinitePi (P := fun _ : ℕ × ZMod L => gaussianReal 0 1)
      (X := fun _ t => t) fun _ => measurable_id

/-- Every shift assignment is a feasible point of rank at most `L` with its quasi-MLE value, so the
SDP is a relaxation of the quasi-MLE problem. -/
theorem integral_feasible {n : ℕ} (κ : Fin n → ZMod L) :
    ∃ X : Matrix (Fin n × ZMod L) (Fin n × ZMod L) ℝ,
      Feasible X ∧ X.rank ≤ L ∧ ∀ y, obj y X = mleVal y κ := by
  classical
  let V : Matrix (Fin n × ZMod L) (ZMod L) ℝ := Matrix.of fun a t => if a.2 + κ a.1 = t then 1 else 0
  have hV : ∀ a b, (V * V.conjTranspose) a b = if a.2 + κ a.1 = b.2 + κ b.1 then 1 else 0 := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, star_trivial]
    by_cases h : a.2 + κ a.1 = b.2 + κ b.1
    · simp [h]
    · simp [h, Ne.symm h]
  refine ⟨V * V.conjTranspose, ⟨Matrix.posSemidef_self_mul_conjTranspose V, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i k l; rw [hV]; simp
  · intro i j k
    simp only [hV]
    have : ∀ l : ZMod L, (k + κ i = l + κ j) = (l = k + κ i - κ j) := fun l =>
      propext ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
    simp [this]
  · intro i j k l g
    simp only [hV]
    have : (k + g + κ i = l + g + κ j) = (k + κ i = l + κ j) :=
      propext ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    simp only [this]
  · intro a b; rw [hV]; split_ifs <;> norm_num
  · refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width V).trans ?_)
    rw [ZMod.card]
  · intro y
    rw [obj_eq_form, mleVal, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e := sum_delta (y i) (y j) (κ j - κ i)
    rw [ip_shift_left, shift_shift]
    have : -κ i + κ j = κ j - κ i := by ring
    rw [this, ← e]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hV]
    have : (k + κ i = l + κ j) = (k - l = κ j - κ i) :=
      propext ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    simp only [this]

/-- Tightness is exactly the statement that the SDP value equals a quasi-MLE value. -/
theorem tight_iff {n : ℕ} (hn : 0 < n) (y : Fin n → Sig L) :
    Tight y ↔ ∃ κ, ∀ X, Feasible X → obj y X ≤ mleVal y κ := by
  constructor
  · rintro ⟨X, ⟨hf, hopt⟩, hr⟩
    obtain ⟨κ, hκ⟩ := obj_of_rank_le hn X hf hr
    exact ⟨κ, fun Z hZ => (hopt Z hZ).trans (hκ y).le⟩
  · rintro ⟨κ, h⟩
    obtain ⟨X, hX, hr, hv⟩ := integral_feasible κ
    exact ⟨X, ⟨hX, fun Z hZ => (h Z hZ).trans (hv y).ge⟩, hr⟩

/-- The SDP has an optimal solution, so "no optimal solution of rank at most `L`" is not vacuous. -/
theorem exists_optimal {n : ℕ} (y : Fin n → Sig L) : ∃ X, IsOptimal y X := by
  classical
  let E := Matrix (Fin n × ZMod L) (Fin n × ZMod L) ℝ
  have ent : ∀ a b, Continuous fun X : E => X a b := fun a b =>
    (continuous_apply b).comp (continuous_apply a)
  have hclosed : IsClosed {X : E | Feasible X} := by
    have e : {X : E | Feasible X} =
        ((⋂ a, ⋂ b, {X : E | X b a = X a b}) ∩ ⋂ f : Fin n × ZMod L → ℝ,
            {X : E | 0 ≤ ∑ a, ∑ b, f a * X a b * f b}) ∩
          ((⋂ i, ⋂ k, ⋂ l, {X : E | X (i, k) (i, l) = if k = l then 1 else 0}) ∩
          ((⋂ i, ⋂ j, ⋂ k, {X : E | ∑ l, X (i, k) (j, l) = 1}) ∩
          ((⋂ i, ⋂ j, ⋂ k, ⋂ l, ⋂ g, {X : E | X (i, k + g) (j, l + g) = X (i, k) (j, l)}) ∩
            ⋂ a, ⋂ b, {X : E | 0 ≤ X a b}))) := by
      ext X
      have hpsd : X.PosSemidef ↔ (∀ a b, X b a = X a b) ∧ ∀ f : Fin n × ZMod L → ℝ,
          0 ≤ ∑ a, ∑ b, f a * X a b * f b := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        have q : ∀ f : Fin n × ZMod L → ℝ, star f ⬝ᵥ (X *ᵥ f) = ∑ a, ∑ b, f a * X a b * f b := by
          intro f
          simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        simp only [q]
        refine and_congr_left fun _ => ⟨fun h a b => ?_, fun h => ?_⟩
        · simpa using congrFun (congrFun h a) b
        · ext a b; simpa using h a b
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        obtain ⟨hs, hq⟩ := hpsd.1 h1
        simp only [Set.mem_inter_iff, Set.mem_iInter]
        exact ⟨⟨hs, hq⟩, h2, h3, h4, h5⟩
      · simp only [Set.mem_inter_iff, Set.mem_iInter]
        rintro ⟨⟨hs, hq⟩, h2, h3, h4, h5⟩
        exact ⟨hpsd.2 ⟨hs, hq⟩, h2, h3, h4, h5⟩
    rw [e]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_)))
    · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (ent b a) (ent a b)
    · refine isClosed_iInter fun f => isClosed_le continuous_const ?_
      exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (continuous_const.mul (ent a b)).mul continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun l =>
        isClosed_eq (ent _ _) continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
        isClosed_eq (continuous_finsetSum _ fun l _ => ent _ _) continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
        isClosed_iInter fun l => isClosed_iInter fun g => isClosed_eq (ent _ _) (ent _ _)
    · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le continuous_const (ent a b)
  have hcomp : IsCompact {X : E | Feasible X} := by
    refine IsCompact.of_isClosed_subset (s := Set.univ.pi fun _ : Fin n × ZMod L =>
      Set.univ.pi fun _ : Fin n × ZMod L => Set.Icc (0 : ℝ) 1)
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc) hclosed ?_
    intro X hX a _ b _
    have hX' : Feasible X := hX
    refine ⟨hX'.nonneg a b, ?_⟩
    rw [← hX'.row a.1 b.1 a.2]
    exact Finset.single_le_sum (f := fun l => X (a.1, a.2) (b.1, l))
      (fun l _ => hX'.nonneg _ _) (mem_univ b.2)
  obtain ⟨X0, hX0, _⟩ := integral_feasible (L := L) (n := n) fun _ => 0
  have hcont : Continuous fun X : E => obj y X := by
    simp only [obj_eq_form]
    exact continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ =>
      (continuous_const.mul (ent b a)).mul continuous_const
  obtain ⟨X, hX, hmax⟩ := hcomp.exists_isMaxOn ⟨X0, hX0⟩ hcont.continuousOn
  exact ⟨X, hX, fun Z hZ => hmax (show Z ∈ {X : E | Feasible X} from hZ)⟩

/-! ### The original formulation (8) of Bandeira–Charikar–Singer–Zhu -/

/-- Feasible set of SDP (8) in arXiv:1308.5256. -/
structure FeasibleB {n : ℕ} (V : Matrix (Fin n × ZMod L) (Fin n × ZMod L) ℝ) : Prop where
  psd : V.PosSemidef
  total : ∀ i j, ∑ k, ∑ l, V (i, k) (j, l) = 1
  offdiag : ∀ i k l, k ≠ l → V (i, k) (i, l) = 0
  nonneg : ∀ p q, 0 ≤ V p q

/-- Objective `tr(CV)` of SDP (8), with `C_{ik;jl} = ⟨R_{-k} y_i, R_{-l} y_j⟩`. -/
def objB {n : ℕ} (y : Fin n → Sig L) (V : Matrix (Fin n × ZMod L) (Fin n × ZMod L) ℝ) : ℝ :=
  ((Matrix.of fun a b : Fin n × ZMod L => shift (-a.2) (y a.1) ⬝ᵥ shift (-b.2) (y b.1)) * V).trace

/-- A feasible point of (115) scales to a feasible point of (8) with the same value. -/
theorem toB {n : ℕ} (y : Fin n → Sig L) {X : Matrix (Fin n × ZMod L) (Fin n × ZMod L) ℝ}
    (hX : Feasible X) : FeasibleB ((L : ℝ)⁻¹ • X) ∧ objB y ((L : ℝ)⁻¹ • X) = obj y X := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have symm : ∀ a b, X a b = X b a := fun a b => by
    simpa using congrFun (congrFun hX.psd.1 b) a
  refine ⟨⟨hX.psd.smul (by positivity), ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hX.row, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    field_simp
  · intro i k l hkl; simp [hX.diag, hkl]
  · intro p q; exact mul_nonneg (by positivity) (hX.nonneg _ _)
  · have e1 : objB y ((L : ℝ)⁻¹ • X) = ∑ i, ∑ j, ∑ k, ∑ l,
        (L : ℝ)⁻¹ * ((shift (-k) (y i) ⬝ᵥ shift (-l) (y j)) * X (i, k) (j, l)) := by
      simp only [objB, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => ?_
      rw [symm (j, l) (i, k)]; ring
    have e2 : obj y X = ∑ i, ∑ j, ∑ k, ∑ l, y i k * X (i, k) (j, l) * y j l := by
      rw [obj_eq_form]
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [e1, e2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have circ : ∀ k l, X (i, k) (j, l) = X (i, k - l) (j, 0) := fun k l => by
      have := hX.circ i j (k - l) 0 l
      simpa using this
    have lhs : ∀ k l, (shift (-k) (y i) ⬝ᵥ shift (-l) (y j)) = y i ⬝ᵥ shift (k - l) (y j) := by
      intro k l
      rw [ip_shift_left, shift_shift, neg_neg, sub_eq_add_neg]
    have hl : ∀ k l, (L : ℝ)⁻¹ * ((shift (-k) (y i) ⬝ᵥ shift (-l) (y j)) * X (i, k) (j, l))
        = (L : ℝ)⁻¹ * ((y i ⬝ᵥ shift (k - l) (y j)) * X (i, k - l) (j, 0)) := fun k l => by
      rw [lhs, circ k l]
    have hr : ∀ k l, y i k * X (i, k) (j, l) * y j l = y i k * X (i, k - l) (j, 0) * y j l :=
      fun k l => by rw [circ k l]
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hl k l,
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hr k l]
    have reparam : ∀ φ : ZMod L → ℝ, ∀ l, ∑ k, φ (k - l) = ∑ g, φ g := fun φ l =>
      Fintype.sum_equiv (Equiv.subRight l) _ _ fun k => rfl
    rw [Finset.sum_comm (f := fun k l => (L : ℝ)⁻¹ * ((y i ⬝ᵥ shift (k - l) (y j)) * X (i, k - l) (j, 0)))]
    have r1 : ∀ l, ∑ k, (L : ℝ)⁻¹ * ((y i ⬝ᵥ shift (k - l) (y j)) * X (i, k - l) (j, 0))
        = (L : ℝ)⁻¹ * ∑ g, (y i ⬝ᵥ shift g (y j)) * X (i, g) (j, 0) := by
      intro l
      rw [← Finset.mul_sum, reparam (fun g => (y i ⬝ᵥ shift g (y j)) * X (i, g) (j, 0)) l]
    simp only [r1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hL, one_mul]
    simp only [dotProduct, shift, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Fintype.sum_equiv (Equiv.subLeft k) _ _ fun g => by
      simp only [Equiv.subLeft_apply, sub_sub_cancel]; ring

/-- SDP (8) also fails to match the quasi-MLE: almost surely, for all large `n`, it has a feasible
point that strictly beats every assignment of shifts. -/
theorem mra_sdpB_gap (hL : 3 ≤ L) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → ZMod L → Ω → ℝ} (hξ : WhiteNoise P ξ)
    (x : Sig L) {σ : ℝ} (hσ : 0 < σ) (ℓ : ℕ → ZMod L) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ V, FeasibleB V ∧
      ∀ κ, mleVal (data x σ ℓ ξ n ω) κ < objB (data x σ ℓ ξ n ω) V := by
  filter_upwards [mra_sdp_gap hL hξ x hσ ℓ] with ω hω
  filter_upwards [hω] with n hn
  obtain ⟨X, hX, hg⟩ := hn
  obtain ⟨h1, h2⟩ := toB (data x σ ℓ ξ n ω) hX
  exact ⟨_, h1, fun κ => by rw [h2]; exact hg κ⟩

end MRA
