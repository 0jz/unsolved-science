import Mathlib

/-!
# FORM-20663: Feng Qi's open problem on `exp (∑ xᵢ)` and power sums (Shi, 2007)

Lean 4 formalization of a published answer. Nothing here is new mathematics.

* Problem: F. Qi, *Inequalities between the sum of squares and the exponential of sum of a
  nonnegative sequence*, J. Inequal. Pure Appl. Math. 8(3) (2007), Art. 78, Open Problem 1:
  for `(x₁, …, xₙ) ∈ [0, ∞)ⁿ` and `n ≥ 2`, determine the best possible constants
  `α, λ ∈ ℝ` and `0 < β, μ < ∞` such that
  `β ∑ xᵢ ^ α ≤ exp (∑ xᵢ) ≤ μ ∑ xᵢ ^ λ`.
* Answer: H.-N. Shi, *Solution of an open problem proposed by Feng Qi*,
  RGMIA Research Report Collection 10(4) (2007), Art. 9,
  https://rgmia.org/papers/v10n4/solFQi.pdf :
  the right inequality is untenable (no finite `μ`); the left one holds for every `α ≥ 1` with
  `β = e ^ α / α ^ α` (Theorem 1, sharp), also for infinite series (Theorem 2).

Conventions: a point of `ℝⁿ₊` is `x : Fin n → ℝ` with `∀ i, 0 ≤ x i`; powers are `Real.rpow`.
The right-hand failure is proved with a witness whose coordinates are all positive, so the value
Lean gives to `0 ^ λ` plays no role there. The proofs are elementary: instead of Shi's
Schur-convexity argument they use `xᵢ ^ α ≤ xᵢ * (∑ xⱼ) ^ (α - 1)` and `y + 1 ≤ exp y`.

Main results:
* `Form20663.qi_open_problem_answer`: the answer for every `n ≥ 2`, in one statement;
* `Form20663.right_ineq_fails`, `Form20663.no_constants_for_double_inequality`,
  `Form20663.paper_witness`: the right inequality fails, for every `λ` and `μ`;
* `Form20663.theorem1`, `Form20663.best_constant`: Shi's Theorem 1 and sharpness of `e^α/α^α`;
* `Form20663.theorem1_eq_iff` (`α > 1`): Shi's equality case;
  `Form20663.theorem1_eq_iff_of_alpha_eq_one` and
  `Form20663.equality_claim_fails_at_alpha_one`: at `α = 1` the equality case is different;
* `Form20663.lemma2`: Shi's Lemma 2;
* `Form20663.qi_inequality`: Shi's Remark 1 for `α = 2` (Qi's inequality with `e ^ 2 / 4`);
* `Form20663.theorem2`: Shi's Theorem 2 (infinite series).
-/

namespace Form20663

/-! ### One-variable inequality (Shi, Lemma 2) -/

/-- Strict form of the core inequality: for `α > 0`, `s ≥ 0`, `s ≠ α`,
`(e ^ α / α ^ α) * s ^ α < e ^ s`. -/
theorem key_lt {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) (hne : s ≠ α) :
    Real.exp α / α ^ α * s ^ α < Real.exp s := by
  have hy : s / α - 1 ≠ 0 := by
    intro h0
    apply hne
    have h2 : s / α = 1 := by linarith
    have h3 := (div_eq_iff hα.ne').mp h2
    linarith
  have h1 : s / α < Real.exp (s / α - 1) := by
    have := Real.add_one_lt_exp hy
    linarith
  have h2 : (s / α) ^ α < Real.exp (s / α - 1) ^ α :=
    Real.rpow_lt_rpow (div_nonneg hs hα.le) h1 hα
  have e1 : (s / α - 1) * α = s - α := by
    rw [sub_mul, div_mul_cancel₀ s hα.ne', one_mul]
  have h3 : Real.exp (s / α - 1) ^ α = Real.exp (s - α) := by
    rw [← Real.exp_mul, e1]
  rw [h3, Real.div_rpow hs hα.le] at h2
  have e2 : Real.exp α / α ^ α * s ^ α = Real.exp α * (s ^ α / α ^ α) := by ring
  rw [e2]
  calc Real.exp α * (s ^ α / α ^ α) < Real.exp α * Real.exp (s - α) :=
        mul_lt_mul_of_pos_left h2 (Real.exp_pos α)
    _ = Real.exp s := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- The core inequality: for `α > 0`, `s ≥ 0`, `(e ^ α / α ^ α) * s ^ α ≤ e ^ s`. -/
theorem key_le {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    Real.exp α / α ^ α * s ^ α ≤ Real.exp s := by
  by_cases h : s = α
  · rw [h]
    exact (div_mul_cancel₀ (Real.exp α) (Real.rpow_pos_of_pos hα α).ne').le
  · exact (key_lt hα hs h).le

/-- Equality in the core inequality holds exactly at `s = α`. -/
theorem key_eq_iff {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    Real.exp α / α ^ α * s ^ α = Real.exp s ↔ s = α := by
  constructor
  · intro h
    by_contra hne
    exact (key_lt hα hs hne).ne h
  · intro h
    rw [h]
    exact div_mul_cancel₀ (Real.exp α) (Real.rpow_pos_of_pos hα α).ne'

/-- **Shi, Lemma 2.** For positive reals `s` and `α`, `e ^ α / α ^ α ≤ e ^ s / s ^ α`,
with equality if and only if `s = α`. -/
theorem lemma2 {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    Real.exp α / α ^ α ≤ Real.exp s / s ^ α ∧
      (Real.exp α / α ^ α = Real.exp s / s ^ α ↔ s = α) := by
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  refine ⟨(le_div_iff₀ hsα).mpr (key_le hα hs.le), ?_⟩
  rw [eq_div_iff hsα.ne']
  exact key_eq_iff hα hs.le

/-! ### Power sums against the power of the sum -/

/-- For `y ≥ 0` and `α ≥ 1`, `y ^ α = y * y ^ (α - 1)` (also when `y = 0`). -/
theorem rpow_eq_mul_rpow_sub_one {y α : ℝ} (hy : 0 ≤ y) (hα : 1 ≤ α) :
    y ^ α = y * y ^ (α - 1) := by
  have hne : (1 : ℝ) + (α - 1) ≠ 0 := by
    have : (0 : ℝ) < 1 + (α - 1) := by linarith
    exact this.ne'
  have h := Real.rpow_add' hy hne
  have e : (1 : ℝ) + (α - 1) = α := by ring
  rw [e, Real.rpow_one] at h
  exact h

/-- For `x ∈ ℝⁿ₊` and `α ≥ 1`, `∑ xᵢ ^ α ≤ (∑ xᵢ) ^ α`. -/
theorem sum_rpow_le_rpow_sum {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) {α : ℝ}
    (hα : 1 ≤ α) : ∑ i, x i ^ α ≤ (∑ i, x i) ^ α := by
  have hs : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx i)
  have hle : ∀ i, x i ≤ ∑ j, x j := fun i =>
    Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
  calc ∑ i, x i ^ α ≤ ∑ i, x i * (∑ j, x j) ^ (α - 1) := by
        apply Finset.sum_le_sum
        intro i _
        rw [rpow_eq_mul_rpow_sub_one (hx i) hα]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx i) (hle i) (by linarith)) (hx i)
    _ = (∑ i, x i) * (∑ j, x j) ^ (α - 1) := by rw [Finset.sum_mul]
    _ = (∑ i, x i) ^ α := (rpow_eq_mul_rpow_sub_one hs hα).symm

/-! ### Shi, Theorem 1, and sharpness of the constant -/

/-- **Shi, Theorem 1 (inequality (5)).** For `x ∈ ℝⁿ₊` and `α ≥ 1`,
`(e ^ α / α ^ α) * ∑ xᵢ ^ α ≤ exp (∑ xᵢ)`. (The paper assumes `n ≥ 2`; this holds for every `n`.) -/
theorem theorem1 {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) {α : ℝ} (hα : 1 ≤ α) :
    Real.exp α / α ^ α * ∑ i, x i ^ α ≤ Real.exp (∑ i, x i) := by
  have hα0 : 0 < α := by linarith
  have hs : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx i)
  calc Real.exp α / α ^ α * ∑ i, x i ^ α ≤ Real.exp α / α ^ α * (∑ i, x i) ^ α :=
        mul_le_mul_of_nonneg_left (sum_rpow_le_rpow_sum x hx hα)
          (div_nonneg (Real.exp_pos α).le (Real.rpow_pos_of_pos hα0 α).le)
    _ ≤ Real.exp (∑ i, x i) := key_le hα0 hs

/-- **Shi, Remark 1 (first part).** `α = 2` in Theorem 1 gives Qi's inequality (1):
`(e ^ 2 / 4) ∑ xᵢ ^ 2 ≤ exp (∑ xᵢ)` for `x ∈ ℝⁿ₊`. -/
theorem qi_inequality {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Real.exp 2 / 4 * ∑ i, x i ^ 2 ≤ Real.exp (∑ i, x i) := by
  have h := theorem1 (α := 2) x hx (by norm_num)
  have e1 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [Real.rpow_two]
    norm_num
  have e2 : ∑ i, x i ^ (2 : ℝ) = ∑ i, x i ^ 2 :=
    Finset.sum_congr rfl (fun i _ => Real.rpow_two (x i))
  rw [e1, e2] at h
  exact h

/-- The point `(0, …, 0, a, 0, …, 0)` of `ℝⁿ`, with `a` in coordinate `i`. -/
noncomputable def spike {n : ℕ} (i : Fin n) (a : ℝ) : Fin n → ℝ :=
  fun j => if j = i then a else 0

theorem spike_nonneg {n : ℕ} (i : Fin n) {a : ℝ} (ha : 0 ≤ a) : ∀ j, 0 ≤ spike i a j := by
  intro j
  show 0 ≤ (if j = i then a else 0)
  by_cases h : j = i
  · exact ha.trans_eq (if_pos h).symm
  · exact (le_refl (0 : ℝ)).trans_eq (if_neg h).symm

theorem sum_spike {n : ℕ} (i : Fin n) (a : ℝ) : ∑ j, spike i a j = a := by
  rw [Finset.sum_eq_single i]
  · show (if i = i then a else 0) = a
    exact if_pos rfl
  · intro b _ hb
    show (if b = i then a else 0) = 0
    exact if_neg hb
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem sum_rpow_spike {n : ℕ} (i : Fin n) (a : ℝ) {p : ℝ} (hp : p ≠ 0) :
    ∑ j, spike i a j ^ p = a ^ p := by
  rw [Finset.sum_eq_single i]
  · show (if i = i then a else 0) ^ p = a ^ p
    exact congrArg (fun y : ℝ => y ^ p) (if_pos rfl)
  · intro b _ hb
    show (if b = i then a else 0) ^ p = 0
    exact (congrArg (fun y : ℝ => y ^ p) (if_neg hb)).trans (Real.zero_rpow hp)
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **Best possible constant.** For `n ≥ 1` and `α ≥ 1`, a constant `β` satisfies
`β ∑ xᵢ ^ α ≤ exp (∑ xᵢ)` on all of `ℝⁿ₊` if and only if `β ≤ e ^ α / α ^ α`.
(Shi states the equality case of Theorem 1, which gives this; the extremal point is `(α, 0, …, 0)`.) -/
theorem best_constant {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 ≤ α) (β : ℝ) :
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → β * ∑ i, x i ^ α ≤ Real.exp (∑ i, x i)) ↔
      β ≤ Real.exp α / α ^ α := by
  have hα0 : 0 < α := by linarith
  have hαα : 0 < α ^ α := Real.rpow_pos_of_pos hα0 α
  constructor
  · intro h
    have h1 := h (spike (⟨0, by omega⟩ : Fin n) α) (spike_nonneg _ hα0.le)
    rw [sum_rpow_spike _ α hα0.ne', sum_spike] at h1
    exact (le_div_iff₀ hαα).mpr h1
  · intro hβ x hx
    have hP : 0 ≤ ∑ i, x i ^ α := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hx i) α)
    calc β * ∑ i, x i ^ α ≤ Real.exp α / α ^ α * ∑ i, x i ^ α :=
          mul_le_mul_of_nonneg_right hβ hP
      _ ≤ Real.exp (∑ i, x i) := theorem1 x hx hα

/-! ### The equality case of Theorem 1 -/

/-- **Shi, Theorem 1, equality case, for `α > 1`.** For `x ∈ ℝⁿ₊`, equality holds in (5) if and
only if `xᵢ = α` for some `i` and `xⱼ = 0` for all `j ≠ i`. -/
theorem theorem1_eq_iff {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) {α : ℝ} (hα : 1 < α) :
    Real.exp α / α ^ α * ∑ i, x i ^ α = Real.exp (∑ i, x i) ↔
      ∃ i, x i = α ∧ ∀ j, j ≠ i → x j = 0 := by
  have hα0 : 0 < α := by linarith
  have hα1 : 1 ≤ α := hα.le
  have hαα : 0 < α ^ α := Real.rpow_pos_of_pos hα0 α
  have hc : 0 < Real.exp α / α ^ α := div_pos (Real.exp_pos α) hαα
  have hs : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx i)
  have hle : ∀ i, x i ≤ ∑ j, x j := fun i =>
    Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
  constructor
  · intro heq
    have h1 : Real.exp α / α ^ α * (∑ i, x i) ^ α = Real.exp (∑ i, x i) := by
      apply le_antisymm (key_le hα0 hs)
      calc Real.exp (∑ i, x i) = Real.exp α / α ^ α * ∑ i, x i ^ α := heq.symm
        _ ≤ Real.exp α / α ^ α * (∑ i, x i) ^ α :=
          mul_le_mul_of_nonneg_left (sum_rpow_le_rpow_sum x hx hα1) hc.le
    have hsα : ∑ i, x i = α := (key_eq_iff hα0 hs).mp h1
    have hPs : ∑ i, x i ^ α = (∑ i, x i) ^ α :=
      mul_left_cancel₀ hc.ne' (heq.trans h1.symm)
    have hpt : ∀ i ∈ Finset.univ, x i ^ α ≤ x i * (∑ j, x j) ^ (α - 1) := by
      intro i _
      rw [rpow_eq_mul_rpow_sub_one (hx i) hα1]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx i) (hle i) (by linarith)) (hx i)
    have hsum2 : ∑ i, x i * (∑ j, x j) ^ (α - 1) = (∑ i, x i) ^ α := by
      rw [← Finset.sum_mul]
      exact (rpow_eq_mul_rpow_sub_one hs hα1).symm
    have heqpt : ∀ i ∈ Finset.univ, x i ^ α = x i * (∑ j, x j) ^ (α - 1) :=
      (Finset.sum_eq_sum_iff_of_le hpt).mp (hPs.trans hsum2.symm)
    have hs_ne : ∑ i, x i ≠ 0 := by
      rw [hsα]
      exact hα0.ne'
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs_ne
    have hxi : x i = ∑ j, x j := by
      have e1 : x i * x i ^ (α - 1) = x i * (∑ j, x j) ^ (α - 1) := by
        rw [← rpow_eq_mul_rpow_sub_one (hx i) hα1]
        exact heqpt i (Finset.mem_univ i)
      have e2 : x i ^ (α - 1) = (∑ j, x j) ^ (α - 1) := mul_left_cancel₀ hi e1
      by_contra hne
      have hlt : x i < ∑ j, x j := lt_of_le_of_ne (hle i) hne
      have h3 := Real.rpow_lt_rpow (hx i) hlt (by linarith : (0 : ℝ) < α - 1)
      rw [e2] at h3
      exact lt_irrefl _ h3
    refine ⟨i, hxi.trans hsα, fun j hj => ?_⟩
    have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    have hjle : x j ≤ ∑ y ∈ Finset.univ.erase i, x y :=
      Finset.single_le_sum (fun y _ => hx y) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hj0 := hx j
    linarith
  · rintro ⟨i, hxi, hrest⟩
    have hxeq : x = spike i α := by
      funext j
      show x j = if j = i then α else 0
      by_cases h : j = i
      · rw [if_pos h, h, hxi]
      · rw [if_neg h, hrest j h]
    rw [hxeq, sum_rpow_spike i α hα0.ne', sum_spike i α]
    exact div_mul_cancel₀ (Real.exp α) hαα.ne'

/-- **The equality case at `α = 1`.** Here equality in (5) holds if and only if `∑ xᵢ = 1`
(this is the case `α = 1` of Móri, J. Inequal. Pure Appl. Math. 9(3) (2008), Art. 87, Remark 1). -/
theorem theorem1_eq_iff_of_alpha_eq_one {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) {α : ℝ}
    (hα : α = 1) :
    Real.exp α / α ^ α * ∑ i, x i ^ α = Real.exp (∑ i, x i) ↔ ∑ i, x i = 1 := by
  subst hα
  have hs : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx i)
  have h := key_eq_iff (α := 1) one_pos hs
  rw [Real.rpow_one (∑ i, x i)] at h
  have e : ∑ i, x i ^ (1 : ℝ) = ∑ i, x i :=
    Finset.sum_congr rfl (fun i _ => Real.rpow_one (x i))
  rw [e]
  exact h

/-- Shi's Theorem 1 states its equality case for all `α ≥ 1`; the "only if" part fails at
`α = 1`: for `n = 2` and `x = (1/2, 1/2)` both sides of (5) equal `e`, but `x` has no
coordinate equal to `α = 1`. (The proof in the paper treats `α > 1` only.) -/
theorem equality_claim_fails_at_alpha_one :
    ∃ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) ∧
      Real.exp 1 / (1 : ℝ) ^ (1 : ℝ) * ∑ i, x i ^ (1 : ℝ) = Real.exp (∑ i, x i) ∧
      ¬ ∃ i, x i = 1 ∧ ∀ j, j ≠ i → x j = 0 := by
  have hx : ∀ i : Fin 2, (0 : ℝ) ≤ (fun _ : Fin 2 => (1 : ℝ) / 2) i := fun _ => by norm_num
  have hsum : ∑ i : Fin 2, (fun _ : Fin 2 => (1 : ℝ) / 2) i = 1 := by
    rw [Fin.sum_univ_two]
    norm_num
  refine ⟨fun _ => (1 : ℝ) / 2, hx, ?_, ?_⟩
  · exact (theorem1_eq_iff_of_alpha_eq_one _ hx rfl).mpr hsum
  · rintro ⟨i, hi, _⟩
    norm_num at hi

/-! ### The right inequality is untenable -/

/-- `exp` beats every real power times every constant: for all `l` and `M` there is `t > 0`
with `M * t ^ l < exp t`. -/
theorem exists_pos_mul_rpow_lt_exp (l M : ℝ) : ∃ t : ℝ, 0 < t ∧ M * t ^ l < Real.exp t := by
  have h1 := (tendsto_exp_div_rpow_atTop l).eventually_gt_atTop M
  have h2 := Filter.eventually_gt_atTop (0 : ℝ)
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  exact ⟨t, ht2, (lt_div_iff₀ (Real.rpow_pos_of_pos ht2 l)).mp ht1⟩

/-- **The right inequality of (2) fails.** For every `n ≥ 1`, every exponent `l` and every
constant `μ` there is `x` with all coordinates positive and `μ ∑ xᵢ ^ l < exp (∑ xᵢ)`.
(Shi proves this for `n = 2` and `l > 0`; the witness here is `x = (t, …, t)` with `t` large.) -/
theorem right_ineq_fails {n : ℕ} (hn : 1 ≤ n) (l μ : ℝ) :
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ μ * ∑ i, x i ^ l < Real.exp (∑ i, x i) := by
  obtain ⟨t, ht, hlt⟩ := exists_pos_mul_rpow_lt_exp l (μ * n)
  refine ⟨fun _ => t, fun _ => ht, ?_⟩
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : ∑ _i : Fin n, t ^ l = n * t ^ l := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e2 : ∑ _i : Fin n, t = n * t := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  show μ * ∑ _i : Fin n, t ^ l < Real.exp (∑ _i : Fin n, t)
  rw [e1, e2]
  calc μ * (n * t ^ l) = μ * n * t ^ l := by ring
    _ < Real.exp t := hlt
    _ ≤ Real.exp (n * t) := Real.exp_le_exp.mpr (by nlinarith)

/-- Shi's own witness (pp. 1–2): for `l > 0`, `n = 2` and `x = (t, 0)` with `t` large,
`μ (x₁ ^ l + x₂ ^ l) < exp (x₁ + x₂)`. -/
theorem paper_witness {l : ℝ} (hl : 0 < l) (μ : ℝ) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ spike (0 : Fin 2) t i) ∧
      μ * ∑ i, spike (0 : Fin 2) t i ^ l < Real.exp (∑ i, spike (0 : Fin 2) t i) := by
  obtain ⟨t, ht, hlt⟩ := exists_pos_mul_rpow_lt_exp l μ
  refine ⟨t, ht, spike_nonneg _ ht.le, ?_⟩
  rw [sum_rpow_spike (0 : Fin 2) t hl.ne', sum_spike (0 : Fin 2) t]
  exact hlt

/-- Hence, for `n ≥ 2`, no constants `α, λ` and `0 < β, μ` make the double inequality (2) hold
on all of `ℝⁿ₊`. -/
theorem no_constants_for_double_inequality {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ α l β μ : ℝ, 0 < β ∧ 0 < μ ∧ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
      β * ∑ i, x i ^ α ≤ Real.exp (∑ i, x i) ∧ Real.exp (∑ i, x i) ≤ μ * ∑ i, x i ^ l := by
  rintro ⟨α, l, β, μ, _, _, h⟩
  obtain ⟨x, hxpos, hlt⟩ := right_ineq_fails (n := n) (by omega) l μ
  exact absurd (h x (fun i => (hxpos i).le)).2 (not_le.mpr hlt)

/-! ### The answer, in one statement -/

/-- **Answer to Qi's Open Problem 1 (Shi 2007), for every `n ≥ 2`.**
1. The right inequality `exp (∑ xᵢ) ≤ μ ∑ xᵢ ^ λ` admits no constant: for every `λ` and `μ` it
   fails at some `x` with all coordinates positive.
2. For every `α ≥ 1`, the left inequality `β ∑ xᵢ ^ α ≤ exp (∑ xᵢ)` holds on `ℝⁿ₊` exactly when
   `β ≤ e ^ α / α ^ α`; so `e ^ α / α ^ α` is the best possible constant. -/
theorem qi_open_problem_answer {n : ℕ} (hn : 2 ≤ n) :
    (∀ l μ : ℝ, ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ μ * ∑ i, x i ^ l < Real.exp (∑ i, x i)) ∧
    (∀ α : ℝ, 1 ≤ α → ∀ β : ℝ,
      ((∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → β * ∑ i, x i ^ α ≤ Real.exp (∑ i, x i)) ↔
        β ≤ Real.exp α / α ^ α)) :=
  ⟨fun l μ => right_ineq_fails (by omega) l μ, fun _ hα β => best_constant (by omega) hα β⟩

/-! ### Shi, Theorem 2 (infinite series) -/

/-- **Shi, Theorem 2 (inequality (6)).** If `xᵢ ≥ 0` and `∑ xᵢ < ∞`, then for `α ≥ 1` the series
`∑ xᵢ ^ α` converges and `(e ^ α / α ^ α) ∑ xᵢ ^ α ≤ exp (∑ xᵢ)`. (Indices start at `0` here.) -/
theorem theorem2 (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (hsum : Summable x) {α : ℝ} (hα : 1 ≤ α) :
    Summable (fun i => x i ^ α) ∧
      Real.exp α / α ^ α * ∑' i, x i ^ α ≤ Real.exp (∑' i, x i) := by
  have hα0 : 0 < α := by linarith
  have hS : 0 ≤ ∑' i, x i := tsum_nonneg hx
  have hle : ∀ i, x i ≤ ∑' j, x j := fun i => hsum.le_tsum i (fun j _ => hx j)
  have hpt : ∀ i, x i ^ α ≤ x i * (∑' j, x j) ^ (α - 1) := by
    intro i
    rw [rpow_eq_mul_rpow_sub_one (hx i) hα]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx i) (hle i) (by linarith)) (hx i)
  have hsum2 : Summable (fun i => x i * (∑' j, x j) ^ (α - 1)) := hsum.mul_right _
  have hsumα : Summable (fun i => x i ^ α) :=
    Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hx i) α) hpt hsum2
  refine ⟨hsumα, ?_⟩
  have h1 : ∑' i, x i ^ α ≤ (∑' i, x i) ^ α := by
    calc ∑' i, x i ^ α ≤ ∑' i, x i * (∑' j, x j) ^ (α - 1) :=
          Summable.tsum_le_tsum hpt hsumα hsum2
      _ = (∑' i, x i) * (∑' j, x j) ^ (α - 1) := hsum.tsum_mul_right _
      _ = (∑' i, x i) ^ α := (rpow_eq_mul_rpow_sub_one hS hα).symm
  calc Real.exp α / α ^ α * ∑' i, x i ^ α ≤ Real.exp α / α ^ α * (∑' i, x i) ^ α :=
        mul_le_mul_of_nonneg_left h1
          (div_nonneg (Real.exp_pos α).le (Real.rpow_pos_of_pos hα0 α).le)
    _ ≤ Real.exp (∑' i, x i) := key_le hα0 hS

end Form20663
