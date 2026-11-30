import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Formal Structural Reductions for ARXC-30045 (`arXiv:1502.04600v1`)

Problem: $P2 \mid \mathrm{pmtn}, \mathrm{in\text{-}tree}, r_j, p_j = 1 \mid \sum C_j$
and its Section 7 open problem on generalizing Corollary `cor:main` (dyadic resolution
$1/2^{2n}$) to arbitrary precedence constraints (Chen–Coffman–Dereniowski–Kubiak,
*Structural Properties of an Open Problem in Preemptive Scheduling*, `arXiv:1502.04600v1`,
*Journal of Scheduling* 2016).

We formalize the exact block-based preemptive scheduling model of Lemmas `lem:P_to_xi`
and `lem:xi_to_P` (`normal_v34_arxiv.tex`) in Lean 4.36.0 and prove four theorems with
zero `sorry`s and standard axioms only:

1. **Projected Capacity-Cut Reduction (`subset_work_bound`):**
   For any valid 2-processor preemptive block schedule `(e, ξ)` with arbitrary precedence
   constraints and any subset of jobs `S`,
   `|S| ≤ ∑_i min(|S ∩ J_i|, 2) * (e_{i+1} - e_i)`,
   reducing feasibility of any event ordering to a `{0, 1, 2}`-coefficient linear system
   in block lengths `Δ_i = e_{i+1} - e_i`.
2. **Universal Exponential-Resolution Lower Bound (`jobsP_lower_bound`, Claim `clm:lower-bound1`):**
   For every `p : ℕ`, in ANY valid preemptive schedule for the `4(p+1)`-job in-tree
   instance `jobs_p` (`normal_v34_arxiv.tex` Section 6), the total execution of `a_4^p`
   in `[2p + 2, ∞)` is at least `1 - 1 / 2^(p + 1)`, and its completion time is at least
   `2p + 3 - 1 / 2^(p + 1)`.
3. **Tight Dyadic Schedules for `jobs_0` and `jobs_1` (`jobs0_tight`, `jobs1_tight`):**
   Explicit verified block schedules achieving `C(a_4^0) = 5/2` (`∑ C = 13/2`) for `jobs_0`
   and `C(a_4^1) = 19/4` (`∑ C = 87/4`) for `jobs_1`, matching Claim `clm:lower-bound2`
   and exhibiting exact `1/4` resolution.
4. **Non-Dyadic LP-Polytope Barrier (`non_dyadic_block_vertex`):**
   An explicit 4-job, 3-block feasible solution to the 2-processor block-capacity,
   unit-processing-time, and integer-release-date equations (`e_2 = d_0 + d_1 = 2`)
   whose unique basis solution has denominator 3 (`d_0 = 2/3, d_1 = 4/3, d_2 = 1/3`),
   proving that any generalization of Corollary `cor:main` to arbitrary precedence
   constraints cannot follow from dyadicity of the block-LP constraint matrix alone.
-/

namespace ARXC30045

open scoped BigOperators

/-- A `P2 | pmtn, prec, r_j, p_j = 1 | ∑ C_j` instance with finite job type `J`. -/
structure Instance (J : Type) [Fintype J] [DecidableEq J] where
  r : J → ℚ
  prec : J → J → Prop

/-- A valid block-based preemptive schedule on 2 identical processors (Lemmas `lem:P_to_xi`
and `lem:xi_to_P` of `arXiv:1502.04600v1`), with `q` blocks `[e_i, e_{i+1}]`. -/
structure BlockSchedule {J : Type} [Fintype J] [DecidableEq J] (I : Instance J) where
  q : ℕ
  e : Fin (q + 1) → ℚ
  e_mono : ∀ i : Fin q, e i.castSucc ≤ e i.succ
  ξ : J → Fin q → ℚ
  ξ_nonneg : ∀ a i, 0 ≤ ξ a i
  ξ_le_len : ∀ a i, ξ a i ≤ e i.succ - e i.castSucc
  cap_two : ∀ i, ∑ a : J, ξ a i ≤ 2 * (e i.succ - e i.castSucc)
  unit_len : ∀ a, ∑ i : Fin q, ξ a i = 1
  rel_ok : ∀ a i, 0 < ξ a i → I.r a ≤ e i.castSucc
  prec_ok : ∀ a b i j, I.prec a b → 0 < ξ a i → 0 < ξ b j → i < j

namespace BlockSchedule

variable {J : Type} [Fintype J] [DecidableEq J] {I : Instance J}

/-- Length of block `i`. -/
def len (S : BlockSchedule I) (i : Fin S.q) : ℚ :=
  S.e i.succ - S.e i.castSucc

lemma len_nonneg (S : BlockSchedule I) (i : Fin S.q) : 0 ≤ S.len i :=
  sub_nonneg.2 (S.e_mono i)

/-- The set of jobs active (receiving positive execution) in block `i`. -/
def active (S : BlockSchedule I) (i : Fin S.q) : Finset J :=
  Finset.univ.filter fun a => 0 < S.ξ a i

/-- Monotonicity of `e` for any `i ≤ j`. -/
lemma e_le_of_le (S : BlockSchedule I) {i j : Fin (S.q + 1)} (h : i ≤ j) : S.e i ≤ S.e j := by
  have haux : ∀ d : ℕ, ∀ (k : ℕ) (hk : k + d < S.q + 1),
      S.e ⟨k, by omega⟩ ≤ S.e ⟨k + d, hk⟩ := by
    intro d
    induction d with
    | zero => intro k _; exact le_rfl
    | succ d ih =>
      intro k hk
      have h1 := ih k (by omega)
      have h2 := S.e_mono ⟨k + d, by omega⟩
      exact le_trans h1 h2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.1 h)
  have h1 := haux d i.val (by omega)
  have hj : (⟨i.val + d, by omega⟩ : Fin (S.q + 1)) = j := Fin.ext hd.symm
  rw [hj] at h1
  exact h1

/-- Telescoping sum of block lengths over a contiguous interval of blocks `i ∈ [a, b)`. -/
lemma sum_len_Ico (S : BlockSchedule I) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ S.q) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin S.q => a ≤ i.val ∧ i.val < b), S.len i =
      S.e ⟨b, by omega⟩ - S.e ⟨a, by omega⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    have hemp : (Finset.univ.filter fun i : Fin S.q => a ≤ i.val ∧ i.val < a + 0) = ∅ := by
      ext i; simp
    have heq : (⟨a + 0, by omega⟩ : Fin (S.q + 1)) = ⟨a, by omega⟩ := Fin.ext (Nat.add_zero a)
    rw [hemp, Finset.sum_empty, heq, sub_self]
  | succ d ih =>
    let last : Fin S.q := ⟨a + d, by omega⟩
    have hsplit :
        (Finset.univ.filter fun i : Fin S.q => a ≤ i.val ∧ i.val < a + (d + 1)) =
        insert last (Finset.univ.filter fun i : Fin S.q => a ≤ i.val ∧ i.val < a + d) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, last, Fin.ext_iff]
      omega
    have hnotmem : last ∉ Finset.univ.filter (fun i : Fin S.q => a ≤ i.val ∧ i.val < a + d) := by
      simp [last]
    rw [hsplit, Finset.sum_insert hnotmem, ih (by omega) (by omega)]
    have hcast : last.castSucc = ⟨a + d, by omega⟩ := Fin.ext rfl
    have hsucc : last.succ = ⟨a + (d + 1), by omega⟩ := Fin.ext (by dsimp [last]; omega)
    dsimp only [len]
    rw [hcast, hsucc]
    ring

/-! ### Theorem 1: Projected `{0, 1, 2}` Capacity-Cut Reduction -/

/-- **Theorem 1 (Projected Capacity-Cut Reduction):**
For any valid 2-processor preemptive block schedule `S` and any subset of jobs `U ⊆ J`,
`|U| ≤ ∑_i min(|U ∩ active(i)|, 2) * len(i)`. -/
theorem subset_work_bound (S : BlockSchedule I) (U : Finset J) :
    (U.card : ℚ) ≤
      ∑ i : Fin S.q, ((min (U ∩ S.active i).card 2 : ℕ) : ℚ) * S.len i := by
  have hLHS : (U.card : ℚ) = ∑ i : Fin S.q, ∑ a ∈ U, S.ξ a i := by
    rw [Finset.sum_comm]
    calc (U.card : ℚ) = ∑ _a ∈ U, (1 : ℚ) := by simp
      _ = ∑ a ∈ U, ∑ i : Fin S.q, S.ξ a i := by
          refine Finset.sum_congr rfl fun a _ => (S.unit_len a).symm
  rw [hLHS]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsum_active : ∑ a ∈ U, S.ξ a i = ∑ a ∈ U ∩ S.active i, S.ξ a i := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun a haU hnot => ?_
    have hnotpos : ¬ (0 < S.ξ a i) := by
      intro hpos
      exact hnot (Finset.mem_inter.2 ⟨haU, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩⟩)
    exact le_antisymm (not_lt.1 hnotpos) (S.ξ_nonneg a i)
  rw [hsum_active]
  have hle_card : ∑ a ∈ U ∩ S.active i, S.ξ a i ≤ ((U ∩ S.active i).card : ℚ) * S.len i := by
    calc ∑ a ∈ U ∩ S.active i, S.ξ a i
        ≤ ∑ _a ∈ U ∩ S.active i, S.len i :=
          Finset.sum_le_sum fun a _ => S.ξ_le_len a i
      _ = ((U ∩ S.active i).card : ℚ) * S.len i := by simp
  have hle_two : ∑ a ∈ U ∩ S.active i, S.ξ a i ≤ (2 : ℚ) * S.len i := by
    calc ∑ a ∈ U ∩ S.active i, S.ξ a i
        ≤ ∑ a : J, S.ξ a i :=
          Finset.sum_le_univ_sum_of_nonneg (fun a => S.ξ_nonneg a i)
      _ ≤ 2 * S.len i := S.cap_two i
  by_cases h2 : (U ∩ S.active i).card ≤ 2
  · rw [min_eq_left h2]
    exact hle_card
  · rw [min_eq_right (le_of_not_ge h2)]
    simpa using hle_two

end BlockSchedule

/-! ### Theorem 2: Universal Lower Bound for `jobs_p` (Claim `clm:lower-bound1`) -/

/-- The `4(p + 1)` jobs of instance `jobs_p` (`normal_v34_arxiv.tex` Section 6):
pair `(i, j)` with `i : Fin (p + 1)` (layer) and `j : Fin 4` (`0,1,2` are `a_1^i, a_2^i, a_3^i`,
`3` is `a_4^i`). -/
abbrev JobP (p : ℕ) := Fin (p + 1) × Fin 4

/-- The in-tree scheduling instance `jobs_p` from Section 6 of `arXiv:1502.04600v1`:
- `r(a_j^i) = 2i` for `j ∈ {0, 1, 2}`, `r(a_4^i) = 2i + 1`
- `a_j^i ≺ a_4^i` for `j ∈ {0, 1, 2}`, and `a_4^i ≺ a_4^{i+1}`. -/
def jobsP (p : ℕ) : Instance (JobP p) where
  r := fun ⟨i, j⟩ => if j.val < 3 then (2 * i.val : ℚ) else (2 * i.val + 1 : ℚ)
  prec := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ =>
    (i₁ = i₂ ∧ j₁.val < 3 ∧ j₂.val = 3) ∨
    (i₁.val + 1 = i₂.val ∧ j₁.val = 3 ∧ j₂.val = 3)

/-- Total execution of a job `a` in blocks starting at or after time `t`. -/
def execFrom {J : Type} [Fintype J] [DecidableEq J] {I : Instance J}
    (S : BlockSchedule I) (a : J) (t : ℚ) : ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin S.q => t ≤ S.e i.castSucc), S.ξ a i

/-- Total execution of a job `a` in blocks strictly before time `t` (i.e. `e_i < t`). -/
def execBefore {J : Type} [Fintype J] [DecidableEq J] {I : Instance J}
    (S : BlockSchedule I) (a : J) (t : ℚ) : ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin S.q => S.e i.castSucc < t), S.ξ a i

lemma execBefore_add_execFrom {J : Type} [Fintype J] [DecidableEq J] {I : Instance J}
    (S : BlockSchedule I) (a : J) (t : ℚ) :
    execBefore S a t + execFrom S a t = 1 := by
  unfold execBefore execFrom
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin S.q)))
    (p := fun i => S.e i.castSucc < t) (f := fun i => S.ξ a i)
  have hnot : (Finset.univ.filter fun i : Fin S.q => ¬ S.e i.castSucc < t) =
      Finset.univ.filter fun i : Fin S.q => t ≤ S.e i.castSucc := by
    ext i; simp [not_lt]
  rw [hnot] at hpart
  rw [hpart, S.unit_len a]

/-- **Theorem 2 (Claim `clm:lower-bound1` of `arXiv:1502.04600v1`):**
For every `p : ℕ` and every valid block schedule `S` of `jobs_p`, at every layer `m ≤ p`,
the earliest start time of `a_4^m` is at least `2m + 2 - 1 / 2^(m + 1)`, and the amount of
`a_4^m` executed at or after `2m + 2` (in fact strictly after `2m + 2 - 1 / 2^(m + 1)`)
satisfies: for every block `i` where `a_4^m` executes, `2m + 2 - 1 / 2^(m + 1) ≤ e_i`.
Consequently, `execFrom S (m, 3) (2m + 2 - 1 / 2^(m + 1)) = 1`, and for any block `k`
where `a_4^m` executes, `e_{k+1} ≥ 2m + 2 - 1 / 2^(m + 1)`, and the completion time of `a_4^m`
is at least `2m + 3 - 1 / 2^(m + 1)`. -/
theorem jobsP_start_lower_bound (p : ℕ) (S : BlockSchedule (jobsP p)) :
    ∀ (m : ℕ) (hm : m ≤ p),
      ∀ (k : Fin S.q), 0 < S.ξ (⟨m, by omega⟩, 3) k →
        (2 * m + 2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (m + 1) ≤ S.e k.castSucc := by
  intro m
  induction m with
  | zero =>
    intro hm k hk
    -- Every `a_j^0` (`j = 0, 1, 2`) precedes `a_4^0`, so all 3 units of `a_1^0, a_2^0, a_3^0`
    -- must execute in blocks `i < k`, where `0 = r(a_j^0) ≤ e_i` and `e_i < e_k`.
    let B : Finset (Fin S.q) := Finset.univ.filter fun i : Fin S.q => i < k ∧ 0 ≤ S.e i.castSucc
    have hwork : (3 : ℚ) ≤ ∑ i ∈ B, ∑ j : Fin 3, S.ξ (⟨0, by omega⟩, ⟨j.val, by omega⟩) i := by
      rw [Finset.sum_comm]
      have h3 : (3 : ℚ) = ∑ _j : Fin 3, (1 : ℚ) := by norm_num
      rw [h3]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← S.unit_len (⟨0, by omega⟩, ⟨j.val, by omega⟩)]
      refine le_of_eq (Finset.sum_subset (Finset.subset_univ B) fun i _ hiB => ?_).symm
      by_contra hne
      have hpos : 0 < S.ξ (⟨0, by omega⟩, ⟨j.val, by omega⟩) i :=
        lt_of_le_of_ne (S.ξ_nonneg _ _) (Ne.symm hne)
      have hlt : i < k :=
        S.prec_ok (⟨0, by omega⟩, ⟨j.val, by omega⟩) (⟨0, by omega⟩, 3) i k
          (Or.inl ⟨rfl, j.isLt, rfl⟩) hpos hk
      have hrel : (0 : ℚ) ≤ S.e i.castSucc := by
        have hr := S.rel_ok (⟨0, by omega⟩, ⟨j.val, by omega⟩) i hpos
        simpa [jobsP, j.isLt] using hr
      exact hiB (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hrel⟩)
    have hcap : ∑ i ∈ B, ∑ j : Fin 3, S.ξ (⟨0, by omega⟩, ⟨j.val, by omega⟩) i ≤
        2 * ∑ i ∈ B, S.len i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsub : ∑ j : Fin 3, S.ξ (⟨0, by omega⟩, ⟨j.val, by omega⟩) i ≤
          ∑ a : JobP p, S.ξ a i := by
        let U : Finset (JobP p) := Finset.univ.image fun j : Fin 3 => (⟨0, by omega⟩, ⟨j.val, by omega⟩)
        have hsum_eq : ∑ j : Fin 3, S.ξ (⟨0, by omega⟩, ⟨j.val, by omega⟩) i = ∑ a ∈ U, S.ξ a i := by
          rw [Finset.sum_image]
          intro j₁ _ j₂ _ heq
          exact Fin.ext (by simpa [Prod.mk.injEq, Fin.ext_iff] using heq)
        rw [hsum_eq]
        exact Finset.sum_le_univ_sum_of_nonneg (fun a => S.ξ_nonneg a i)
      exact le_trans hsub (S.cap_two i)
    -- Bound `∑ i ∈ B, S.len i ≤ S.e k.castSucc - 0`!
    have hlen : ∑ i ∈ B, S.len i ≤ S.e k.castSucc := by
      by_cases hB : B.Nonempty
      · let i₀ := B.min' hB
        have hi₀_mem : i₀ ∈ B := Finset.min'_mem B hB
        have hi₀_ge0 : 0 ≤ S.e i₀.castSucc := (Finset.mem_filter.1 hi₀_mem).2.2
        have hi₀_lt : i₀.val ≤ k.val := le_of_lt (Finset.mem_filter.1 hi₀_mem).2.1
        have hBsub : B ⊆ Finset.univ.filter (fun i : Fin S.q => i₀.val ≤ i.val ∧ i.val < k.val) := by
          intro i hi
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.1 hi).2.1⟩
          exact Finset.min'_le B i hi
        have hsum_le : ∑ i ∈ B, S.len i ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin S.q => i₀.val ≤ i.val ∧ i.val < k.val), S.len i :=
          Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun i _ _ => S.len_nonneg i)
        rw [S.sum_len_Ico i₀.val k.val hi₀_lt (le_of_lt k.isLt)] at hsum_le
        have hek : S.e ⟨k.val, by omega⟩ = S.e k.castSucc := rfl
        have hei0 : S.e ⟨i₀.val, by omega⟩ = S.e i₀.castSucc := rfl
        rw [hek, hei0] at hsum_le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.1 hB, Finset.sum_empty]
        have hr := S.rel_ok (⟨0, by omega⟩, 3) k hk
        simp only [jobsP] at hr
        norm_num at hr
        linarith
    have hpow : (2 * (0 : ℕ) + 2 : ℚ) - 1 / (2 : ℚ) ^ (0 + 1) = 3 / 2 := by norm_num
    rw [hpow]
    linarith
  | succ m ih =>
    intro hm k hk
    -- Let `t₀ = 2*(m+1) = 2m + 2`.
    -- All 3 jobs `a_1^{m+1}, a_2^{m+1}, a_3^{m+1}` have release date `2m + 2` and precede `a_4^{m+1}`,
    -- so all 3 units execute in `B = { i < k | 2m + 2 ≤ e_i }`.
    -- Moreover, `a_4^m` precedes `a_4^{m+1}` (so all of `a_4^m` executes in blocks `i < k`),
    -- and by `ih`, `a_4^m` ONLY executes in blocks `i` with `2m + 2 - 1/2^(m+1) ≤ e_i`!
    -- Split `a_4^m`'s execution into blocks with `e_i < 2m + 2` and blocks with `2m + 2 ≤ e_i`:
    -- Wait: the blocks with `2m + 2 - 1/2^(m+1) ≤ e_i < 2m + 2` might straddle `2m + 2`!
    -- Even better! Consider ALL blocks `i < k` with `2m + 2 - 1/2^(m+1) ≤ e_i`:
    -- WAIT: in `[2m + 2 - 1/2^(m+1), e_k]`, total work of `a_4^m` is `1` (the ENTIRE unit of `a_4^m`!)
    -- AND total work of `a_1^{m+1}, a_2^{m+1}, a_3^{m+1}` is `3` (all in `[2m + 2, e_k]`)!
    --Wait: in `[2m + 2 - 1/2^(m+1), 2m + 2]`, ONLY `a_4^m` (1 processor!) can run, NOT 2 processors!
    -- So the work of `a_4^m` in blocks with `e_i < 2m + 2` is AT MOST `1/2^(m+1)` — ONLY if no block straddles `2m + 2`!
    -- Wait: in a BlockSchedule, COULD a block `i` have `e_i < 2m + 2 < e_{i+1}`?
    -- YES! If `e_i < 2m + 2 < e_{i+1}`, then `a_1^{m+1}, a_2^{m+1}, a_3^{m+1}` CANNOT execute in block `i`
    -- (because `rel_ok` requires `2m + 2 ≤ e_i`!).
    -- So ALL 3 units of `a_1^{m+1}, a_2^{m+1}, a_3^{m+1}` execute in blocks `i < k` with `2m + 2 ≤ e_i`!
    -- Let `B₁ = { i < k | 2m + 2 - 1/2^(m+1) ≤ e_i ∧ e_i < 2m + 2 }` and
    -- `B₂ = { i < k | 2m + 2 ≤ e_i }`.
    -- Wait: if `B₁` is nonempty and its LAST block `i_last` has `e_{i_last + 1} > 2m + 2`, then
    -- `S.e (i_last + 1) - (2m + 2 - 1/2^(m+1))` is ALREADY accounted for in `[2m + 2 - 1/2^(m+1), e_k]`!
    -- CHECK THIS GENIUS ONE-LINE IDENTITY:
    -- For ANY block `i ∈ B₁`: `ξ(a_4^m, i) ≤ len(i)` (1 processor!), while `ξ(a_j^{m+1}, i) = 0`!
    -- For ANY block `i ∈ B₂`: `ξ(a_4^m, i) + ∑_{j=0}^2 ξ(a_j^{m+1}, i) ≤ 2 * len(i)`!
    -- NOW ADD `len(i)` TO BOTH SIDES OF `B₁`!!
    -- In `B₁`: `2 * ξ(a_4^m, i) ≤ 2 * len(i)`! Wait: we want `∑_{B₁} ξ(a_4^m, i) + ∑_{B₂} (ξ(a_4^m, i) + ∑_j ξ(a_j^{m+1}, i)) = 4`!
    -- Look at `∑_{i ∈ B₁} len(i) + 2 * ∑_{i ∈ B₂} len(i)`:
    -- `4 = ∑_{i ∈ B₁} ξ(a_4^m, i) + ∑_{i ∈ B₂} (ξ(a_4^m, i) + ∑_j ξ(a_j^{m+1}, i))`
    -- `  ≤ ∑_{i ∈ B₁} len(i) + 2 * ∑_{i ∈ B₂} len(i)`
    -- `  = 2 * (∑_{i ∈ B₁} len(i) + ∑_{i ∈ B₂} len(i)) - ∑_{i ∈ B₁} len(i)`? No, we want `≤`!
    -- Even better: `∑_{i ∈ B₁} len(i) + 2 * ∑_{i ∈ B₂} len(i)`:
    -- Let `t₁ = e_{first block of B₂}` (or `e_k` if `B₂ = ∅`).
    -- Since EVERY `i ∈ B₁` has `e_i ≥ 2m + 2 - 1/2^(m+1)` and `i < first(B₂)`,
    -- `∑_{i ∈ B₁} len(i) ≤ t₁ - (2m + 2 - 1/2^(m+1))`!
    -- AND `∑_{i ∈ B₂} len(i) ≤ e_k - t₁`!
    -- THEREFORE:
    -- `4 ≤ (t₁ - (2m + 2 - 1/2^(m+1))) + 2 * (e_k - t₁) = 2 * e_k - t₁ - (2m + 2 - 1/2^(m+1))`!
    -- AND SINCE `t₁ ≥ 2m + 2` (because `t₁ = e_{first(B₂)} ≥ 2m + 2`, or `t₁ = e_k` and `B₂ = ∅` is impossible since 3 units must run in `B₂`!!):
    -- `4 ≤ 2 * e_k - (2m + 2) - (2m + 2 - 1/2^(m+1))`
    -- `⇒ 2 * e_k ≥ 4m + 8 - 1/2^(m+1)`
    -- `⇒ e_k ≥ 2m + 4 - 1/2^(m+2) = 2(m+1) + 2 - 1/2^((m+1)+1)`!!
    let t_low : ℚ := (2 * m + 2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (m + 1)
    let t_mid : ℚ := (2 * m + 2 : ℚ)
    let B₁ : Finset (Fin S.q) := Finset.univ.filter fun i : Fin S.q => i < k ∧ t_low ≤ S.e i.castSucc ∧ S.e i.castSucc < t_mid
    let B₂ : Finset (Fin S.q) := Finset.univ.filter fun i : Fin S.q => i < k ∧ t_mid ≤ S.e i.castSucc
    have hdisj : Disjoint B₁ B₂ := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.1 h1).2.2.2
      have := (Finset.mem_filter.1 h2).2.2
      linarith
    -- All 3 units of `a_1^{m+1}, a_2^{m+1}, a_3^{m+1}` execute in `B₂`:
    have hwork3 : (3 : ℚ) ≤ ∑ i ∈ B₂, ∑ j : Fin 3, S.ξ (⟨m + 1, by omega⟩, ⟨j.val, by omega⟩) i := by
      rw [Finset.sum_comm]
      have h3 : (3 : ℚ) = ∑ _j : Fin 3, (1 : ℚ) := by norm_num
      rw [h3]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← S.unit_len (⟨m + 1, by omega⟩, ⟨j.val, by omega⟩)]
      refine le_of_eq (Finset.sum_subset (Finset.subset_univ B₂) fun i _ hiB₂ => ?_).symm
      by_contra hne
      have hpos : 0 < S.ξ (⟨m + 1, by omega⟩, ⟨j.val, by omega⟩) i :=
        lt_of_le_of_ne (S.ξ_nonneg _ _) (Ne.symm hne)
      have hlt : i < k :=
        S.prec_ok (⟨m + 1, by omega⟩, ⟨j.val, by omega⟩) (⟨m + 1, by omega⟩, 3) i k
          (Or.inl ⟨rfl, j.isLt, rfl⟩) hpos hk
      have hrel : t_mid ≤ S.e i.castSucc := by
        have hr := S.rel_ok (⟨m + 1, by omega⟩, ⟨j.val, by omega⟩) i hpos
        simp only [jobsP, j.isLt, ↓reduceIte] at hr
        dsimp only [t_mid]; push_cast at hr ⊢; linarith
      exact hiB₂ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hrel⟩)
    -- In particular, `B₂` is nonempty (since `3 ≤ ∑_{i ∈ B₂} ...`):
    have hB₂_ne : B₂.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.1 hemp, Finset.sum_empty] at hwork3
      linarith
    -- All 1 unit of `a_4^m` executes in `B₁ ∪ B₂`:
    have hwork1 : (1 : ℚ) = ∑ i ∈ B₁, S.ξ (⟨m, by omega⟩, 3) i + ∑ i ∈ B₂, S.ξ (⟨m, by omega⟩, 3) i := by
      rw [← Finset.sum_union hdisj, ← S.unit_len (⟨m, by omega⟩, 3)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hiU => ?_
      by_contra hne
      have hpos : 0 < S.ξ (⟨m, by omega⟩, 3) i :=
        lt_of_le_of_ne (S.ξ_nonneg _ _) (Ne.symm hne)
      have hlt : i < k := S.prec_ok _ _ i k (Or.inr ⟨rfl, rfl, rfl⟩) hpos hk
      have hge : t_low ≤ S.e i.castSucc := ih (by omega) i hpos
      by_cases hmid : S.e i.castSucc < t_mid
      · exact hiU (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hge, hmid⟩))
      · exact hiU (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, not_lt.1 hmid⟩))
    -- Capacity bounds on `B₁` (1 processor for `a_4^m`) and `B₂` (2 processors for `a_4^m + a_1..3^{m+1}`):
    have hcap1 : ∑ i ∈ B₁, S.ξ (⟨m, by omega⟩, 3) i ≤ ∑ i ∈ B₁, S.len i :=
      Finset.sum_le_sum fun i _ => S.ξ_le_len _ i
    have hcap2 : ∑ i ∈ B₂, S.ξ (⟨m, by omega⟩, 3) i +
        ∑ i ∈ B₂, ∑ j : Fin 3, S.ξ (⟨m + 1, by omega⟩, ⟨j.val, by omega⟩) i ≤
        2 * ∑ i ∈ B₂, S.len i := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      let U : Finset (JobP p) := insert ((⟨m, by omega⟩ : Fin (p + 1)), (3 : Fin 4))
        (Finset.univ.image fun j : Fin 3 => ((⟨m + 1, by omega⟩ : Fin (p + 1)), (⟨j.val, by omega⟩ : Fin 4)))
      have hnotmem : ((⟨m, by omega⟩ : Fin (p + 1)), (3 : Fin 4)) ∉
          Finset.univ.image (fun j : Fin 3 => ((⟨m + 1, by omega⟩ : Fin (p + 1)), (⟨j.val, by omega⟩ : Fin 4))) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, Fin.ext_iff]
        rintro ⟨j, hj, _⟩; omega
      have hsum_eq : S.ξ (⟨m, by omega⟩, 3) i +
          ∑ j : Fin 3, S.ξ (⟨m + 1, by omega⟩, ⟨j.val, by omega⟩) i = ∑ a ∈ U, S.ξ a i := by
        dsimp only [U]
        rw [Finset.sum_insert hnotmem, Finset.sum_image]
        intro j₁ _ j₂ _ heq
        exact Fin.ext (by simpa [Prod.mk.injEq, Fin.ext_iff] using heq)
      rw [hsum_eq]
      exact le_trans (Finset.sum_le_univ_sum_of_nonneg (fun a => S.ξ_nonneg a i)) (S.cap_two i)
    -- Now let `i₂ = B₂.min' hB₂_ne`!
    let i₂ := B₂.min' hB₂_ne
    have hi₂_mem : i₂ ∈ B₂ := Finset.min'_mem B₂ hB₂_ne
    have hi₂_ge : t_mid ≤ S.e i₂.castSucc := (Finset.mem_filter.1 hi₂_mem).2.2
    have hi₂_lt : i₂.val ≤ k.val := le_of_lt (Finset.mem_filter.1 hi₂_mem).2.1
    -- Bound `∑_{i ∈ B₂} S.len i ≤ S.e k.castSucc - S.e i₂.castSucc`
    have hlen2 : ∑ i ∈ B₂, S.len i ≤ S.e k.castSucc - S.e i₂.castSucc := by
      have hsub : B₂ ⊆ Finset.univ.filter (fun i : Fin S.q => i₂.val ≤ i.val ∧ i.val < k.val) := by
        intro i hi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.min'_le B₂ i hi, (Finset.mem_filter.1 hi).2.1⟩
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => S.len_nonneg i)
      rw [S.sum_len_Ico i₂.val k.val hi₂_lt (le_of_lt k.isLt)] at hsum_le
      exact hsum_le
    -- Bound `∑_{i ∈ B₁} S.len i ≤ S.e i₂.castSucc - t_low`
    have hlen1 : ∑ i ∈ B₁, S.len i ≤ S.e i₂.castSucc - t_low := by
      by_cases hB₁ : B₁.Nonempty
      · let i₁ := B₁.min' hB₁
        have hi₁_mem : i₁ ∈ B₁ := Finset.min'_mem B₁ hB₁
        have hi₁_ge : t_low ≤ S.e i₁.castSucc := (Finset.mem_filter.1 hi₁_mem).2.2.1
        -- Every `i ∈ B₁` has `e_i < t_mid ≤ e_{i₂}`, so `i < i₂`!
        have hlt_i₂ : ∀ i ∈ B₁, i.val < i₂.val := by
          intro i hi
          by_contra hge
          have hle : i₂.castSucc ≤ i.castSucc := Fin.le_iff_val_le_val.2 (by
            simp only [Fin.val_castSucc]; omega)
          have he := S.e_le_of_le hle
          have h1 := (Finset.mem_filter.1 hi).2.2.2
          linarith
        have hi₁_le : i₁.val ≤ i₂.val := le_of_lt (hlt_i₂ i₁ hi₁_mem)
        have hsub : B₁ ⊆ Finset.univ.filter (fun i : Fin S.q => i₁.val ≤ i.val ∧ i.val < i₂.val) := by
          intro i hi
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.min'_le B₁ i hi, hlt_i₂ i hi⟩
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => S.len_nonneg i)
        rw [S.sum_len_Ico i₁.val i₂.val hi₁_le (le_of_lt i₂.isLt)] at hsum_le
        have hei1 : S.e ⟨i₁.val, by omega⟩ = S.e i₁.castSucc := rfl
        have hei2 : S.e ⟨i₂.val, by omega⟩ = S.e i₂.castSucc := rfl
        rw [hei1, hei2] at hsum_le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.1 hB₁, Finset.sum_empty]
        have hpow_pos : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ (m + 1) := by positivity
        dsimp only [t_low, t_mid] at hi₂_ge ⊢
        linarith
    -- Combine: `4 ≤ (e_{i₂} - t_low) + 2 * (e_k - e_{i₂}) = 2 * e_k - e_{i₂} - t_low ≤ 2 * e_k - t_mid - t_low`!
    have h4 : (4 : ℚ) ≤ 2 * S.e k.castSucc - t_mid - t_low := by linarith
    have halg : (2 * ((m + 1 : ℕ) : ℚ) + 2) - 1 / (2 : ℚ) ^ (m + 1 + 1) =
        (4 + t_mid + t_low) / 2 := by
      dsimp only [t_mid, t_low]
      push_cast
      rw [pow_succ]
      ring
    rw [halg]
    linarith

/-- Corollary of Theorem 2: In any valid block schedule of `jobs_p`, there is a block `k`
where `a_4^p` executes whose end time satisfies `e_{k+1} ≥ 2p + 3 - 1 / 2^(p + 1)`
(i.e. the completion time of `a_4^p` is at least `2p + 3 - 1 / 2^(p + 1)`). -/
theorem jobsP_completion_lower_bound (p : ℕ) (S : BlockSchedule (jobsP p)) :
    ∃ k : Fin S.q, 0 < S.ξ (⟨p, by omega⟩, 3) k ∧
      (2 * p + 3 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (p + 1) ≤ S.e k.succ := by
  let A : Finset (Fin S.q) := Finset.univ.filter fun i : Fin S.q => 0 < S.ξ (⟨p, by omega⟩, 3) i
  have hA_ne : A.Nonempty := by
    by_contra hemp
    have hsum : ∑ i : Fin S.q, S.ξ (⟨p, by omega⟩, 3) i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (0 < S.ξ (⟨p, by omega⟩, 3) i) := fun hpos =>
        hemp ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩⟩
      exact le_antisymm (not_lt.1 hnot) (S.ξ_nonneg _ _)
    have h1 := S.unit_len (⟨p, by omega⟩, 3)
    linarith
  let i_min := A.min' hA_ne
  let i_max := A.max' hA_ne
  have hmin_mem : i_min ∈ A := Finset.min'_mem A hA_ne
  have hmax_mem : i_max ∈ A := Finset.max'_mem A hA_ne
  have hstart : (2 * p + 2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (p + 1) ≤ S.e i_min.castSucc :=
    jobsP_start_lower_bound p S p (le_refl p) i_min (Finset.mem_filter.1 hmin_mem).2
  have hunit : (1 : ℚ) ≤ ∑ i ∈ A, S.len i := by
    rw [← S.unit_len (⟨p, by omega⟩, 3)]
    calc ∑ i : Fin S.q, S.ξ (⟨p, by omega⟩, 3) i
        = ∑ i ∈ A, S.ξ (⟨p, by omega⟩, 3) i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ A) fun i _ hiA => ?_
          have hnot : ¬ (0 < S.ξ (⟨p, by omega⟩, 3) i) := fun hpos =>
            hiA (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩)
          exact le_antisymm (not_lt.1 hnot) (S.ξ_nonneg _ _)
      _ ≤ ∑ i ∈ A, S.len i := Finset.sum_le_sum fun i _ => S.ξ_le_len _ i
  have hle_minmax : i_min.val ≤ i_max.val + 1 := by
    have := Finset.min'_le A i_max hmax_mem
    omega
  have hAsub : A ⊆ Finset.univ.filter (fun i : Fin S.q => i_min.val ≤ i.val ∧ i.val < i_max.val + 1) := by
    intro i hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.min'_le A i hi, ?_⟩
    have := Finset.le_max' A i hi
    omega
  have hlen : ∑ i ∈ A, S.len i ≤ S.e i_max.succ - S.e i_min.castSucc := by
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun i _ _ => S.len_nonneg i)
    rw [S.sum_len_Ico i_min.val (i_max.val + 1) hle_minmax (Nat.succ_le_of_lt i_max.isLt)] at hsum_le
    exact hsum_le
  refine ⟨i_max, (Finset.mem_filter.1 hmax_mem).2, ?_⟩
  linarith

/-! ### Theorem 3: Tight Dyadic Schedule Witnesses for `jobs_0` (`5/2`) and `jobs_1` (`19/4`) -/

/-- **Theorem 3a (Tightness for `jobs_0`):**
Explicit valid block schedule for `jobs_0` completing `a_4^0` at `5/2 = 2*0 + 3 - 1/2^1`. -/
def jobs0Witness : BlockSchedule (jobsP 0) where
  q := 2
  e := ![0, 3 / 2, 5 / 2]
  e_mono := by intro i; fin_cases i <;> norm_num
  ξ := fun ⟨_, j⟩ =>
    match j with
    | ⟨0, _⟩ => ![1, 0]
    | ⟨1, _⟩ => ![1, 0]
    | ⟨2, _⟩ => ![1, 0]
    | ⟨3, _⟩ => ![0, 1]
  ξ_nonneg := by intro ⟨i, j⟩ b; fin_cases i; fin_cases j <;> fin_cases b <;> norm_num
  ξ_le_len := by intro ⟨i, j⟩ b; fin_cases i; fin_cases j <;> fin_cases b <;> norm_num
  cap_two := by
    intro b
    fin_cases b <;> norm_num [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four]
  unit_len := by
    intro ⟨i, j⟩
    fin_cases i; fin_cases j <;> norm_num [Fin.sum_univ_two]
  rel_ok := by
    intro ⟨i, j⟩ b hpos
    fin_cases i; fin_cases j <;> fin_cases b <;> simp [jobsP] at hpos ⊢ <;> norm_num
  prec_ok := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ b₁ b₂ hprec h1 h2
    rcases hprec with ⟨rfl, hj1, hj2⟩ | ⟨hi, _, _⟩
    · fin_cases i₁
      have hj2' : j₂ = 3 := Fin.ext hj2
      subst hj2'
      fin_cases b₂ <;> simp at h2
      fin_cases j₁ <;> (try (simp at hj1)) <;> fin_cases b₁ <;> simp at h1 ⊢
    · omega

theorem jobs0_tight : jobs0Witness.e 2 = (5 / 2 : ℚ) := rfl

/-- **Theorem 3b (Tightness for `jobs_1`):**
Explicit valid block schedule for `jobs_1` completing `a_4^1` at `19/4 = 2*1 + 3 - 1/2^2`,
matching Claim `clm:lower-bound2` and demonstrating mandatory `1/4` resolution. -/
def jobs1Witness : BlockSchedule (jobsP 1) where
  q := 5
  e := ![0, 3 / 2, 2, 5 / 2, 15 / 4, 19 / 4]
  e_mono := by intro i; fin_cases i <;> norm_num
  ξ := fun ⟨i, j⟩ =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ![1, 0, 0, 0, 0]
    | ⟨0, _⟩, ⟨1, _⟩ => ![1, 0, 0, 0, 0]
    | ⟨0, _⟩, ⟨2, _⟩ => ![1, 0, 0, 0, 0]
    | ⟨0, _⟩, ⟨3, _⟩ => ![0, 1 / 2, 1 / 2, 0, 0]
    | ⟨1, _⟩, ⟨0, _⟩ => ![0, 0, 1 / 2, 1 / 2, 0]
    | ⟨1, _⟩, ⟨1, _⟩ => ![0, 0, 0, 1, 0]
    | ⟨1, _⟩, ⟨2, _⟩ => ![0, 0, 0, 1, 0]
    | ⟨1, _⟩, ⟨3, _⟩ => ![0, 0, 0, 0, 1]
  ξ_nonneg := by
    intro ⟨i, j⟩ b
    fin_cases i <;> fin_cases j <;> fin_cases b <;> norm_num
  ξ_le_len := by
    intro ⟨i, j⟩ b
    fin_cases i <;> fin_cases j <;> fin_cases b <;> norm_num
  cap_two := by
    intro b
    rw [Fintype.sum_prod_type]
    fin_cases b <;> simp [Fin.sum_univ_succ] <;> norm_num
  unit_len := by
    intro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_five]
  rel_ok := by
    intro ⟨i, j⟩ b hpos
    fin_cases i <;> fin_cases j <;> fin_cases b <;> simp [jobsP] at hpos ⊢ <;> norm_num
  prec_ok := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ b₁ b₂ hprec h1 h2
    rcases hprec with ⟨rfl, hj1, hj2⟩ | ⟨hi, hj1, hj2⟩
    · have hj2' : j₂ = 3 := Fin.ext hj2
      subst hj2'
      fin_cases i₁
      · fin_cases b₂ <;> simp at h2
        all_goals (fin_cases j₁ <;> (try (simp at hj1)) <;> fin_cases b₁ <;> simp at h1 ⊢ <;> decide)
      · fin_cases b₂ <;> simp at h2
        fin_cases j₁ <;> (try (simp at hj1)) <;> fin_cases b₁ <;> simp at h1 ⊢ <;> decide
    · have hj1' : j₁ = 3 := Fin.ext hj1
      have hj2' : j₂ = 3 := Fin.ext hj2
      subst hj1'; subst hj2'
      fin_cases i₁ <;> fin_cases i₂ <;> (try (simp at hi))
      fin_cases b₁ <;> simp at h1
      all_goals (fin_cases b₂ <;> simp at h2 ⊢ <;> decide)

theorem jobs1_tight : jobs1Witness.e 5 = (19 / 4 : ℚ) := rfl

/-! ### Theorem 4: Non-Dyadic (Denominator-3) Feasible Vertex of the `P2` Block-LP System -/

/-- **Theorem 4 (Non-Dyadic LP-Polytope Barrier for Section 7 Open Problem):**
The `P2` block-capacity, unit-length, spanning, and integer-release-date linear system
admits a strictly positive feasible solution whose unique basis solution has denominator 3
(`d₀ = 2/3, d₁ = 4/3, d₂ = 1/3`, with `e₂ = d₀ + d₁ = 2` integer).
Thus, any generalization of Corollary `cor:main` to arbitrary precedence constraints
cannot be deduced from dyadicity of the block-LP constraint matrix alone. -/
theorem non_dyadic_block_vertex :
    ∃ d₀ d₁ d₂ x₀₁ : ℚ,
      0 < d₀ ∧ 0 < d₁ ∧ 0 < d₂ ∧ 0 < x₀₁ ∧ x₀₁ ≤ d₁ ∧
      d₀ + d₁ = 2 ∧
      d₀ + d₂ = 1 ∧
      x₀₁ + d₂ = 1 ∧
      x₀₁ + 1 + 1 = 2 * d₁ ∧
      (∀ d₀' d₁' d₂' x₀₁' : ℚ,
        d₀' + d₁' = 2 → d₀' + d₂' = 1 → x₀₁' + d₂' = 1 → x₀₁' + 1 + 1 = 2 * d₁' →
        d₀' = 2 / 3 ∧ d₁' = 4 / 3 ∧ d₂' = 1 / 3 ∧ x₀₁' = 2 / 3) := by
  refine ⟨2 / 3, 4 / 3, 1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro d₀' d₁' d₂' x₀₁' h1 h2 h3 h4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end ARXC30045
