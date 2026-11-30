import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An explicit counterexample to Problem 3 in arXiv:1201.5156v1. -/

open Filter Finset
open scoped BigOperators Topology

namespace ARXM30155

def blockLength (j : ℕ) : ℕ := 2 ^ (2 ^ (2 * j))
def blockStart (j : ℕ) : ℕ := 2 ^ j * blockLength j
def blockEnd (j : ℕ) : ℕ := blockStart j + blockLength j
def block (j : ℕ) : Finset ℕ := Ioc (blockStart j) (blockEnd j)

/-- The union of the blocks of consecutive positive integers. -/
def counterexample : Set ℕ := {n | ∃ j, n ∈ block j}

noncomputable def count (A : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Icc 1 n).filter fun m => m ∈ A).card

/-- The product of the first `k` iterated natural logarithms. -/
noncomputable def logProduct (k : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ range k, (Real.log^[i + 1]) x

noncomputable def weight (k n : ℕ) : ℝ := (n : ℝ) / logProduct k n

private theorem length_pos (j : ℕ) : 0 < blockLength j := by
  unfold blockLength
  positivity

private theorem start_pos (j : ℕ) : 0 < blockStart j := by
  unfold blockStart
  exact Nat.mul_pos (by positivity) (length_pos j)

private theorem card_block (j : ℕ) : (block j).card = blockLength j := by
  simp [block, blockEnd]

theorem counterexample_positive : counterexample ⊆ Set.Ici 1 := by
  rintro n ⟨j, hn⟩
  have h := (mem_Ioc.mp hn).1
  change 1 ≤ n
  omega

private theorem block_mass_le (j : ℕ) :
    (∑ n ∈ block j, (n : ℝ)⁻¹) ≤ (1 / 2 : ℝ) ^ j := by
  calc
    (∑ n ∈ block j, (n : ℝ)⁻¹) ≤ ∑ _n ∈ block j, (blockStart j : ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      apply inv_anti₀
      · exact_mod_cast start_pos j
      · exact_mod_cast (mem_Ioc.mp hn).1.le
    _ = (1 / 2 : ℝ) ^ j := by
      rw [sum_const, nsmul_eq_mul, card_block]
      simp only [blockStart, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv_rev,
        inv_pow, one_div]
      have h : (blockLength j : ℝ) ≠ 0 := by exact_mod_cast (length_pos j).ne'
      rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem counterexample_summable :
    Summable (fun n : counterexample => (n.val : ℝ)⁻¹) := by
  classical
  let term (p : Σ j : ℕ, {n // n ∈ block j}) : ℝ := (p.2.val : ℝ)⁻¹
  have hSigma : Summable term := by
    apply (summable_sigma_of_nonneg (f := term) (by intro p; dsimp [term]; positivity)).2
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    apply (summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).of_nonneg_of_le
    · intro j
      exact tsum_nonneg (by intro n; dsimp [term]; positivity)
    · intro j
      simpa [term, tsum_fintype, ← sum_attach (block j) (fun n => (n : ℝ)⁻¹)]
        using block_mass_le j
  have hex (n : counterexample) : ∃ j, n.val ∈ block j := n.property
  choose j hj using hex
  let f (n : counterexample) : Σ j : ℕ, {n // n ∈ block j} := ⟨j n, ⟨n.val, hj n⟩⟩
  apply hSigma.comp_injective (i := f)
  intro a b hab
  exact Subtype.ext (congrArg (fun p : Σ j : ℕ, {n // n ∈ block j} => p.2.val) hab)

private theorem card_le_count_at_end (j : ℕ) :
    blockLength j ≤ count counterexample (blockEnd j) := by
  classical
  rw [← card_block j]
  apply card_le_card
  intro n hn
  have h := mem_Ioc.mp hn
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h.2⟩, ⟨j, hn⟩⟩

private theorem index_le_end (j : ℕ) : j ≤ blockEnd j := by
  have hp : 2 ^ j ≤ blockStart j := by
    unfold blockStart
    exact Nat.le_mul_of_pos_right _ (length_pos j)
  exact ((show j < (2 : ℕ) ^ j from Nat.lt_two_pow_self).le).trans (hp.trans (Nat.le_add_right _ _))

private theorem endpoint_bound (j : ℕ) :
    ((2 : ℝ) ^ j * Real.log 2) / 2 ≤
      (count counterexample (blockEnd j) : ℝ) * Real.log (blockEnd j : ℝ) /
      (blockEnd j : ℝ) := by
  have hlen : 0 < (blockLength j : ℝ) := by exact_mod_cast length_pos j
  have hbase : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hend : 0 < (blockEnd j : ℝ) := by
    exact_mod_cast (start_pos j).trans_le (Nat.le_add_right _ _)
  have hpow : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hlen_le : (blockLength j : ℝ) ≤ (blockEnd j : ℝ) := by
    exact_mod_cast Nat.le_add_left (blockLength j) (blockStart j)
  have hlog : (2 : ℝ) ^ (2 * j) * Real.log 2 ≤ Real.log (blockEnd j : ℝ) := by
    calc
      (2 : ℝ) ^ (2 * j) * Real.log 2 = Real.log (blockLength j : ℝ) := by
        simp [blockLength, Real.log_pow]
      _ ≤ Real.log (blockEnd j : ℝ) := Real.log_le_log hlen hlen_le
  have hsize : (blockEnd j : ℝ) ≤ 2 * (2 : ℝ) ^ j * (blockLength j : ℝ) := by
    simp only [blockEnd, blockStart, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_right hpow hlen.le]
  have hcount : (blockLength j : ℝ) ≤ count counterexample (blockEnd j) := by
    exact_mod_cast card_le_count_at_end j
  have htarget_nonneg : 0 ≤ (2 : ℝ) ^ j * Real.log 2 / 2 := by positivity
  apply (le_div_iff₀ hend).2
  calc
    ((2 : ℝ) ^ j * Real.log 2 / 2) * (blockEnd j : ℝ) ≤
        ((2 : ℝ) ^ j * Real.log 2 / 2) * (2 * (2 : ℝ) ^ j * (blockLength j : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hsize htarget_nonneg
    _ = (blockLength j : ℝ) * ((2 : ℝ) ^ (2 * j) * Real.log 2) := by
      rw [mul_comm 2 j, pow_mul, pow_two]
      ring
    _ ≤ (count counterexample (blockEnd j) : ℝ) * Real.log (blockEnd j : ℝ) := by
      exact mul_le_mul hcount hlog (by positivity) (hlen.le.trans hcount)

private theorem tendsto_iterated_log (k : ℕ) :
    Tendsto (fun n : ℕ => (Real.log^[k]) (n : ℝ)) atTop atTop := by
  induction k with
  | zero => simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
  | succ k ih =>
    simpa only [Function.iterate_succ_apply', Function.comp_def] using
      Real.tendsto_log_atTop.comp ih

private theorem eventually_product_bounds (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ logProduct k n ∧ (0 < k → Real.log (n : ℝ) ≤ logProduct k n) := by
  induction k with
  | zero => simp [logProduct]
  | succ k ih =>
    have hlast := (tendsto_atTop.1 (tendsto_iterated_log (k + 1))) 1
    filter_upwards [ih, hlast] with n hn hnlog
    have hmul : logProduct (k + 1) n =
        logProduct k n * (Real.log^[k + 1]) (n : ℝ) := by
      simp only [logProduct, prod_range_succ]
    rw [hmul]
    refine ⟨one_le_mul_of_one_le_of_one_le hn.1 hnlog, ?_⟩
    intro _
    cases k with
    | zero => simp [logProduct]
    | succ k =>
      exact (hn.2 (Nat.succ_pos _)).trans (le_mul_of_one_le_right (by linarith [hn.1]) hnlog)

private theorem exists_ratio_gt (k : ℕ) (hk : 0 < k) (C : ℝ) (N : ℕ) :
    ∃ n ≥ N, C < (count counterexample n : ℝ) / weight k n := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_product_bounds k)
  have hbase : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨J, hJ⟩ := exists_nat_gt (C * 2 / Real.log 2)
  let j := max (max M N) J
  let n := blockEnd j
  have hj : j ≤ n := index_le_end j
  have hm : M ≤ n := (le_max_left M N).trans ((le_max_left (max M N) J).trans hj)
  have hn : N ≤ n := (le_max_right M N).trans ((le_max_left (max M N) J).trans hj)
  have hpow : (J : ℝ) ≤ (2 : ℝ) ^ j := by
    exact_mod_cast (le_max_right (max M N) J).trans ((show j < (2 : ℕ) ^ j from Nat.lt_two_pow_self).le)
  have hlarge : C < (2 : ℝ) ^ j * Real.log 2 / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    exact (div_lt_iff₀ hbase).1 (hJ.trans_le hpow)
  have hP := hM n hm
  refine ⟨n, hn, (hlarge.trans_le (endpoint_bound j)).trans_le ?_⟩
  rw [weight, div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hP.2 hk) (by positivity))
    (by positivity)

/-- The weighted upper density is infinite for every positive number of log factors. -/
theorem counterexample_weighted_upper_density (k : ℕ) (hk : 0 < k) :
    limsup (fun n : ℕ => (((count counterexample n : ℝ) / weight k n : ℝ) : EReal))
      atTop = ⊤ := by
  apply top_unique
  refine Filter.le_limsup_of_le ?_ ?_
  · exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  · intro b hb
    by_contra! h
    obtain ⟨q, hbq, _⟩ := EReal.exists_rat_btwn_of_lt h
    obtain ⟨N, hN⟩ := eventually_atTop.1 hb
    obtain ⟨n, hn, hq⟩ := exists_ratio_gt k hk (q : ℝ) N
    exact (hbq.trans (EReal.coe_lt_coe_iff.2 hq)).not_ge (hN n hn)

/-- Problem 3 has a negative answer simultaneously for all the displayed weights. -/
theorem problem3_counterexample :
    ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧ Summable (fun n : A => (n.val : ℝ)⁻¹) ∧
      ∀ k : ℕ, 0 < k →
        limsup (fun n : ℕ => (((count A n : ℝ) / weight k n : ℝ) : EReal)) atTop = ⊤ :=
  ⟨counterexample, counterexample_positive, counterexample_summable,
    counterexample_weighted_upper_density⟩

end ARXM30155
