import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-!
# Decision-to-search transfer for integer factoring

The threshold language asks for a proper divisor at most the supplied threshold.
The reduction handles prime inputs too: the least nontrivial divisor is then the
input itself. The trace records every threshold comparison.
-/

namespace FactoringBarrier

/-- Canonical binary width, counting zero as a one-bit value. -/
def bits (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- The threshold language in CS-10004.M1, on already decoded natural numbers. -/
def threshold (n k : ℕ) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ d < n ∧ d ≤ k ∧ d ∣ n

lemma threshold_iff {n k : ℕ} (hn : 2 ≤ n) :
    threshold n k ↔ n.minFac < n ∧ n.minFac ≤ k := by
  constructor
  · rintro ⟨d, hd, hdn, hdk, hdiv⟩
    have h := Nat.minFac_le_of_dvd hd hdiv
    exact ⟨h.trans_lt hdn, h.trans hdk⟩
  · rintro ⟨hProper, hThreshold⟩
    exact ⟨n.minFac, (Nat.minFac_prime (by omega : n ≠ 1)).two_le,
      hProper, hThreshold, Nat.minFac_dvd n⟩

/-- A threshold at or above n is affirmative without an oracle call. -/
def comparison (oracle : ℕ → ℕ → Bool) (n k : ℕ) : Bool :=
  if n ≤ k then true else oracle n k

lemma comparison_spec {oracle : ℕ → ℕ → Bool} {n k : ℕ} (hn : 2 ≤ n)
    (hOracle : ∀ t, oracle n t = true ↔ threshold n t) :
    comparison oracle n k = true ↔ n.minFac ≤ k := by
  by_cases hk : n ≤ k
  · simp [comparison, hk, (Nat.minFac_le (by omega : 0 < n)).trans hk]
  · rw [comparison, ite_eq_right hk, hOracle, threshold_iff hn]
    omega

/-- Returns an integer and the thresholds addressed in the course of the run. -/
def bisect (q : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × List ℕ
  | 0, lo, _ => (lo, [])
  | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        let result := if q mid then bisect q fuel lo mid else bisect q fuel (mid + 1) hi
        (result.1, mid :: result.2)
      else (lo, [])

/-- If x is in the interval and its width is below 2^fuel, the search returns x. -/
lemma bisect_correct (q : ℕ → Bool) (x : ℕ) (hQ : ∀ k, q k = true ↔ x ≤ k)
    {fuel lo hi : ℕ} (hLo : lo ≤ x) (hHi : x ≤ hi) (hWidth : hi - lo < 2 ^ fuel) :
    (bisect q fuel lo hi).1 = x := by
  induction fuel generalizing lo hi with
  | zero => simp only [Nat.pow_zero] at hWidth; simp [bisect, show lo = x by omega]
  | succ fuel ih =>
      by_cases hInterval : lo < hi
      · let mid := (lo + hi) / 2
        change hi - lo < 2 ^ (fuel + 1) at hWidth
        rw [pow_succ] at hWidth
        have hLeft : mid - lo < 2 ^ fuel := by dsimp [mid]; omega
        have hRight : hi - (mid + 1) < 2 ^ fuel := by dsimp [mid]; omega
        simp only [bisect, ite_eq_left hInterval]
        change (if q mid then bisect q fuel lo mid else bisect q fuel (mid + 1) hi).1 = x
        by_cases hx : x ≤ mid
        · simpa [(hQ mid).mpr hx] using ih hLo hx hLeft
        · have hFalse : q mid ≠ true := fun h => hx ((hQ mid).mp h)
          simpa [hFalse] using ih (show mid + 1 ≤ x by omega) hHi hRight
      · simpa [bisect, hInterval] using (show lo = x by omega)

lemma bisect_trace_length (q : ℕ → Bool) (fuel lo hi : ℕ) :
    (bisect q fuel lo hi).2.length ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => simp [bisect]
  | succ fuel ih =>
      by_cases hInterval : lo < hi
      · simp only [bisect, ite_eq_left hInterval, List.length_cons, Nat.add_le_add_iff_right]
        split <;> exact ih _ _
      · simp [bisect, hInterval]

lemma bisect_trace_le (q : ℕ → Bool) (fuel lo hi : ℕ) {k : ℕ}
    (hk : k ∈ (bisect q fuel lo hi).2) : k ≤ hi := by
  induction fuel generalizing lo hi with
  | zero => simp [bisect] at hk
  | succ fuel ih =>
      by_cases hInterval : lo < hi
      · simp only [bisect, ite_eq_left hInterval, List.mem_cons] at hk
        rcases hk with rfl | hk
        · omega
        · split at hk
          · have h := ih lo ((lo + hi) / 2) hk
            omega
          · exact ih _ _ hk
      · simp [bisect, hInterval] at hk

/-- The initial interval contains all possible least divisors and needs at most
one bisection per bit of the input. -/
def recover (oracle : ℕ → ℕ → Bool) (n : ℕ) : ℕ × List ℕ :=
  bisect (comparison oracle n) (bits n) 2 n

theorem recover_correct (oracle : ℕ → ℕ → Bool) {n : ℕ} (hn : 2 ≤ n)
    (hOracle : ∀ k, oracle n k = true ↔ threshold n k) :
    (recover oracle n).1 = n.minFac := by
  apply bisect_correct (comparison oracle n) n.minFac (fun _ => comparison_spec hn hOracle)
  · exact (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  · exact Nat.minFac_le (by omega : 0 < n)
  · exact (Nat.sub_le n 2).trans_lt (Nat.lt_pow_succ_log_self (by decide) n)

theorem recover_query_bounds (oracle : ℕ → ℕ → Bool) (n : ℕ) :
    (recover oracle n).2.length ≤ bits n ∧
    ∀ k ∈ (recover oracle n).2, bits k ≤ bits n :=
  ⟨bisect_trace_length _ _ _ _, fun _ hk => Nat.add_le_add_right (Nat.log_mono_right (bisect_trace_le _ _ _ _ hk)) 1⟩

/-- Cost envelope for fixed binary encodings. The overhead term accounts for
at most b rounds of O(b) scans and arithmetic on b+1 bit registers. It is
legitimate to charge an oracle cost at every recorded midpoint, even if the
answer follows from n ≤ k. -/
def recoveryCost (oracle : ℕ → ℕ → Bool) (cost : ℕ → ℕ → ℕ) (overhead n : ℕ) : ℕ :=
  overhead * (bits n + 1)^2 + ((recover oracle n).2.map (cost n)).sum

lemma sum_map_le (xs : List ℕ) (f : ℕ → ℕ) (limit : ℕ)
    (hLimit : ∀ x ∈ xs, f x ≤ limit) : (xs.map f).sum ≤ xs.length * limit := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      simpa [Nat.add_comm] using Nat.add_le_add (hLimit x (by simp))
        (ih (fun n hn => hLimit n (by simp [hn])))

/-- Substitution of a polynomial-time threshold solver preserves polynomial time
in the bit-cost envelope. C and d are the solver's fixed binary-size bound. -/
theorem recovery_cost_bound (oracle : ℕ → ℕ → Bool) (cost : ℕ → ℕ → ℕ)
    (overhead C d n : ℕ) (hCost : ∀ k, cost n k ≤ C * (bits n + bits k + 1)^d) :
    recoveryCost oracle cost overhead n ≤
      (overhead + C * 2^d) * (bits n + 1)^(d + 2) := by
  obtain ⟨hLength, hSize⟩ := recover_query_bounds oracle n
  let b := bits n + 1
  have hB : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hSum : ((recover oracle n).2.map (cost n)).sum ≤ b * (C * (2 * b)^d) := by
    have hEach : ∀ k ∈ (recover oracle n).2, cost n k ≤ C * (2 * b)^d := by
      intro k hk
      have hK : bits n + bits k + 1 ≤ 2 * b := by
        have := hSize k hk
        dsimp only [b]
        omega
      exact (hCost k).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hK d))
    exact (sum_map_le _ _ _ hEach).trans (Nat.mul_le_mul_right _ (hLength.trans (Nat.le_succ _)))
  have hStep : b ^ 2 ≤ b ^ (d + 2) := Nat.pow_le_pow_right hB (by omega)
  have hStep' : b ^ (d + 1) ≤ b ^ (d + 2) := Nat.pow_le_pow_right hB (by omega)
  change overhead * b^2 + _ ≤ _ * b^(d + 2)
  calc
    _ ≤ overhead * b^(d + 2) + b * (C * (2 * b)^d) :=
      Nat.add_le_add (Nat.mul_le_mul_left overhead hStep) hSum
    _ = overhead * b^(d + 2) + (C * 2^d) * b^(d + 1) := by simp [mul_pow, pow_succ]; ac_rfl
    _ ≤ overhead * b^(d + 2) + (C * 2^d) * b^(d + 2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hStep') _
    _ = _ := (Nat.add_mul _ _ _).symm

/-- Pointwise agreement on the reference execution's comparisons forces the
same execution, even though comparisons are chosen adaptively. -/
lemma bisect_eq_of_agrees (q r : ℕ → Bool) (fuel lo hi : ℕ)
    (hAgree : ∀ k ∈ (bisect q fuel lo hi).2, q k = r k) :
    bisect q fuel lo hi = bisect r fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
      by_cases hInterval : lo < hi
      · let mid := (lo + hi) / 2
        let qStep := if q mid then bisect q fuel lo mid else bisect q fuel (mid + 1) hi
        let rStep := if r mid then bisect r fuel lo mid else bisect r fuel (mid + 1) hi
        have hStepAgree : ∀ k ∈ qStep.2, q k = r k := by
          intro k hk
          apply hAgree
          simp only [bisect, ite_eq_left hInterval]
          change k ∈ mid :: qStep.2
          exact List.mem_cons_of_mem _ hk
        have hMid : q mid = r mid := hAgree mid (by simp [bisect, hInterval, mid])
        have hStep : qStep = rStep := by
          by_cases hLeft : q mid = true
          · have hr : r mid = true := hMid.symm.trans hLeft
            simpa [qStep, rStep, hLeft, hr] using ih lo mid
              (by simpa [qStep, hLeft] using hStepAgree)
          · have hr : r mid ≠ true := fun h => hLeft (hMid.trans h)
            simpa [qStep, rStep, hLeft, hr] using ih (mid + 1) hi
              (by simpa [qStep, hLeft] using hStepAgree)
        simpa only [bisect, ite_eq_left hInterval] using
          congrArg (fun result : ℕ × List ℕ => (result.1, mid :: result.2)) hStep
      · simp [bisect, hInterval]

section Randomized

variable {Seed : Type*} [Fintype Seed]

/-- The set of seeds on which a fixed comparison is answered incorrectly. -/
def comparisonErrors (oracle : Seed → ℕ → ℕ → Bool) (n k : ℕ) : Finset Seed :=
  Finset.univ.filter fun s => comparison (oracle s) n k ≠ decide (n.minFac ≤ k)

/-- The set of seeds for which the adaptive search returns the wrong number. -/
def recoveryErrors (oracle : Seed → ℕ → ℕ → Bool) (n : ℕ) : Finset Seed :=
  Finset.univ.filter fun s => (recover (oracle s) n).1 ≠ n.minFac

/-- At most b times the worst per-comparison error count can fail the whole
search on a b-bit input. The per-comparison bound is needed only for thresholds
at most n. This union bound allows correlations between answers. -/
theorem recovery_errors_card_le (oracle : Seed → ℕ → ℕ → Bool)
    {n : ℕ} (hn : 2 ≤ n) (E : ℕ)
    (hError : ∀ k ≤ n, (comparisonErrors oracle n k).card ≤ E) :
    (recoveryErrors oracle n).card ≤ bits n * E := by
  classical
  let ideal : ℕ → Bool := fun k => decide (n.minFac ≤ k)
  let reference := bisect ideal (bits n) 2 n
  let thresholds := reference.2.toFinset
  have hIdeal : reference.1 = n.minFac := by
    apply bisect_correct ideal n.minFac (fun k => by simp [ideal])
    · exact (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    · exact Nat.minFac_le (by omega : 0 < n)
    · exact (Nat.sub_le n 2).trans_lt (Nat.lt_pow_succ_log_self (by decide) n)
  have hSubset : recoveryErrors oracle n ⊆ thresholds.biUnion (comparisonErrors oracle n) := by
    intro s hs
    by_contra hNoError
    have hAgree : ∀ k ∈ reference.2, ideal k = comparison (oracle s) n k := by
      intro k hk
      by_contra hDiff
      apply hNoError
      exact Finset.mem_biUnion.mpr ⟨k, List.mem_toFinset.mpr hk,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hDiff h.symm⟩⟩
    have hEq := bisect_eq_of_agrees ideal (comparison (oracle s) n) (bits n) 2 n hAgree
    exact (Finset.mem_filter.mp hs).2 ((congrArg Prod.fst hEq).symm.trans hIdeal)
  calc
    (recoveryErrors oracle n).card ≤ (thresholds.biUnion (comparisonErrors oracle n)).card :=
      Finset.card_le_card hSubset
    _ ≤ ∑ k ∈ thresholds, (comparisonErrors oracle n k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ thresholds, E := Finset.sum_le_sum fun k hk =>
      hError k (bisect_trace_le _ _ _ _ (List.mem_toFinset.mp hk))
    _ = thresholds.card * E := by simp
    _ ≤ bits n * E := Nat.mul_le_mul_right E
      ((List.toFinset_card_le reference.2).trans (bisect_trace_length _ _ _ _))

/-- A per-comparison error probability at most 1/(3b) implies recovery with
probability at least 2/3 over a uniform seed. This is stated without division. -/
theorem recovery_two_thirds (oracle : Seed → ℕ → ℕ → Bool) {n : ℕ} (hn : 2 ≤ n)
    (E : ℕ) (hError : ∀ k ≤ n, (comparisonErrors oracle n k).card ≤ E)
    (hConfidence : 3 * (bits n * E) ≤ Fintype.card Seed) :
    3 * (recoveryErrors oracle n).card ≤ Fintype.card Seed :=
  (Nat.mul_le_mul_left 3 (recovery_errors_card_le oracle hn E hError)).trans hConfidence

end Randomized

/-- On every composite input, successful least-factor recovery returns a proper
prime factor and therefore solves the usual search factoring problem. -/
theorem recovered_factor {n d : ℕ} (hn : 2 ≤ n) (hnp : ¬n.Prime) (hd : d = n.minFac) :
    d.Prime ∧ 2 ≤ d ∧ d < n ∧ d ∣ n := by
  rw [hd]
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  exact ⟨hp, hp.two_le, (Nat.not_prime_iff_minFac_lt hn).mp hnp, Nat.minFac_dvd n⟩

end FactoringBarrier
