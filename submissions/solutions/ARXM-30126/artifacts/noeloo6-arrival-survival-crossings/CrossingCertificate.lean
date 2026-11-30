import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

namespace ArrivalCrossings

open scoped BigOperators

/-- A nonnegative substochastic kernel preserves the unit interval for every
iterate. This bounds every coefficient in the uniformization series. -/
theorem uniformization_coefficients {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (positive : ∀ i j, 0 ≤ P i j)
    (rows : ∀ i, (∑ j, P i j) ≤ 1) (k : ℕ) :
    ∀ i, 0 ≤ ((fun (v : ι → ℝ) i => ∑ j, P i j * v j)^[k] (fun _ => 1)) i ∧
      ((fun (v : ι → ℝ) i => ∑ j, P i j * v j)^[k] (fun _ => 1)) i ≤ 1 := by
  let K := fun (v : ι → ℝ) i => ∑ j, P i j * v j
  change ∀ i, 0 ≤ (K^[k] (fun _ => 1)) i ∧ (K^[k] (fun _ => 1)) i ≤ 1
  induction k with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    rw [Function.iterate_succ_apply']
    constructor
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (positive i j) (ih j).1)
    · apply le_trans _ (rows i)
      apply Finset.sum_le_sum
      intro j _
      simpa using mul_le_mul_of_nonneg_left (ih j).2 (positive i j)

/-- A certified pair of strict endpoint signs gives a zero strictly inside
the interval. Distinct disjoint open intervals give distinct zeros. -/
theorem crossing (D : ℝ → ℝ) (a b : ℝ) (ab : a < b)
    (cont : ContinuousOn D (Set.Icc a b))
    (signs : (D a < 0 ∧ 0 < D b) ∨ (0 < D a ∧ D b < 0)) :
    ∃ t ∈ Set.Ioo a b, D t = 0 := by
  have h : (0 : ℝ) ∈ D '' Set.Icc a b := by
    rcases signs with hs | hs
    · exact intermediate_value_Icc ab.le cont ⟨hs.1.le, hs.2.le⟩
    · exact intermediate_value_Icc' ab.le cont ⟨hs.2.le, hs.1.le⟩
  obtain ⟨t, ⟨hat, htb⟩, ht⟩ := h
  refine ⟨t, ⟨lt_of_le_of_ne hat ?_, lt_of_le_of_ne htb ?_⟩, ht⟩
  · intro heq
    subst t
    rcases signs with hs | hs <;> linarith
  · intro heq
    subst t
    rcases signs with hs | hs <;> linarith

end ArrivalCrossings
