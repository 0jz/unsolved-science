import Std

/-!
Exact finite certificate for the integer-coefficient ARXM-30195 example.

The sample has eight equally likely outcomes. Each predictor and response
below is multiplied by five, so all arithmetic is integral. Equality of the
eight-slot laws means equality of point counts. Minimality is proved for
arbitrary functions of either single predictor, in any codomain containing
an injective image of the response support.
-/

namespace TwoPredictor

def signs : List Int := [-1, 1]

/-- Marginal values for five times the first standardized predictor. -/
def firstValues : List Int := signs.map (fun r => 5 * r)

/-- Marginal values for five times the second standardized predictor. -/
def secondValues : List Int :=
  signs.flatMap (fun s => signs.map (fun t => 3 * s + 4 * t))

/-- All equally likely predictor pairs. -/
def predictorPairs : List (Int × Int) :=
  firstValues.flatMap (fun x => secondValues.map (fun y => (x, y)))

def beta : Int × Int := (9, 20)
def gamma : Int × Int := (16, 15)

def responses (coeff : Int × Int) : List Int :=
  predictorPairs.map (fun xy => coeff.1 * xy.1 + coeff.2 * xy.2)

def commonSupport : List Int := [-185, -95, -65, -25, 25, 65, 95, 185]

theorem sample_sizes :
    firstValues.length = 2 ∧ secondValues.length = 4 ∧ predictorPairs.length = 8 := by
  decide

theorem marginal_supports :
    firstValues.Nodup ∧ secondValues.Nodup ∧ predictorPairs.Nodup := by
  decide

private theorem fixed_first_count (a x y : Int) (bs : List Int) :
    (bs.map (fun b => (a, b))).count (x, y) =
      if x = a then bs.count y else 0 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    by_cases hx : x = a
    · subst a
      simp [List.count_cons, ih]
    · simp [ih, hx, Ne.symm hx]

private theorem product_count (xs ys : List Int) (x y : Int) :
    (xs.flatMap (fun a => ys.map (fun b => (a, b)))).count (x, y) =
      xs.count x * ys.count y := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.count_append, fixed_first_count, ih, List.count_cons,
      beq_iff_eq]
    by_cases h : x = a
    · subst a
      simp [Nat.add_mul, Nat.add_comm]
    · simp [h, Ne.symm h]

/-- The two finite uniform marginal measures have the enumerated joint product law. -/
theorem independent_counts (x y : Int) :
    predictorPairs.count (x, y) = firstValues.count x * secondValues.count y := by
  exact product_count firstValues secondValues x y

def sumSquares (xs : List Int) : Int := (xs.map (fun x => x * x)).sum

/-- Dividing the values by five gives mean zero and variance one. -/
theorem centered_scaled_variances :
    firstValues.sum = 0 ∧ secondValues.sum = 0 ∧
    sumSquares firstValues = 25 * (firstValues.length : Int) ∧
    sumSquares secondValues = 25 * (secondValues.length : Int) := by
  decide

theorem exact_law_lists :
    (responses beta).Perm commonSupport ∧ (responses gamma).Perm commonSupport := by
  decide

/-- Equal multiplicities on all integers, with the same denominator eight. -/
theorem same_law (x : Int) : (responses beta).count x = (responses gamma).count x :=
  (exact_law_lists.1.trans exact_law_lists.2.symm).count_eq x

theorem eight_distinct_responses : (responses beta).Nodup ∧ (responses beta).length = 8 := by
  decide

/-- A candidate law with fewer than eight listed values cannot even cover the support. -/
theorem no_shorter_support {α : Type} (embed : Int → α)
    (injective : ∀ ⦃x y : Int⦄, embed x = embed y → x = y)
    (ys : List α) (hsize : ys.length < 8) :
    ¬ ((responses beta).map embed ⊆ ys) := by
  intro covers
  have distinct : ((responses beta).map embed).Nodup :=
    List.Pairwise.map embed (fun _ _ ne e => ne (injective e))
      eight_distinct_responses.1
  have bound := distinct.length_le_of_subset covers
  rw [List.length_map, eight_distinct_responses.2] at bound
  omega

/-- This proves minimality against any function of the first predictor. -/
theorem no_first_only {α : Type} (embed g : Int → α)
    (injective : ∀ ⦃x y : Int⦄, embed x = embed y → x = y) :
    ¬ ((responses beta).map embed ⊆ firstValues.map g) := by
  apply no_shorter_support embed injective
  simp [sample_sizes.1]

/-- This also rules out any function of the second predictor. -/
theorem no_second_only {α : Type} (embed g : Int → α)
    (injective : ∀ ⦃x y : Int⦄, embed x = embed y → x = y) :
    ¬ ((responses beta).map embed ⊆ secondValues.map g) := by
  apply no_shorter_support embed injective
  simp [sample_sizes.2.1]

/-- Constant representations have one support value. -/
theorem no_constant {α : Type} (embed : Int → α)
    (injective : ∀ ⦃x y : Int⦄, embed x = embed y → x = y) (v : α) :
    ¬ ((responses beta).map embed ⊆ [v]) := by
  apply no_shorter_support embed injective
  simp

def equalUpToSign (x y : Int) : Prop := x = y ∨ x = -y

def signedPermutation (a b : Int × Int) : Prop :=
  (equalUpToSign a.1 b.1 ∧ equalUpToSign a.2 b.2) ∨
  (equalUpToSign a.1 b.2 ∧ equalUpToSign a.2 b.1)

theorem no_signed_permutation : ¬ signedPermutation beta gamma := by
  unfold signedPermutation equalUpToSign
  decide

end TwoPredictor
