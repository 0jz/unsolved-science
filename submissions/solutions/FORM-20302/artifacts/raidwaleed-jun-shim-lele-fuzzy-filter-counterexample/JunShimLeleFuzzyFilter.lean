import Mathlib

/-!
# FORM-20302: a fuzzy filter of a BCI-algebra whose level subset misses the p-radical

This file formalizes the decisive part of a published result:

Yong Lin Liu, San Yang Liu and Yang Xu, *An answer to the Jun-Shim-Lele's open problem on the
fuzzy filters*, J. Appl. Math. & Computing 21 (2006), 325-329, doi:10.1007/BF02896410.

Jun, Shim and Lele (J. Fuzzy Math. 10 (2002), 469-474) asked whether, for a fuzzy filter `μ` of a
BCI-algebra `X`, each level subset of `μ` contains the p-radical of `X`. Liu, Liu and Xu answer no.
Their Example 1 (p. 326) is formalized here. The result and the example are theirs.

The definitions follow pp. 325-326 of that paper:
* a BCI-algebra is a set with a binary operation `op` (the paper's `*`) and a constant `zero`
  (the paper's `0`) satisfying conditions (1)-(4). It is a BCK-algebra if (5) also holds;
* `x ≤ y` means `x * y = 0`, and `x ∧ y = y * (y * x)`;
* the p-radical is `X₊ = {x | 0 ≤ x}`;
* a fuzzy subset is a function into `[0, 1]`, encoded here as a real function with values in
  `[0, 1]`. Its level subset at `t` is `{s | μ s ≥ t}`;
* a fuzzy filter is a fuzzy subset satisfying (F4) and (F5).

Main results:
* `FORM20302.example1`: Example 1 of the paper, for all `t0 < t1` in `[0, 1]`;
* `FORM20302.exists_counterexample` and `FORM20302.answer`: the negative answer, even when only
  nonempty level subsets are required to contain the p-radical;
* `FORM20302.answer_literal`: the negative answer to the problem read literally.
-/

namespace FORM20302

/-- A BCI-algebra (p. 325 of the paper): a binary operation `op` and a constant `zero` satisfying
conditions (1)-(4) for all `x y z`. The carrier is nonempty, since it contains `zero`. -/
structure BCIAlgebra (X : Type*) where
  /-- the binary operation, written `*` in the paper -/
  op : X → X → X
  /-- the constant, written `0` in the paper -/
  zero : X
  /-- condition (1): `((x * y) * (x * z)) * (z * y) = 0` -/
  cond1 : ∀ x y z : X, op (op (op x y) (op x z)) (op z y) = zero
  /-- condition (2): `(x * (x * y)) * y = 0` -/
  cond2 : ∀ x y : X, op (op x (op x y)) y = zero
  /-- condition (3): `x * x = 0` -/
  cond3 : ∀ x : X, op x x = zero
  /-- condition (4): `x * y = 0` and `y * x = 0` imply `x = y` -/
  cond4 : ∀ x y : X, op x y = zero → op y x = zero → x = y

namespace BCIAlgebra

variable {X : Type*} (A : BCIAlgebra X)

/-- Condition (5), `0 * x = 0`. A BCI-algebra satisfying it is a BCK-algebra. -/
def IsBCK : Prop := ∀ x : X, A.op A.zero x = A.zero

/-- The ordering of a BCI-algebra: `x ≤ y` if and only if `x * y = 0`. -/
def le (x y : X) : Prop := A.op x y = A.zero

/-- The paper's notation `x ∧ y = y * (y * x)`. -/
def meet (x y : X) : X := A.op y (A.op y x)

/-- The p-radical (BCK-part) `X₊ = {x ∈ X | 0 ≤ x}`. -/
def pRadical : Set X := {x | A.le A.zero x}

end BCIAlgebra

/-- A fuzzy subset of `S`, that is a function `S → [0, 1]`, encoded as a real function whose
values lie in `[0, 1]`. -/
def IsFuzzySubset {S : Type*} (mu : S → ℝ) : Prop := ∀ s : S, mu s ∈ Set.Icc (0 : ℝ) 1

/-- The level subset `μ_t = {s ∈ S | μ(s) ≥ t}`. The paper uses it for `t ∈ [0, 1]`. That
restriction is imposed where level subsets are quantified over. -/
def levelSubset {S : Type*} (mu : S → ℝ) (t : ℝ) : Set S := {s | mu s ≥ t}

/-- Definition 1 of the paper (attributed there to Jun, Shim and Lele): a fuzzy filter of a
BCI-algebra is a fuzzy subset satisfying (F4) and (F5). -/
def IsFuzzyFilter {X : Type*} (A : BCIAlgebra X) (mu : X → ℝ) : Prop :=
  IsFuzzySubset mu ∧
    -- (F4): `min {μ(x ∧ y), μ(y ∧ x)} ≥ min {μ(x), μ(y)}`
    (∀ x y : X, min (mu (A.meet x y)) (mu (A.meet y x)) ≥ min (mu x) (mu y)) ∧
    -- (F5): `x ≤ y` implies `μ(x) ≤ μ(y)`
    (∀ x y : X, A.le x y → mu x ≤ mu y)

/-- A positive answer to the Jun-Shim-Lele problem, in the reading used for the main theorem: for
every fuzzy filter `μ` of every BCI-algebra `X`, every nonempty level subset `μ_t` with
`t ∈ [0, 1]` contains the p-radical of `X`. -/
def JunShimLelePositive : Prop :=
  ∀ (X : Type) (A : BCIAlgebra X) (mu : X → ℝ), IsFuzzyFilter A mu →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (levelSubset mu t).Nonempty → A.pRadical ⊆ levelSubset mu t

/-- A positive answer to the problem read literally: every level subset `μ_t` with `t ∈ [0, 1]`
contains the p-radical. -/
def JunShimLelePositiveLiteral : Prop :=
  ∀ (X : Type) (A : BCIAlgebra X) (mu : X → ℝ), IsFuzzyFilter A mu →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, A.pRadical ⊆ levelSubset mu t

/-! ## Example 1 of the paper (p. 326) -/

/-- The Cayley table of Example 1 on `X = {0, 1, 2}`: row `x`, column `y`, entry `x * y`. -/
def ex1Op : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 0, 0],
    ![1, 0, 0],
    ![2, 1, 0]]

/-- The algebra of Example 1: the table above, with constant `0`. Conditions (1)-(4) are checked
by evaluating every case. -/
def ex1 : BCIAlgebra (Fin 3) where
  op := ex1Op
  zero := 0
  cond1 := by decide
  cond2 := by decide
  cond3 := by decide
  cond4 := by decide

/-- The algebra of Example 1 is also a BCK-algebra, as the paper notes. -/
theorem ex1_isBCK : ex1.IsBCK := by
  show ∀ x : Fin 3, ex1Op 0 x = 0
  decide

/-- The fuzzy subset of Example 1: `μ(0) = t0` and `μ(1) = μ(2) = t1`. -/
def ex1Mu (t0 t1 : ℝ) (x : Fin 3) : ℝ := if x = 0 then t0 else t1

theorem ex1Mu_zero (t0 t1 : ℝ) : ex1Mu t0 t1 0 = t0 := if_pos rfl

theorem ex1Mu_of_ne (t0 t1 : ℝ) {x : Fin 3} (hx : x ≠ 0) : ex1Mu t0 t1 x = t1 := if_neg hx

/-- The values are those of the paper: `μ(0) = t0`, `μ(1) = t1`, `μ(2) = t1`. -/
theorem ex1Mu_values (t0 t1 : ℝ) :
    ex1Mu t0 t1 0 = t0 ∧ ex1Mu t0 t1 1 = t1 ∧ ex1Mu t0 t1 2 = t1 :=
  ⟨ex1Mu_zero t0 t1, ex1Mu_of_ne t0 t1 (by decide), ex1Mu_of_ne t0 t1 (by decide)⟩

theorem ex1Mu_ge (t0 t1 : ℝ) (h : t0 ≤ t1) (x : Fin 3) : t0 ≤ ex1Mu t0 t1 x := by
  by_cases hx : x = 0
  · subst hx
    exact le_of_eq (ex1Mu_zero t0 t1).symm
  · rw [ex1Mu_of_ne t0 t1 hx]
    exact h

theorem ex1Mu_le (t0 t1 : ℝ) (h : t0 ≤ t1) (x : Fin 3) : ex1Mu t0 t1 x ≤ t1 := by
  by_cases hx : x = 0
  · subst hx
    rw [ex1Mu_zero]
    exact h
  · exact le_of_eq (ex1Mu_of_ne t0 t1 hx)

/-- In Example 1, `0 ≤ x` for every `x`. -/
theorem ex1_zero_le : ∀ x : Fin 3, ex1Op 0 x = 0 := by
  decide

/-- In Example 1, `x ≤ 0` forces `x = 0`. -/
theorem ex1_le_zero : ∀ x : Fin 3, ex1Op x 0 = 0 → x = 0 := by
  decide

/-- In Example 1, `x ∧ y = 0` forces `x = 0` or `y = 0`. -/
theorem ex1_meet_eq_zero : ∀ x y : Fin 3, ex1Op y (ex1Op y x) = 0 → x = 0 ∨ y = 0 := by
  decide

theorem fin3_ne_zero_iff : ∀ s : Fin 3, s ≠ 0 ↔ (s = 1 ∨ s = 2) := by
  decide

/-- The key inequality behind (F4): `μ(x ∧ y) ≥ min {μ(x), μ(y)}`. -/
theorem ex1_meet_ge (t0 t1 : ℝ) (h : t0 ≤ t1) (x y : Fin 3) :
    min (ex1Mu t0 t1 x) (ex1Mu t0 t1 y) ≤ ex1Mu t0 t1 (ex1Op y (ex1Op y x)) := by
  by_cases hm : ex1Op y (ex1Op y x) = 0
  · rw [hm, ex1Mu_zero]
    rcases ex1_meet_eq_zero x y hm with hx | hy
    · subst hx
      rw [ex1Mu_zero]
      exact min_le_left _ _
    · subst hy
      rw [ex1Mu_zero]
      exact min_le_right _ _
  · rw [ex1Mu_of_ne t0 t1 hm]
    exact le_trans (min_le_left _ _) (ex1Mu_le t0 t1 h x)

/-- In Example 1, `μ` is a fuzzy filter whenever `t0, t1 ∈ [0, 1]` and `t0 < t1`. -/
theorem ex1_isFuzzyFilter (t0 t1 : ℝ) (h0 : t0 ∈ Set.Icc (0 : ℝ) 1)
    (h1 : t1 ∈ Set.Icc (0 : ℝ) 1) (h : t0 < t1) : IsFuzzyFilter ex1 (ex1Mu t0 t1) := by
  unfold IsFuzzyFilter
  refine ⟨?_, ?_, ?_⟩
  · show ∀ s : Fin 3, ex1Mu t0 t1 s ∈ Set.Icc (0 : ℝ) 1
    intro s
    by_cases hs : s = 0
    · subst hs
      rw [ex1Mu_zero]
      exact h0
    · rw [ex1Mu_of_ne t0 t1 hs]
      exact h1
  · intro x y
    show min (ex1Mu t0 t1 x) (ex1Mu t0 t1 y) ≤
      min (ex1Mu t0 t1 (ex1Op y (ex1Op y x))) (ex1Mu t0 t1 (ex1Op x (ex1Op x y)))
    exact le_min (ex1_meet_ge t0 t1 h.le x y)
      (le_trans (le_of_eq (min_comm _ _)) (ex1_meet_ge t0 t1 h.le y x))
  · intro x y hxy
    have hxy' : ex1Op x y = 0 := hxy
    by_cases hx : x = 0
    · subst hx
      rw [ex1Mu_zero]
      exact ex1Mu_ge t0 t1 h.le y
    · have hy : y ≠ 0 := by
        intro hy
        subst hy
        exact hx (ex1_le_zero x hxy')
      exact le_of_eq ((ex1Mu_of_ne t0 t1 hx).trans (ex1Mu_of_ne t0 t1 hy).symm)

/-- In Example 1, `μ_{t1} = {1, 2}`. -/
theorem ex1_level (t0 t1 : ℝ) (h : t0 < t1) : levelSubset (ex1Mu t0 t1) t1 = {1, 2} := by
  ext s
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, ← fin3_ne_zero_iff s]
  show ex1Mu t0 t1 s ≥ t1 ↔ s ≠ 0
  constructor
  · intro hs hs0
    subst hs0
    rw [ex1Mu_zero] at hs
    linarith
  · intro hs0
    exact le_of_eq (ex1Mu_of_ne t0 t1 hs0).symm

/-- In Example 1, `X₊ = {0, 1, 2}`. -/
theorem ex1_pRadical : ex1.pRadical = {0, 1, 2} := by
  ext s
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  show ex1Op 0 s = 0 ↔ (s = 0 ∨ s = 1 ∨ s = 2)
  revert s
  decide

/-- In Example 1, `X₊` is the whole algebra. -/
theorem ex1_pRadical_eq_univ : ex1.pRadical = Set.univ :=
  Set.eq_univ_of_forall (fun x => show ex1Op 0 x = 0 from ex1_zero_le x)

/-- In Example 1, the level subset `μ_{t1}` does not contain `X₊`, since it misses `0`. -/
theorem ex1_not_subset (t0 t1 : ℝ) (h : t0 < t1) :
    ¬ ex1.pRadical ⊆ levelSubset (ex1Mu t0 t1) t1 := by
  intro hsub
  have h0mem : (0 : Fin 3) ∈ ex1.pRadical := ex1_zero_le 0
  have hlev : ex1Mu t0 t1 0 ≥ t1 := hsub h0mem
  rw [ex1Mu_zero] at hlev
  linarith

/-- **Example 1** of Liu, Liu and Xu (p. 326). `X = {0, 1, 2}` with the table `ex1Op` is a
BCI-algebra (it is `ex1`, and it is also a BCK-algebra). For `t0, t1 ∈ [0, 1]` with `t1 > t0`, the
fuzzy subset `μ(0) = t0`, `μ(1) = μ(2) = t1` is a fuzzy filter with `μ_{t1} = {1, 2}` and
`X₊ = {0, 1, 2}`. So `μ_{t1}` does not contain `X₊`. -/
theorem example1 (t0 t1 : ℝ) (h0 : t0 ∈ Set.Icc (0 : ℝ) 1) (h1 : t1 ∈ Set.Icc (0 : ℝ) 1)
    (h : t1 > t0) :
    ex1.IsBCK ∧ IsFuzzyFilter ex1 (ex1Mu t0 t1) ∧ levelSubset (ex1Mu t0 t1) t1 = {1, 2} ∧
      ex1.pRadical = {0, 1, 2} ∧ ¬ ex1.pRadical ⊆ levelSubset (ex1Mu t0 t1) t1 :=
  ⟨ex1_isBCK, ex1_isFuzzyFilter t0 t1 h0 h1 h, ex1_level t0 t1 h, ex1_pRadical,
    ex1_not_subset t0 t1 h⟩

/-- A counterexample to the Jun-Shim-Lele problem: a BCK-algebra (in particular a BCI-algebra),
a fuzzy filter `μ` of it, and `t ∈ [0, 1]` such that the level subset `μ_t` is nonempty and does
not contain the p-radical. -/
theorem exists_counterexample :
    ∃ (X : Type) (A : BCIAlgebra X) (mu : X → ℝ), A.IsBCK ∧ IsFuzzyFilter A mu ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, (levelSubset mu t).Nonempty ∧ ¬ A.pRadical ⊆ levelSubset mu t := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc.mpr ⟨le_refl 0, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc.mpr ⟨zero_le_one, le_refl 1⟩
  have hne : (levelSubset (ex1Mu 0 1) 1).Nonempty :=
    ⟨1, le_of_eq (ex1Mu_of_ne 0 1 (by decide : (1 : Fin 3) ≠ 0)).symm⟩
  exact ⟨Fin 3, ex1, ex1Mu 0 1, ex1_isBCK, ex1_isFuzzyFilter 0 1 h01 h11 zero_lt_one, 1, h11,
    hne, ex1_not_subset 0 1 zero_lt_one⟩

/-- **The answer of Liu, Liu and Xu: no.** It is not true that every nonempty level subset `μ_t`,
`t ∈ [0, 1]`, of every fuzzy filter `μ` of every BCI-algebra `X` contains the p-radical of `X`. -/
theorem answer : ¬ JunShimLelePositive := by
  intro hpos
  obtain ⟨X, A, mu, -, hF, t, ht, hne, hns⟩ := exists_counterexample
  exact hns (hpos X A mu hF t ht hne)

/-- The negative answer to the problem read literally (all level subsets, empty or not). -/
theorem answer_literal : ¬ JunShimLelePositiveLiteral := fun h =>
  answer (fun X A mu hF t ht _ => h X A mu hF t ht)

end FORM20302
