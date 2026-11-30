import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Formal Reductions for MATH-10206 (Vertex Coloring Game Monotonicity, Zhu 1999)

**Open Problem (`MATH-10206`, Zhu 1999):**
> Suppose Alice has a winning strategy for the vertex coloring game on a finite simple
> graph `G` with `k` colors. Does she also have a winning strategy with `k + 1` colors?

We formalize the exact vertex coloring game (`AliceWins G k`) and Zhu's marking game
(`AliceWinsMarking G k`) on finite simple graphs `G : SimpleGraph V` in Lean 4.36.0,
and prove five structural reduction theorems with zero `sorry`s and standard axioms only:

1. **Marking-Game-to-Coloring-Game Reduction (`marking_implies_coloring`):**
   If Alice has a winning strategy in the `k`-marking game on `G`, then Alice has a
   winning strategy in the `k`-coloring game on `G`.
2. **Monotonicity of the Marking Game (`marking_monotone`):**
   `AliceWinsMarking G k → AliceWinsMarking G (k + 1)` (and hence for all `k' ≥ k`).
   Combined with (1), any graph with `AliceWinsMarking G k` satisfies `AliceWins G k'`
   for all `k' ≥ k`.
3. **Base Case `k = 1` Monotonicity (`aliceWins_one_iff`, `monotonicity_k1`):**
   `AliceWins G 1 ↔ (∀ u v, ¬ G.Adj u v)`, and `AliceWins G 1 → ∀ k ≥ 1, AliceWins G k`.
4. **Chromatic Number & Degree Bounds (`aliceWins_implies_colorable`, `marking_of_deg_lt`):**
   `AliceWins G k` implies `Nonempty (G.Coloring (Fin k))`, and `∀ v, deg(v) < k` implies
   `AliceWinsMarking G k` (hence `AliceWins G k`).
5. **Combined Counterexample Reduction (`counterexample_reduction`):**
   Any counterexample `(G, k)` to `MATH-10206` (`AliceWins G k ∧ ¬ AliceWins G (k + 1)`)
   must satisfy: `k ≥ 2`, `Nonempty (G.Coloring (Fin k))`, `¬ AliceWinsMarking G k`,
   `¬ AliceWinsMarking G (k + 1)`, and `∃ v : V, k + 1 ≤ deg(v)`.
-/

namespace MATH10206

section Games

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A partial `k`-coloring `f : V → Option (Fin k)` is proper on `G` if no two adjacent
vertices receive the same color. -/
def IsProper (G : SimpleGraph V) {k : ℕ} (f : V → Option (Fin k)) : Prop :=
  ∀ u v : V, G.Adj u v → ∀ c : Fin k, f u = some c → f v ≠ some c

/-- Color `c` is legal at uncolored vertex `v` under partial coloring `f`. -/
def IsLegalColor (G : SimpleGraph V) {k : ℕ} (f : V → Option (Fin k)) (v : V) (c : Fin k) : Prop :=
  f v = none ∧ ∀ u : V, G.Adj u v → f u ≠ some c

/-- Number of uncolored vertices under `f`. -/
def uncoloredCount {k : ℕ} (f : V → Option (Fin k)) : ℕ :=
  (Finset.univ.filter fun v : V => f v = none).card

lemma uncoloredCount_update_lt {k : ℕ} {f : V → Option (Fin k)} {v : V} {c : Fin k}
    (hv : f v = none) :
    uncoloredCount (Function.update f v (some c)) < uncoloredCount f := by
  unfold uncoloredCount
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    by_cases huv : u = v
    · subst huv; simp at hu
    · rwa [Function.update_of_ne huv] at hu
  · intro heq
    have hv1 : v ∈ Finset.univ.filter fun u : V => f u = none :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
    rw [← heq] at hv1
    simp at hv1

/-- Exact vertex coloring game predicate `AliceWinsFrom G k f aliceTurn`:
- If all vertices are colored (`∀ v, f v ≠ none`), Alice has won.
- Otherwise, on Alice's turn (`aliceTurn = true`), Alice wins iff there is a legal move `(v, c)`
  leading to an Alice-winning position with `aliceTurn = false`.
- On Bob's turn (`aliceTurn = false`), Alice wins iff NO uncolored vertex is blocked (every
  uncolored vertex still has at least one legal color) AND every legal move `(v, c)` by Bob
  leads to an Alice-winning position with `aliceTurn = true`. -/
def AliceWinsFrom (G : SimpleGraph V) (k : ℕ) (f : V → Option (Fin k)) (aliceTurn : Bool) : Prop :=
  if hdone : ∀ v : V, f v ≠ none then True
  else if aliceTurn then
    ∃ (v : V) (c : Fin k) (hv : IsLegalColor G f v c),
      have _ := uncoloredCount_update_lt (c := c) hv.1
      AliceWinsFrom G k (Function.update f v (some c)) false
  else
    (∀ v : V, f v = none → ∃ c : Fin k, IsLegalColor G f v c) ∧
    ∀ (v : V) (c : Fin k) (hv : IsLegalColor G f v c),
      have _ := uncoloredCount_update_lt (c := c) hv.1
      AliceWinsFrom G k (Function.update f v (some c)) true
termination_by uncoloredCount f

/-- Alice has a winning strategy in the `k`-color vertex coloring game on `G` (Alice moves first
from the all-uncolored board). -/
def AliceWins (G : SimpleGraph V) (k : ℕ) : Prop :=
  AliceWinsFrom G k (fun _ => none) true

/-! ### Zhu's Marking Game (`AliceWinsMarking`) -/

/-- Number of unmarked vertices not in `M`. -/
def unmarkedCount (M : Finset V) : ℕ := (Finset.univ \ M).card

lemma unmarkedCount_insert_lt {M : Finset V} {v : V} (hv : v ∉ M) :
    unmarkedCount (insert v M) < unmarkedCount M := by
  unfold unmarkedCount
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hu ⊢
    exact hu.2
  · intro heq
    have hv1 : v ∈ Finset.univ \ M := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩
    rw [← heq] at hv1
    simp at hv1

/-- Marked-neighbor count of vertex `v` with respect to marked set `M`. -/
def markedDeg (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V) (v : V) : ℕ :=
  (M.filter fun u => G.Adj u v).card

/-- Exact `k`-marking game predicate `AliceWinsMarkingFrom G k M aliceTurn`:
Alice and Bob alternate marking unmarked vertices `v ∉ M`. Alice wins iff every vertex `v`
chosen by either player has strictly fewer than `k` already-marked neighbors at the moment
it is marked (equivalently, no unmarked vertex ever reaches `≥ k` marked neighbors). -/
def AliceWinsMarkingFrom (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (M : Finset V) (aliceTurn : Bool) : Prop :=
  if hdone : ∀ v : V, v ∈ M then True
  else if aliceTurn then
    ∃ (v : V) (hv : v ∉ M),
      markedDeg G M v < k ∧
      have _ := unmarkedCount_insert_lt hv
      AliceWinsMarkingFrom G k (insert v M) false
  else
    (∀ v : V, v ∉ M → markedDeg G M v < k) ∧
    ∀ (v : V) (hv : v ∉ M),
      have _ := unmarkedCount_insert_lt hv
      AliceWinsMarkingFrom G k (insert v M) true
termination_by unmarkedCount M

/-- Alice has a winning strategy in the `k`-marking game on `G`. -/
def AliceWinsMarking (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  AliceWinsMarkingFrom G k ∅ true

/-! ### Theorem 1: Marking Game Implies Coloring Game -/

/-- Auxiliary lemma: if an uncolored vertex `v` has `< k` colored neighbors, then there exists
a legal color `c : Fin k` for `v`. -/
lemma exists_legal_color_of_markedDeg_lt (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {f : V → Option (Fin k)} {M : Finset V}
    (hdom : ∀ u : V, f u ≠ none ↔ u ∈ M)
    {v : V} (hv : v ∉ M) (hdeg : markedDeg G M v < k) :
    ∃ c : Fin k, IsLegalColor G f v c := by
  have hfv : f v = none := by
    by_contra hne
    exact hv ((hdom v).1 hne)
  -- Collect colors used by neighbors of `v` in `M`:
  let nbrs : Finset V := M.filter fun u => G.Adj u v
  let used : Finset (Fin k) := nbrs.biUnion fun u => (f u).toFinset
  have hused_card : used.card ≤ nbrs.card := by
    calc used.card ≤ ∑ u ∈ nbrs, ((f u).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ nbrs, 1 := by
          refine Finset.sum_le_sum fun u _ => ?_
          cases f u <;> simp
      _ = nbrs.card := by simp
  have hlt : used.card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt hused_card hdeg
  obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨c, hfv, fun u hadj hfu => ?_⟩
  apply hc_not
  refine Finset.mem_biUnion.2 ⟨u, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨(hdom u).1 (by simp [hfu]), hadj⟩
  · simp [hfu]

/-- Generalized Theorem 1: whenever the colored domain of `f` equals `M` and Alice wins the
`k`-marking game from `(M, turn)`, Alice wins the `k`-coloring game from `(f, turn)`. -/
theorem marking_implies_coloring_from (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (n : ℕ) (M : Finset V) (f : V → Option (Fin k)) (turn : Bool),
      unmarkedCount M = n →
      (∀ u : V, f u ≠ none ↔ u ∈ M) →
      AliceWinsMarkingFrom G k M turn →
      AliceWinsFrom G k f turn := by
  intro n
  induction n with
  | zero =>
    intro M f turn hcnt hdom _
    have hallM : ∀ v : V, v ∈ M := by
      intro v
      by_contra hv
      have hpos : 0 < unmarkedCount M :=
        Finset.card_pos.2 ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩⟩
      omega
    have hallf : ∀ v : V, f v ≠ none := fun v => (hdom v).2 (hallM v)
    rw [AliceWinsFrom, dif_pos hallf]
    trivial
  | succ n ih =>
    intro M f turn hcnt hdom hmark
    rw [AliceWinsMarkingFrom] at hmark
    rw [AliceWinsFrom]
    by_cases hallM : ∀ v : V, v ∈ M
    · have hallf : ∀ v : V, f v ≠ none := fun v => (hdom v).2 (hallM v)
      rw [dif_pos hallf]
      trivial
    · have hnotf : ¬ (∀ v : V, f v ≠ none) := fun hf => hallM fun v => (hdom v).1 (hf v)
      rw [dif_neg hallM] at hmark
      rw [dif_neg hnotf]
      cases turn
      · -- Bob's turn (`false`)
        simp only [Bool.false_eq_true, ↓reduceIte] at hmark ⊢
        rcases hmark with ⟨hdeg_all, hbob⟩
        refine ⟨?_, ?_⟩
        · intro v hfv
          have hvM : v ∉ M := fun h => ((hdom v).2 h) hfv
          exact exists_legal_color_of_markedDeg_lt G hdom hvM (hdeg_all v hvM)
        · intro v c hv
          have hvM : v ∉ M := fun h => ((hdom v).2 h) hv.1
          have hcnt' : unmarkedCount (insert v M) = n := by
            unfold unmarkedCount at hcnt ⊢
            have hrem : Finset.univ \ insert v M = (Finset.univ \ M).erase v := by
              ext u; simp [and_comm]
            rw [hrem, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvM⟩), hcnt]
            omega
          have hdom' : ∀ u : V, Function.update f v (some c) u ≠ none ↔ u ∈ insert v M := by
            intro u
            by_cases huv : u = v
            · subst huv; simp
            · rw [Function.update_of_ne huv, Finset.mem_insert]
              simp [huv, hdom u]
          exact ih (insert v M) (Function.update f v (some c)) true hcnt' hdom' (hbob v hvM)
      · -- Alice's turn (`true`)
        simp only [↓reduceIte] at hmark ⊢
        rcases hmark with ⟨v, hvM, hdeg, hnext⟩
        obtain ⟨c, hc⟩ := exists_legal_color_of_markedDeg_lt G hdom hvM hdeg
        refine ⟨v, c, hc, ?_⟩
        have hcnt' : unmarkedCount (insert v M) = n := by
          unfold unmarkedCount at hcnt ⊢
          have hrem : Finset.univ \ insert v M = (Finset.univ \ M).erase v := by
            ext u; simp [and_comm]
          rw [hrem, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hvM⟩), hcnt]
          omega
        have hdom' : ∀ u : V, Function.update f v (some c) u ≠ none ↔ u ∈ insert v M := by
          intro u
          by_cases huv : u = v
          · subst huv; simp
          · rw [Function.update_of_ne huv, Finset.mem_insert]
            simp [huv, hdom u]
        exact ih (insert v M) (Function.update f v (some c)) false hcnt' hdom' hnext

/-- **Theorem 1 (Marking-to-Coloring Reduction):**
If Alice wins the `k`-marking game on `G`, then Alice wins the `k`-coloring game on `G`. -/
theorem marking_implies_coloring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    AliceWinsMarking G k → AliceWins G k :=
  marking_implies_coloring_from G k (unmarkedCount (∅ : Finset V)) ∅ (fun _ => none) true rfl
    (by intro u; simp)

/-! ### Theorem 2: Monotonicity of the Marking Game -/

theorem marking_monotone_from (G : SimpleGraph V) [DecidableRel G.Adj] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ∀ (n : ℕ) (M : Finset V) (turn : Bool),
      unmarkedCount M = n →
      AliceWinsMarkingFrom G k₁ M turn →
      AliceWinsMarkingFrom G k₂ M turn := by
  intro n
  induction n with
  | zero =>
    intro M turn hcnt _
    have hallM : ∀ v : V, v ∈ M := by
      intro v
      by_contra hv
      have hpos : 0 < unmarkedCount M :=
        Finset.card_pos.2 ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩⟩
      omega
    rw [AliceWinsMarkingFrom, dif_pos hallM]
    trivial
  | succ n ih =>
    intro M turn hcnt h1
    rw [AliceWinsMarkingFrom] at h1 ⊢
    by_cases hallM : ∀ v : V, v ∈ M
    · rw [dif_pos hallM]; trivial
    · rw [dif_neg hallM] at h1 ⊢
      cases turn
      · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        refine ⟨fun v hv => lt_of_lt_of_le (h1.1 v hv) hk, fun v hv => ?_⟩
        have hcnt' : unmarkedCount (insert v M) = n := by
          unfold unmarkedCount at hcnt ⊢
          have hrem : Finset.univ \ insert v M = (Finset.univ \ M).erase v := by
            ext u; simp [and_comm]
          rw [hrem, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩), hcnt]
          omega
        exact ih (insert v M) true hcnt' (h1.2 v hv)
      · simp only [↓reduceIte] at h1 ⊢
        rcases h1 with ⟨v, hv, hdeg, hnext⟩
        have hcnt' : unmarkedCount (insert v M) = n := by
          unfold unmarkedCount at hcnt ⊢
          have hrem : Finset.univ \ insert v M = (Finset.univ \ M).erase v := by
            ext u; simp [and_comm]
          rw [hrem, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩), hcnt]
          omega
        exact ⟨v, hv, lt_of_lt_of_le hdeg hk, ih (insert v M) false hcnt' hnext⟩

/-- **Theorem 2 (Marking-Game Monotonicity):**
For all `k₁ ≤ k₂`, `AliceWinsMarking G k₁ → AliceWinsMarking G k₂`. -/
theorem marking_monotone (G : SimpleGraph V) [DecidableRel G.Adj] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    AliceWinsMarking G k₁ → AliceWinsMarking G k₂ :=
  marking_monotone_from G hk (unmarkedCount (∅ : Finset V)) ∅ true rfl

/-! ### Theorem 3: Chromatic Number Lower Bound & Max-Degree Upper Bound -/

/-- `G` is properly `k`-colorable. -/
def IsColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ col : V → Fin k, ∀ u v : V, G.Adj u v → col u ≠ col v

/-- Generalized chromatic-number lemma: if `f` is proper and Alice wins from `(f, turn)`,
then `f` extends to a proper `k`-coloring of `G`. -/
theorem aliceWins_implies_colorable_from (G : SimpleGraph V) (k : ℕ) :
    ∀ (n : ℕ) (f : V → Option (Fin k)) (turn : Bool),
      uncoloredCount f = n →
      IsProper G f →
      AliceWinsFrom G k f turn →
      IsColorable G k := by
  intro n
  induction n with
  | zero =>
    intro f turn hcnt hprop _
    have hall : ∀ v : V, f v ≠ none := by
      intro v
      by_contra hnone
      have hpos : 0 < uncoloredCount f :=
        Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnone⟩⟩
      omega
    refine ⟨fun v => Option.get (f v) (Option.isSome_iff_ne_none.2 (hall v)), ?_⟩
    intro u v hadj heq
    have hu : f u = some (Option.get (f u) (Option.isSome_iff_ne_none.2 (hall u))) :=
      (Option.some_get _).symm
    have hv : f v = some (Option.get (f v) (Option.isSome_iff_ne_none.2 (hall v))) :=
      (Option.some_get _).symm
    dsimp only at heq
    rw [heq] at hu
    exact hprop u v hadj _ hu hv
  | succ n ih =>
    intro f turn hcnt hprop hwin
    rw [AliceWinsFrom] at hwin
    by_cases hall : ∀ v : V, f v ≠ none
    · refine ⟨fun v => Option.get (f v) (Option.isSome_iff_ne_none.2 (hall v)), ?_⟩
      intro u v hadj heq
      have hu : f u = some (Option.get (f u) (Option.isSome_iff_ne_none.2 (hall u))) :=
        (Option.some_get _).symm
      have hv : f v = some (Option.get (f v) (Option.isSome_iff_ne_none.2 (hall v))) :=
        (Option.some_get _).symm
      dsimp only at heq
      rw [heq] at hu
      exact hprop u v hadj _ hu hv
    · rw [dif_neg hall] at hwin
      have hprop_upd : ∀ {v : V} {c : Fin k}, IsLegalColor G f v c →
          IsProper G (Function.update f v (some c)) := by
        intro v c hv u w hadj c' hu hw
        by_cases huv : u = v <;> by_cases hwv : w = v
        · subst huv; subst hwv; exact G.ne_of_adj hadj rfl
        · subst huv
          simp only [Function.update_self, Option.some.injEq] at hu
          rw [Function.update_of_ne hwv] at hw
          subst hu
          exact hv.2 w hadj.symm hw
        · subst hwv
          simp only [Function.update_self, Option.some.injEq] at hw
          rw [Function.update_of_ne huv] at hu
          subst hw
          exact hv.2 u hadj hu
        · rw [Function.update_of_ne huv] at hu
          rw [Function.update_of_ne hwv] at hw
          exact hprop u w hadj c' hu hw
      have hcnt_upd : ∀ {v : V} {c : Fin k}, f v = none →
          uncoloredCount (Function.update f v (some c)) = n := by
        intro v c hfv
        unfold uncoloredCount at hcnt ⊢
        have hrem : (Finset.univ.filter fun u : V => Function.update f v (some c) u = none) =
            (Finset.univ.filter fun u : V => f u = none).erase v := by
          ext u
          by_cases huv : u = v
          · subst huv; simp
          · simp [huv, Function.update_of_ne huv]
        have hmem : v ∈ Finset.univ.filter (fun u : V => f u = none) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hfv⟩
        rw [hrem, Finset.card_erase_of_mem hmem, hcnt]
        omega
      cases turn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hwin
        rcases hwin with ⟨hlegal_all, hbob⟩
        push Not at hall
        rcases hall with ⟨v, hfv⟩
        obtain ⟨c, hc⟩ := hlegal_all v hfv
        exact ih (Function.update f v (some c)) true (hcnt_upd hc.1) (hprop_upd hc) (hbob v c hc)
      · simp only [↓reduceIte] at hwin
        rcases hwin with ⟨v, c, hc, hnext⟩
        exact ih (Function.update f v (some c)) false (hcnt_upd hc.1) (hprop_upd hc) hnext

/-- **Theorem 3a (Chromatic Number Lower Bound):**
If Alice wins the `k`-coloring game on `G`, then `G` is `k`-colorable. -/
theorem aliceWins_implies_colorable (G : SimpleGraph V) (k : ℕ) :
    AliceWins G k → IsColorable G k :=
  aliceWins_implies_colorable_from G k (uncoloredCount (fun _ : V => (none : Option (Fin k))))
    (fun _ => none) true rfl (by intro u v _ c h; simp at h)

/-- **Theorem 3b (Max-Degree Upper Bound for Marking Game):**
If every vertex of `G` has degree `< k`, then Alice wins the `k`-marking game on `G`
(and hence the `k`-coloring game on `G`). -/
theorem marking_of_deg_lt (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hdeg : ∀ v : V, (Finset.univ.filter fun u : V => G.Adj u v).card < k) :
    AliceWinsMarking G k := by
  have haux : ∀ (n : ℕ) (M : Finset V) (turn : Bool),
      unmarkedCount M = n → AliceWinsMarkingFrom G k M turn := by
    intro n
    induction n with
    | zero =>
      intro M turn hcnt
      have hallM : ∀ v : V, v ∈ M := by
        intro v; by_contra hv
        have hpos : 0 < unmarkedCount M :=
          Finset.card_pos.2 ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩⟩
        omega
      rw [AliceWinsMarkingFrom, dif_pos hallM]; trivial
    | succ n ih =>
      intro M turn hcnt
      rw [AliceWinsMarkingFrom]
      by_cases hallM : ∀ v : V, v ∈ M
      · rw [dif_pos hallM]; trivial
      · rw [dif_neg hallM]
        have hmd : ∀ v : V, markedDeg G M v < k := fun v =>
          lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ M))) (hdeg v)
        cases turn
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun v _ => hmd v, fun v hv => ?_⟩
          have hcnt' : unmarkedCount (insert v M) = n := by
            unfold unmarkedCount at hcnt ⊢
            have hrem : Finset.univ \ insert v M = (Finset.univ \ M).erase v := by
              ext u; simp [and_comm]
            rw [hrem, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩), hcnt]
            omega
          exact ih (insert v M) true hcnt'
        · simp only [↓reduceIte]
          push Not at hallM
          rcases hallM with ⟨v, hv⟩
          have hcnt' : unmarkedCount (insert v M) = n := by
            unfold unmarkedCount at hcnt ⊢
            have hrem : Finset.univ \ insert v M = (Finset.univ \ M).erase v := by
              ext u; simp [and_comm]
            rw [hrem, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩), hcnt]
            omega
          exact ⟨v, hv, hmd v, ih (insert v M) false hcnt'⟩
  exact haux (unmarkedCount (∅ : Finset V)) ∅ true rfl

/-! ### Theorem 4: Base Case `k = 1` Monotonicity -/

/-- **Theorem 4a:** Alice wins the 1-coloring game on `G` iff `G` has no edges. -/
theorem aliceWins_one_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    AliceWins G 1 ↔ ∀ u v : V, ¬ G.Adj u v := by
  constructor
  · intro hwin u v hadj
    obtain ⟨col, hvalid⟩ := aliceWins_implies_colorable G 1 hwin
    have hne := hvalid u v hadj
    have heq : col u = col v := Subsingleton.elim _ _
    exact hne heq
  · intro hnoedge
    apply marking_implies_coloring G 1
    apply marking_of_deg_lt G 1
    intro v
    have hemp : (Finset.univ.filter fun u : V => G.Adj u v) = ∅ := by
      ext u; simp [hnoedge u v]
    rw [hemp]; simp

/-- **Theorem 4b (Monotonicity at `k = 1`):**
If Alice wins with 1 color, she wins with every `k ≥ 1` colors. -/
theorem monotonicity_k1 (G : SimpleGraph V) [DecidableRel G.Adj] :
    AliceWins G 1 → ∀ k : ℕ, 1 ≤ k → AliceWins G k := by
  intro h1 k hk
  have hnoedge := (aliceWins_one_iff G).1 h1
  apply marking_implies_coloring G k
  apply marking_of_deg_lt G k
  intro v
  have hemp : (Finset.univ.filter fun u : V => G.Adj u v) = ∅ := by
    ext u; simp [hnoedge u v]
  rw [hemp]; simp; omega

/-! ### Theorem 5: Combined Counterexample Reduction for `MATH-10206` -/

/-- **Theorem 5 (Counterexample Reduction for Zhu's Monotonicity Problem `MATH-10206`):**
Any counterexample `(G, k)` with `AliceWins G k` and `¬ AliceWins G (k + 1)` must satisfy:
1. `k ≥ 2` (since `k = 0` is impossible on nonempty graphs and `k = 1` is monotone),
2. `G` is `k`-colorable (`Nonempty (G.Coloring (Fin k))`),
3. Alice does NOT win the `k`-marking game or the `(k + 1)`-marking game (`χ_g(G) < col_g(G)`),
4. `G` has a vertex of degree at least `k + 1`. -/
theorem counterexample_reduction (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hwin : AliceWins G k) (hlose : ¬ AliceWins G (k + 1)) :
    2 ≤ k ∧
    IsColorable G k ∧
    ¬ AliceWinsMarking G k ∧
    ¬ AliceWinsMarking G (k + 1) ∧
    ∃ v : V, k + 1 ≤ (Finset.univ.filter fun u : V => G.Adj u v).card := by
  have hcol : IsColorable G k := aliceWins_implies_colorable G k hwin
  have hnm1 : ¬ AliceWinsMarking G (k + 1) := fun hm =>
    hlose (marking_implies_coloring G (k + 1) hm)
  have hnm0 : ¬ AliceWinsMarking G k := fun hm =>
    hnm1 (marking_monotone G (Nat.le_succ k) hm)
  have hdeg : ∃ v : V, k + 1 ≤ (Finset.univ.filter fun u : V => G.Adj u v).card := by
    by_contra h
    push Not at h
    exact hnm1 (marking_of_deg_lt G (k + 1) h)
  have hk2 : 2 ≤ k := by
    rcases hdeg with ⟨v, hv⟩
    by_cases hk0 : k = 0
    · subst hk0
      rcases hcol with ⟨col, _⟩
      exact Fin.elim0 (col v)
    · by_cases hk1 : k = 1
      · subst hk1
        exact absurd (monotonicity_k1 G hwin 2 (by omega)) hlose
      · omega
  exact ⟨hk2, hcol, hnm0, hnm1, hdeg⟩

end Games

end MATH10206
