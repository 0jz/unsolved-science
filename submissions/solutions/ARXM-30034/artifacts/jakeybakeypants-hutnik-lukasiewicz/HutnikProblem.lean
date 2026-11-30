import Mathlib

/-!
# ARXM-30034: Hutník's open problem (FSTA 2014, Problem 9.2)

Source: M. Boczek, M. Kaluszka, *The solution of Hutník's open problem*,
arXiv:1410.7261 (2014), answering Problem 9.2 of R. Mesiar, A. Stupňanová,
*Open problems from the 12th International Conference on Fuzzy Set Theory and
Its Applications*, Fuzzy Sets and Systems 261 (2015) 112–123.

**Problem 9.2 (O. Hutník).** Characterize the class of semicopulas `S` for which
the smallest semicopula-based integral
`I(μ, f) = sup_{t ∈ [0,1]} S(t, μ {f ≥ t})` satisfies

  `I(μ, f + a) = I(μ, f) + a`

for every measurable space `(X, 𝒜)`, every capacity `μ` on `𝒜`, every
`𝒜`-measurable `f : X → [0,1]` and every `a ∈ [0,1]` with `f + a ∈ [0,1]`.

**Answer (formalized here).** Exactly one semicopula works: the Łukasiewicz
t-norm `S_L(x, y) = max (x + y - 1) 0`.  Both directions are proved:

* `lukasiewicz_translation` / `lukasiewicz_solves`: `S_L` has the translation
  property (for every measurable space, in every universe);
* `solves_imp_eq_lukasiewicz`: every semicopula with the property agrees with
  `S_L` on `[0,1]²` (already forced by two-point spaces);
* `hutnik_characterization`: the resulting `iff`;
* `hutnik_problem_solution`: packaged final answer.

All objects are the literal ones of the paper: semicopulas are functions on
`[0,1]²` (modelled as `ℝ → ℝ → ℝ`, constrained only on `[0,1]²`), capacities are
monotone set functions on measurable sets with `μ ∅ = 0`, `μ X = 1`, and the
integral is a real supremum over `t ∈ [0,1]`.
-/

namespace Hutnik

open Set

/-- A *semicopula* (t-seminorm): a map `[0,1]² → [0,1]`, non-decreasing in each
coordinate, with neutral element `1`, and bounded above by `min`. Only the values
on `[0,1]²` are constrained. -/
structure IsSemicopula (S : ℝ → ℝ → ℝ) : Prop where
  mem : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, S x y ∈ Icc (0:ℝ) 1
  mono_left : ∀ x ∈ Icc (0:ℝ) 1, ∀ x' ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    x ≤ x' → S x y ≤ S x' y
  mono_right : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∀ y' ∈ Icc (0:ℝ) 1,
    y ≤ y' → S x y ≤ S x y'
  one_right : ∀ x ∈ Icc (0:ℝ) 1, S x 1 = x
  one_left : ∀ y ∈ Icc (0:ℝ) 1, S 1 y = y
  le_min : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, S x y ≤ min x y

/-- The Łukasiewicz t-norm `S_L(x,y) = (x + y - 1) ∨ 0`. -/
def lukasiewicz (x y : ℝ) : ℝ := max (x + y - 1) 0

/-- A *capacity* on a measurable space: a set function, non-decreasing on
measurable sets, with `μ ∅ = 0` and `μ X = 1`. -/
structure IsCapacity {X : Type*} [MeasurableSpace X] (μ : Set X → ℝ) : Prop where
  mono : ∀ s t : Set X, MeasurableSet s → MeasurableSet t → s ⊆ t → μ s ≤ μ t
  empty : μ ∅ = 0
  univ : μ univ = 1

/-- The smallest semicopula-based integral `I(μ,f) = sup_{t∈[0,1]} S(t, μ{f ≥ t})`. -/
noncomputable def semicopulaIntegral (S : ℝ → ℝ → ℝ) {X : Type*} (μ : Set X → ℝ)
    (f : X → ℝ) : ℝ :=
  ⨆ t : Icc (0:ℝ) 1, S t (μ {x | (t : ℝ) ≤ f x})

/-- `S` solves Hutník's Problem 9.2: the integral is translation-equivariant for
every measurable space, capacity, measurable `f : X → [0,1]` and admissible shift
`a ∈ [0,1]` with `f + a ∈ [0,1]`. -/
def SolvesHutnik (S : ℝ → ℝ → ℝ) : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Set X → ℝ), IsCapacity μ →
    ∀ f : X → ℝ, Measurable f → (∀ x, f x ∈ Icc (0:ℝ) 1) →
    ∀ a : ℝ, a ∈ Icc (0:ℝ) 1 → (∀ x, f x + a ∈ Icc (0:ℝ) 1) →
      semicopulaIntegral S μ (fun x => f x + a) = semicopulaIntegral S μ f + a

instance instNonemptyIcc01 : Nonempty (Icc (0:ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩

lemma IsCapacity.mem_Icc {X : Type*} [MeasurableSpace X] {μ : Set X → ℝ}
    (hμ : IsCapacity μ) {s : Set X} (hs : MeasurableSet s) : μ s ∈ Icc (0:ℝ) 1 := by
  have h1 := hμ.mono ∅ s MeasurableSet.empty hs (empty_subset s)
  have h2 := hμ.mono s Set.univ hs MeasurableSet.univ (subset_univ s)
  rw [hμ.empty] at h1
  rw [hμ.univ] at h2
  exact ⟨h1, h2⟩

lemma bddAbove_of_le {g : Icc (0:ℝ) 1 → ℝ} {M : ℝ} (h : ∀ t, g t ≤ M) :
    BddAbove (range g) := ⟨M, by rintro _ ⟨t, rfl⟩; exact h t⟩

/-! ### The Łukasiewicz t-norm is a semicopula -/

theorem lukasiewicz_isSemicopula : IsSemicopula lukasiewicz where
  mem := by
    intro x hx y hy
    exact ⟨le_max_right _ _, max_le (by linarith [hx.2, hy.2]) zero_le_one⟩
  mono_left := by
    intro x _ x' _ y _ hxx'
    exact max_le_max (by linarith) le_rfl
  mono_right := by
    intro x _ y _ y' _ hyy'
    exact max_le_max (by linarith) le_rfl
  one_right := by
    intro x hx
    unfold lukasiewicz
    rw [show x + 1 - 1 = x by ring]
    exact max_eq_left hx.1
  one_left := by
    intro y hy
    unfold lukasiewicz
    rw [show 1 + y - 1 = y by ring]
    exact max_eq_left hy.1
  le_min := by
    intro x hx y hy
    exact max_le (le_min (by linarith [hy.2]) (by linarith [hx.2])) (le_min hx.1 hy.1)

/-! ### Sufficiency: `S_L` solves the problem -/

/-- **Sufficiency** (Halčinová–Hutník–Molnárová): the Łukasiewicz t-norm satisfies
`I(μ, f + a) = I(μ, f) + a`, for measurable spaces in any universe. -/
theorem lukasiewicz_translation {X : Type*} [MeasurableSpace X] (μ : Set X → ℝ)
    (hμ : IsCapacity μ) (f : X → ℝ) (hf : Measurable f) (hf01 : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hfa : ∀ x, f x + a ∈ Icc (0:ℝ) 1) :
    semicopulaIntegral lukasiewicz μ (fun x => f x + a) =
      semicopulaIntegral lukasiewicz μ f + a := by
  unfold semicopulaIntegral
  have hmeas : ∀ s : ℝ, MeasurableSet {x | s ≤ f x} :=
    fun s => measurableSet_le measurable_const hf
  have hmeas' : ∀ s : ℝ, MeasurableSet {x | s ≤ f x + a} :=
    fun s => measurableSet_le measurable_const (hf.add_const a)
  have hv : ∀ s : ℝ, μ {x | s ≤ f x} ∈ Icc (0:ℝ) 1 := fun s => hμ.mem_Icc (hmeas s)
  have hv' : ∀ s : ℝ, μ {x | s ≤ f x + a} ∈ Icc (0:ℝ) 1 := fun s => hμ.mem_Icc (hmeas' s)
  have hle1 : ∀ (t v : ℝ), t ∈ Icc (0:ℝ) 1 → v ∈ Icc (0:ℝ) 1 → lukasiewicz t v ≤ 1 :=
    fun t v ht hv => max_le (by linarith [ht.2, hv.2]) zero_le_one
  have hbdd : BddAbove (range fun t : Icc (0:ℝ) 1 => lukasiewicz t (μ {x | (t:ℝ) ≤ f x})) :=
    bddAbove_of_le (fun t => hle1 _ _ t.2 (hv t))
  have hbdd' : BddAbove
      (range fun t : Icc (0:ℝ) 1 => lukasiewicz t (μ {x | (t:ℝ) ≤ f x + a})) :=
    bddAbove_of_le (fun t => hle1 _ _ t.2 (hv' t))
  set R := ⨆ t : Icc (0:ℝ) 1, lukasiewicz t (μ {x | (t:ℝ) ≤ f x}) with hR
  set L := ⨆ t : Icc (0:ℝ) 1, lukasiewicz t (μ {x | (t:ℝ) ≤ f x + a}) with hL
  have hRge : ∀ s : Icc (0:ℝ) 1, lukasiewicz s (μ {x | (s:ℝ) ≤ f x}) ≤ R :=
    fun s => le_ciSup hbdd s
  have hLge : ∀ s : Icc (0:ℝ) 1, lukasiewicz s (μ {x | (s:ℝ) ≤ f x + a}) ≤ L :=
    fun s => le_ciSup hbdd' s
  -- the term `t = a` of the left-hand side equals `a`
  have haL : a ≤ L := by
    have h := hLge ⟨a, ha⟩
    have hset : {x | a ≤ f x + a} = Set.univ :=
      Set.eq_univ_of_forall (fun x => show a ≤ f x + a by linarith [(hf01 x).1])
    simp only [hset, hμ.univ, lukasiewicz] at h
    linarith [le_max_left (a + 1 - 1) 0]
  have hR0 : 0 ≤ R := le_trans (le_max_right _ _) (hRge ⟨0, by norm_num, by norm_num⟩)
  apply le_antisymm
  · -- `L ≤ R + a`
    apply ciSup_le
    intro t
    obtain ⟨ht0, ht1⟩ := t.2
    by_cases hta : (t:ℝ) ≤ a
    · have hv1 := (hv' t).2
      exact max_le (by linarith) (by linarith [ha.1])
    · replace hta := not_le.mp hta
      have hs : (t:ℝ) - a ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ha.1]⟩
      have hset : {x | (t:ℝ) ≤ f x + a} = {x | (t:ℝ) - a ≤ f x} := by
        ext x
        change (t:ℝ) ≤ f x + a ↔ (t:ℝ) - a ≤ f x
        constructor <;> intro h <;> linarith
      rw [hset]
      have h := hRge ⟨(t:ℝ) - a, hs⟩
      simp only [lukasiewicz] at h ⊢
      refine max_le ?_ (by linarith [ha.1])
      have := le_max_left ((t:ℝ) - a + μ {x | (t:ℝ) - a ≤ f x} - 1) 0
      linarith
  · -- `R + a ≤ L`
    have key : R ≤ L - a := by
      apply ciSup_le
      intro s
      obtain ⟨hs0, hs1⟩ := s.2
      by_cases hpos : (s:ℝ) + μ {x | (s:ℝ) ≤ f x} - 1 ≤ 0
      · have : lukasiewicz s (μ {x | (s:ℝ) ≤ f x}) = 0 := max_eq_right hpos
        rw [this]; linarith
      · replace hpos := not_le.mp hpos
        have hsa : (s:ℝ) + a ≤ 1 := by
          by_contra hcon
          replace hcon := not_le.mp hcon
          have hempty : {x | (s:ℝ) ≤ f x} = ∅ := by
            ext x
            change (s:ℝ) ≤ f x ↔ False
            constructor
            · intro h; linarith [(hfa x).2]
            · intro h; exact h.elim
          rw [hempty, hμ.empty] at hpos
          linarith
        have ht : (s:ℝ) + a ∈ Icc (0:ℝ) 1 := ⟨by linarith [ha.1], hsa⟩
        have h := hLge ⟨(s:ℝ) + a, ht⟩
        have hset : {x | (s:ℝ) + a ≤ f x + a} = {x | (s:ℝ) ≤ f x} := by
          ext x
          change (s:ℝ) + a ≤ f x + a ↔ (s:ℝ) ≤ f x
          constructor <;> intro h <;> linarith
        simp only [hset] at h
        have heq : lukasiewicz s (μ {x | (s:ℝ) ≤ f x}) =
            (s:ℝ) + μ {x | (s:ℝ) ≤ f x} - 1 := max_eq_left hpos.le
        rw [heq]
        have := le_max_left ((s:ℝ) + a + μ {x | (s:ℝ) ≤ f x} - 1) 0
        simp only [lukasiewicz] at h
        linarith
    linarith

/-- `S_L` solves Hutník's problem. -/
theorem lukasiewicz_solves : SolvesHutnik lukasiewicz := by
  intro X _ μ hμ f hf hf01 a ha hfa
  exact lukasiewicz_translation μ hμ f hf hf01 a ha hfa

/-! ### Necessity: only `S_L` solves the problem -/

/-- **Necessity** (Boczek–Kaluszka): every semicopula solving Problem 9.2 coincides
with the Łukasiewicz t-norm on `[0,1]²`. The proof only uses two-point spaces. -/
theorem solves_imp_eq_lukasiewicz {S : ℝ → ℝ → ℝ} (hS : IsSemicopula S)
    (hsol : SolvesHutnik S) :
    ∀ c ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, S c b = lukasiewicz c b := by
  intro c hc b hb
  classical
  -- two-point space `Bool`, all subsets measurable
  let μ : Set Bool → ℝ := fun s => if true ∈ s then (if false ∈ s then 1 else b) else 0
  let f : Bool → ℝ := fun x => if x = true then c else 0
  have hμ : @IsCapacity Bool ⊤ μ :=
    { mono := by
        intro s t _ _ hst
        have h1 : true ∈ s → true ∈ t := fun h => hst h
        have h2 : false ∈ s → false ∈ t := fun h => hst h
        simp only [μ]
        split_ifs <;> first | linarith [hb.1, hb.2] | (exfalso; tauto)
      empty := by simp [μ]
      univ := by simp [μ] }
  have hf01 : ∀ x, f x ∈ Icc (0:ℝ) 1 := by
    intro x; cases x <;> simp [f, hc.1, hc.2]
  have ha : (1 - c) ∈ Icc (0:ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have hfa : ∀ x, f x + (1 - c) ∈ Icc (0:ℝ) 1 := by
    intro x; cases x
    · simp only [f, Bool.false_eq_true, if_false]
      exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
    · simp only [f, if_true]; exact ⟨by linarith, by linarith⟩
  have key := @hsol Bool ⊤ μ hμ f measurable_from_top hf01 (1 - c) ha hfa
  -- level-set values
  have hμf : ∀ t : ℝ, μ {x | t ≤ f x} = if t ≤ c then (if t ≤ 0 then 1 else b) else 0 := by
    intro t; simp [μ, f]
  have hμfa : ∀ t : ℝ, μ {x | t ≤ f x + (1 - c)} =
      if t ≤ 1 then (if t ≤ 1 - c then 1 else b) else 0 := by
    intro t
    have e : c + (1 - c) = 1 := by ring
    simp only [μ, f, Set.mem_ofPred_eq, if_true, Bool.false_eq_true, if_false, e, zero_add]
  have h1mem : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0mem : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- `I(μ, f) = S(c, b)`
  have hI : semicopulaIntegral S μ f = S c b := by
    unfold semicopulaIntegral
    have hle : ∀ t : Icc (0:ℝ) 1, S t (μ {x | (t:ℝ) ≤ f x}) ≤ S c b := by
      intro t
      obtain ⟨ht0, ht1⟩ := t.2
      rw [hμf]
      split_ifs with h1 h2
      · have : (t:ℝ) = 0 := le_antisymm h2 ht0
        rw [hS.one_right _ t.2, this]
        exact (hS.mem c hc b hb).1
      · exact hS.mono_left _ t.2 c hc b hb h1
      · replace h1 := not_le.mp h1
        have h := hS.le_min _ t.2 0 h0mem
        have : min (t:ℝ) 0 = 0 := min_eq_right ht0
        linarith [(hS.mem c hc b hb).1]
    apply le_antisymm (ciSup_le hle)
    refine le_ciSup_of_le (bddAbove_of_le hle) ⟨c, hc⟩ ?_
    show S c b ≤ S c (μ {x | c ≤ f x})
    rw [hμf]
    split_ifs with h1 h2
    · exact hS.mono_right c hc b hb 1 h1mem hb.2
    · exact le_rfl
    · exact absurd le_rfl h1
  -- `I(μ, f + (1 - c)) = max (1 - c) b`
  have hIa : semicopulaIntegral S μ (fun x => f x + (1 - c)) = max (1 - c) b := by
    unfold semicopulaIntegral
    have hle : ∀ t : Icc (0:ℝ) 1,
        S t (μ {x | (t:ℝ) ≤ f x + (1 - c)}) ≤ max (1 - c) b := by
      intro t
      obtain ⟨ht0, ht1⟩ := t.2
      rw [hμfa, if_pos ht1]
      split_ifs with h2
      · rw [hS.one_right _ t.2]; exact le_trans h2 (le_max_left _ _)
      · have h := hS.le_min _ t.2 b hb
        exact le_trans h (le_trans (min_le_right _ _) (le_max_right _ _))
    have hbdd := bddAbove_of_le hle
    apply le_antisymm (ciSup_le hle)
    apply max_le
    · refine le_ciSup_of_le hbdd ⟨1 - c, ha⟩ ?_
      show 1 - c ≤ S (1 - c) (μ {x | 1 - c ≤ f x + (1 - c)})
      rw [hμfa, if_pos ha.2, if_pos le_rfl, hS.one_right _ ha]
    · refine le_ciSup_of_le hbdd ⟨1, h1mem⟩ ?_
      show b ≤ S 1 (μ {x | (1:ℝ) ≤ f x + (1 - c)})
      rw [hμfa, if_pos le_rfl]
      split_ifs with h1
      · rw [hS.one_right _ h1mem]; exact hb.2
      · rw [hS.one_left _ hb]
  rw [hIa, hI] at key
  unfold lukasiewicz
  rcases le_total b (1 - c) with hbc | hbc
  · rw [max_eq_left hbc] at key
    rw [max_eq_right (by linarith)]
    linarith
  · rw [max_eq_right hbc] at key
    rw [max_eq_left (by linarith)]
    linarith

/-! ### The characterization -/

lemma integral_congr {S T : ℝ → ℝ → ℝ}
    (hST : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, S x y = T x y)
    {X : Type*} [MeasurableSpace X] {μ : Set X → ℝ} (hμ : IsCapacity μ) {g : X → ℝ}
    (hg : Measurable g) : semicopulaIntegral S μ g = semicopulaIntegral T μ g := by
  unfold semicopulaIntegral
  congr 1
  funext t
  exact hST _ t.2 _ (hμ.mem_Icc (measurableSet_le measurable_const hg))

/-- **Main theorem.** A semicopula solves Hutník's Problem 9.2 if and only if it is
the Łukasiewicz t-norm (on `[0,1]²`). -/
theorem hutnik_characterization (S : ℝ → ℝ → ℝ) (hS : IsSemicopula S) :
    SolvesHutnik S ↔ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, S x y = lukasiewicz x y := by
  constructor
  · exact solves_imp_eq_lukasiewicz hS
  · intro hST X _ μ hμ f hf hf01 a ha hfa
    rw [integral_congr hST hμ (hf.add_const a), integral_congr hST hμ hf]
    exact lukasiewicz_solves X μ hμ f hf hf01 a ha hfa

/-- **Answer to Problem 9.2.** The class of semicopulas solving Hutník's problem is
exactly `{S_L}`: `S_L` is a semicopula, it solves the problem, and every solving
semicopula equals `S_L` on `[0,1]²`. -/
theorem hutnik_problem_solution :
    IsSemicopula lukasiewicz ∧ SolvesHutnik lukasiewicz ∧
      ∀ S : ℝ → ℝ → ℝ, IsSemicopula S → SolvesHutnik S →
        ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, S x y = lukasiewicz x y :=
  ⟨lukasiewicz_isSemicopula, lukasiewicz_solves,
    fun _ hS hsol => solves_imp_eq_lukasiewicz hS hsol⟩

end Hutnik

#print axioms Hutnik.hutnik_characterization
#print axioms Hutnik.hutnik_problem_solution
#print axioms Hutnik.lukasiewicz_translation
