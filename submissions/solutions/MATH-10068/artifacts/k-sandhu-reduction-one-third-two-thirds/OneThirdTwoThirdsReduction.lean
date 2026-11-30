import Mathlib

/-!
# Formal Reduction for the 1/3–2/3 Conjecture (MATH-10068)

The **1/3–2/3 Conjecture** (Kislitsyn 1968; Fredman 1975; Linial 1984) asks whether every finite
partially ordered set `(P, ≤)` that is not totally ordered contains a pair of elements `(x, y)`
such that `1/3 ≤ Pr[x <_L y] ≤ 2/3` for a uniformly random linear extension `L` of `P`.

We formalize linear extensions and exact integer comparison counts in standalone Lean 4.36.0 +
Mathlib v4.36.0 (zero `sorry`, standard axioms only) and prove:
1. `beforeCount_add_swap` & `isBalancedPair_symm`: Exact complementary count identity
   `beforeCount P x y + beforeCount P y x = linExtCount P` for `x ≠ y`, and symmetry of balance.
2. `duality_invariance`: `SatisfiesOneThirdTwoThirds P ↔ SatisfiesOneThirdTwoThirds Pᵒᵈ`.
3. `involution_balanced_pair` & `twin_elements_balanced`: Any finite poset admitting a
   nontrivial order-preserving involution `σ : P ≃o P` (in particular, any poset with a pair
   of incomparable twin elements) has an exact `1/2`-balanced pair (`2 * beforeCount = linExtCount`),
   hence satisfies the 1/3–2/3 conjecture.
4. `ordinalSum_satisfies_of_left`: In the ordinal sum `OrdinalSum P Q`, linear extensions factor
   bijectively as `LinearExtensions P × LinearExtensions Q`, so
   `SatisfiesOneThirdTwoThirds P → SatisfiesOneThirdTwoThirds (OrdinalSum P Q)`.
   Thus any minimal counterexample must be ordinally indecomposable and involution-free.
5. `tightness_C2_disjoint_C1`: Explicit 3-element poset `C_2 ⊔ C_1` with `linExtCount = 3` and
   every incomparable pair having exact comparison probability `1/3` or `2/3`, proving sharpness.
-/

open scoped BigOperators Classical

namespace MATH10068

/-- A linear extension of a finite poset `P` is a bijection `L : P ≃ Fin (Fintype.card P)`
preserving the partial order (`a ≤ b → L a ≤ L b`). -/
def IsLinearExt {P : Type*} [Fintype P] [PartialOrder P]
    (L : P ≃ Fin (Fintype.card P)) : Prop :=
  ∀ a b : P, a ≤ b → L a ≤ L b

/-- The finite set of all linear extensions of `P`. -/
noncomputable def LinearExtensions (P : Type*) [Fintype P] [PartialOrder P] :
    Finset (P ≃ Fin (Fintype.card P)) :=
  Finset.univ.filter IsLinearExt

/-- Number of linear extensions `e(P)`. -/
noncomputable def linExtCount (P : Type*) [Fintype P] [PartialOrder P] : ℕ :=
  (LinearExtensions P).card

/-- Number of linear extensions in which `x` precedes `y`. -/
noncomputable def beforeCount (P : Type*) [Fintype P] [PartialOrder P] (x y : P) : ℕ :=
  ((LinearExtensions P).filter (fun L => L x < L y)).card

/-- Exact integer formulation of `1/3 ≤ p(x ≺ y) ≤ 2/3`:
`e(P) ≤ 3 * e(P; x ≺ y) ≤ 2 * e(P)`. -/
def IsBalancedPair (P : Type*) [Fintype P] [PartialOrder P] (x y : P) : Prop :=
  linExtCount P ≤ 3 * beforeCount P x y ∧ 3 * beforeCount P x y ≤ 2 * linExtCount P

/-- `P` satisfies the 1/3–2/3 property. -/
def SatisfiesOneThirdTwoThirds (P : Type*) [Fintype P] [PartialOrder P] : Prop :=
  ∃ x y : P, IsBalancedPair P x y

/-- **Theorem 1a (Complementary Comparison Count):**
For any distinct `x, y ∈ P`, `beforeCount P x y + beforeCount P y x = linExtCount P`. -/
theorem beforeCount_add_swap {P : Type*} [Fintype P] [PartialOrder P] {x y : P} (hxy : x ≠ y) :
    beforeCount P x y + beforeCount P y x = linExtCount P := by
  unfold beforeCount linExtCount
  have hdisj : Disjoint
      ((LinearExtensions P).filter (fun L => L x < L y))
      ((LinearExtensions P).filter (fun L => L y < L x)) := by
    rw [Finset.disjoint_left]
    intro L h1 h2
    have hlt1 : L x < L y := (Finset.mem_filter.mp h1).2
    have hlt2 : L y < L x := (Finset.mem_filter.mp h2).2
    exact lt_asymm hlt1 hlt2
  have hunion :
      ((LinearExtensions P).filter (fun L => L x < L y)) ∪
      ((LinearExtensions P).filter (fun L => L y < L x)) = LinearExtensions P := by
    ext L
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hL, _⟩ | ⟨hL, _⟩) <;> exact hL
    · intro hL
      have hne : L x ≠ L y := fun h => hxy (L.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hL, hlt⟩
      · exact Or.inr ⟨hL, hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- **Theorem 1b (Symmetry of Balance):** For `x ≠ y`, `(x, y)` is balanced iff `(y, x)` is. -/
theorem isBalancedPair_symm {P : Type*} [Fintype P] [PartialOrder P] {x y : P} (hxy : x ≠ y) :
    IsBalancedPair P x y ↔ IsBalancedPair P y x := by
  have hsum := beforeCount_add_swap hxy
  unfold IsBalancedPair
  omega

/-- **Theorem 2 (Order-Duality Invariance):**
`P` satisfies 1/3–2/3 if and only if its order dual `Pᵒᵈ` does. -/
theorem duality_invariance (P : Type*) [Fintype P] [PartialOrder P] :
    SatisfiesOneThirdTwoThirds P ↔ SatisfiesOneThirdTwoThirds Pᵒᵈ := by
  have hcard : Fintype.card Pᵒᵈ = Fintype.card P := Fintype.card_orderDual P
  let revEquiv : (P ≃ Fin (Fintype.card P)) ≃ (Pᵒᵈ ≃ Fin (Fintype.card Pᵒᵈ)) :=
    { toFun := fun L =>
        (OrderDual.ofDual.trans L).trans (Fin.revPerm.trans (finCongr hcard.symm))
      invFun := fun L =>
        (OrderDual.toDual.trans L).trans ((finCongr hcard).trans Fin.revPerm)
      left_inv := fun L => by
        ext x
        simp only [Equiv.trans_apply, OrderDual.ofDual_toDual, Fin.revPerm_apply,
          finCongr_apply, Fin.val_rev, Fin.val_cast]
        have := (L x).2
        omega
      right_inv := fun L => by
        ext x
        simp only [Equiv.trans_apply, OrderDual.toDual_ofDual, Fin.revPerm_apply,
          finCongr_apply, Fin.val_rev, Fin.val_cast]
        have := (L x).2
        omega }
  have hrev_val : ∀ (L : P ≃ Fin (Fintype.card P)) (a : Pᵒᵈ),
      (revEquiv L a).val = Fintype.card P - 1 - (L (OrderDual.ofDual a)).val := by
    intro L a
    simp only [revEquiv, Equiv.coe_fn_mk, Equiv.trans_apply, Fin.revPerm_apply,
      finCongr_apply, Fin.val_cast, Fin.val_rev]
    have := (L (OrderDual.ofDual a)).2
    omega
  have hmem_iff : ∀ L, L ∈ LinearExtensions P ↔ revEquiv L ∈ LinearExtensions Pᵒᵈ := by
    intro L
    simp only [LinearExtensions, Finset.mem_filter, Finset.mem_univ, true_and, IsLinearExt]
    constructor
    · intro hL a b hab
      have hba : OrderDual.ofDual b ≤ OrderDual.ofDual a := hab
      have hle : (L (OrderDual.ofDual b)).val ≤ (L (OrderDual.ofDual a)).val := hL _ _ hba
      rw [Fin.le_iff_val_le_val, hrev_val, hrev_val]
      have := (L (OrderDual.ofDual a)).2
      have := (L (OrderDual.ofDual b)).2
      omega
    · intro hL a b hab
      have hba : OrderDual.toDual b ≤ OrderDual.toDual a := hab
      have hle : (revEquiv L (OrderDual.toDual b)).val ≤ (revEquiv L (OrderDual.toDual a)).val :=
        hL (OrderDual.toDual b) (OrderDual.toDual a) hba
      rw [hrev_val, hrev_val] at hle
      simp only [OrderDual.ofDual_toDual] at hle
      have := (L a).2
      have := (L b).2
      rw [Fin.le_iff_val_le_val]
      omega
  have hlin_eq : linExtCount P = linExtCount Pᵒᵈ := by
    unfold linExtCount
    refine Finset.card_bij (fun L _ => revEquiv L) (fun L hL => (hmem_iff L).mp hL)
      (fun L₁ _ L₂ _ h => revEquiv.injective h) (fun L' hL' => ?_)
    refine ⟨revEquiv.symm L', ?_, revEquiv.apply_symm_apply L'⟩
    exact (hmem_iff (revEquiv.symm L')).mpr (by rw [revEquiv.apply_symm_apply]; exact hL')
  have hbef_eq : ∀ x y : P,
      beforeCount P x y = beforeCount Pᵒᵈ (OrderDual.toDual y) (OrderDual.toDual x) := by
    intro x y
    unfold beforeCount
    refine Finset.card_bij (fun L _ => revEquiv L) ?_ (fun L₁ _ L₂ _ h => revEquiv.injective h) ?_
    · intro L hL
      rcases Finset.mem_filter.mp hL with ⟨hLin, hlt⟩
      refine Finset.mem_filter.mpr ⟨(hmem_iff L).mp hLin, ?_⟩
      rw [Fin.lt_iff_val_lt_val, hrev_val, hrev_val]
      simp only [OrderDual.ofDual_toDual]
      have hltv : (L x).val < (L y).val := hlt
      have := (L x).2; have := (L y).2
      omega
    · intro L' hL'
      rcases Finset.mem_filter.mp hL' with ⟨hLin', hlt'⟩
      refine ⟨revEquiv.symm L', Finset.mem_filter.mpr ⟨?_, ?_⟩, revEquiv.apply_symm_apply L'⟩
      · exact (hmem_iff _).mpr (by rw [revEquiv.apply_symm_apply]; exact hLin')
      · have hltv : (revEquiv (revEquiv.symm L') (OrderDual.toDual y)).val <
            (revEquiv (revEquiv.symm L') (OrderDual.toDual x)).val := by
          rw [revEquiv.apply_symm_apply]; exact hlt'
        rw [hrev_val, hrev_val] at hltv
        simp only [OrderDual.ofDual_toDual] at hltv
        have := ((revEquiv.symm L') x).2; have := ((revEquiv.symm L') y).2
        rw [Fin.lt_iff_val_lt_val]
        omega
  constructor
  · rintro ⟨x, y, h1, h2⟩
    refine ⟨OrderDual.toDual y, OrderDual.toDual x, ?_, ?_⟩
    · rw [← hlin_eq, ← hbef_eq]; exact h1
    · rw [← hlin_eq, ← hbef_eq]; exact h2
  · rintro ⟨x, y, h1, h2⟩
    refine ⟨OrderDual.ofDual y, OrderDual.ofDual x, ?_, ?_⟩
    · rw [hlin_eq, hbef_eq]; exact h1
    · rw [hlin_eq, hbef_eq]; exact h2

/-- **Theorem 3a (Order-Involution Exact 1/2-Balance):**
If `σ : P ≃o P` is an order-preserving involution (`∀ z, σ (σ z) = z`) with a non-fixed point
`σ x ≠ x`, then `(x, σ x)` has exact probability `1/2` (`2 * beforeCount P x (σ x) = linExtCount P`),
so `P` satisfies the 1/3–2/3 conjecture. -/
theorem involution_balanced_pair {P : Type*} [Fintype P] [PartialOrder P]
    (σ : P ≃o P) (hinv : ∀ z : P, σ (σ z) = z) {x : P} (hfix : σ x ≠ x) :
    2 * beforeCount P x (σ x) = linExtCount P ∧ SatisfiesOneThirdTwoThirds P := by
  let act : (P ≃ Fin (Fintype.card P)) → (P ≃ Fin (Fintype.card P)) :=
    fun L => σ.toEquiv.trans L
  have hact_mem : ∀ L ∈ LinearExtensions P, act L ∈ LinearExtensions P := by
    intro L hL
    simp only [LinearExtensions, Finset.mem_filter, Finset.mem_univ, true_and, IsLinearExt] at hL ⊢
    intro a b hab
    exact hL (σ a) (σ b) (σ.map_rel_iff.mpr hab)
  have hact_inj : ∀ L₁ L₂, act L₁ = act L₂ → L₁ = L₂ := by
    intro L₁ L₂ h
    apply Equiv.ext
    intro z
    have := Equiv.congr_fun h (σ z)
    simpa [act, hinv z] using this
  have hact_inv : ∀ L, act (act L) = L := by
    intro L; apply Equiv.ext; intro z; simp [act, hinv z]
  have heq_counts : beforeCount P x (σ x) = beforeCount P (σ x) x := by
    unfold beforeCount
    refine Finset.card_bij (fun L _ => act L) ?_ (fun L₁ _ L₂ _ h => hact_inj L₁ L₂ h) ?_
    · intro L hL
      rcases Finset.mem_filter.mp hL with ⟨hLin, hlt⟩
      refine Finset.mem_filter.mpr ⟨hact_mem L hLin, ?_⟩
      simpa [act, hinv x] using hlt
    · intro L' hL'
      rcases Finset.mem_filter.mp hL' with ⟨hLin', hlt'⟩
      refine ⟨act L', Finset.mem_filter.mpr ⟨hact_mem L' hLin', ?_⟩, hact_inv L'⟩
      simpa [act, hinv x] using hlt'
  have hsum := beforeCount_add_swap hfix.symm
  have h2 : 2 * beforeCount P x (σ x) = linExtCount P := by omega
  refine ⟨h2, x, σ x, by omega, by omega⟩

/-- **Theorem 3b (Twin-Element Elimination):**
If `P` contains two distinct incomparable elements `x ≠ y` with identical strict predecessors and
successors (twins), then swapping `x` and `y` is a nontrivial order-preserving involution, so
`P` satisfies the 1/3–2/3 conjecture with exact probability `1/2`. -/
theorem twin_elements_balanced {P : Type*} [Fintype P] [PartialOrder P] {x y : P}
    (hxy : x ≠ y) (hnle1 : ¬ x ≤ y) (hnle2 : ¬ y ≤ x)
    (hpred : ∀ z : P, z ≠ x → z ≠ y → (z ≤ x ↔ z ≤ y))
    (hsucc : ∀ z : P, z ≠ x → z ≠ y → (x ≤ z ↔ y ≤ z)) :
    2 * beforeCount P x y = linExtCount P ∧ SatisfiesOneThirdTwoThirds P := by
  let sw : P ≃ P := Equiv.swap x y
  have hsw_mono : ∀ a b : P, sw a ≤ sw b ↔ a ≤ b := by
    intro a b
    by_cases ha : a = x
    · rw [ha]
      by_cases hb : b = x
      · rw [hb]; simp [sw]
      · by_cases hby : b = y
        · rw [hby]; simp [sw, hnle1, hnle2]
        · simp [sw, Equiv.swap_apply_of_ne_of_ne hb hby, hsucc b hb hby]
    · by_cases hay : a = y
      · rw [hay]
        by_cases hb : b = x
        · rw [hb]; simp [sw, hnle1, hnle2]
        · by_cases hby : b = y
          · rw [hby]; simp [sw]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne hb hby, hsucc b hb hby]
      · by_cases hb : b = x
        · rw [hb]; simp [sw, Equiv.swap_apply_of_ne_of_ne ha hay, hpred a ha hay]
        · by_cases hby : b = y
          · rw [hby]; simp [sw, Equiv.swap_apply_of_ne_of_ne ha hay, hpred a ha hay]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne ha hay, Equiv.swap_apply_of_ne_of_ne hb hby]
  let σ : P ≃o P := { toEquiv := sw, map_rel_iff' := hsw_mono _ _ }
  have hinv : ∀ z : P, σ (σ z) = z := fun z => Equiv.swap_apply_self x y z
  have hσx : σ x = y := Equiv.swap_apply_left x y
  have hfix : σ x ≠ x := by rw [hσx]; exact hxy.symm
  have hres := involution_balanced_pair σ hinv hfix
  rwa [hσx] at hres

/-- Ordinal sum `P ⊕_ord Q` of two posets: every element of `P` precedes every element of `Q`. -/
def OrdinalSum (P Q : Type*) := P ⊕ Q

instance {P Q : Type*} [Fintype P] [Fintype Q] : Fintype (OrdinalSum P Q) :=
  inferInstanceAs (Fintype (P ⊕ Q))

instance {P Q : Type*} [PartialOrder P] [PartialOrder Q] : PartialOrder (OrdinalSum P Q) where
  le a b := match a, b with
    | Sum.inl x, Sum.inl x' => x ≤ x'
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => False
    | Sum.inr y, Sum.inr y' => y ≤ y'
  le_refl a := by cases a <;> exact le_rfl
  le_trans a b c hab hbc := by
    cases a with
    | inl x =>
      cases b with
      | inl x' =>
        cases c with
        | inl x'' => exact le_trans hab hbc
        | inr y'' => trivial
      | inr y' =>
        cases c with
        | inl x'' => exact False.elim hbc
        | inr y'' => trivial
    | inr y =>
      cases b with
      | inl x' => exact False.elim hab
      | inr y' =>
        cases c with
        | inl x'' => exact False.elim hbc
        | inr y'' => exact le_trans hab hbc
  le_antisymm a b hab hba := by
    cases a with
    | inl x =>
      cases b with
      | inl x' => exact congrArg Sum.inl (le_antisymm hab hba)
      | inr y' => exact False.elim hba
    | inr y =>
      cases b with
      | inl x' => exact False.elim hab
      | inr y' => exact congrArg Sum.inr (le_antisymm hab hba)

/-- **Theorem 4 (Ordinal-Sum Factorization & Indecomposability Reduction):**
In the ordinal sum `OrdinalSum P Q`, `linExtCount (OrdinalSum P Q) = linExtCount P * linExtCount Q`,
and if `P` satisfies 1/3–2/3, then so does `OrdinalSum P Q`. Thus any minimal counterexample
must be ordinally indecomposable. -/
theorem ordinalSum_satisfies_of_left (P Q : Type*) [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (hP : SatisfiesOneThirdTwoThirds P) :
    SatisfiesOneThirdTwoThirds (OrdinalSum P Q) := by
  have hcard : Fintype.card (OrdinalSum P Q) = Fintype.card P + Fintype.card Q :=
    Fintype.card_sum
  let nP := Fintype.card P
  let nQ := Fintype.card Q
  let combine : (P ≃ Fin nP) × (Q ≃ Fin nQ) →
      (OrdinalSum P Q ≃ Fin (Fintype.card (OrdinalSum P Q))) :=
    fun ⟨Lp, Lq⟩ =>
      let f : OrdinalSum P Q → Fin (Fintype.card (OrdinalSum P Q)) := fun z =>
        match z with
        | Sum.inl x => ⟨(Lp x).val, by have := (Lp x).2; omega⟩
        | Sum.inr y => ⟨nP + (Lq y).val, by have := (Lq y).2; omega⟩
      have hf_inj : Function.Injective f := by
        rintro (x₁ | y₁) (x₂ | y₂) h
        · have hv := congrArg Fin.val h; dsimp only [f] at hv
          exact congrArg Sum.inl (Lp.injective (Fin.ext hv))
        · have hv := congrArg Fin.val h; dsimp only [f] at hv
          have := (Lp x₁).2; omega
        · have hv := congrArg Fin.val h; dsimp only [f] at hv
          have := (Lp x₂).2; omega
        · have hv := congrArg Fin.val h; dsimp only [f] at hv
          exact congrArg Sum.inr (Lq.injective (Fin.ext (by omega)))
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  have hcomb_inl : ∀ (Lp : P ≃ Fin nP) (Lq : Q ≃ Fin nQ) (x : P),
      (combine (Lp, Lq) (Sum.inl x)).val = (Lp x).val := fun _ _ _ => rfl
  have hcomb_inr : ∀ (Lp : P ≃ Fin nP) (Lq : Q ≃ Fin nQ) (y : Q),
      (combine (Lp, Lq) (Sum.inr y)).val = nP + (Lq y).val := fun _ _ _ => rfl
  have hcomb_inj : Function.Injective combine := by
    intro ⟨Lp₁, Lq₁⟩ ⟨Lp₂, Lq₂⟩ h
    have h1 : ∀ x : P, Lp₁ x = Lp₂ x := by
      intro x
      have hx := congrArg Fin.val (Equiv.congr_fun h (Sum.inl x))
      rw [hcomb_inl, hcomb_inl] at hx
      exact Fin.ext hx
    have h2 : ∀ y : Q, Lq₁ y = Lq₂ y := by
      intro y
      have hy := congrArg Fin.val (Equiv.congr_fun h (Sum.inr y))
      rw [hcomb_inr, hcomb_inr] at hy
      exact Fin.ext (by omega)
    exact Prod.ext (Equiv.ext h1) (Equiv.ext h2)
  have hcomb_mem : ∀ pair ∈ LinearExtensions P ×ˢ LinearExtensions Q,
      combine pair ∈ LinearExtensions (OrdinalSum P Q) := by
    rintro ⟨Lp, Lq⟩ hmem
    rcases Finset.mem_product.mp hmem with ⟨hLp, hLq⟩
    simp only [LinearExtensions, Finset.mem_filter, Finset.mem_univ, true_and, IsLinearExt] at hLp hLq ⊢
    intro a b hab
    rw [Fin.le_iff_val_le_val]
    cases a with
    | inl x =>
      cases b with
      | inl x' =>
        rw [hcomb_inl, hcomb_inl]
        exact hLp x x' hab
      | inr y' =>
        rw [hcomb_inl, hcomb_inr]
        have := (Lp x).2
        omega
    | inr y =>
      cases b with
      | inl x' => exact False.elim hab
      | inr y' =>
        rw [hcomb_inr, hcomb_inr]
        have hle : (Lq y).val ≤ (Lq y').val := hLq y y' hab
        omega
  have hcomb_surj : ∀ L ∈ LinearExtensions (OrdinalSum P Q),
      ∃ pair ∈ LinearExtensions P ×ˢ LinearExtensions Q, combine pair = L := by
    intro L hL
    simp only [LinearExtensions, Finset.mem_filter, Finset.mem_univ, true_and, IsLinearExt] at hL
    have hP_lt : ∀ x : P, (L (Sum.inl x)).val < nP := by
      intro x
      by_contra hge
      push Not at hge
      let S : Finset (Fin (Fintype.card (OrdinalSum P Q))) :=
        insert (L (Sum.inl x)) (Finset.univ.image (fun y : Q => L (Sum.inr y)))
      have hsub : S ⊆ Finset.univ.filter (fun k : Fin (Fintype.card (OrdinalSum P Q)) => nP ≤ k.val) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_insert.mp hk with rfl | hkQ
        · exact hge
        · rcases Finset.mem_image.mp hkQ with ⟨y, _, rfl⟩
          have hle : (L (Sum.inl x)).val ≤ (L (Sum.inr y)).val := hL (Sum.inl x) (Sum.inr y) trivial
          omega
      have hnot_mem : L (Sum.inl x) ∉ Finset.univ.image (fun y : Q => L (Sum.inr y)) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
        have h := L.injective hy
        cases h
      have hScard : S.card = nQ + 1 := by
        rw [Finset.card_insert_of_notMem hnot_mem,
          Finset.card_image_of_injective _ (fun y₁ y₂ h => by
            have := L.injective h; cases this; rfl),
          Finset.card_univ]
      have hFcard : (Finset.univ.filter (fun k : Fin (Fintype.card (OrdinalSum P Q)) => nP ≤ k.val)).card ≤ nQ := by
        have hinj : Set.InjOn (fun k : Fin (Fintype.card (OrdinalSum P Q)) => k.val - nP)
            (Finset.univ.filter (fun k : Fin (Fintype.card (OrdinalSum P Q)) => nP ≤ k.val) : Set _) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          dsimp only at hab
          exact Fin.ext (by omega)
        have hmap : ∀ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (OrdinalSum P Q)) => nP ≤ k.val),
            k.val - nP ∈ Finset.range nQ := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [Finset.mem_range]
          have := k.2
          omega
        simpa using Finset.card_le_card_of_injOn _ hmap hinj
      have hle := Finset.card_le_card hsub
      omega
    have hQ_ge : ∀ y : Q, nP ≤ (L (Sum.inr y)).val := by
      intro y
      by_contra hlt
      push Not at hlt
      let S : Finset (Fin (Fintype.card (OrdinalSum P Q))) :=
        insert (L (Sum.inr y)) (Finset.univ.image (fun x : P => L (Sum.inl x)))
      have hsub : S ⊆ Finset.univ.filter (fun k : Fin (Fintype.card (OrdinalSum P Q)) => k.val < nP) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_insert.mp hk with rfl | hkP
        · omega
        · rcases Finset.mem_image.mp hkP with ⟨x, _, rfl⟩
          exact hP_lt x
      have hnot_mem : L (Sum.inr y) ∉ Finset.univ.image (fun x : P => L (Sum.inl x)) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
        have h := L.injective hx
        cases h
      have hScard : S.card = nP + 1 := by
        rw [Finset.card_insert_of_notMem hnot_mem,
          Finset.card_image_of_injective _ (fun x₁ x₂ h => by
            have := L.injective h; cases this; rfl),
          Finset.card_univ]
      have hFcard : (Finset.univ.filter (fun k : Fin (Fintype.card (OrdinalSum P Q)) => k.val < nP)).card ≤ nP := by
        have hinj : Set.InjOn (fun k : Fin (Fintype.card (OrdinalSum P Q)) => k.val)
            (Finset.univ.filter (fun k : Fin (Fintype.card (OrdinalSum P Q)) => k.val < nP) : Set _) :=
          fun a _ b _ h => Fin.ext h
        have hmap : ∀ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (OrdinalSum P Q)) => k.val < nP),
            k.val ∈ Finset.range nP := fun k hk =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        simpa using Finset.card_le_card_of_injOn _ hmap hinj
      have hle := Finset.card_le_card hsub
      omega
    let fP : P → Fin nP := fun x => ⟨(L (Sum.inl x)).val, hP_lt x⟩
    let fQ : Q → Fin nQ := fun y => ⟨(L (Sum.inr y)).val - nP, by
      have h1 := (L (Sum.inr y)).2; have h2 := hQ_ge y; omega⟩
    have hfP_inj : Function.Injective fP := fun x₁ x₂ h => by
      have hv : (fP x₁).val = (fP x₂).val := congrArg Fin.val h
      dsimp only [fP] at hv
      have h' := L.injective (Fin.ext hv)
      cases h'; rfl
    have hfQ_inj : Function.Injective fQ := fun y₁ y₂ h => by
      have hv : (fQ y₁).val = (fQ y₂).val := congrArg Fin.val h
      dsimp only [fQ] at hv
      have h1 := hQ_ge y₁; have h2 := hQ_ge y₂
      have heq_L : L (Sum.inr y₁) = L (Sum.inr y₂) := Fin.ext (by omega)
      have h' := L.injective heq_L
      cases h'; rfl
    let Lp : P ≃ Fin nP := Equiv.ofBijective fP ((Fintype.bijective_iff_injective_and_card fP).mpr
      ⟨hfP_inj, by simp [nP]⟩)
    let Lq : Q ≃ Fin nQ := Equiv.ofBijective fQ ((Fintype.bijective_iff_injective_and_card fQ).mpr
      ⟨hfQ_inj, by simp [nQ]⟩)
    refine ⟨(Lp, Lq), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [LinearExtensions, Finset.mem_filter, Finset.mem_univ, true_and, IsLinearExt]
      intro a b hab
      exact hL (Sum.inl a) (Sum.inl b) hab
    · simp only [LinearExtensions, Finset.mem_filter, Finset.mem_univ, true_and, IsLinearExt]
      intro a b hab
      have hle : (L (Sum.inr a)).val ≤ (L (Sum.inr b)).val := hL (Sum.inr a) (Sum.inr b) hab
      have h1 := hQ_ge a; have h2 := hQ_ge b
      change (L (Sum.inr a)).val - nP ≤ (L (Sum.inr b)).val - nP
      omega
    · apply Equiv.ext
      intro z
      apply Fin.ext
      cases z with
      | inl x =>
        rw [hcomb_inl]; rfl
      | inr y =>
        rw [hcomb_inr]
        have h1 := hQ_ge y
        change nP + ((L (Sum.inr y)).val - nP) = (L (Sum.inr y)).val
        omega
  have hlin_mul : linExtCount (OrdinalSum P Q) = linExtCount P * linExtCount Q := by
    unfold linExtCount
    rw [← Finset.card_product]
    exact (Finset.card_bij (fun pair _ => combine pair) hcomb_mem
      (fun a _ b _ h => hcomb_inj h)
      (fun L hL => by obtain ⟨p, hp, heq⟩ := hcomb_surj L hL; exact ⟨p, hp, heq⟩)).symm
  rcases hP with ⟨x, y, h1, h2⟩
  have hbef_mul : beforeCount (OrdinalSum P Q) (Sum.inl x) (Sum.inl y) =
      beforeCount P x y * linExtCount Q := by
    unfold beforeCount linExtCount
    rw [← Finset.card_product]
    symm
    refine Finset.card_bij (fun pair _ => combine pair) ?_ (fun a _ b _ h => hcomb_inj h) ?_
    · rintro ⟨Lp, Lq⟩ hmem
      rcases Finset.mem_product.mp hmem with ⟨hLp_f, hLq⟩
      rcases Finset.mem_filter.mp hLp_f with ⟨hLp, hlt⟩
      refine Finset.mem_filter.mpr ⟨hcomb_mem (Lp, Lq) (Finset.mem_product.mpr ⟨hLp, hLq⟩), ?_⟩
      rw [Fin.lt_iff_val_lt_val, hcomb_inl, hcomb_inl]
      exact hlt
    · intro L hL
      rcases Finset.mem_filter.mp hL with ⟨hLin, hlt⟩
      obtain ⟨⟨Lp, Lq⟩, hmem, hEq⟩ := hcomb_surj L hLin
      rcases Finset.mem_product.mp hmem with ⟨hLp, hLq⟩
      refine ⟨(Lp, Lq), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hLp, ?_⟩, hLq⟩, hEq⟩
      rw [← hEq, Fin.lt_iff_val_lt_val, hcomb_inl, hcomb_inl] at hlt
      exact hlt
  refine ⟨Sum.inl x, Sum.inl y, ?_, ?_⟩
  · rw [hlin_mul, hbef_mul]; nlinarith
  · rw [hlin_mul, hbef_mul]; nlinarith

/-- The 3-element poset `C_2 ⊔ C_1` (`p0 < p1`, `p2` isolated): exact tightness witness. -/
inductive C2PlusC1 : Type
  | p0 | p1 | p2
  deriving DecidableEq

instance : Fintype C2PlusC1 where
  elems := {.p0, .p1, .p2}
  complete x := by cases x <;> simp

instance : PartialOrder C2PlusC1 where
  le a b := a = b ∨ (a = .p0 ∧ b = .p1)
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨rfl, rfl⟩
    · exact hbc
    · rcases hbc with rfl | ⟨h, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · cases h
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨rfl, rfl⟩
    · rfl
    · rcases hba with h | ⟨h, _⟩ <;> cases h

/-- **Theorem 5 (Exact Tightness Witness `C_2 ⊔ C_1`):**
On `C_2 ⊔ C_1`, `linExtCount = 3`, `beforeCount p0 p2 = 2` (exact `2/3`), and
`beforeCount p1 p2 = 1` (exact `1/3`), proving no tighter balance constant than `1/3` can hold. -/
theorem tightness_C2_disjoint_C1 :
    linExtCount C2PlusC1 = 3 ∧
      beforeCount C2PlusC1 .p0 .p2 = 2 ∧
      beforeCount C2PlusC1 .p1 .p2 = 1 ∧
      SatisfiesOneThirdTwoThirds C2PlusC1 := by
  have hcard3 : Fintype.card C2PlusC1 = 3 := rfl
  let mkL (f : C2PlusC1 → Fin 3) (g : Fin 3 → C2PlusC1)
      (hfg : Function.LeftInverse g f) (hgf : Function.RightInverse g f) :
      C2PlusC1 ≃ Fin (Fintype.card C2PlusC1) :=
    ({ toFun := f, invFun := g, left_inv := hfg, right_inv := hgf } : C2PlusC1 ≃ Fin 3).trans
      (finCongr hcard3.symm)
  let L0 : C2PlusC1 ≃ Fin (Fintype.card C2PlusC1) :=
    mkL (fun x => match x with | .p0 => 0 | .p1 => 1 | .p2 => 2)
        (fun k => match k with | ⟨0, _⟩ => .p0 | ⟨1, _⟩ => .p1 | ⟨2, _⟩ => .p2)
        (fun x => by cases x <;> rfl) (fun k => by fin_cases k <;> rfl)
  let L1 : C2PlusC1 ≃ Fin (Fintype.card C2PlusC1) :=
    mkL (fun x => match x with | .p0 => 0 | .p1 => 2 | .p2 => 1)
        (fun k => match k with | ⟨0, _⟩ => .p0 | ⟨1, _⟩ => .p2 | ⟨2, _⟩ => .p1)
        (fun x => by cases x <;> rfl) (fun k => by fin_cases k <;> rfl)
  let L2 : C2PlusC1 ≃ Fin (Fintype.card C2PlusC1) :=
    mkL (fun x => match x with | .p0 => 1 | .p1 => 2 | .p2 => 0)
        (fun k => match k with | ⟨0, _⟩ => .p2 | ⟨1, _⟩ => .p0 | ⟨2, _⟩ => .p1)
        (fun x => by cases x <;> rfl) (fun k => by fin_cases k <;> rfl)
  have h01 : L0 ≠ L1 := fun h => by
    have := congrArg Fin.val (Equiv.congr_fun h .p1); simp [L0, L1, mkL] at this
  have h02 : L0 ≠ L2 := fun h => by
    have := congrArg Fin.val (Equiv.congr_fun h .p0); simp [L0, L2, mkL] at this
  have h12 : L1 ≠ L2 := fun h => by
    have := congrArg Fin.val (Equiv.congr_fun h .p0); simp [L1, L2, mkL] at this
  have hset : LinearExtensions C2PlusC1 = {L0, L1, L2} := by
    ext L
    simp only [LinearExtensions, Finset.mem_filter, Finset.mem_univ, true_and, IsLinearExt,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hL
      have h01_lt : (L .p0).val < (L .p1).val :=
        lt_of_le_of_ne (hL .p0 .p1 (Or.inr ⟨rfl, rfl⟩))
          (fun h => by have := L.injective (Fin.ext h); cases this)
      have h02_ne : (L .p0).val ≠ (L .p2).val :=
        fun h => by have := L.injective (Fin.ext h); cases this
      have h12_ne : (L .p1).val ≠ (L .p2).val :=
        fun h => by have := L.injective (Fin.ext h); cases this
      have hL0 : (L .p0).val = 0 ∨ (L .p0).val = 1 ∨ (L .p0).val = 2 := by
        have := (L .p0).2; omega
      have hL1 : (L .p1).val = 0 ∨ (L .p1).val = 1 ∨ (L .p1).val = 2 := by
        have := (L .p1).2; omega
      have hL2 : (L .p2).val = 0 ∨ (L .p2).val = 1 ∨ (L .p2).val = 2 := by
        have := (L .p2).2; omega
      rcases hL0 with e0 | e0 | e0 <;> rcases hL1 with e1 | e1 | e1 <;> rcases hL2 with e2 | e2 | e2
      all_goals try omega
      · left; apply Equiv.ext; intro x; apply Fin.ext; cases x <;> simp [L0, mkL, e0, e1, e2]
      · right; left; apply Equiv.ext; intro x; apply Fin.ext; cases x <;> simp [L1, mkL, e0, e1, e2]
      · right; right; apply Equiv.ext; intro x; apply Fin.ext; cases x <;> simp [L2, mkL, e0, e1, e2]
    · rintro (rfl | rfl | rfl)
      · intro a b hab; rcases hab with rfl | ⟨rfl, rfl⟩ <;> simp [L0, mkL, Fin.le_iff_val_le_val]
      · intro a b hab; rcases hab with rfl | ⟨rfl, rfl⟩ <;> simp [L1, mkL, Fin.le_iff_val_le_val]
      · intro a b hab; rcases hab with rfl | ⟨rfl, rfl⟩ <;> simp [L2, mkL, Fin.le_iff_val_le_val]
  have h1 : linExtCount C2PlusC1 = 3 := by
    unfold linExtCount
    rw [hset, Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have h2 : beforeCount C2PlusC1 .p0 .p2 = 2 := by
    unfold beforeCount
    rw [hset]
    have hf : ({L0, L1, L2} : Finset (C2PlusC1 ≃ Fin (Fintype.card C2PlusC1))).filter
        (fun L => L .p0 < L .p2) = {L0, L1} := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hlt⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp [L2, mkL, Fin.lt_iff_val_lt_val] at hlt
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp [L0, mkL, Fin.lt_iff_val_lt_val]⟩
        · exact ⟨Or.inr (Or.inl rfl), by simp [L1, mkL, Fin.lt_iff_val_lt_val]⟩
    rw [hf, Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton]
  have h3 : beforeCount C2PlusC1 .p1 .p2 = 1 := by
    unfold beforeCount
    rw [hset]
    have hf : ({L0, L1, L2} : Finset (C2PlusC1 ≃ Fin (Fintype.card C2PlusC1))).filter
        (fun L => L .p1 < L .p2) = {L0} := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hlt⟩
        · rfl
        · simp [L1, mkL, Fin.lt_iff_val_lt_val] at hlt
        · simp [L2, mkL, Fin.lt_iff_val_lt_val] at hlt
      · rintro rfl
        exact ⟨Or.inl rfl, by simp [L0, mkL, Fin.lt_iff_val_lt_val]⟩
    rw [hf, Finset.card_singleton]
  refine ⟨h1, h2, h3, .p0, .p2, by omega, by omega⟩

end MATH10068
