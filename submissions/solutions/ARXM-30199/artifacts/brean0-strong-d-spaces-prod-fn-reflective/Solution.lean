/-
  ARXM-30199 · Solutions to Questions 8.10, 8.11, and 8.12 (Section 8, Strong d-spaces)
  Paper: Xiaoquan Xu and Dongsheng Zhao,
         "Some open problems on well-filtered spaces and sober spaces",
         arXiv:2005.00539v1 [math.GN], 1 May 2020.

  Verbatim problem statements (Section 8, Strong d-spaces):
    - Definition 8.1 (\label{strong $d$-space}):
      "A T_0 space X is called a strong d-space if for any D \in \mathcal{D}(X),
       x \in X and U \in \mathcal{O}(X), \bigcap_{d \in D} \uparrow d \cap \uparrow x \subseteq U
       implies \uparrow d \cap \uparrow x \subseteq U for some d \in D.
       The category of all strong d-spaces with continuous mappings is denoted by S-Top_d."
    - Question 8.10 (\label{strong d-space prod question}; prompt ref: Question 8.9):
      "Is the product space of an arbitrary family of strong d-spaces again a strong d-space?"
    - Question 8.11 (\label{strong d-space function question}; prompt ref: Question 8.10):
      "Let X be a T_0 space and Y a strong d-space. Is the function space Top_0(X, Y)
       equipped with the pointwise convergence topology a strong d-space?"
    - Question 8.12 (\label{super H-sober reflective question}; prompt ref: Question 8.11):
      "Is S-Top_d reflective in Top_0?"

  Note on numbering: in the compiled LaTeX of arXiv:2005.00539v1, Section 8
  has Proposition 8.9 (\label{strong d-space retract}) immediately preceding
  Questions 8.10, 8.11, and 8.12 (referred to as Questions 8.9, 8.10, and 8.11
  in the task prompt).

  All three questions are settled in the NEGATIVE:
    1. X0 = Sigma(N cup {infty}) and Sigma P (where P = {a, b} cup {z_n : n in N}
       with a < z_n, b < z_n) are countable strong d-spaces, yet neither their
       binary product ProdSpace X0 SigmaP nor the indexed product
       PiSpace Bool (fun b => if b then X0 else SigmaP) is a strong d-space.
       Thus Question 8.10 (\label{strong d-space prod question}) is answered in the negative.
    2. For X = DiscreteBool (T_0) and Y = DisjointUnion X0 SigmaP (strong d-space),
       the function space PointwiseFunctionSpace X Y (i.e., Top_0(X, Y) with the
       pointwise convergence topology) is not a strong d-space.
       Thus Question 8.11 (\label{strong d-space function question}) is answered in the negative.
    3. Proposition 8.9 (strongDSpace_of_retract) implies that if S-Top_d were
       reflective in Top_0, then ProdSpace X0 SigmaP would be a retract of its
       strong d-space reflection and hence a strong d-space, contradiction.
       Thus Question 8.12 (\label{super H-sober reflective question}) is answered in the negative.

  Scope: Settles Questions 8.10, 8.11, and 8.12 (prompt refs Q8.9-Q8.11) in Section 8
  of arXiv:2005.00539v1. Remaining open questions in Sections 3-7 and 9 are not claimed.
  Pure Lean core (Init only, no Mathlib), using only standard axioms (propext, Classical.choice).
-/

namespace ARXM30199

universe u v w

abbrev Set (α : Type u) : Type u := α → Prop

def InList {α : Type u} (x : α) : List α → Prop
  | [] => False
  | y :: ys => x = y ∨ InList x ys

theorem inList_append {α : Type u} (x : α) (L1 L2 : List α) :
    InList x (L1 ++ L2) ↔ InList x L1 ∨ InList x L2 := by
  induction L1 with
  | nil =>
    constructor
    · intro h; exact Or.inr h
    · intro h
      cases h with
      | inl h1 => exact False.elim h1
      | inr h2 => exact h2
  | cons a L1 ih =>
    constructor
    · intro h
      cases h with
      | inl ha => exact Or.inl (Or.inl ha)
      | inr hrest =>
        cases ih.1 hrest with
        | inl h1 => exact Or.inl (Or.inr h1)
        | inr h2 => exact Or.inr h2
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl ha => exact Or.inl ha
        | inr hrest => exact Or.inr (ih.2 (Or.inl hrest))
      | inr h2 => exact Or.inr (ih.2 (Or.inr h2))

def natMax : Nat → Nat → Nat
  | 0, n => n
  | m + 1, 0 => m + 1
  | m + 1, n + 1 => natMax m n + 1

theorem le_natMax_left : ∀ m n : Nat, m ≤ natMax m n
  | 0, _ => by dsimp only [natMax]; omega
  | m + 1, 0 => by dsimp only [natMax]; omega
  | m + 1, n + 1 => by
    have ih := le_natMax_left m n
    dsimp only [natMax]
    omega

theorem le_natMax_right : ∀ m n : Nat, n ≤ natMax m n
  | 0, _ => by dsimp only [natMax]; omega
  | m + 1, 0 => by dsimp only [natMax]; omega
  | m + 1, n + 1 => by
    have ih := le_natMax_right m n
    dsimp only [natMax]
    omega

/-! ## General Topology, Specialization Order, Strong d-Spaces, and Proposition 8.9 -/

structure TopSpace : Type (u + 1) where
  Carrier : Type u
  IsOpen : Set Carrier → Prop
  isOpen_empty : IsOpen (fun _ => False)
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ F : Set (Set Carrier), (∀ U, F U → IsOpen U) → IsOpen (fun x => ∃ U, F U ∧ U x)

def Continuous (X : TopSpace.{u}) (Y : TopSpace.{v}) (f : X.Carrier → Y.Carrier) : Prop :=
  ∀ V, Y.IsOpen V → X.IsOpen (fun x => V (f x))

def IsT0 (X : TopSpace.{u}) : Prop :=
  ∀ x y : X.Carrier, (∀ U, X.IsOpen U → (U x ↔ U y)) → x = y

def SpecLe (X : TopSpace.{u}) (x y : X.Carrier) : Prop :=
  ∀ U, X.IsOpen U → U x → U y

def Closure (X : TopSpace.{u}) (S : Set X.Carrier) : Set X.Carrier :=
  fun x => ∀ U, X.IsOpen U → U x → ∃ y, S y ∧ U y

theorem specLe_iff_mem_closure_singleton (X : TopSpace.{u}) (x y : X.Carrier) :
    SpecLe X x y ↔ Closure X (fun z => z = y) x := by
  constructor
  · intro h U hU hx
    exact ⟨y, rfl, h U hU hx⟩
  · intro h U hU hx
    cases h U hU hx with
    | intro z hz =>
      rw [← hz.1]
      exact hz.2

theorem specLe_refl (X : TopSpace.{u}) (x : X.Carrier) : SpecLe X x x :=
  fun _ _ hx => hx

theorem specLe_trans (X : TopSpace.{u}) {x y z : X.Carrier}
    (hxy : SpecLe X x y) (hyz : SpecLe X y z) : SpecLe X x z :=
  fun U hU hx => hyz U hU (hxy U hU hx)

theorem continuous_mono (X : TopSpace.{u}) (Y : TopSpace.{v}) (f : X.Carrier → Y.Carrier)
    (hf : Continuous X Y f) {a b : X.Carrier} (hab : SpecLe X a b) :
    SpecLe Y (f a) (f b) :=
  fun V hV hfa => hab (fun x => V (f x)) (hf V hV) hfa

def IsDirected {α : Type u} (le : α → α → Prop) (D : Set α) : Prop :=
  (∃ d, D d) ∧ ∀ a b, D a → D b → ∃ c, D c ∧ le a c ∧ le b c

/-- Definition 8.1 (\label{strong $d$-space}): strong d-space.
    Since every directed set D is nonempty, (\bigcap_{d in D} \uparrow d) \cap \uparrow x
    equals \bigcap_{d in D} (\uparrow d \cap \uparrow x). -/
def IsStrongDSpace (X : TopSpace.{u}) : Prop :=
  IsT0 X ∧
  ∀ (D : Set X.Carrier) (x : X.Carrier) (U : Set X.Carrier),
    IsDirected (SpecLe X) D →
    X.IsOpen U →
    (∀ y, (∀ d, D d → SpecLe X d y) → SpecLe X x y → U y) →
    ∃ d, D d ∧ ∀ y, SpecLe X d y → SpecLe X x y → U y

/-- Proposition 8.9 (\label{strong d-space retract}):
    A retract of a strong d-space is a strong d-space. -/
theorem strongDSpace_of_retract {X : TopSpace.{u}} {Y : TopSpace.{v}}
    (hX : IsStrongDSpace X) (hYT0 : IsT0 Y)
    (r : X.Carrier → Y.Carrier) (s : Y.Carrier → X.Carrier)
    (hr : Continuous X Y r) (hs : Continuous Y X s)
    (hrs : ∀ y, r (s y) = y) :
    IsStrongDSpace Y := by
  refine ⟨hYT0, ?_⟩
  intro D y V hD hV hSub
  let D' : Set X.Carrier := fun x => ∃ d, D d ∧ x = s d
  have hD' : IsDirected (SpecLe X) D' := by
    constructor
    · cases hD.1 with
      | intro d hd => exact ⟨s d, d, hd, rfl⟩
    · intro x1 x2 hx1 hx2
      cases hx1 with
      | intro d1 hd1 =>
        cases hx2 with
        | intro d2 hd2 =>
          cases hD.2 d1 d2 hd1.1 hd2.1 with
          | intro d3 hd3 =>
            refine ⟨s d3, ⟨d3, hd3.1, rfl⟩, ?_, ?_⟩
            · rw [hd1.2]; exact continuous_mono Y X s hs hd3.2.1
            · rw [hd2.2]; exact continuous_mono Y X s hs hd3.2.2
  have hSub' : ∀ t, (∀ d', D' d' → SpecLe X d' t) → SpecLe X (s y) t → V (r t) := by
    intro t ht1 ht2
    apply hSub (r t)
    · intro d hd
      have h1 : SpecLe Y (r (s d)) (r t) := continuous_mono X Y r hr (ht1 (s d) ⟨d, hd, rfl⟩)
      rw [hrs d] at h1
      exact h1
    · have h2 : SpecLe Y (r (s y)) (r t) := continuous_mono X Y r hr ht2
      rw [hrs y] at h2
      exact h2
  cases hX.2 D' (s y) (fun t => V (r t)) hD' (hr V hV) hSub' with
  | intro d' hd' =>
    cases hd'.1 with
    | intro d hd =>
      refine ⟨d, hd.1, ?_⟩
      intro w hdw hyw
      have h1 : SpecLe X d' (s w) := by
        rw [hd.2]
        exact continuous_mono Y X s hs hdw
      have h2 : SpecLe X (s y) (s w) := continuous_mono Y X s hs hyw
      have hVr : V (r (s w)) := hd'.2 (s w) h1 h2
      rw [hrs w] at hVr
      exact hVr

/-! ## Posets and the Scott Topology \Sigma P -/

structure Poset : Type (u + 1) where
  Carrier : Type u
  le : Carrier → Carrier → Prop
  le_refl : ∀ x, le x x
  le_antisymm : ∀ x y, le x y → le y x → x = y
  le_trans : ∀ x y z, le x y → le y z → le x z

def IsUpperBound (P : Poset.{u}) (S : Set P.Carrier) (s : P.Carrier) : Prop :=
  ∀ a, S a → P.le a s

def IsLUB (P : Poset.{u}) (S : Set P.Carrier) (s : P.Carrier) : Prop :=
  IsUpperBound P S s ∧ ∀ u, IsUpperBound P S u → P.le s u

def IsUpperSet (P : Poset.{u}) (U : Set P.Carrier) : Prop :=
  ∀ x y, U x → P.le x y → U y

def IsScottOpen (P : Poset.{u}) (U : Set P.Carrier) : Prop :=
  IsUpperSet P U ∧
  ∀ (D : Set P.Carrier) (s : P.Carrier),
    IsDirected P.le D → IsLUB P D s → U s → ∃ d, D d ∧ U d

def ScottSpace (P : Poset.{u}) : TopSpace.{u} where
  Carrier := P.Carrier
  IsOpen := IsScottOpen P
  isOpen_empty := ⟨fun _ _ h _ => False.elim h, fun _ _ _ _ h => False.elim h⟩
  isOpen_univ :=
    ⟨fun _ _ _ _ => True.intro,
     fun _ _ hD _ _ => by
       cases hD.1 with
       | intro d hd => exact ⟨d, hd, True.intro⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun x y ⟨hxU, hxV⟩ hxy => ⟨hU.1 x y hxU hxy, hV.1 x y hxV hxy⟩, ?_⟩
    intro D s hD hs ⟨hsU, hsV⟩
    cases hU.2 D s hD hs hsU with
    | intro d1 hd1 =>
      cases hV.2 D s hD hs hsV with
      | intro d2 hd2 =>
        cases hD.2 d1 d2 hd1.1 hd2.1 with
        | intro d hd =>
          exact ⟨d, hd.1, hU.1 d1 d hd1.2 hd.2.1, hV.1 d2 d hd2.2 hd.2.2⟩
  isOpen_sUnion F hF := by
    refine ⟨fun x y ⟨U, hFU, hxU⟩ hxy => ⟨U, hFU, (hF U hFU).1 x y hxU hxy⟩, ?_⟩
    intro D s hD hs ⟨U, hFU, hsU⟩
    cases (hF U hFU).2 D s hD hs hsU with
    | intro d hd =>
      exact ⟨d, hd.1, U, hFU, hd.2⟩

theorem scottSpace_specLe (P : Poset.{u}) (x y : P.Carrier) :
    SpecLe (ScottSpace P) x y ↔ P.le x y := by
  constructor
  · intro h
    let U : Set P.Carrier := fun z => ¬ P.le z y
    have hU : IsScottOpen P U := by
      constructor
      · intro a b ha hab hby
        exact ha (P.le_trans a b y hab hby)
      · intro D s _ hs hsU
        apply Classical.byContradiction
        intro hno
        have hub : IsUpperBound P D y := by
          intro d hd
          apply Classical.byContradiction
          intro hndy
          exact hno ⟨d, hd, hndy⟩
        exact hsU (hs.2 y hub)
    apply Classical.byContradiction
    intro hnxy
    exact (h U hU hnxy) (P.le_refl y)
  · intro hxy U hU hxU
    exact hU.1 x y hxU hxy

theorem scottSpace_isT0 (P : Poset.{u}) : IsT0 (ScottSpace P) := by
  intro x y hxy
  have h1 : SpecLe (ScottSpace P) x y := fun U hU hx => (hxy U hU).1 hx
  have h2 : SpecLe (ScottSpace P) y x := fun U hU hy => (hxy U hU).2 hy
  exact P.le_antisymm x y ((scottSpace_specLe P x y).1 h1) ((scottSpace_specLe P y x).1 h2)

/-! ## Countable Strong d-Space Factors X_0 = \Sigma(N \cup \{\infty\}) and \Sigma P -/

inductive NatInf : Type
  | fin : Nat → NatInf
  | infty : NatInf

def natInfLe : NatInf → NatInf → Prop
  | NatInf.fin m, NatInf.fin n => m ≤ n
  | NatInf.fin _, NatInf.infty => True
  | NatInf.infty, NatInf.fin _ => False
  | NatInf.infty, NatInf.infty => True

private theorem natInfLe_refl : ∀ x : NatInf, natInfLe x x
  | NatInf.fin m => Nat.le_refl m
  | NatInf.infty => True.intro

private theorem natInfLe_antisymm : ∀ x y : NatInf, natInfLe x y → natInfLe y x → x = y
  | NatInf.fin _, NatInf.fin _ => fun h1 h2 => congrArg NatInf.fin (Nat.le_antisymm h1 h2)
  | NatInf.fin _, NatInf.infty => fun _ h2 => False.elim h2
  | NatInf.infty, NatInf.fin _ => fun h1 _ => False.elim h1
  | NatInf.infty, NatInf.infty => fun _ _ => rfl

private theorem natInfLe_trans :
    ∀ x y z : NatInf, natInfLe x y → natInfLe y z → natInfLe x z
  | NatInf.fin _, NatInf.fin _, NatInf.fin _ => fun h1 h2 => Nat.le_trans h1 h2
  | NatInf.fin _, NatInf.fin _, NatInf.infty => fun _ _ => True.intro
  | NatInf.fin _, NatInf.infty, NatInf.fin _ => fun _ h2 => False.elim h2
  | NatInf.fin _, NatInf.infty, NatInf.infty => fun _ _ => True.intro
  | NatInf.infty, NatInf.fin _, _ => fun h1 _ => False.elim h1
  | NatInf.infty, NatInf.infty, NatInf.fin _ => fun _ h2 => False.elim h2
  | NatInf.infty, NatInf.infty, NatInf.infty => fun _ _ => True.intro

def NatInfPoset : Poset.{0} where
  Carrier := NatInf
  le := natInfLe
  le_refl := natInfLe_refl
  le_antisymm := natInfLe_antisymm
  le_trans := natInfLe_trans

abbrev X0 : TopSpace.{0} := ScottSpace NatInfPoset

private theorem natInf_directed_bounded_has_max (D : Set NatInf) :
    IsDirected natInfLe D →
    ∀ N : Nat, (∀ d, D d → ∃ m, d = NatInf.fin m ∧ m ≤ N) →
      ∃ d0, D d0 ∧ ∀ d, D d → natInfLe d d0 := by
  intro hD N
  induction N with
  | zero =>
    intro hB
    cases hD.1 with
    | intro d hd =>
      cases hB d hd with
      | intro m hm =>
        refine ⟨d, hd, ?_⟩
        intro d' hd'
        cases hB d' hd' with
        | intro m' hm' =>
          have hm0 : m = 0 := by omega
          have hm'0 : m' = 0 := by omega
          rw [hm.1, hm'.1, hm0, hm'0]
          dsimp only [natInfLe]
          omega
  | succ k ih =>
    intro hB
    cases Classical.em (D (NatInf.fin (k + 1))) with
    | inl hk1 =>
      refine ⟨NatInf.fin (k + 1), hk1, ?_⟩
      intro d hd
      cases hB d hd with
      | intro m hm =>
        rw [hm.1]
        exact hm.2
    | inr hnk1 =>
      apply ih
      intro d hd
      cases hB d hd with
      | intro m hm =>
        refine ⟨m, hm.1, ?_⟩
        cases Classical.em (m = k + 1) with
        | inl heq =>
          exfalso
          apply hnk1
          have hd_eq : NatInf.fin (k + 1) = d := by
            rw [← heq, hm.1]
          rw [hd_eq]
          exact hd
        | inr hne =>
          omega

theorem X0_isStrongDSpace : IsStrongDSpace X0 := by
  refine ⟨scottSpace_isT0 NatInfPoset, ?_⟩
  intro D x U hD hU hSub
  have hD' : IsDirected natInfLe D := by
    refine ⟨hD.1, ?_⟩
    intro a b ha hb
    cases hD.2 a b ha hb with
    | intro c hc =>
      exact ⟨c, hc.1, (scottSpace_specLe NatInfPoset a c).1 hc.2.1,
        (scottSpace_specLe NatInfPoset b c).1 hc.2.2⟩
  cases Classical.em (∃ d0, D d0 ∧ ∀ d, D d → natInfLe d d0) with
  | inl hmax =>
    cases hmax with
    | intro d0 hd0 =>
      refine ⟨d0, hd0.1, ?_⟩
      intro y hdy hxy
      apply hSub y
      · intro d hd
        have hdd0 : SpecLe X0 d d0 := (scottSpace_specLe NatInfPoset d d0).2 (hd0.2 d hd)
        exact specLe_trans X0 hdd0 hdy
      · exact hxy
  | inr hnomax =>
    have hnin : ¬ D NatInf.infty := by
      intro hinf
      apply hnomax
      refine ⟨NatInf.infty, hinf, ?_⟩
      intro d _
      cases d with
      | fin _ => exact True.intro
      | infty => exact True.intro
    have hcofinal : ∀ n : Nat, ∃ d, D d ∧ natInfLe (NatInf.fin n) d := by
      intro n
      apply Classical.byContradiction
      intro hno
      apply hnomax
      apply natInf_directed_bounded_has_max D hD' n
      intro d hd
      cases d with
      | infty => exact False.elim (hnin hd)
      | fin m =>
        refine ⟨m, rfl, ?_⟩
        apply Classical.byContradiction
        intro hmgt
        apply hno
        refine ⟨NatInf.fin m, hd, ?_⟩
        dsimp only [natInfLe]
        omega
    have hLUB : IsLUB NatInfPoset D NatInf.infty := by
      constructor
      · intro d _
        cases d with
        | fin _ => exact True.intro
        | infty => exact True.intro
      · intro u hu
        cases u with
        | infty => exact True.intro
        | fin n =>
          cases hcofinal (n + 1) with
          | intro d hd =>
            have hdu : natInfLe d (NatInf.fin n) := hu d hd.1
            cases d with
            | infty => exact False.elim hdu
            | fin m =>
              have h1 : n + 1 ≤ m := hd.2
              have h2 : m ≤ n := hdu
              omega
    have hUinf : U NatInf.infty := by
      apply hSub NatInf.infty
      · intro d _
        apply (scottSpace_specLe NatInfPoset d NatInf.infty).2
        cases d with
        | fin _ => exact True.intro
        | infty => exact True.intro
      · apply (scottSpace_specLe NatInfPoset x NatInf.infty).2
        cases x with
        | fin _ => exact True.intro
        | infty => exact True.intro
    cases hU.2 D NatInf.infty hD' hLUB hUinf with
    | intro d hd =>
      refine ⟨d, hd.1, ?_⟩
      intro y hdy _
      exact hdy U hU hd.2

theorem X0_isOpen_upsetFin (n : Nat) : X0.IsOpen (fun y => natInfLe (NatInf.fin n) y) := by
  constructor
  · intro x y hx hxy
    exact natInfLe_trans (NatInf.fin n) x y hx hxy
  · intro D s hD hs hns
    cases n with
    | zero =>
      cases hD.1 with
      | intro d hd =>
        refine ⟨d, hd, ?_⟩
        cases d with
        | fin m => dsimp only [natInfLe]; omega
        | infty => exact True.intro
    | succ k =>
      apply Classical.byContradiction
      intro hno
      have hub : IsUpperBound NatInfPoset D (NatInf.fin k) := by
        intro d hd
        cases d with
        | infty =>
          exact False.elim (hno ⟨NatInf.infty, hd, True.intro⟩)
        | fin m =>
          apply Classical.byContradiction
          intro hmgt
          apply hno
          refine ⟨NatInf.fin m, hd, ?_⟩
          dsimp only [natInfLe]
          have h1 : ¬ (m ≤ k) := hmgt
          omega
      have hle : natInfLe (NatInf.fin (k + 1)) (NatInf.fin k) :=
        natInfLe_trans (NatInf.fin (k + 1)) s (NatInf.fin k) hns (hs.2 (NatInf.fin k) hub)
      have hlt : k + 1 ≤ k := hle
      omega

inductive PEl : Type
  | a : PEl
  | b : PEl
  | z : Nat → PEl

def pLe : PEl → PEl → Prop
  | PEl.a, PEl.a => True
  | PEl.a, PEl.z _ => True
  | PEl.b, PEl.b => True
  | PEl.b, PEl.z _ => True
  | PEl.z m, PEl.z n => m = n
  | _, _ => False

private theorem pLe_refl : ∀ x : PEl, pLe x x
  | PEl.a => True.intro
  | PEl.b => True.intro
  | PEl.z _ => rfl

private theorem pLe_antisymm : ∀ x y : PEl, pLe x y → pLe y x → x = y
  | PEl.a, PEl.a => fun _ _ => rfl
  | PEl.a, PEl.b => fun h _ => False.elim h
  | PEl.a, PEl.z _ => fun _ h => False.elim h
  | PEl.b, PEl.a => fun h _ => False.elim h
  | PEl.b, PEl.b => fun _ _ => rfl
  | PEl.b, PEl.z _ => fun _ h => False.elim h
  | PEl.z _, PEl.a => fun h _ => False.elim h
  | PEl.z _, PEl.b => fun h _ => False.elim h
  | PEl.z _, PEl.z _ => fun h _ => congrArg PEl.z h

private theorem pLe_trans : ∀ x y z : PEl, pLe x y → pLe y z → pLe x z
  | PEl.a, PEl.a, _ => fun _ h => h
  | PEl.a, PEl.b, _ => fun h _ => False.elim h
  | PEl.a, PEl.z _, PEl.a => fun _ h => False.elim h
  | PEl.a, PEl.z _, PEl.b => fun _ h => False.elim h
  | PEl.a, PEl.z _, PEl.z _ => fun _ _ => True.intro
  | PEl.b, PEl.a, _ => fun h _ => False.elim h
  | PEl.b, PEl.b, _ => fun _ h => h
  | PEl.b, PEl.z _, PEl.a => fun _ h => False.elim h
  | PEl.b, PEl.z _, PEl.b => fun _ h => False.elim h
  | PEl.b, PEl.z _, PEl.z _ => fun _ _ => True.intro
  | PEl.z _, PEl.a, _ => fun h _ => False.elim h
  | PEl.z _, PEl.b, _ => fun h _ => False.elim h
  | PEl.z _, PEl.z _, PEl.a => fun _ h => False.elim h
  | PEl.z _, PEl.z _, PEl.b => fun _ h => False.elim h
  | PEl.z _, PEl.z _, PEl.z _ => fun h1 h2 => Eq.trans h1 h2

def PPoset : Poset.{0} where
  Carrier := PEl
  le := pLe
  le_refl := pLe_refl
  le_antisymm := pLe_antisymm
  le_trans := pLe_trans

abbrev SigmaP : TopSpace.{0} := ScottSpace PPoset

private theorem pel_z_inj {m n : Nat} (h : PEl.z m = PEl.z n) : m = n := by
  cases h; rfl

private theorem sum_inl_inj {α : Type u} {β : Type v} {x1 x2 : α}
    (h : (Sum.inl x1 : Sum α β) = Sum.inl x2) : x1 = x2 := by
  cases h; rfl

private theorem sum_inr_inj {α : Type u} {β : Type v} {y1 y2 : β}
    (h : (Sum.inr y1 : Sum α β) = Sum.inr y2) : y1 = y2 := by
  cases h; rfl

theorem p_directed_has_max (D : Set PEl) (hD : IsDirected pLe D) :
    ∃ d0, D d0 ∧ ∀ d, D d → pLe d d0 := by
  cases Classical.em (∃ n, D (PEl.z n)) with
  | inl hz =>
    cases hz with
    | intro n hzn =>
      refine ⟨PEl.z n, hzn, ?_⟩
      intro d hd
      cases hD.2 (PEl.z n) d hzn hd with
      | intro u hu =>
        have huz : u = PEl.z n := by
          cases u with
          | a => exact False.elim hu.2.1
          | b => exact False.elim hu.2.1
          | z k => exact congrArg PEl.z hu.2.1.symm
        have hret := hu.2.2
        rw [huz] at hret
        exact hret
  | inr hnz =>
    cases hD.1 with
    | intro d0 hd0 =>
      refine ⟨d0, hd0, ?_⟩
      intro d hd
      cases hD.2 d0 d hd0 hd with
      | intro u hu =>
        have hud0 : u = d0 := by
          cases u with
          | z k => exact False.elim (hnz ⟨k, hu.1⟩)
          | a =>
            cases d0 with
            | a => rfl
            | b => exact False.elim hu.2.1
            | z _ => exact False.elim hu.2.1
          | b =>
            cases d0 with
            | a => exact False.elim hu.2.1
            | b => rfl
            | z _ => exact False.elim hu.2.1
        have hret := hu.2.2
        rw [hud0] at hret
        exact hret

theorem sigmaP_isOpen_of_upper (U : Set PEl) (hU : IsUpperSet PPoset U) : SigmaP.IsOpen U := by
  refine ⟨hU, ?_⟩
  intro D s hD hs hsU
  cases p_directed_has_max D hD with
  | intro d0 hd0 =>
    have hsd0 : s = d0 := pLe_antisymm s d0 (hs.2 d0 hd0.2) (hs.1 d0 hd0.1)
    rw [hsd0] at hsU
    exact ⟨d0, hd0.1, hsU⟩

theorem sigmaP_isOpen_singleton_z (n : Nat) : SigmaP.IsOpen (fun y => y = PEl.z n) := by
  apply sigmaP_isOpen_of_upper
  intro x y hx hxy
  rw [hx] at hxy
  cases y with
  | a => exact False.elim hxy
  | b => exact False.elim hxy
  | z k => exact congrArg PEl.z hxy.symm

theorem sigmaP_isStrongDSpace : IsStrongDSpace SigmaP := by
  refine ⟨scottSpace_isT0 PPoset, ?_⟩
  intro D x U hD hU hSub
  have hD' : IsDirected pLe D := by
    refine ⟨hD.1, ?_⟩
    intro x1 x2 hx1 hx2
    cases hD.2 x1 x2 hx1 hx2 with
    | intro c hc =>
      exact ⟨c, hc.1, (scottSpace_specLe PPoset x1 c).1 hc.2.1,
        (scottSpace_specLe PPoset x2 c).1 hc.2.2⟩
  cases p_directed_has_max D hD' with
  | intro d0 hd0 =>
    refine ⟨d0, hd0.1, ?_⟩
    intro y hdy hxy
    apply hSub y
    · intro d hd
      have hdd0 : SpecLe SigmaP d d0 := (scottSpace_specLe PPoset d d0).2 (hd0.2 d hd)
      exact specLe_trans SigmaP hdd0 hdy
    · exact hxy

/-! ## Binary and Arbitrary Products (Question 8.10 / prompt ref Q8.9) -/

def ProdSpace (A : TopSpace.{u}) (B : TopSpace.{v}) : TopSpace.{max u v} where
  Carrier := A.Carrier × B.Carrier
  IsOpen U :=
    ∀ p, U p →
      ∃ (VA : Set A.Carrier) (VB : Set B.Carrier),
        A.IsOpen VA ∧ B.IsOpen VB ∧ VA p.1 ∧ VB p.2 ∧
        ∀ q, VA q.1 → VB q.2 → U q
  isOpen_empty := fun _ hp => False.elim hp
  isOpen_univ := fun _ _ =>
    ⟨fun _ => True, fun _ => True, A.isOpen_univ, B.isOpen_univ,
     True.intro, True.intro, fun _ _ _ => True.intro⟩
  isOpen_inter U1 U2 h1 h2 := fun p ⟨hp1, hp2⟩ => by
    cases h1 p hp1 with
    | intro VA1 hA1 =>
      cases hA1 with
      | intro VB1 hB1 =>
        cases h2 p hp2 with
        | intro VA2 hA2 =>
          cases hA2 with
          | intro VB2 hB2 =>
            refine ⟨fun a => VA1 a ∧ VA2 a, fun b => VB1 b ∧ VB2 b,
              A.isOpen_inter VA1 VA2 hB1.1 hB2.1,
              B.isOpen_inter VB1 VB2 hB1.2.1 hB2.2.1,
              ⟨hB1.2.2.1, hB2.2.2.1⟩,
              ⟨hB1.2.2.2.1, hB2.2.2.2.1⟩, ?_⟩
            intro q hqa hqb
            exact ⟨hB1.2.2.2.2 q hqa.1 hqb.1, hB2.2.2.2.2 q hqa.2 hqb.2⟩
  isOpen_sUnion F hF := fun p ⟨U, hFU, hpU⟩ => by
    cases hF U hFU p hpU with
    | intro VA hA =>
      cases hA with
      | intro VB hB =>
        exact ⟨VA, VB, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1,
          fun q hqa hqb => ⟨U, hFU, hB.2.2.2.2 q hqa hqb⟩⟩

theorem prodSpace_continuous_fst (A : TopSpace.{u}) (B : TopSpace.{v}) :
    Continuous (ProdSpace A B) A (fun p => p.1) := by
  intro V hV p hp
  exact ⟨V, fun _ => True, hV, B.isOpen_univ, hp, True.intro, fun _ hq _ => hq⟩

theorem prodSpace_continuous_snd (A : TopSpace.{u}) (B : TopSpace.{v}) :
    Continuous (ProdSpace A B) B (fun p => p.2) := by
  intro V hV p hp
  exact ⟨fun _ => True, V, A.isOpen_univ, hV, True.intro, hp, fun _ _ hq => hq⟩

theorem prodSpace_continuous_pair {A : TopSpace.{u}} {B : TopSpace.{v}} {Z : TopSpace.{w}}
    (f : Z.Carrier → A.Carrier) (g : Z.Carrier → B.Carrier)
    (hf : Continuous Z A f) (hg : Continuous Z B g) :
    Continuous Z (ProdSpace A B) (fun z => (f z, g z)) := by
  intro U hU
  let F : Set (Set Z.Carrier) := fun W => Z.IsOpen W ∧ ∀ z, W z → U (f z, g z)
  have hF : ∀ W, F W → Z.IsOpen W := fun _ hW => hW.1
  have hEq : (fun z => U (f z, g z)) = (fun z => ∃ W, F W ∧ W z) := by
    funext z
    apply propext
    constructor
    · intro hz
      cases hU (f z, g z) hz with
      | intro VA hA =>
        cases hA with
        | intro VB hB =>
          refine ⟨fun z' => VA (f z') ∧ VB (g z'), ⟨?_, ?_⟩, ⟨hB.2.2.1, hB.2.2.2.1⟩⟩
          · exact Z.isOpen_inter (fun z' => VA (f z')) (fun z' => VB (g z'))
              (hf VA hB.1) (hg VB hB.2.1)
          · intro z' hz'
            exact hB.2.2.2.2 (f z', g z') hz'.1 hz'.2
    · intro hz
      cases hz with
      | intro W hW => exact hW.1.2 z hW.2
  rw [hEq]
  exact Z.isOpen_sUnion F hF

theorem prodSpace_isT0 {A : TopSpace.{u}} {B : TopSpace.{v}} (hA : IsT0 A) (hB : IsT0 B) :
    IsT0 (ProdSpace A B) := by
  intro p q hpq
  have h1 : p.1 = q.1 := by
    apply hA p.1 q.1
    intro VA hVA
    exact hpq (fun r => VA r.1) (prodSpace_continuous_fst A B VA hVA)
  have h2 : p.2 = q.2 := by
    apply hB p.2 q.2
    intro VB hVB
    exact hpq (fun r => VB r.2) (prodSpace_continuous_snd A B VB hVB)
  cases p with
  | mk p1 p2 =>
    cases q with
    | mk q1 q2 =>
      dsimp only at h1 h2
      rw [h1, h2]

theorem prodSpace_specLe (A : TopSpace.{u}) (B : TopSpace.{v}) (p q : A.Carrier × B.Carrier) :
    SpecLe (ProdSpace A B) p q ↔ SpecLe A p.1 q.1 ∧ SpecLe B p.2 q.2 := by
  constructor
  · intro h
    constructor
    · intro VA hVA hp
      exact h (fun r => VA r.1) (prodSpace_continuous_fst A B VA hVA) hp
    · intro VB hVB hp
      exact h (fun r => VB r.2) (prodSpace_continuous_snd A B VB hVB) hp
  · intro ⟨h1, h2⟩ U hU hpU
    cases hU p hpU with
    | intro VA hA =>
      cases hA with
      | intro VB hB =>
        exact hB.2.2.2.2 q (h1 VA hB.1 hB.2.2.1) (h2 VB hB.2.1 hB.2.2.2.1)

theorem prod_X0_SigmaP_not_strongDSpace : ¬ IsStrongDSpace (ProdSpace X0 SigmaP) := by
  intro hSD
  let D : Set (NatInf × PEl) := fun p => ∃ n : Nat, p = (NatInf.fin n, PEl.a)
  let x0 : NatInf × PEl := (NatInf.fin 0, PEl.b)
  let U : Set (NatInf × PEl) :=
    fun p => ∃ n : Nat, natInfLe (NatInf.fin n) p.1 ∧ p.2 = PEl.z n
  have hD : IsDirected (SpecLe (ProdSpace X0 SigmaP)) D := by
    constructor
    · exact ⟨(NatInf.fin 0, PEl.a), 0, rfl⟩
    · intro p1 p2 hp1 hp2
      cases hp1 with
      | intro m hm =>
        cases hp2 with
        | intro n hn =>
          let k := natMax m n
          refine ⟨(NatInf.fin k, PEl.a), ⟨k, rfl⟩, ?_, ?_⟩
          · rw [hm]
            apply (prodSpace_specLe X0 SigmaP (NatInf.fin m, PEl.a) (NatInf.fin k, PEl.a)).2
            exact ⟨(scottSpace_specLe NatInfPoset (NatInf.fin m) (NatInf.fin k)).2
              (le_natMax_left m n),
              (scottSpace_specLe PPoset PEl.a PEl.a).2 True.intro⟩
          · rw [hn]
            apply (prodSpace_specLe X0 SigmaP (NatInf.fin n, PEl.a) (NatInf.fin k, PEl.a)).2
            exact ⟨(scottSpace_specLe NatInfPoset (NatInf.fin n) (NatInf.fin k)).2
              (le_natMax_right m n),
              (scottSpace_specLe PPoset PEl.a PEl.a).2 True.intro⟩
  have hU : (ProdSpace X0 SigmaP).IsOpen U := by
    intro p hp
    cases hp with
    | intro n hn =>
      refine ⟨fun y => natInfLe (NatInf.fin n) y, fun y => y = PEl.z n,
        X0_isOpen_upsetFin n, sigmaP_isOpen_singleton_z n, hn.1, hn.2, ?_⟩
      intro q hq1 hq2
      exact ⟨n, hq1, hq2⟩
  have hSub : ∀ y, (∀ d, D d → SpecLe (ProdSpace X0 SigmaP) d y) →
      SpecLe (ProdSpace X0 SigmaP) x0 y → U y := by
    intro y hy1 hy2
    have hinf : y.1 = NatInf.infty := by
      cases hy1eq : y.1 with
      | infty => rfl
      | fin m =>
        have hspec := (prodSpace_specLe X0 SigmaP (NatInf.fin (m + 1), PEl.a) y).1
          (hy1 (NatInf.fin (m + 1), PEl.a) ⟨m + 1, rfl⟩)
        have hle : natInfLe (NatInf.fin (m + 1)) y.1 :=
          (scottSpace_specLe NatInfPoset (NatInf.fin (m + 1)) y.1).1 hspec.1
        rw [hy1eq] at hle
        have hbad : m + 1 ≤ m := hle
        omega
    have ha : pLe PEl.a y.2 := by
      have hspec := (prodSpace_specLe X0 SigmaP (NatInf.fin 0, PEl.a) y).1
        (hy1 (NatInf.fin 0, PEl.a) ⟨0, rfl⟩)
      exact (scottSpace_specLe PPoset PEl.a y.2).1 hspec.2
    have hb : pLe PEl.b y.2 := by
      have hspec := (prodSpace_specLe X0 SigmaP x0 y).1 hy2
      exact (scottSpace_specLe PPoset PEl.b y.2).1 hspec.2
    cases hy2eq : y.2 with
    | a =>
      rw [hy2eq] at hb
      exact False.elim hb
    | b =>
      rw [hy2eq] at ha
      exact False.elim ha
    | z k =>
      refine ⟨k, ?_, hy2eq⟩
      rw [hinf]
      exact True.intro
  cases hSD.2 D x0 U hD hU hSub with
  | intro d hd =>
    cases hd.1 with
    | intro m hm =>
      let w : NatInf × PEl := (NatInf.fin m, PEl.z (m + 1))
      have hdw : SpecLe (ProdSpace X0 SigmaP) d w := by
        rw [hm]
        apply (prodSpace_specLe X0 SigmaP (NatInf.fin m, PEl.a) w).2
        exact ⟨(scottSpace_specLe NatInfPoset (NatInf.fin m) (NatInf.fin m)).2 (Nat.le_refl m),
          (scottSpace_specLe PPoset PEl.a (PEl.z (m + 1))).2 True.intro⟩
      have hx0w : SpecLe (ProdSpace X0 SigmaP) x0 w := by
        apply (prodSpace_specLe X0 SigmaP x0 w).2
        exact ⟨(scottSpace_specLe NatInfPoset (NatInf.fin 0) (NatInf.fin m)).2 (Nat.zero_le m),
          (scottSpace_specLe PPoset PEl.b (PEl.z (m + 1))).2 True.intro⟩
      cases hd.2 w hdw hx0w with
      | intro n hn =>
        have hnz : m + 1 = n := pel_z_inj hn.2
        have hle : n ≤ m := hn.1
        omega

/-! ### Arbitrary Indexed Product Space (PiSpace) -/

def PiSpace (I : Type u) (X : I → TopSpace.{v}) : TopSpace.{max u v} where
  Carrier := ∀ i : I, (X i).Carrier
  IsOpen U :=
    ∀ f, U f →
      ∃ L : List (Sigma fun i : I => Set (X i).Carrier),
        (∀ p, InList p L → (X p.1).IsOpen p.2 ∧ p.2 (f p.1)) ∧
        (∀ g, (∀ p, InList p L → p.2 (g p.1)) → U g)
  isOpen_empty := fun _ hf => False.elim hf
  isOpen_univ := fun _ _ => ⟨[], fun _ h => False.elim h, fun _ _ => True.intro⟩
  isOpen_inter U1 U2 h1 h2 := fun f ⟨hf1, hf2⟩ => by
    cases h1 f hf1 with
    | intro L1 hL1 =>
      cases h2 f hf2 with
      | intro L2 hL2 =>
        refine ⟨L1 ++ L2, ?_, ?_⟩
        · intro p hp
          cases (inList_append p L1 L2).1 hp with
          | inl hp1 => exact hL1.1 p hp1
          | inr hp2 => exact hL2.1 p hp2
        · intro g hg
          constructor
          · apply hL1.2
            intro p hp
            exact hg p ((inList_append p L1 L2).2 (Or.inl hp))
          · apply hL2.2
            intro p hp
            exact hg p ((inList_append p L1 L2).2 (Or.inr hp))
  isOpen_sUnion F hF := fun f ⟨U, hFU, hfU⟩ => by
    cases hF U hFU f hfU with
    | intro L hL =>
      exact ⟨L, hL.1, fun g hg => ⟨U, hFU, hL.2 g hg⟩⟩

theorem piSpace_continuous_proj {I : Type u} (X : I → TopSpace.{v}) (j : I) :
    Continuous (PiSpace I X) (X j) (fun f => f j) := by
  intro W hW f hfj
  refine ⟨[⟨j, W⟩], ?_, ?_⟩
  · intro p hp
    cases hp with
    | inl hpeq =>
      rw [hpeq]
      exact ⟨hW, hfj⟩
    | inr hfalse =>
      exact False.elim hfalse
  · intro g hg
    exact hg ⟨j, W⟩ (Or.inl rfl)

theorem piSpace_specLe {I : Type u} (X : I → TopSpace.{v})
    (f g : (PiSpace I X).Carrier) :
    SpecLe (PiSpace I X) f g ↔ ∀ i, SpecLe (X i) (f i) (g i) := by
  constructor
  · intro hfg i W hW hfi
    exact hfg (fun h => W (h i)) (piSpace_continuous_proj X i W hW) hfi
  · intro hfg U hU hfU
    cases hU f hfU with
    | intro L hL =>
      apply hL.2 g
      intro p hp
      exact hfg p.1 p.2 (hL.1 p hp).1 (hL.1 p hp).2

theorem piSpace_isT0 {I : Type u} (X : I → TopSpace.{v}) (hT0 : ∀ i, IsT0 (X i)) :
    IsT0 (PiSpace I X) := by
  intro f g hfg
  funext i
  apply hT0 i (f i) (g i)
  intro W hW
  exact hfg (fun h => W (h i)) (piSpace_continuous_proj X i W hW)

private def boxListPreimage {I : Type u} {X : I → TopSpace.{v}} {Z : TopSpace.{w}}
    (ϕ : Z.Carrier → ∀ i, (X i).Carrier) :
    List (Sigma fun i : I => Set (X i).Carrier) → Set Z.Carrier
  | [] => fun _ => True
  | p :: ps => fun z => p.2 (ϕ z p.1) ∧ boxListPreimage ϕ ps z

private theorem boxListPreimage_isOpen {I : Type u} {X : I → TopSpace.{v}} {Z : TopSpace.{w}}
    (ϕ : Z.Carrier → ∀ i, (X i).Carrier)
    (hϕ : ∀ i, Continuous Z (X i) (fun z => ϕ z i))
    (L : List (Sigma fun i : I => Set (X i).Carrier))
    (hL : ∀ p, InList p L → (X p.1).IsOpen p.2) :
    Z.IsOpen (boxListPreimage ϕ L) := by
  induction L with
  | nil => exact Z.isOpen_univ
  | cons p ps ih =>
    apply Z.isOpen_inter
    · exact hϕ p.1 p.2 (hL p (Or.inl rfl))
    · exact ih (fun q hq => hL q (Or.inr hq))

private theorem boxListPreimage_of_mem {I : Type u} {X : I → TopSpace.{v}} {Z : TopSpace.{w}}
    (ϕ : Z.Carrier → ∀ i, (X i).Carrier)
    (L : List (Sigma fun i : I => Set (X i).Carrier))
    (z : Z.Carrier)
    (hz : ∀ p, InList p L → p.2 (ϕ z p.1)) :
    boxListPreimage ϕ L z := by
  induction L with
  | nil => exact True.intro
  | cons p ps ih =>
    exact ⟨hz p (Or.inl rfl), ih (fun q hq => hz q (Or.inr hq))⟩

private theorem boxListPreimage_to_mem {I : Type u} {X : I → TopSpace.{v}} {Z : TopSpace.{w}}
    (ϕ : Z.Carrier → ∀ i, (X i).Carrier)
    (L : List (Sigma fun i : I => Set (X i).Carrier))
    (z : Z.Carrier)
    (hz : boxListPreimage ϕ L z) :
    ∀ p, InList p L → p.2 (ϕ z p.1) := by
  induction L with
  | nil =>
    intro _ hp
    exact False.elim hp
  | cons p ps ih =>
    intro q hq
    cases hq with
    | inl hqp =>
      rw [hqp]
      exact hz.1
    | inr hqps =>
      exact ih hz.2 q hqps

theorem piSpace_continuous_pair {I : Type u} {X : I → TopSpace.{v}} {Z : TopSpace.{w}}
    (ϕ : Z.Carrier → ∀ i, (X i).Carrier)
    (hϕ : ∀ i, Continuous Z (X i) (fun z => ϕ z i)) :
    Continuous Z (PiSpace I X) ϕ := by
  intro U hU
  let F : Set (Set Z.Carrier) := fun B => Z.IsOpen B ∧ ∀ z, B z → U (ϕ z)
  have hF : ∀ B, F B → Z.IsOpen B := fun _ hB => hB.1
  have hEq : (fun z => U (ϕ z)) = (fun z => ∃ B, F B ∧ B z) := by
    funext z
    apply propext
    constructor
    · intro hz
      cases hU (ϕ z) hz with
      | intro L hL =>
        refine ⟨boxListPreimage ϕ L, ⟨?_, ?_⟩, ?_⟩
        · exact boxListPreimage_isOpen ϕ hϕ L (fun p hp => (hL.1 p hp).1)
        · intro z' hz'
          exact hL.2 (ϕ z') (boxListPreimage_to_mem ϕ L z' hz')
        · exact boxListPreimage_of_mem ϕ L z (fun p hp => (hL.1 p hp).2)
    · intro hz
      cases hz with
      | intro B hB => exact hB.1.2 z hB.2
  rw [hEq]
  exact Z.isOpen_sUnion F hF

def twoSpaces : Bool → TopSpace.{0}
  | true => X0
  | false => SigmaP

private def piSeq (n : Nat) : ∀ b : Bool, (twoSpaces b).Carrier
  | true => NatInf.fin n
  | false => PEl.a

private def piBase : ∀ b : Bool, (twoSpaces b).Carrier
  | true => NatInf.fin 0
  | false => PEl.b

private def piWitness (m : Nat) : ∀ b : Bool, (twoSpaces b).Carrier
  | true => NatInf.fin m
  | false => PEl.z (m + 1)

private def twoSpacesRect (n : Nat) : ∀ b : Bool, Set (twoSpaces b).Carrier
  | true => fun y => natInfLe (NatInf.fin n) y
  | false => fun y => y = PEl.z n

private theorem twoSpacesRect_isOpen (n : Nat) :
    ∀ b : Bool, (twoSpaces b).IsOpen (twoSpacesRect n b)
  | true => X0_isOpen_upsetFin n
  | false => sigmaP_isOpen_singleton_z n

theorem twoSpaces_all_strongDSpace : ∀ b : Bool, IsStrongDSpace (twoSpaces b)
  | true => X0_isStrongDSpace
  | false => sigmaP_isStrongDSpace

theorem piSpace_twoSpaces_not_strongDSpace :
    ¬ IsStrongDSpace (PiSpace Bool twoSpaces) := by
  intro hSD
  let D : Set (PiSpace Bool twoSpaces).Carrier := fun f => ∃ n : Nat, f = piSeq n
  let U : Set (PiSpace Bool twoSpaces).Carrier :=
    fun f => ∃ n : Nat, natInfLe (NatInf.fin n) (f true) ∧ f false = PEl.z n
  have hD : IsDirected (SpecLe (PiSpace Bool twoSpaces)) D := by
    constructor
    · exact ⟨piSeq 0, 0, rfl⟩
    · intro f1 f2 hf1 hf2
      cases hf1 with
      | intro m hm =>
        cases hf2 with
        | intro n hn =>
          let k := natMax m n
          refine ⟨piSeq k, ⟨k, rfl⟩, ?_, ?_⟩
          · rw [hm]
            apply (piSpace_specLe twoSpaces (piSeq m) (piSeq k)).2
            intro b
            cases b with
            | true =>
              exact (scottSpace_specLe NatInfPoset (NatInf.fin m) (NatInf.fin k)).2
                (le_natMax_left m n)
            | false =>
              exact (scottSpace_specLe PPoset PEl.a PEl.a).2 True.intro
          · rw [hn]
            apply (piSpace_specLe twoSpaces (piSeq n) (piSeq k)).2
            intro b
            cases b with
            | true =>
              exact (scottSpace_specLe NatInfPoset (NatInf.fin n) (NatInf.fin k)).2
                (le_natMax_right m n)
            | false =>
              exact (scottSpace_specLe PPoset PEl.a PEl.a).2 True.intro
  have hU : (PiSpace Bool twoSpaces).IsOpen U := by
    intro f hf
    cases hf with
    | intro n hn =>
      refine ⟨[⟨true, twoSpacesRect n true⟩, ⟨false, twoSpacesRect n false⟩], ?_, ?_⟩
      · intro p hp
        cases hp with
        | inl hp1 =>
          rw [hp1]
          exact ⟨twoSpacesRect_isOpen n true, hn.1⟩
        | inr hp2 =>
          cases hp2 with
          | inl hp2' =>
            rw [hp2']
            exact ⟨twoSpacesRect_isOpen n false, hn.2⟩
          | inr hfalse => exact False.elim hfalse
      · intro g hg
        exact ⟨n, hg ⟨true, twoSpacesRect n true⟩ (Or.inl rfl),
          hg ⟨false, twoSpacesRect n false⟩ (Or.inr (Or.inl rfl))⟩
  have hSub : ∀ y, (∀ d, D d → SpecLe (PiSpace Bool twoSpaces) d y) →
      SpecLe (PiSpace Bool twoSpaces) piBase y → U y := by
    intro y hy1 hy2
    have hinf : y true = NatInf.infty := by
      cases hy1eq : y true with
      | infty => rfl
      | fin m =>
        have hspec := (piSpace_specLe twoSpaces (piSeq (m + 1)) y).1
          (hy1 (piSeq (m + 1)) ⟨m + 1, rfl⟩) true
        have hle : natInfLe (NatInf.fin (m + 1)) (y true) :=
          (scottSpace_specLe NatInfPoset (NatInf.fin (m + 1)) (y true)).1 hspec
        rw [hy1eq] at hle
        have hbad : m + 1 ≤ m := hle
        omega
    have ha : pLe PEl.a (y false) := by
      have hspec := (piSpace_specLe twoSpaces (piSeq 0) y).1
        (hy1 (piSeq 0) ⟨0, rfl⟩) false
      exact (scottSpace_specLe PPoset PEl.a (y false)).1 hspec
    have hb : pLe PEl.b (y false) := by
      have hspec := (piSpace_specLe twoSpaces piBase y).1 hy2 false
      exact (scottSpace_specLe PPoset PEl.b (y false)).1 hspec
    cases hy2eq : y false with
    | a =>
      rw [hy2eq] at hb
      exact False.elim hb
    | b =>
      rw [hy2eq] at ha
      exact False.elim ha
    | z k =>
      refine ⟨k, ?_, hy2eq⟩
      rw [hinf]
      exact True.intro
  cases hSD.2 D piBase U hD hU hSub with
  | intro d hd =>
    cases hd.1 with
    | intro m hm =>
      have hdw : SpecLe (PiSpace Bool twoSpaces) d (piWitness m) := by
        rw [hm]
        apply (piSpace_specLe twoSpaces (piSeq m) (piWitness m)).2
        intro b
        cases b with
        | true =>
          exact (scottSpace_specLe NatInfPoset (NatInf.fin m) (NatInf.fin m)).2 (Nat.le_refl m)
        | false =>
          exact (scottSpace_specLe PPoset PEl.a (PEl.z (m + 1))).2 True.intro
      have hbw : SpecLe (PiSpace Bool twoSpaces) piBase (piWitness m) := by
        apply (piSpace_specLe twoSpaces piBase (piWitness m)).2
        intro b
        cases b with
        | true =>
          exact (scottSpace_specLe NatInfPoset (NatInf.fin 0) (NatInf.fin m)).2 (Nat.zero_le m)
        | false =>
          exact (scottSpace_specLe PPoset PEl.b (PEl.z (m + 1))).2 True.intro
      cases hd.2 (piWitness m) hdw hbw with
      | intro n hn =>
        have hnz : m + 1 = n := pel_z_inj hn.2
        have hle : n ≤ m := hn.1
        omega

/-- Negative answer to Question 8.10 (\label{strong d-space prod question}, prompt ref Q8.9). -/
theorem question_8_10_answer :
    ¬ (∀ (I : Type 0) (F : I → TopSpace.{0}),
        (∀ i, IsStrongDSpace (F i)) → IsStrongDSpace (PiSpace I F)) := by
  intro hAll
  exact piSpace_twoSpaces_not_strongDSpace (hAll Bool twoSpaces twoSpaces_all_strongDSpace)

theorem question_8_10_binary_counterexample :
    IsStrongDSpace X0 ∧ IsStrongDSpace SigmaP ∧ ¬ IsStrongDSpace (ProdSpace X0 SigmaP) :=
  ⟨X0_isStrongDSpace, sigmaP_isStrongDSpace, prod_X0_SigmaP_not_strongDSpace⟩

/-! ## Disjoint Union and Pointwise Function Space (Question 8.11 / prompt ref Q8.10) -/

def DisjointUnion (A : TopSpace.{u}) (B : TopSpace.{v}) : TopSpace.{max u v} where
  Carrier := Sum A.Carrier B.Carrier
  IsOpen U := A.IsOpen (fun a => U (Sum.inl a)) ∧ B.IsOpen (fun b => U (Sum.inr b))
  isOpen_empty := ⟨A.isOpen_empty, B.isOpen_empty⟩
  isOpen_univ := ⟨A.isOpen_univ, B.isOpen_univ⟩
  isOpen_inter U V hU hV :=
    ⟨A.isOpen_inter _ _ hU.1 hV.1, B.isOpen_inter _ _ hU.2 hV.2⟩
  isOpen_sUnion F hF := by
    constructor
    · have hEq : (fun a => ∃ U, F U ∧ U (Sum.inl a)) =
          (fun a => ∃ UA : Set A.Carrier, (∃ U, F U ∧ UA = fun x => U (Sum.inl x)) ∧ UA a) := by
        funext a
        apply propext
        constructor
        · intro ⟨U, hFU, ha⟩
          exact ⟨fun x => U (Sum.inl x), ⟨U, hFU, rfl⟩, ha⟩
        · intro ⟨UA, ⟨U, hFU, hUeq⟩, ha⟩
          rw [hUeq] at ha
          exact ⟨U, hFU, ha⟩
      rw [hEq]
      apply A.isOpen_sUnion
      intro UA ⟨U, hFU, hUeq⟩
      rw [hUeq]
      exact (hF U hFU).1
    · have hEq : (fun b => ∃ U, F U ∧ U (Sum.inr b)) =
          (fun b => ∃ UB : Set B.Carrier, (∃ U, F U ∧ UB = fun y => U (Sum.inr y)) ∧ UB b) := by
        funext b
        apply propext
        constructor
        · intro ⟨U, hFU, hb⟩
          exact ⟨fun y => U (Sum.inr y), ⟨U, hFU, rfl⟩, hb⟩
        · intro ⟨UB, ⟨U, hFU, hUeq⟩, hb⟩
          rw [hUeq] at hb
          exact ⟨U, hFU, hb⟩
      rw [hEq]
      apply B.isOpen_sUnion
      intro UB ⟨U, hFU, hUeq⟩
      rw [hUeq]
      exact (hF U hFU).2

theorem disjointUnion_isT0 {A : TopSpace.{u}} {B : TopSpace.{v}}
    (hA : IsT0 A) (hB : IsT0 B) : IsT0 (DisjointUnion A B) := by
  intro x y hxy
  cases x with
  | inl a1 =>
    cases y with
    | inl a2 =>
      apply congrArg Sum.inl
      apply hA a1 a2
      intro UA hUA
      let U : Set (Sum A.Carrier B.Carrier) := fun z =>
        match z with
        | Sum.inl a => UA a
        | Sum.inr _ => False
      have hU : (DisjointUnion A B).IsOpen U := ⟨hUA, B.isOpen_empty⟩
      exact hxy U hU
    | inr b2 =>
      let U : Set (Sum A.Carrier B.Carrier) := fun z =>
        match z with
        | Sum.inl _ => True
        | Sum.inr _ => False
      have hU : (DisjointUnion A B).IsOpen U := ⟨A.isOpen_univ, B.isOpen_empty⟩
      exact False.elim ((hxy U hU).1 True.intro)
  | inr b1 =>
    cases y with
    | inl a2 =>
      let U : Set (Sum A.Carrier B.Carrier) := fun z =>
        match z with
        | Sum.inl _ => False
        | Sum.inr _ => True
      have hU : (DisjointUnion A B).IsOpen U := ⟨A.isOpen_empty, B.isOpen_univ⟩
      exact False.elim ((hxy U hU).1 True.intro)
    | inr b2 =>
      apply congrArg Sum.inr
      apply hB b1 b2
      intro UB hUB
      let U : Set (Sum A.Carrier B.Carrier) := fun z =>
        match z with
        | Sum.inl _ => False
        | Sum.inr b => UB b
      have hU : (DisjointUnion A B).IsOpen U := ⟨A.isOpen_empty, hUB⟩
      exact hxy U hU

theorem disjointUnion_specLe (A : TopSpace.{u}) (B : TopSpace.{v})
    (x y : Sum A.Carrier B.Carrier) :
    SpecLe (DisjointUnion A B) x y ↔
      match x, y with
      | Sum.inl a1, Sum.inl a2 => SpecLe A a1 a2
      | Sum.inr b1, Sum.inr b2 => SpecLe B b1 b2
      | _, _ => False := by
  cases x with
  | inl a1 =>
    cases y with
    | inl a2 =>
      constructor
      · intro h UA hUA ha1
        let U : Set (Sum A.Carrier B.Carrier) := fun z =>
          match z with
          | Sum.inl a => UA a
          | Sum.inr _ => False
        exact h U ⟨hUA, B.isOpen_empty⟩ ha1
      · intro h U hU ha1
        exact h (fun a => U (Sum.inl a)) hU.1 ha1
    | inr b2 =>
      constructor
      · intro h
        let U : Set (Sum A.Carrier B.Carrier) := fun z =>
          match z with
          | Sum.inl _ => True
          | Sum.inr _ => False
        exact h U ⟨A.isOpen_univ, B.isOpen_empty⟩ True.intro
      · intro h
        exact False.elim h
  | inr b1 =>
    cases y with
    | inl a2 =>
      constructor
      · intro h
        let U : Set (Sum A.Carrier B.Carrier) := fun z =>
          match z with
          | Sum.inl _ => False
          | Sum.inr _ => True
        exact h U ⟨A.isOpen_empty, B.isOpen_univ⟩ True.intro
      · intro h
        exact False.elim h
    | inr b2 =>
      constructor
      · intro h UB hUB hb1
        let U : Set (Sum A.Carrier B.Carrier) := fun z =>
          match z with
          | Sum.inl _ => False
          | Sum.inr b => UB b
        exact h U ⟨A.isOpen_empty, hUB⟩ hb1
      · intro h U hU hb1
        exact h (fun b => U (Sum.inr b)) hU.2 hb1

theorem disjointUnion_isStrongDSpace {A : TopSpace.{u}} {B : TopSpace.{v}}
    (hA : IsStrongDSpace A) (hB : IsStrongDSpace B) :
    IsStrongDSpace (DisjointUnion A B) := by
  refine ⟨disjointUnion_isT0 hA.1 hB.1, ?_⟩
  intro D x U hD hU hSub
  cases hD.1 with
  | intro d0 hd0 =>
    cases d0 with
    | inl a0 =>
      have hallL : ∀ d, D d → ∃ a0', d = Sum.inl a0' := by
        intro d hd
        cases hD.2 (Sum.inl a0) d hd0 hd with
        | intro u hu =>
          have hua : ∃ au, u = Sum.inl au := by
            cases u with
            | inl au => exact ⟨au, rfl⟩
            | inr bu =>
              exact False.elim ((disjointUnion_specLe A B (Sum.inl a0) (Sum.inr bu)).1 hu.2.1)
          cases hua with
          | intro au hau =>
            cases d with
            | inl ad => exact ⟨ad, rfl⟩
            | inr bd =>
              have hbad : SpecLe (DisjointUnion A B) (Sum.inr bd) (Sum.inl au) := by
                rw [← hau]
                exact hu.2.2
              exact False.elim ((disjointUnion_specLe A B (Sum.inr bd) (Sum.inl au)).1 hbad)
      let DA : Set A.Carrier := fun a0' => D (Sum.inl a0')
      have hDA : IsDirected (SpecLe A) DA := by
        constructor
        · exact ⟨a0, hd0⟩
        · intro a1 a2 ha1 ha2
          cases hD.2 (Sum.inl a1) (Sum.inl a2) ha1 ha2 with
          | intro u hu =>
            cases hallL u hu.1 with
            | intro au hau =>
              rw [hau] at hu
              refine ⟨au, hu.1,
                (disjointUnion_specLe A B (Sum.inl a1) (Sum.inl au)).1 hu.2.1,
                (disjointUnion_specLe A B (Sum.inl a2) (Sum.inl au)).1 hu.2.2⟩
      cases x with
      | inr bx =>
        refine ⟨Sum.inl a0, hd0, ?_⟩
        intro y hy1 hy2
        cases y with
        | inl ay => exact False.elim ((disjointUnion_specLe A B (Sum.inr bx) (Sum.inl ay)).1 hy2)
        | inr by_ => exact False.elim ((disjointUnion_specLe A B (Sum.inl a0) (Sum.inr by_)).1 hy1)
      | inl ax =>
        have hSubA : ∀ ay, (∀ a0', DA a0' → SpecLe A a0' ay) → SpecLe A ax ay → U (Sum.inl ay) := by
          intro ay hay1 hay2
          apply hSub (Sum.inl ay)
          · intro d hd
            cases hallL d hd with
            | intro ad had =>
              rw [had]
              apply (disjointUnion_specLe A B (Sum.inl ad) (Sum.inl ay)).2
              apply hay1 ad
              dsimp only [DA]
              rw [← had]
              exact hd
          · exact (disjointUnion_specLe A B (Sum.inl ax) (Sum.inl ay)).2 hay2
        cases hA.2 DA ax (fun a0' => U (Sum.inl a0')) hDA hU.1 hSubA with
        | intro ad had =>
          refine ⟨Sum.inl ad, had.1, ?_⟩
          intro y hy1 hy2
          cases y with
          | inr by_ => exact False.elim ((disjointUnion_specLe A B (Sum.inl ad) (Sum.inr by_)).1 hy1)
          | inl ay =>
            exact had.2 ay
              ((disjointUnion_specLe A B (Sum.inl ad) (Sum.inl ay)).1 hy1)
              ((disjointUnion_specLe A B (Sum.inl ax) (Sum.inl ay)).1 hy2)
    | inr b0 =>
      have hallR : ∀ d, D d → ∃ b0', d = Sum.inr b0' := by
        intro d hd
        cases hD.2 (Sum.inr b0) d hd0 hd with
        | intro u hu =>
          have hub : ∃ bu, u = Sum.inr bu := by
            cases u with
            | inr bu => exact ⟨bu, rfl⟩
            | inl au =>
              exact False.elim ((disjointUnion_specLe A B (Sum.inr b0) (Sum.inl au)).1 hu.2.1)
          cases hub with
          | intro bu hbu =>
            cases d with
            | inr bd => exact ⟨bd, rfl⟩
            | inl ad =>
              have hbad : SpecLe (DisjointUnion A B) (Sum.inl ad) (Sum.inr bu) := by
                rw [← hbu]
                exact hu.2.2
              exact False.elim ((disjointUnion_specLe A B (Sum.inl ad) (Sum.inr bu)).1 hbad)
      let DB : Set B.Carrier := fun b0' => D (Sum.inr b0')
      have hDB : IsDirected (SpecLe B) DB := by
        constructor
        · exact ⟨b0, hd0⟩
        · intro b1 b2 hb1 hb2
          cases hD.2 (Sum.inr b1) (Sum.inr b2) hb1 hb2 with
          | intro u hu =>
            cases hallR u hu.1 with
            | intro bu hbu =>
              rw [hbu] at hu
              refine ⟨bu, hu.1,
                (disjointUnion_specLe A B (Sum.inr b1) (Sum.inr bu)).1 hu.2.1,
                (disjointUnion_specLe A B (Sum.inr b2) (Sum.inr bu)).1 hu.2.2⟩
      cases x with
      | inl ax =>
        refine ⟨Sum.inr b0, hd0, ?_⟩
        intro y hy1 hy2
        cases y with
        | inl ay => exact False.elim ((disjointUnion_specLe A B (Sum.inr b0) (Sum.inl ay)).1 hy1)
        | inr by_ => exact False.elim ((disjointUnion_specLe A B (Sum.inl ax) (Sum.inr by_)).1 hy2)
      | inr bx =>
        have hSubB : ∀ by_, (∀ b0', DB b0' → SpecLe B b0' by_) → SpecLe B bx by_ → U (Sum.inr by_) := by
          intro by_ hby1 hby2
          apply hSub (Sum.inr by_)
          · intro d hd
            cases hallR d hd with
            | intro bd hbd =>
              rw [hbd]
              apply (disjointUnion_specLe A B (Sum.inr bd) (Sum.inr by_)).2
              apply hby1 bd
              dsimp only [DB]
              rw [← hbd]
              exact hd
          · exact (disjointUnion_specLe A B (Sum.inr bx) (Sum.inr by_)).2 hby2
        cases hB.2 DB bx (fun b0' => U (Sum.inr b0')) hDB hU.2 hSubB with
        | intro bd hbd =>
          refine ⟨Sum.inr bd, hbd.1, ?_⟩
          intro y hy1 hy2
          cases y with
          | inl ay => exact False.elim ((disjointUnion_specLe A B (Sum.inr bd) (Sum.inl ay)).1 hy1)
          | inr by_ =>
            exact hbd.2 by_
              ((disjointUnion_specLe A B (Sum.inr bd) (Sum.inr by_)).1 hy1)
              ((disjointUnion_specLe A B (Sum.inr bx) (Sum.inr by_)).1 hy2)

/-- Function space Top_0(X, Y) equipped with the pointwise convergence topology. -/
def PointwiseFunctionSpace (X : TopSpace.{u}) (Y : TopSpace.{v}) : TopSpace.{max u v} where
  Carrier := Subtype (Continuous X Y)
  IsOpen U :=
    ∀ f, U f →
      ∃ L : List (X.Carrier × Set Y.Carrier),
        (∀ p, InList p L → Y.IsOpen p.2 ∧ p.2 (f.1 p.1)) ∧
        (∀ g, (∀ p, InList p L → p.2 (g.1 p.1)) → U g)
  isOpen_empty := fun _ hf => False.elim hf
  isOpen_univ := fun _ _ => ⟨[], fun _ h => False.elim h, fun _ _ => True.intro⟩
  isOpen_inter U1 U2 h1 h2 := fun f ⟨hf1, hf2⟩ => by
    cases h1 f hf1 with
    | intro L1 hL1 =>
      cases h2 f hf2 with
      | intro L2 hL2 =>
        refine ⟨L1 ++ L2, ?_, ?_⟩
        · intro p hp
          cases (inList_append p L1 L2).1 hp with
          | inl hp1 => exact hL1.1 p hp1
          | inr hp2 => exact hL2.1 p hp2
        · intro g hg
          constructor
          · apply hL1.2
            intro p hp
            exact hg p ((inList_append p L1 L2).2 (Or.inl hp))
          · apply hL2.2
            intro p hp
            exact hg p ((inList_append p L1 L2).2 (Or.inr hp))
  isOpen_sUnion F hF := fun f ⟨U, hFU, hfU⟩ => by
    cases hF U hFU f hfU with
    | intro L hL =>
      exact ⟨L, hL.1, fun g hg => ⟨U, hFU, hL.2 g hg⟩⟩

theorem pointwise_isOpen_eval {X : TopSpace.{u}} {Y : TopSpace.{v}}
    (x : X.Carrier) (W : Set Y.Carrier) (hW : Y.IsOpen W) :
    (PointwiseFunctionSpace X Y).IsOpen (fun f => W (f.1 x)) := by
  intro f hfx
  refine ⟨[(x, W)], ?_, ?_⟩
  · intro p hp
    cases hp with
    | inl hpeq =>
      rw [hpeq]
      exact ⟨hW, hfx⟩
    | inr hfalse => exact False.elim hfalse
  · intro g hg
    exact hg (x, W) (Or.inl rfl)

theorem pointwise_specLe (X : TopSpace.{u}) (Y : TopSpace.{v})
    (f g : (PointwiseFunctionSpace X Y).Carrier) :
    SpecLe (PointwiseFunctionSpace X Y) f g ↔ ∀ x, SpecLe Y (f.1 x) (g.1 x) := by
  constructor
  · intro hfg x W hW hfx
    exact hfg (fun h => W (h.1 x)) (pointwise_isOpen_eval x W hW) hfx
  · intro hfg U hU hfU
    cases hU f hfU with
    | intro L hL =>
      apply hL.2 g
      intro p hp
      exact hfg p.1 p.2 (hL.1 p hp).1 (hL.1 p hp).2

theorem pointwise_isT0 {X : TopSpace.{u}} {Y : TopSpace.{v}} (hY : IsT0 Y) :
    IsT0 (PointwiseFunctionSpace X Y) := by
  intro f g hfg
  have hval : f.1 = g.1 := by
    funext x
    apply hY (f.1 x) (g.1 x)
    intro W hW
    exact hfg (fun h => W (h.1 x)) (pointwise_isOpen_eval x W hW)
  cases f with
  | mk f1 hf1 =>
    cases g with
    | mk g1 hg1 =>
      dsimp only at hval
      cases hval
      rfl

def DiscreteBool : TopSpace.{0} where
  Carrier := Bool
  IsOpen _ := True
  isOpen_empty := True.intro
  isOpen_univ := True.intro
  isOpen_inter _ _ _ _ := True.intro
  isOpen_sUnion _ _ := True.intro

theorem discreteBool_isT0 : IsT0 DiscreteBool := by
  intro x y hxy
  cases x with
  | true =>
    cases y with
    | true => rfl
    | false =>
      have h := (hxy (fun b0 => b0 = true) True.intro).1 rfl
      cases h
  | false =>
    cases y with
    | true =>
      have h := (hxy (fun b0 => b0 = false) True.intro).1 rfl
      cases h
    | false => rfl

abbrev Y0 : TopSpace.{0} := DisjointUnion X0 SigmaP

theorem Y0_isStrongDSpace : IsStrongDSpace Y0 :=
  disjointUnion_isStrongDSpace X0_isStrongDSpace sigmaP_isStrongDSpace

private def fnSeqMap (n : Nat) : Bool → Y0.Carrier
  | true => Sum.inl (NatInf.fin n)
  | false => Sum.inr PEl.a

private def fnBaseMap : Bool → Y0.Carrier
  | true => Sum.inl (NatInf.fin 0)
  | false => Sum.inr PEl.b

private def fnWitnessMap (m : Nat) : Bool → Y0.Carrier
  | true => Sum.inl (NatInf.fin m)
  | false => Sum.inr (PEl.z (m + 1))

private def fnSeq (n : Nat) : (PointwiseFunctionSpace DiscreteBool Y0).Carrier :=
  ⟨fnSeqMap n, fun _ _ => True.intro⟩

private def fnBase : (PointwiseFunctionSpace DiscreteBool Y0).Carrier :=
  ⟨fnBaseMap, fun _ _ => True.intro⟩

private def fnWitness (m : Nat) : (PointwiseFunctionSpace DiscreteBool Y0).Carrier :=
  ⟨fnWitnessMap m, fun _ _ => True.intro⟩

private theorem Y0_isOpen_inl_upsetFin (n : Nat) :
    Y0.IsOpen (fun y => ∃ k : NatInf, y = Sum.inl k ∧ natInfLe (NatInf.fin n) k) := by
  constructor
  · have hEq : (fun a0 : NatInf => ∃ k : NatInf,
        (Sum.inl a0 : Sum NatInf PEl) = Sum.inl k ∧ natInfLe (NatInf.fin n) k) =
        (fun a0 : NatInf => natInfLe (NatInf.fin n) a0) := by
      funext a0
      apply propext
      constructor
      · intro ⟨k, hk, hle⟩
        have hka : a0 = k := sum_inl_inj hk
        rw [hka]
        exact hle
      · intro hle
        exact ⟨a0, rfl, hle⟩
    exact Eq.mpr (congrArg X0.IsOpen hEq) (X0_isOpen_upsetFin n)
  · have hEq : (fun b0 : PEl => ∃ k : NatInf,
        (Sum.inr b0 : Sum NatInf PEl) = Sum.inl k ∧ natInfLe (NatInf.fin n) k) =
        (fun _ => False) := by
      funext b0
      apply propext
      constructor
      · intro ⟨k, hk, _⟩
        cases hk
      · intro h
        exact False.elim h
    exact Eq.mpr (congrArg SigmaP.IsOpen hEq) SigmaP.isOpen_empty

private theorem Y0_isOpen_inr_singleton_z (n : Nat) :
    Y0.IsOpen (fun y => y = Sum.inr (PEl.z n)) := by
  constructor
  · have hEq : (fun a0 : NatInf => (Sum.inl a0 : Sum NatInf PEl) = Sum.inr (PEl.z n)) =
        (fun _ => False) := by
      funext a0
      apply propext
      constructor
      · intro h; cases h
      · intro h; exact False.elim h
    exact Eq.mpr (congrArg X0.IsOpen hEq) X0.isOpen_empty
  · have hEq : (fun b0 : PEl => (Sum.inr b0 : Sum NatInf PEl) = Sum.inr (PEl.z n)) =
        (fun b0 : PEl => b0 = PEl.z n) := by
      funext b0
      apply propext
      constructor
      · intro h; exact sum_inr_inj h
      · intro h; exact congrArg Sum.inr h
    exact Eq.mpr (congrArg SigmaP.IsOpen hEq) (sigmaP_isOpen_singleton_z n)

theorem pointwise_DiscreteBool_Y0_not_strongDSpace :
    ¬ IsStrongDSpace (PointwiseFunctionSpace DiscreteBool Y0) := by
  intro hSD
  let D : Set (PointwiseFunctionSpace DiscreteBool Y0).Carrier := fun f => ∃ n : Nat, f = fnSeq n
  let U : Set (PointwiseFunctionSpace DiscreteBool Y0).Carrier :=
    fun f => ∃ n : Nat,
      (∃ k : NatInf, f.1 true = Sum.inl k ∧ natInfLe (NatInf.fin n) k) ∧
      f.1 false = Sum.inr (PEl.z n)
  have hD : IsDirected (SpecLe (PointwiseFunctionSpace DiscreteBool Y0)) D := by
    constructor
    · exact ⟨fnSeq 0, 0, rfl⟩
    · intro f1 f2 hf1 hf2
      cases hf1 with
      | intro m hm =>
        cases hf2 with
        | intro n hn =>
          let k := natMax m n
          refine ⟨fnSeq k, ⟨k, rfl⟩, ?_, ?_⟩
          · rw [hm]
            apply (pointwise_specLe DiscreteBool Y0 (fnSeq m) (fnSeq k)).2
            intro b0
            cases b0 with
            | true =>
              dsimp only [fnSeq, fnSeqMap]
              apply (disjointUnion_specLe X0 SigmaP (Sum.inl (NatInf.fin m)) (Sum.inl (NatInf.fin k))).2
              exact (scottSpace_specLe NatInfPoset (NatInf.fin m) (NatInf.fin k)).2
                (le_natMax_left m n)
            | false =>
              dsimp only [fnSeq, fnSeqMap]
              apply (disjointUnion_specLe X0 SigmaP (Sum.inr PEl.a) (Sum.inr PEl.a)).2
              exact (scottSpace_specLe PPoset PEl.a PEl.a).2 True.intro
          · rw [hn]
            apply (pointwise_specLe DiscreteBool Y0 (fnSeq n) (fnSeq k)).2
            intro b0
            cases b0 with
            | true =>
              dsimp only [fnSeq, fnSeqMap]
              apply (disjointUnion_specLe X0 SigmaP (Sum.inl (NatInf.fin n)) (Sum.inl (NatInf.fin k))).2
              exact (scottSpace_specLe NatInfPoset (NatInf.fin n) (NatInf.fin k)).2
                (le_natMax_right m n)
            | false =>
              dsimp only [fnSeq, fnSeqMap]
              apply (disjointUnion_specLe X0 SigmaP (Sum.inr PEl.a) (Sum.inr PEl.a)).2
              exact (scottSpace_specLe PPoset PEl.a PEl.a).2 True.intro
  have hU : (PointwiseFunctionSpace DiscreteBool Y0).IsOpen U := by
    intro f hf
    cases hf with
    | intro n hn =>
      let V1 : Set Y0.Carrier := fun y => ∃ k : NatInf, y = Sum.inl k ∧ natInfLe (NatInf.fin n) k
      let V2 : Set Y0.Carrier := fun y => y = Sum.inr (PEl.z n)
      refine ⟨[(true, V1), (false, V2)], ?_, ?_⟩
      · intro p hp
        cases hp with
        | inl hp1 =>
          rw [hp1]
          exact ⟨Y0_isOpen_inl_upsetFin n, hn.1⟩
        | inr hp2 =>
          cases hp2 with
          | inl hp2' =>
            rw [hp2']
            exact ⟨Y0_isOpen_inr_singleton_z n, hn.2⟩
          | inr hfalse => exact False.elim hfalse
      · intro g hg
        exact ⟨n, hg (true, V1) (Or.inl rfl), hg (false, V2) (Or.inr (Or.inl rfl))⟩
  have hSub : ∀ y, (∀ d, D d → SpecLe (PointwiseFunctionSpace DiscreteBool Y0) d y) →
      SpecLe (PointwiseFunctionSpace DiscreteBool Y0) fnBase y → U y := by
    intro y hy1 hy2
    have hyTrue : y.1 true = Sum.inl NatInf.infty := by
      cases hyt : y.1 true with
      | inr b0 =>
        have hspec := (pointwise_specLe DiscreteBool Y0 (fnSeq 0) y).1 (hy1 (fnSeq 0) ⟨0, rfl⟩) true
        dsimp only [fnSeq, fnSeqMap] at hspec
        rw [hyt] at hspec
        exact False.elim ((disjointUnion_specLe X0 SigmaP (Sum.inl (NatInf.fin 0)) (Sum.inr b0)).1 hspec)
      | inl k =>
        cases k with
        | infty => rfl
        | fin m =>
          have hspec := (pointwise_specLe DiscreteBool Y0 (fnSeq (m + 1)) y).1
            (hy1 (fnSeq (m + 1)) ⟨m + 1, rfl⟩) true
          dsimp only [fnSeq, fnSeqMap] at hspec
          rw [hyt] at hspec
          have hle : natInfLe (NatInf.fin (m + 1)) (NatInf.fin m) :=
            (scottSpace_specLe NatInfPoset (NatInf.fin (m + 1)) (NatInf.fin m)).1
              ((disjointUnion_specLe X0 SigmaP (Sum.inl (NatInf.fin (m + 1))) (Sum.inl (NatInf.fin m))).1 hspec)
          have hbad : m + 1 ≤ m := hle
          omega
    have hyFalse : ∃ k : Nat, y.1 false = Sum.inr (PEl.z k) := by
      cases hyf : y.1 false with
      | inl a0 =>
        have hspec := (pointwise_specLe DiscreteBool Y0 (fnSeq 0) y).1 (hy1 (fnSeq 0) ⟨0, rfl⟩) false
        dsimp only [fnSeq, fnSeqMap] at hspec
        rw [hyf] at hspec
        exact False.elim ((disjointUnion_specLe X0 SigmaP (Sum.inr PEl.a) (Sum.inl a0)).1 hspec)
      | inr p =>
        cases p with
        | a =>
          have hspec := (pointwise_specLe DiscreteBool Y0 fnBase y).1 hy2 false
          dsimp only [fnBase, fnBaseMap] at hspec
          rw [hyf] at hspec
          have hbad : pLe PEl.b PEl.a :=
            (scottSpace_specLe PPoset PEl.b PEl.a).1
              ((disjointUnion_specLe X0 SigmaP (Sum.inr PEl.b) (Sum.inr PEl.a)).1 hspec)
          exact False.elim hbad
        | b =>
          have hspec := (pointwise_specLe DiscreteBool Y0 (fnSeq 0) y).1 (hy1 (fnSeq 0) ⟨0, rfl⟩) false
          dsimp only [fnSeq, fnSeqMap] at hspec
          rw [hyf] at hspec
          have hbad : pLe PEl.a PEl.b :=
            (scottSpace_specLe PPoset PEl.a PEl.b).1
              ((disjointUnion_specLe X0 SigmaP (Sum.inr PEl.a) (Sum.inr PEl.b)).1 hspec)
          exact False.elim hbad
        | z k => exact ⟨k, rfl⟩
    cases hyFalse with
    | intro k hk =>
      exact ⟨k, ⟨NatInf.infty, hyTrue, True.intro⟩, hk⟩
  cases hSD.2 D fnBase U hD hU hSub with
  | intro d hd =>
    cases hd.1 with
    | intro m hm =>
      have hdw : SpecLe (PointwiseFunctionSpace DiscreteBool Y0) d (fnWitness m) := by
        rw [hm]
        apply (pointwise_specLe DiscreteBool Y0 (fnSeq m) (fnWitness m)).2
        intro b0
        cases b0 with
        | true =>
          dsimp only [fnSeq, fnSeqMap, fnWitness, fnWitnessMap]
          apply (disjointUnion_specLe X0 SigmaP (Sum.inl (NatInf.fin m)) (Sum.inl (NatInf.fin m))).2
          exact (scottSpace_specLe NatInfPoset (NatInf.fin m) (NatInf.fin m)).2 (Nat.le_refl m)
        | false =>
          dsimp only [fnSeq, fnSeqMap, fnWitness, fnWitnessMap]
          apply (disjointUnion_specLe X0 SigmaP (Sum.inr PEl.a) (Sum.inr (PEl.z (m + 1)))).2
          exact (scottSpace_specLe PPoset PEl.a (PEl.z (m + 1))).2 True.intro
      have hbw : SpecLe (PointwiseFunctionSpace DiscreteBool Y0) fnBase (fnWitness m) := by
        apply (pointwise_specLe DiscreteBool Y0 fnBase (fnWitness m)).2
        intro b0
        cases b0 with
        | true =>
          dsimp only [fnBase, fnBaseMap, fnWitness, fnWitnessMap]
          apply (disjointUnion_specLe X0 SigmaP (Sum.inl (NatInf.fin 0)) (Sum.inl (NatInf.fin m))).2
          exact (scottSpace_specLe NatInfPoset (NatInf.fin 0) (NatInf.fin m)).2 (Nat.zero_le m)
        | false =>
          dsimp only [fnBase, fnBaseMap, fnWitness, fnWitnessMap]
          apply (disjointUnion_specLe X0 SigmaP (Sum.inr PEl.b) (Sum.inr (PEl.z (m + 1)))).2
          exact (scottSpace_specLe PPoset PEl.b (PEl.z (m + 1))).2 True.intro
      cases hd.2 (fnWitness m) hdw hbw with
      | intro n hn =>
        dsimp only [fnWitness, fnWitnessMap] at hn
        have hnz : m + 1 = n := pel_z_inj (sum_inr_inj hn.2)
        cases hn.1 with
        | intro k hk =>
          have hkinj : NatInf.fin m = k := sum_inl_inj hk.1
          have hle : natInfLe (NatInf.fin n) (NatInf.fin m) := by
            rw [hkinj]
            exact hk.2
          have hbad : n ≤ m := hle
          omega

/-- Negative answer to Question 8.11 (\label{strong d-space function question}, prompt ref Q8.10). -/
theorem question_8_11_answer :
    ¬ (∀ (X Y : TopSpace.{0}), IsT0 X → IsStrongDSpace Y →
        IsStrongDSpace (PointwiseFunctionSpace X Y)) := by
  intro hAll
  exact pointwise_DiscreteBool_Y0_not_strongDSpace
    (hAll DiscreteBool Y0 discreteBool_isT0 Y0_isStrongDSpace)

/-! ## Non-Reflectivity of S-Top_d in Top_0 (Question 8.12 / prompt ref Q8.11) -/

/-- Definition 7.1 (\label{WFtion}) / Question 8.12 (\label{super H-sober reflective question}):
    Reflectivity of S-Top_d in Top_0. -/
def IsStrongDSpaceReflective : Prop :=
  ∀ (X : TopSpace.{u}), IsT0 X →
    ∃ (Xtilde : TopSpace.{u}) (μ : X.Carrier → Xtilde.Carrier),
      IsStrongDSpace Xtilde ∧
      Continuous X Xtilde μ ∧
      ∀ (Y : TopSpace.{u}), IsStrongDSpace Y →
      ∀ (f : X.Carrier → Y.Carrier), Continuous X Y f →
        ∃ (fStar : Xtilde.Carrier → Y.Carrier),
          Continuous Xtilde Y fStar ∧
          (∀ x, fStar (μ x) = f x) ∧
          (∀ g : Xtilde.Carrier → Y.Carrier,
            Continuous Xtilde Y g → (∀ x, g (μ x) = f x) → g = fStar)

theorem no_strongDSpace_reflection_of_counterexample
    (Xtilde : TopSpace.{v})
    (μ : (ProdSpace X0 SigmaP).Carrier → Xtilde.Carrier)
    (hSD : IsStrongDSpace Xtilde)
    (hμ : Continuous (ProdSpace X0 SigmaP) Xtilde μ)
    (hUniv : ∀ (Y : TopSpace.{0}), IsStrongDSpace Y →
      ∀ (f : (ProdSpace X0 SigmaP).Carrier → Y.Carrier),
        Continuous (ProdSpace X0 SigmaP) Y f →
        ∃ fStar : Xtilde.Carrier → Y.Carrier,
          Continuous Xtilde Y fStar ∧ ∀ x, fStar (μ x) = f x) :
    False := by
  cases hUniv X0 X0_isStrongDSpace (fun p => p.1) (prodSpace_continuous_fst X0 SigmaP) with
  | intro π1Star hπ1 =>
    cases hUniv SigmaP sigmaP_isStrongDSpace (fun p => p.2) (prodSpace_continuous_snd X0 SigmaP) with
    | intro π2Star hπ2 =>
      let r : Xtilde.Carrier → (ProdSpace X0 SigmaP).Carrier := fun t => (π1Star t, π2Star t)
      have hr : Continuous Xtilde (ProdSpace X0 SigmaP) r :=
        prodSpace_continuous_pair π1Star π2Star hπ1.1 hπ2.1
      have hretract : ∀ p, r (μ p) = p := by
        intro p
        cases p with
        | mk p1 p2 =>
          dsimp only [r]
          have h1 : π1Star (μ (p1, p2)) = p1 := hπ1.2 (p1, p2)
          have h2 : π2Star (μ (p1, p2)) = p2 := hπ2.2 (p1, p2)
          rw [h1, h2]
      have hProdT0 : IsT0 (ProdSpace X0 SigmaP) :=
        prodSpace_isT0 (scottSpace_isT0 NatInfPoset) (scottSpace_isT0 PPoset)
      exact prod_X0_SigmaP_not_strongDSpace
        (strongDSpace_of_retract hSD hProdT0 r μ hr hμ hretract)

/-- Negative answer to Question 8.12 (\label{super H-sober reflective question}, prompt ref Q8.11). -/
theorem question_8_12_answer : ¬ IsStrongDSpaceReflective.{0} := by
  intro hRefl
  have hProdT0 : IsT0 (ProdSpace X0 SigmaP) :=
    prodSpace_isT0 (scottSpace_isT0 NatInfPoset) (scottSpace_isT0 PPoset)
  cases hRefl (ProdSpace X0 SigmaP) hProdT0 with
  | intro Xtilde hRest =>
    cases hRest with
    | intro μ hProp =>
      exact no_strongDSpace_reflection_of_counterexample Xtilde μ hProp.1 hProp.2.1
        (fun Y hY f hf => by
          cases hProp.2.2 Y hY f hf with
          | intro fStar hfStar => exact ⟨fStar, hfStar.1, hfStar.2.1⟩)

end ARXM30199
