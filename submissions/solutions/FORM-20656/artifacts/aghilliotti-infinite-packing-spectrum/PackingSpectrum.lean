import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Group

open Cardinal Set Ordinal

namespace PackingSpectrum
universe u
variable {G : Type u} [Group G] [Infinite G]

noncomputable abbrev Stage (G : Type u) := (ord (#G)).ToType

noncomputable def enumerate : Stage G ≃ G :=
  Classical.choice (Cardinal.eq.mp (by simp [Stage]))

noncomputable def target (F : Set G) (i : Stage G) : G := by
  classical
  exact if enumerate (G := G) i ∈ F then 1 else enumerate i

omit [Infinite G] in
theorem target_notMem (F : Set G) (h1 : 1 ∉ F) (i : Stage G) : target F i ∉ F := by
  classical
  unfold target
  split <;> assumption

noncomputable def previous (F : Set G) (i : Stage G)
    (f : ∀ j : Stage G, j < i → G) : Set G :=
  {1} ∪ (range (fun j : Iio i => f j.1 j.2) ∪
    range (fun j : Iio i => target F j.1 * f j.1 j.2))

theorem previous_lt (F : Set G) (i : Stage G) (f : ∀ j : Stage G, j < i → G) :
    #(previous F i f) < #G := by
  have hG := Cardinal.aleph0_le_mk G
  have h : #(Iio i) < #G := by
    have h' := Cardinal.mk_Iio_lt i (by simp [Stage, Ordinal.type_toType])
    simpa [Stage] using h'
  unfold previous
  refine (Cardinal.mk_union_le _ _).trans_lt ?_
  rw [Cardinal.mk_singleton]
  apply Cardinal.add_lt_of_lt hG (Cardinal.one_lt_aleph0.trans_le hG)
  exact (Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt hG (Cardinal.mk_range_le.trans_lt h) (Cardinal.mk_range_le.trans_lt h))

theorem exists_fresh (F A : Set G) (hF : #F < #G) (hA : #A < #G) (g : G) :
    ∃ x : G, ∀ a ∈ A, x * a⁻¹ ∉ F ∧ (g*x)*a⁻¹ ∉ F := by
  classical
  let B : Set G := range (fun q : F × A => q.1.val * q.2.val) ∪
    range (fun q : F × A => g⁻¹ * (q.1.val * q.2.val))
  have hG := Cardinal.aleph0_le_mk G
  have hP : #(F × A) < #G := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt hG hF hA
  have hB : #B < #G := (Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt hG (Cardinal.mk_range_le.trans_lt hP) (Cardinal.mk_range_le.trans_lt hP))
  have hx : ∃ x : G, x ∉ B := by
    by_contra! h
    have eq : B = Set.univ := eq_univ_of_forall h
    rw [eq, Cardinal.mk_univ] at hB
    exact (lt_irrefl _ hB)
  obtain ⟨x, hx⟩ := hx
  refine ⟨x, fun a ha => ⟨?_, ?_⟩⟩
  · intro h
    apply hx
    exact Or.inl ⟨(⟨x*a⁻¹,h⟩,⟨a,ha⟩), by simp [mul_assoc]⟩
  · intro h
    apply hx
    exact Or.inr ⟨(⟨(g*x)*a⁻¹,h⟩,⟨a,ha⟩), by simp [mul_assoc]⟩

noncomputable def points (F : Set G) (hF : #F < #G) : Stage G → G :=
  wellFounded_lt.fix fun i prev =>
    Classical.choose (exists_fresh F (previous F i prev) hF (previous_lt F i prev) (target F i))

theorem points_fresh (F : Set G) (hF : #F < #G) (i : Stage G) (a : G)
    (ha : a ∈ previous F i (fun j _ => points F hF j)) :
    points F hF i*a⁻¹ ∉ F ∧ (target F i*points F hF i)*a⁻¹ ∉ F := by
  unfold points at ⊢
  rw [WellFounded.fix_eq]
  exact Classical.choose_spec (exists_fresh F _ hF (previous_lt F i _) (target F i)) a ha

/-- The two points introduced at a stage. -/
noncomputable def stagePoint (F : Set G) (hF : #F < #G) (i : Stage G) : Bool → G
  | false => points F hF i
  | true => target F i * points F hF i

noncomputable def point (F : Set G) (hF : #F < #G) : Option (Stage G × Bool) → G
  | none => 1
  | some (i,b) => stagePoint F hF i b

def differences (A : Set G) : Set G := {g | ∃ a ∈ A, ∃ b ∈ A, a*b⁻¹=g}

omit [Infinite G] in
theorem flip_difference (F : Set G) (hSym : ∀ g ∈ F, g⁻¹ ∈ F) {a b : G}
    (h : a*b⁻¹ ∉ F) : b*a⁻¹ ∉ F := by
  intro h'
  apply h
  simpa using hSym _ h'

theorem stage_fresh (F : Set G) (hF : #F < #G) (i : Stage G) (a : G)
    (ha : a ∈ previous F i (fun j _ => points F hF j)) (b : Bool) :
    stagePoint F hF i b * a⁻¹ ∉ F := by
  have hf := points_fresh F hF i a ha
  cases b
  · exact hf.1
  · exact hf.2

theorem stage_earlier (F : Set G) (hF : #F < #G) {i j : Stage G}
    (h : j < i) (b : Bool) :
    stagePoint F hF j b ∈ previous F i (fun k _ => points F hF k) := by
  cases b
  · exact Or.inr (Or.inl ⟨⟨j,h⟩,rfl⟩)
  · exact Or.inr (Or.inr ⟨⟨j,h⟩,rfl⟩)

theorem same_stage (F : Set G) (hF : #F < #G) (h1 : 1 ∉ F)
    (hSym : ∀ g ∈ F, g⁻¹ ∈ F) (i : Stage G) (b c : Bool) :
    stagePoint F hF i b * (stagePoint F hF i c)⁻¹ ∉ F := by
  have htarget : stagePoint F hF i true * (stagePoint F hF i false)⁻¹ ∉ F := by
    simpa [stagePoint, mul_assoc] using target_notMem F h1 i
  cases b <;> cases c
  · simpa using h1
  · exact flip_difference F hSym htarget
  · exact htarget
  · simpa using h1

theorem avoids (F : Set G) (hF : #F < #G) (h1 : 1 ∉ F) (hSym : ∀ g ∈ F, g⁻¹ ∈ F)
    (i j : Option (Stage G × Bool)) : point F hF i * (point F hF j)⁻¹ ∉ F := by
  cases i with
  | none =>
    cases j with
    | none => simpa [point] using h1
    | some jb =>
      obtain ⟨j,b⟩ := jb
      exact flip_difference F hSym (stage_fresh F hF j 1 (Or.inl rfl) b)
  | some ib =>
    obtain ⟨i,b⟩ := ib
    cases j with
    | none => exact stage_fresh F hF i 1 (Or.inl rfl) b
    | some jc =>
      obtain ⟨j,c⟩ := jc
      rcases lt_trichotomy i j with l|eq|l
      · exact flip_difference F hSym (stage_fresh F hF j _ (stage_earlier F hF l b) c)
      · subst j
        exact same_stage F hF h1 hSym i b c
      · exact stage_fresh F hF i _ (stage_earlier F hF l c) b

/-- Every small symmetric forbidden set disjoint from the identity is exactly a complement of a difference set. -/
theorem realizes_complement (F : Set G) (hF : #F < #G) (h1 : 1 ∉ F)
    (hSym : ∀ g ∈ F, g⁻¹ ∈ F) : ∃ A : Set G, differences A = Fᶜ := by
  classical
  refine ⟨range (point F hF), ?_⟩
  ext g
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
    exact avoids F hF h1 hSym i j
  · intro hg
    let i : Stage G := enumerate.symm g
    have hi : enumerate i = g := Equiv.apply_symm_apply _ _
    have hit : target F i = g := by simp [target,hi,show g ∉ F from hg]
    refine ⟨point F hF (some (i,true)), ⟨_,rfl⟩, point F hF (some (i,false)), ⟨_,rfl⟩, ?_⟩
    change (target F i*points F hF i)*(points F hF i)⁻¹ = g
    rw [hit]
    group

/-- Translation indices in `S` have pairwise disjoint left translates of `A`. -/
def IsPacking (A S : Set G) : Prop :=
  ∀ ⦃s t : G⦄, s ∈ S → t ∈ S → s ≠ t →
    ∀ ⦃x y : G⦄, x ∈ A → y ∈ A → s*x ≠ t*y

omit [Infinite G] in
theorem packing_iff (A S : Set G) : IsPacking A S ↔
    ∀ ⦃s t : G⦄, s ∈ S → t ∈ S → s ≠ t → t⁻¹*s ∉ differences A := by
  constructor
  · intro h s t hs ht hst hd
    obtain ⟨a,ha,b,hb,heq⟩ := hd
    apply h hs ht hst hb ha
    calc
      s*b = t*(t⁻¹*s)*b := by group
      _ = t*a := by rw [← heq]; group
  · intro h s t hs ht hst x y hx hy heq
    apply h hs ht hst
    refine ⟨y,hy,x,hx,?_⟩
    calc
      y*x⁻¹ = t⁻¹*(t*y)*x⁻¹ := by group
      _ = t⁻¹*s := by rw [← heq]; group

/-- The quotient set needed for a given packing, with the identity removed. -/
def forbidden (S : Set G) : Set G :=
  range (fun p : S × S => p.1.val⁻¹ * p.2.val) \ {1}

omit [Infinite G] in
theorem forbidden_card_le {S : Set G} (hS : ℵ₀ ≤ #S) : #(forbidden S) ≤ #S := by
  unfold forbidden
  calc
    _ ≤ #(range (fun p : S × S => p.1.val⁻¹ * p.2.val)) :=
      Cardinal.mk_le_mk_of_subset sdiff_subset
    _ ≤ #(S × S) := Cardinal.mk_range_le
    _ = #S := by simpa only [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mul_eq_self hS

omit [Infinite G] in
theorem forbidden_no_one (S : Set G) : 1 ∉ forbidden S := fun h => h.2 rfl

omit [Infinite G] in
theorem forbidden_symmetric (S : Set G) : ∀ g ∈ forbidden S, g⁻¹ ∈ forbidden S := by
  rintro g ⟨⟨⟨a,b⟩,rfl⟩,hne⟩
  refine ⟨⟨(b,a),by simp⟩,?_⟩
  intro heq
  apply hne
  have h := congrArg Inv.inv (show (a.val⁻¹*b.val)⁻¹ = 1 from heq)
  simpa using h

/-- For every infinite cardinal up to `#G`, the maximal packing size of some
nonempty subset is exactly that cardinal, and the maximum is attained. -/
theorem infinite_packing_spectrum (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hG : κ ≤ #G) :
    ∃ A : Set G, A.Nonempty ∧ (∃ S : Set G, IsPacking A S ∧ #S = κ) ∧
      ∀ T : Set G, IsPacking A T → #T ≤ κ := by
  classical
  rcases lt_or_eq_of_le hG with hlt | heq
  · obtain ⟨e⟩ : Nonempty ((Quotient.out κ) ↪ G) := (Cardinal.le_def _ _).mp (by simpa only [Cardinal.mk_out] using hG)
    let S : Set G := range e
    have hS : #S = κ := by simpa [S, Cardinal.mk_out] using Cardinal.mk_range_eq_of_injective e.injective
    have hF : #(forbidden S) ≤ κ := (forbidden_card_le (by rwa [hS])).trans hS.le
    obtain ⟨A,hA⟩ := realizes_complement (forbidden S) (hF.trans_lt hlt)
      (forbidden_no_one S) (forbidden_symmetric S)
    have hAne : A.Nonempty := by
      have h : (1 : G) ∈ differences A := by rw [hA]; exact forbidden_no_one S
      exact let ⟨a,ha,_,_,_⟩ := h; ⟨a,ha⟩
    refine ⟨A,hAne,⟨S,?_,hS⟩,?_⟩
    · rw [packing_iff, hA]
      intro s t hs ht hst hOut
      apply hOut
      refine ⟨⟨(⟨t,ht⟩,⟨s,hs⟩),rfl⟩,?_⟩
      intro h
      exact hst ((inv_mul_eq_one.mp (show t⁻¹*s=1 from h)).symm)
    · intro T hT
      by_cases hne : T.Nonempty
      · obtain ⟨t₀,ht₀⟩ := hne
        let f : T → ↥(forbidden S ∪ {(1 : G)}) := fun t => ⟨t₀⁻¹*t.val, by
          by_cases ht : t.val = t₀
          · exact Or.inr (by simp [ht])
          · have hd := (packing_iff A T).mp hT t.property ht₀ ht
            rw [hA] at hd
            exact Or.inl (by simpa using hd)⟩
        have hf : Function.Injective f := by
          intro a b h
          apply Subtype.ext
          exact mul_left_cancel (congrArg Subtype.val h)
        calc
          #T ≤ #(forbidden S ∪ {(1 : G)} : Set G) := Cardinal.mk_le_of_injective hf
          _ ≤ #(forbidden S) + #({(1 : G)} : Set G) := Cardinal.mk_union_le _ _
          _ ≤ κ + 1 := by rw [Cardinal.mk_singleton]; simpa [add_comm] using add_le_add_right hF 1
          _ = κ := Cardinal.add_one_of_aleph0_le hκ
      · have hzero : #T = 0 := Cardinal.mk_eq_zero_iff.mpr
          ⟨fun x => hne ⟨x.val,x.property⟩⟩
        rw [hzero]
        exact zero_le
  · refine ⟨{1},⟨1,rfl⟩,⟨Set.univ,?_,?_⟩,?_⟩
    · simp [IsPacking]
    · rw [Cardinal.mk_univ, heq]
    · intro T _
      rw [heq]
      exact Cardinal.mk_subtype_le _

end PackingSpectrum
