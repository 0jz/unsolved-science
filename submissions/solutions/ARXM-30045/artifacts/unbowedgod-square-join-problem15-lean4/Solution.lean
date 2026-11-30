import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Set.Defs

set_option maxRecDepth 10000

namespace SquareJoin

/-- The square's face poset, represented by vertex sets as four-bit masks.
The four edges are masks 3, 6, 12, and 9. -/
structure Square where
  index : Fin 10
  deriving DecidableEq

instance : Fintype Square :=
  Fintype.ofEquiv (Fin 10) ⟨Square.mk, Square.index, fun _ => rfl, fun _ => rfl⟩

instance (n : Nat) : OfNat Square n := ⟨⟨OfNat.ofNat n⟩⟩

def mask (a : Square) : Nat :=
  (![0, 1, 2, 4, 8, 3, 6, 12, 9, 15] : Fin 10 → Nat) a.index

def squareRank (a : Square) : Nat :=
  if a = 0 then 0 else if a.index.val < 5 then 1 else if a.index.val < 9 then 2 else 3

def squareLE (a b : Square) : Prop := mask a &&& mask b = mask a

instance (a b : Square) : Decidable (squareLE a b) :=
  inferInstanceAs (Decidable (mask a &&& mask b = mask a))

instance : PartialOrder Square where
  le := squareLE
  lt a b := squareLE a b ∧ ¬ squareLE b a
  lt_iff_le_not_ge := by intros; rfl
  le_refl := by decide
  le_trans := by
    intro a b c
    exact (by decide : ∀ a b c, squareLE a b → squareLE b c → squareLE a c) a b c
  le_antisymm := by
    intro a b
    exact (by decide : ∀ a b, squareLE a b → squareLE b a → a = b) a b

instance (a b : Square) : Decidable (a ≤ b) := inferInstanceAs (Decidable (squareLE a b))
instance (a b : Square) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

theorem square_bottom : ∀ a : Square, (0 : Square) ≤ a := by decide
theorem square_top : ∀ a : Square, a ≤ (9 : Square) := by decide
theorem square_rank_lt : ∀ a b : Square, a < b → squareRank a < squareRank b := by decide
theorem square_step : ∀ a b : Square, a < b →
    ∃ z, a < z ∧ z ≤ b ∧ squareRank z = squareRank a + 1 := by decide

def Inside {α : Type} [PartialOrder α] (a b x : α) : Prop := a < x ∧ x < b

def TwoBetween {α : Type} [PartialOrder α] (a b : α) : Prop :=
  ∃ u v, u ≠ v ∧ Inside a b u ∧ Inside a b v ∧
    ∀ z, Inside a b z → z = u ∨ z = v

instance {α : Type} [PartialOrder α] [DecidableRel (α := α) (· < ·)] (a b x : α) :
    Decidable (Inside a b x) := inferInstanceAs (Decidable (a < x ∧ x < b))

theorem square_diamond : ∀ a b : Square, a < b → squareRank b = squareRank a + 2 →
    TwoBetween a b := by
  unfold TwoBetween
  decide

def Link {α : Type} [PartialOrder α] (a b x y : α) : Prop :=
  Inside a b x ∧ Inside a b y ∧ (x ≤ y ∨ y ≤ x)

abbrev Connected {α : Type} [PartialOrder α] (a b : α) :=
  ∀ x y, Inside a b x → Inside a b y → Relation.ReflTransGen (Link a b) x y

theorem link {α : Type} [PartialOrder α] {a b x y : α}
    (hx : Inside a b x) (hy : Inside a b y) (h : x ≤ y ∨ y ≤ x) :
    Relation.ReflTransGen (Link a b) x y :=
  Relation.ReflTransGen.single ⟨hx, hy, h⟩

theorem reversePath {α : Type} [PartialOrder α] {a b x y : α}
    (h : Relation.ReflTransGen (Link a b) x y) :
    Relation.ReflTransGen (Link a b) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact (link hstep.2.1 hstep.1 hstep.2.2.symm).trans ih

/-- Only the bottom-to-top square interval has rank gap at least three.
Every interior face can reach vertex 1 along the boundary cycle. -/
theorem square_connected (a b : Square) (h : squareRank a + 3 ≤ squareRank b) :
    Connected a b := by
  have bounds : ∀ a b : Square, squareRank a + 3 ≤ squareRank b → a = 0 ∧ b = 9 := by
    decide
  obtain ⟨rfl, rfl⟩ := bounds a b h
  intro x y hx hy
  have toVertex (z : Square) (hz : Inside (0 : Square) 9 z) :
      Relation.ReflTransGen (Link (0 : Square) 9) z 1 := by
    have h1 : Inside (0 : Square) 9 1 := by decide
    have h2 : Inside (0 : Square) 9 2 := by decide
    have h4 : Inside (0 : Square) 9 4 := by decide
    have h5 : Inside (0 : Square) 9 5 := by decide
    have h6 : Inside (0 : Square) 9 6 := by decide
    have h8 : Inside (0 : Square) 9 8 := by decide
    have from2 := link h2 h5 (by decide) |>.trans (link h5 h1 (by decide))
    have from4 := link h4 h8 (by decide) |>.trans (link h8 h1 (by decide))
    obtain hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' :=
      (by decide : ∀ z : Square, Inside (0 : Square) 9 z →
        z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8) z hz
    · subst z; exact .refl
    · subst z; exact from2
    · subst z
      exact (link hz h6 (by decide)).trans ((link h6 h2 (by decide)).trans from2)
    · subst z; exact from4
    · subst z; exact link h5 h1 (by decide)
    · subst z; exact (link h6 h2 (by decide)).trans from2
    · subst z; exact (link hz h4 (by decide)).trans from4
    · subst z; exact link h8 h1 (by decide)
  exact (toVertex x hx).trans (reversePath (toVertex y hy))

abbrev Face := Square × Square

def rank (x : Face) : Nat := squareRank x.1 + squareRank x.2

theorem rank_le {a b : Square} (h : a ≤ b) : squareRank a ≤ squareRank b :=
  (lt_or_eq_of_le h).elim (fun hs => (square_rank_lt a b hs).le) (fun he => he ▸ le_rfl)

theorem rank_eq {a b : Square} (h : a ≤ b) (hr : squareRank a = squareRank b) : a = b := by
  rcases lt_or_eq_of_le h with hl | he
  · have := square_rank_lt a b hl
    omega
  · exact he

theorem pair_le {a b c d : Square} (h : a ≤ c) (h' : b ≤ d) :
    (a, b) ≤ (c, d) := ⟨h, h'⟩

theorem pair_lt_left {a b c d : Square} (h : a < c) (h' : b ≤ d) :
    (a, b) < (c, d) :=
  lt_of_le_not_ge ⟨h.le, h'⟩ (fun h'₁ => h.not_ge h'₁.1)

theorem pair_lt_right {a b c d : Square} (h : a ≤ c) (h' : b < d) :
    (a, b) < (c, d) :=
  lt_of_le_not_ge ⟨h, h'.le⟩ (fun h'₁ => h'.not_ge h'₁.2)

theorem product_rank_lt {a b : Face} (h : a < b) : rank a < rank b := by
  have h₁ := rank_le h.le.1
  have h₂ := rank_le h.le.2
  by_contra! hr
  have hr' : a = b := Prod.ext (rank_eq h.le.1 (by unfold rank at hr; omega))
    (rank_eq h.le.2 (by unfold rank at hr; omega))
  exact h.ne hr'

theorem product_step {a b : Face} (h : a < b) :
    ∃ z, a < z ∧ z ≤ b ∧ rank z = rank a + 1 := by
  rcases lt_or_eq_of_le h.le.1 with hl | he
  · obtain ⟨z, hz, hzb, hr⟩ := square_step _ _ hl
    exact ⟨(z, a.2), pair_lt_left hz le_rfl, ⟨hzb, h.le.2⟩, by simp [rank, hr]; omega⟩
  · have hl : a.2 < b.2 := lt_of_le_not_ge h.le.2 fun hb => h.not_ge ⟨he.ge, hb⟩
    obtain ⟨z, hz, hzb, hr⟩ := square_step _ _ hl
    exact ⟨(a.1, z), pair_lt_right le_rfl hz, ⟨h.le.1, hzb⟩, by dsimp [rank]; omega⟩

/-- Exchange the two square factors. -/
def swap : Face ≃o Face where
  toEquiv := Equiv.prodComm _ _
  map_rel_iff' := and_comm

theorem swap_rank (a : Face) : rank (swap a) = rank a := Nat.add_comm _ _

theorem diamond_map {α : Type} [PartialOrder α] (e : α ≃o α) {a b : α}
    (h : TwoBetween a b) : TwoBetween (e a) (e b) := by
  obtain ⟨u, v, hne, hu, hv, h⟩ := h
  refine ⟨e u, e v, fun he => hne (e.injective he),
    ⟨e.strictMono hu.1, e.strictMono hu.2⟩, ⟨e.strictMono hv.1, e.strictMono hv.2⟩, ?_⟩
  intro z hz
  have hz' : Inside a b (e.symm z) :=
    ⟨by simpa using e.symm.strictMono hz.1, by simpa using e.symm.strictMono hz.2⟩
  simpa using (h _ hz').imp (congrArg e) (congrArg e)

theorem product_diamond_left {a b : Face} (h : a ≤ b) (he : a.2 = b.2)
    (hr : squareRank b.1 = squareRank a.1 + 2) : TwoBetween a b := by
  obtain ⟨u, v, hne, hu, hv, only⟩ := square_diamond a.1 b.1
    (lt_of_le_of_ne h.1 (by intro hab; rw [hab] at hr; omega)) hr
  refine ⟨(u, a.2), (v, a.2), fun hc => hne (congrArg Prod.fst hc),
    ⟨pair_lt_left hu.1 le_rfl, pair_lt_left hu.2 he.le⟩,
    ⟨pair_lt_left hv.1 le_rfl, pair_lt_left hv.2 he.le⟩, ?_⟩
  intro z hz
  have hz₂ : a.2 = z.2 := le_antisymm hz.1.le.2 (by simpa only [he] using hz.2.le.2)
  have hz₁ : Inside a.1 b.1 z.1 :=
    ⟨lt_of_le_not_ge hz.1.le.1 (fun hh => hz.1.not_ge ⟨hh, hz₂.ge⟩),
     lt_of_le_not_ge hz.2.le.1 (fun hh => hz.2.not_ge ⟨hh, (he.symm.trans hz₂).le⟩)⟩
  exact (only z.1 hz₁).imp (fun h => Prod.ext h hz₂.symm) (fun h => Prod.ext h hz₂.symm)

theorem product_diamond {a b : Face} (h : a < b) (hr : rank b = rank a + 2) :
    TwoBetween a b := by
  have h₁ := rank_le h.le.1
  have h₂ := rank_le h.le.2
  unfold rank at hr
  by_cases eq₂ : squareRank a.2 = squareRank b.2
  · exact product_diamond_left h.le (rank_eq h.le.2 eq₂) (by omega)
  by_cases eq₁ : squareRank a.1 = squareRank b.1
  · have hd : TwoBetween (swap a) (swap b) :=
      product_diamond_left (swap.monotone h.le) (rank_eq h.le.1 eq₁) (by
        change squareRank b.2 = squareRank a.2 + 2
        omega)
    simpa only [OrderIso.symm_apply_apply] using diamond_map swap.symm hd
  have lt₁ : a.1 < b.1 := lt_of_le_of_ne h.le.1 (fun he => eq₁ (congrArg squareRank he))
  have lt₂ : a.2 < b.2 := lt_of_le_of_ne h.le.2 (fun he => eq₂ (congrArg squareRank he))
  have corners_ne : (b.1, a.2) ≠ (a.1, b.2) := by
    intro he
    have hf := congrArg (fun x : Face => x.1) he
    exact lt₁.ne hf.symm
  refine ⟨(b.1, a.2), (a.1, b.2), corners_ne,
    ⟨pair_lt_left lt₁ le_rfl, pair_lt_right le_rfl lt₂⟩,
    ⟨pair_lt_right le_rfl lt₂, pair_lt_left lt₁ le_rfl⟩, ?_⟩
  intro z hz
  have hrz₁ := rank_le hz.1.le.1
  have hrz₂ := rank_le hz.2.le.1
  have hrz₃ := rank_le hz.1.le.2
  have hrz₄ := rank_le hz.2.le.2
  have hrz₅ := product_rank_lt hz.1
  unfold rank at hrz₅
  by_cases hza : squareRank z.1 = squareRank a.1
  · right
    have hz₂ : squareRank z.2 = squareRank b.2 := by omega
    exact Prod.ext (rank_eq hz.1.le.1 hza.symm).symm (rank_eq hz.2.le.2 hz₂)
  · left
    have hrz₆ := product_rank_lt hz.2
    unfold rank at hrz₆
    have hz₁ : squareRank z.1 = squareRank b.1 := by omega
    have hz₂ : squareRank a.2 = squareRank z.2 := by omega
    exact Prod.ext (rank_eq hz.2.le.1 hz₁) (rank_eq hz.1.le.2 hz₂).symm

theorem mapPath {α β : Type} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ {x y}, r x y → s (f x) (f y)) {x y : α} (h : Relation.ReflTransGen r x y) :
    Relation.ReflTransGen s (f x) (f y) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hf hstep)

theorem connected_map {α : Type} [PartialOrder α] (e : α ≃o α) {a b : α}
    (h : Connected a b) : Connected (e a) (e b) := by
  intro x y hx hy
  have preimage (z : α) (hz : Inside (e a) (e b) z) : Inside a b (e.symm z) :=
    ⟨by simpa using e.symm.strictMono hz.1, by simpa using e.symm.strictMono hz.2⟩
  have hp := h _ _ (preimage x hx) (preimage y hy)
  have hl {u v : α} (huv : Link a b u v) : Link (e a) (e b) (e u) (e v) :=
    ⟨⟨e.strictMono huv.1.1, e.strictMono huv.1.2⟩,
     ⟨e.strictMono huv.2.1.1, e.strictMono huv.2.1.2⟩,
     huv.2.2.imp (fun h => e.monotone h) (fun h => e.monotone h)⟩
  simpa using mapPath e @hl hp

theorem product_connected_left {a b : Face} (he : a.2 = b.2)
    (h : Connected a.1 b.1) : Connected a b := by
  intro x y hx hy
  have second {z : Face} (hz : Inside a b z) : z.2 = a.2 :=
    (le_antisymm hz.1.le.2 (by simpa only [he] using hz.2.le.2)).symm
  have first {z : Face} (hz : Inside a b z) : Inside a.1 b.1 z.1 := by
    have hz₂ := second hz
    exact ⟨lt_of_le_not_ge hz.1.le.1 (fun hg => hz.1.not_ge ⟨hg, hz₂.le⟩),
      lt_of_le_not_ge hz.2.le.1 (fun hg => hz.2.not_ge ⟨hg, (he.symm.trans hz₂.symm).le⟩)⟩
  have toPair (z : Square) (hz : Inside a.1 b.1 z) : Inside a b (z, a.2) :=
    ⟨pair_lt_left hz.1 le_rfl, pair_lt_left hz.2 he.le⟩
  have hl {u v : Square} (huv : Link a.1 b.1 u v) : Link a b (u, a.2) (v, a.2) :=
    ⟨toPair _ huv.1, toPair _ huv.2.1,
     huv.2.2.imp (fun h => pair_le h le_rfl) (fun h => pair_le h le_rfl)⟩
  have hp := mapPath (fun z : Square => (z, a.2)) @hl (h _ _ (first hx) (first hy))
  rw [show (x.1, a.2) = x from Prod.ext rfl (second hx).symm,
    show (y.1, a.2) = y from Prod.ext rfl (second hy).symm] at hp
  exact hp

/-- With both coordinates varying, an intermediate first coordinate bridges the corners. -/
theorem product_connected_corner {a b : Face} {m : Square}
    (hm₁ : a.1 < m) (hm₂ : m < b.1) (hb : a.2 < b.2) : Connected a b := by
  let left : Face := (b.1, a.2)
  let right : Face := (a.1, b.2)
  have ha := hm₁.trans hm₂
  have hleft : Inside a b left := ⟨pair_lt_left ha le_rfl, pair_lt_right le_rfl hb⟩
  have hright : Inside a b right := ⟨pair_lt_right le_rfl hb, pair_lt_left ha le_rfl⟩
  have hmLow : Inside a b (m, a.2) :=
    ⟨pair_lt_left hm₁ le_rfl, pair_lt_left hm₂ hb.le⟩
  have hmHigh : Inside a b (m, b.2) :=
    ⟨pair_lt_left hm₁ hb.le, pair_lt_left hm₂ le_rfl⟩
  have bridge : Relation.ReflTransGen (Link a b) right left :=
    (link hright hmHigh (Or.inl (pair_le hm₁.le le_rfl))).trans
      ((link hmHigh hmLow (Or.inr (pair_le le_rfl hb.le))).trans
        (link hmLow hleft (Or.inl (pair_le hm₂.le le_rfl))))
  have toLeft (z : Face) (hz : Inside a b z) : Relation.ReflTransGen (Link a b) z left := by
    rcases lt_or_eq_of_le hz.1.le.1 with hs | he
    · have hmid : Inside a b (z.1, a.2) :=
        ⟨pair_lt_left hs le_rfl, pair_lt_right hz.2.le.1 hb⟩
      exact (link hz hmid (Or.inr (pair_le le_rfl hz.1.le.2))).trans
        (link hmid hleft (Or.inl (pair_le hz.2.le.1 le_rfl)))
    · exact (link hz hright (Or.inl ⟨he.ge, hz.2.le.2⟩)).trans bridge
  intro x y hx hy
  exact (toLeft x hx).trans (reversePath (toLeft y hy))

theorem product_connected {a b : Face} (h : a < b) (hr : rank a + 3 ≤ rank b) :
    Connected a b := by
  have h₁ := rank_le h.le.1
  have h₂ := rank_le h.le.2
  unfold rank at hr
  by_cases eq₂ : a.2 = b.2
  · exact product_connected_left eq₂ (square_connected _ _ (by rw [eq₂] at hr; omega))
  by_cases eq₁ : a.1 = b.1
  · have hc : Connected (swap a) (swap b) :=
      product_connected_left eq₁ (square_connected _ _ (by
        change squareRank a.2 + 3 ≤ squareRank b.2
        rw [eq₁] at hr
        omega))
    simpa only [OrderIso.symm_apply_apply] using connected_map swap.symm hc
  have lt₁ := lt_of_le_of_ne h.le.1 eq₁
  have lt₂ := lt_of_le_of_ne h.le.2 eq₂
  by_cases gap₁ : squareRank a.1 + 2 ≤ squareRank b.1
  · obtain ⟨m, ha, hmb, hm⟩ := square_step _ _ lt₁
    have hb : m < b.1 := lt_of_le_of_ne hmb (by intro he; rw [he] at hm; omega)
    exact product_connected_corner ha hb lt₂
  · have gap₂ : squareRank a.2 + 2 ≤ squareRank b.2 := by omega
    obtain ⟨m, ha, hmb, hm⟩ := square_step _ _ lt₂
    have hb : m < b.2 := lt_of_le_of_ne hmb (by intro he; rw [he] at hm; omega)
    have hc : Connected (swap a) (swap b) := product_connected_corner ha hb lt₁
    simpa only [OrderIso.symm_apply_apply] using connected_map swap.symm hc

def bottom : Face := (0, 0)
def top : Face := (9, 9)
def facet : Face := (9, 5)
def vertex₁ : Face := (1, 0)
def vertex₂ : Face := (0, 1)

theorem bottom_le (x : Face) : bottom ≤ x := ⟨square_bottom _, square_bottom _⟩
theorem le_top (x : Face) : x ≤ top := ⟨square_top _, square_top _⟩

/-- The source's four polytope axioms on a closed interval, with ranks shifted by one.
The rank-step property is the finite-poset formulation of the maximal-chain axiom. -/
def IsPolytopeSection (a b : Face) (n : Nat) : Prop :=
  a ≤ b ∧ rank b = rank a + (n + 1) ∧
  ∀ x y, a ≤ x → x < y → y ≤ b →
    rank x < rank y ∧
    (∃ z, x < z ∧ z ≤ y ∧ rank z = rank x + 1) ∧
    (rank y = rank x + 2 → TwoBetween x y) ∧
    (rank x + 3 ≤ rank y → Connected x y)

theorem isPolytopeSection {a b : Face} {n : Nat} (hab : a ≤ b)
    (hr : rank b = rank a + (n + 1)) : IsPolytopeSection a b n :=
  ⟨hab, hr, fun _ _ _ h _ =>
    ⟨product_rank_lt h, product_step h, product_diamond h, product_connected h⟩⟩

def turnFn (a : Square) : Square :=
  ⟨(![0, 2, 3, 4, 1, 6, 7, 8, 5, 9] : Fin 10 → Fin 10) a.index⟩

def backFn (a : Square) : Square :=
  ⟨(![0, 4, 1, 2, 3, 8, 5, 6, 7, 9] : Fin 10 → Fin 10) a.index⟩

/-- Rotate a square by one quarter-turn. -/
def turn : Square ≃o Square where
  toEquiv := ⟨turnFn, backFn,
    (by decide : ∀ x : Square, backFn (turnFn x) = x),
    (by decide : ∀ x : Square, turnFn (backFn x) = x)⟩
  map_rel_iff' := by
    intro x y
    exact (by decide : ∀ a b, turnFn a ≤ turnFn b ↔ a ≤ b) x y

def turnBy (k : Fin 4) : Square ≃o Square :=
  (![OrderIso.refl _, turn, turn.trans turn, turn.symm] : Fin 4 → Square ≃o Square) k

theorem turnBy_rank : ∀ k a, squareRank (turnBy k a) = squareRank a := by decide
theorem turnBy_bottom : ∀ k, turnBy k 0 = 0 := by decide
theorem turnBy_top : ∀ k, turnBy k 9 = 9 := by decide
theorem turnBy_edge : ∀ a : Square, squareRank a = 2 → ∃ k, turnBy k 5 = a := by decide
theorem turnBy_vertex : ∀ a : Square, squareRank a = 1 → ∃ k, turnBy k 1 = a := by decide

def rotateFirst (k : Fin 4) : Face ≃o Face where
  toEquiv := Equiv.prodCongr (turnBy k).toEquiv (Equiv.refl Square)
  map_rel_iff' := by
    intro x y
    change (turnBy k x.1 ≤ turnBy k y.1 ∧ x.2 ≤ y.2) ↔ (x.1 ≤ y.1 ∧ x.2 ≤ y.2)
    rw [OrderIso.le_iff_le]

theorem rotateFirst_rank (k : Fin 4) (x : Face) : rank (rotateFirst k x) = rank x := by
  change squareRank (turnBy k x.1) + squareRank x.2 = rank x
  rw [turnBy_rank]
  rfl

def rotateSecond (k : Fin 4) : Face ≃o Face := (swap.trans (rotateFirst k)).trans swap

theorem rotateSecond_rank (k : Fin 4) (x : Face) : rank (rotateSecond k x) = rank x := by
  change rank (swap (rotateFirst k (swap x))) = rank x
  rw [swap_rank, rotateFirst_rank, swap_rank]

def SectionIso (a b c d : Face) : Prop :=
  ∃ e : Set.Icc a b ≃o Set.Icc c d, ∀ x,
    rank (e x).val - rank c = rank x.val - rank a

/-- Restrict an ambient, rank-preserving automorphism to a section. -/
theorem section_of_automorphism (e : Face ≃o Face) (hr : ∀ x, rank (e x) = rank x)
    (a b : Face) : SectionIso a b (e a) (e b) := by
  let emb : Set.Icc a b → Set.Icc (e a) (e b) :=
    fun x => ⟨e x.val, e.monotone x.2.1, e.monotone x.2.2⟩
  let inv : Set.Icc (e a) (e b) → Set.Icc a b :=
    fun y => ⟨e.symm y.val, by simpa using e.symm.monotone y.2.1,
      by simpa using e.symm.monotone y.2.2⟩
  refine ⟨{ toEquiv := ⟨emb, inv, ?_, ?_⟩, map_rel_iff' := ?_ }, ?_⟩
  · intro x
    exact Subtype.ext (e.symm_apply_apply x.val)
  · intro y
    exact Subtype.ext (e.apply_symm_apply y.val)
  · intro x y
    exact e.le_iff_le
  · intro x
    change rank (e x.val) - rank (e a) = rank x.val - rank a
    rw [hr, hr]

theorem facet_orbit (x : Face) (hx : rank x = 5) : SectionIso bottom facet bottom x := by
  have max_rank : ∀ a : Square, squareRank a ≤ 3 := by decide
  have full : ∀ a : Square, squareRank a = 3 → a = 9 := by decide
  have h₁ := max_rank x.1
  have h₂ := max_rank x.2
  unfold rank at hx
  by_cases hx₁ : squareRank x.1 = 3
  · obtain ⟨k, hk⟩ := turnBy_edge x.2 (by omega)
    have hbot : rotateSecond k bottom = bottom := Prod.ext rfl (turnBy_bottom k)
    have hface : rotateSecond k facet = x := Prod.ext (full _ hx₁).symm hk
    simpa only [hbot, hface] using
      section_of_automorphism (rotateSecond k) (rotateSecond_rank k) bottom facet
  · obtain ⟨k, hk⟩ := turnBy_edge x.1 (by omega)
    let e := (rotateSecond k).trans swap
    have he (a : Face) : rank (e a) = rank a := by
      change rank (swap (rotateSecond k a)) = rank a
      rw [swap_rank, rotateSecond_rank]
    have hbot : e bottom = bottom := Prod.ext (turnBy_bottom k) rfl
    have hface : e facet = x := Prod.ext hk (full _ (by omega)).symm
    simpa only [hbot, hface] using section_of_automorphism e he bottom facet

theorem vertex_orbit (x : Face) (hx : rank x = 1) : SectionIso vertex₁ top x top := by
  have empty : ∀ a : Square, squareRank a = 0 → a = 0 := by decide
  unfold rank at hx
  by_cases hx₁ : squareRank x.1 = 1
  · obtain ⟨k, hk⟩ := turnBy_vertex x.1 hx₁
    have htop : rotateFirst k top = top := Prod.ext (turnBy_top k) rfl
    have hvert : rotateFirst k vertex₁ = x := Prod.ext hk (empty _ (by omega)).symm
    simpa only [htop, hvert] using
      section_of_automorphism (rotateFirst k) (rotateFirst_rank k) vertex₁ top
  · obtain ⟨k, hk⟩ := turnBy_vertex x.2 (by omega)
    let e := (rotateFirst k).trans swap
    have he (a : Face) : rank (e a) = rank a := by
      change rank (swap (rotateFirst k a)) = rank a
      rw [swap_rank, rotateFirst_rank]
    have htop : e top = top := Prod.ext rfl (turnBy_top k)
    have hvert : e vertex₁ = x := Prod.ext (empty _ (by omega)).symm hk
    simpa only [htop, hvert] using section_of_automorphism e he vertex₁ top

instance (x y : Face) : Decidable (x ≤ y) := by
  change Decidable (x.1 ≤ y.1 ∧ x.2 ≤ y.2)
  infer_instance

instance sectionFintype (a b : Face) : Fintype (Set.Icc a b) :=
  Fintype.subtype (Finset.univ.filter (fun x => a ≤ x ∧ x ≤ b))
    (fun _ => by simp [Set.mem_Icc])

theorem distinct_vertex_figures : ¬ Nonempty (Set.Icc vertex₁ facet ≃o Set.Icc vertex₂ facet) := by
  intro ⟨e⟩
  have h := Fintype.card_congr e.toEquiv
  rw [show Fintype.card (Set.Icc vertex₁ facet) = 16 by decide,
    show Fintype.card (Set.Icc vertex₂ facet) = 20 by decide] at h
  omega

/-- Cunningham–Pellicer Problem 15. R is the join of two squares, P a
representative facet, and Q a representative vertex figure. The last two
conditions identify two vertices of P whose vertex figures differ. -/
theorem amalgamation_problem15 :
    (∀ x : Face, bottom ≤ x ∧ x ≤ top) ∧
    IsPolytopeSection bottom top 5 ∧
    IsPolytopeSection bottom facet 4 ∧
    IsPolytopeSection vertex₁ top 4 ∧
    (∀ f, rank f = 5 → SectionIso bottom facet bottom f) ∧
    (∀ v, rank v = 1 → SectionIso vertex₁ top v top) ∧
    (bottom ≤ vertex₁ ∧ vertex₁ ≤ facet ∧ rank vertex₁ = 1) ∧
    (bottom ≤ vertex₂ ∧ vertex₂ ≤ facet ∧ rank vertex₂ = 1) ∧
    ¬ Nonempty (Set.Icc vertex₁ facet ≃o Set.Icc vertex₂ facet) :=
  ⟨fun x => ⟨bottom_le x, le_top x⟩,
   isPolytopeSection (by decide) (by decide),
   isPolytopeSection (by decide) (by decide),
   isPolytopeSection (by decide) (by decide),
   facet_orbit, vertex_orbit, by decide, by decide, distinct_vertex_figures⟩

end SquareJoin
