import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic


/-
Equality in inequality (5) of

  O. Pikhurko, "Results and open problems on minimum saturated hypergraphs",
  Ars Combinatoria 72 (2004), 111-127, Section 4,

for l = 2, every m ≥ 1 and every n ≥ m + 2.  The paper proves equality for n ≥ n_0(l, m) and says
about (5): "(This may be true for all n ≥ m + l but the author was not able to work this out.)"
This file settles the case l = 2 of that remark.  l ≥ 3 is not covered.

Main results (namespace `BookSaturation`):
* `sat_generalised_star_two` : sat(n, S_{2,m}) = sat(n-1, K_{1,m}) + C(1,2) + (n-1)
* `sat_book_explicit`, `sat_star_explicit` : explicit values
* `book_values` : Conjecture 1.1 of Chen, Faudree, Gould, "Saturation numbers of books" (2008)
* `deficiency`, `extremal` : the combinatorial core
-/

set_option linter.unusedSectionVars false

open Finset

namespace BookSaturation

/-! ### Core: the deficiency lemma, for a symmetric irreflexive neighbourhood function `N`
(in the application `N v` is the set of non-neighbours of `v` in the saturated graph). -/
section core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The abstract hypotheses on the complement of an `S_{2,m}`-saturated graph. -/
structure Crit (N : V → Finset V) (q : ℕ) : Prop where
  irr : ∀ x, x ∉ N x
  sym : ∀ x y, y ∈ N x → x ∈ N y
  ha : ∀ u v, u ≠ v → v ∉ N u → q ≤ (N u ∪ N v).card
  hb : ∀ x y, y ∈ N x →
    (∃ w, w ∉ N y ∧ w ∉ N x ∧ (N x ∪ N w).card ≤ q) ∨
    (∃ w, w ∉ N y ∧ w ∉ N x ∧ (N y ∪ N w).card ≤ q) ∨
    (N x ∪ N y).card ≤ q + 1

/-- low vertices -/
def low (N : V → Finset V) (q : ℕ) : Finset V := univ.filter fun v => (N v).card ≤ q

/-- common neighbours of the colour class `k` of `c` on the low vertices -/
def com (N : V → Finset V) (q : ℕ) (c : V → V) (k : V) : Finset V :=
  univ.filter fun y => ∀ v ∈ low N q, c v = k → y ∈ N v

/-- colour class -/
def cls (N : V → Finset V) (q : ℕ) (c : V → V) (k : V) : Finset V :=
  (low N q).filter fun v => c v = k

variable {N : V → Finset V} {q : ℕ}

lemma mem_low {v : V} : v ∈ low N q ↔ (N v).card ≤ q := by simp [low]

lemma mem_com {c : V → V} {k y : V} :
    y ∈ com N q c k ↔ ∀ v ∈ low N q, c v = k → y ∈ N v := by simp [com]

lemma mem_cls {c : V → V} {k v : V} : v ∈ cls N q c k ↔ v ∈ low N q ∧ c v = k := by
  simp [cls]

lemma com_subset {c : V → V} {v : V} (hv : v ∈ low N q) : com N q c (c v) ⊆ N v :=
  fun _ hy => mem_com.1 hy v hv rfl

lemma com_card_le {c : V → V} {k : V} (hk : k ∈ (low N q).image c) :
    (com N q c k).card ≤ q := by
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hk
  exact (card_le_card (com_subset hv)).trans (mem_low.1 hv)

lemma exists_min (h : ∑ v ∈ low N q, (q - (N v).card) < q) :
    ∃ c : V → V, (∑ k ∈ (low N q).image c, (q - (com N q c k).card) < q) ∧
      ∀ a ∈ (low N q).image c, ∀ b ∈ (low N q).image c, a ≠ b →
        q + 1 ≤ (com N q c a ∪ com N q c b).card := by
  classical
  let S : Finset (V → V) := univ.filter fun c =>
    ∑ k ∈ (low N q).image c, (q - (com N q c k).card) < q
  have hS : S.Nonempty := by
    refine ⟨id, ?_⟩
    simp only [S, mem_filter, mem_univ, true_and, image_id]
    refine lt_of_le_of_lt (sum_le_sum fun v hv => ?_) h
    have : N v ⊆ com N q id v := by
      intro y hy
      refine mem_com.2 ?_
      rintro w _ rfl
      exact hy
    exact Nat.sub_le_sub_left (card_le_card this) q
  obtain ⟨c, hc, hmin⟩ := exists_min_image S (fun c => ((low N q).image c).card) hS
  have hc' : ∑ k ∈ (low N q).image c, (q - (com N q c k).card) < q := by
    simpa [S] using hc
  refine ⟨c, hc', ?_⟩
  intro a ha b hb hab
  by_contra hlt
  push Not at hlt
  -- merge colour b into colour a
  let c' : V → V := fun v => if c v = b then a else c v
  have himg : (low N q).image c' = ((low N q).image c).erase b := by
    ext k
    simp only [mem_image, mem_erase, c']
    constructor
    · rintro ⟨v, hv, rfl⟩
      by_cases h1 : c v = b
      · simp only [h1, ite_true]
        exact ⟨hab, by simpa using ha⟩
      · simp only [h1, ite_false]
        exact ⟨h1, v, hv, rfl⟩
    · rintro ⟨hkb, v, hv, rfl⟩
      exact ⟨v, hv, by simp [hkb]⟩
  have hcoma : com N q c a ∩ com N q c b ⊆ com N q c' a := by
    intro y hy
    rw [mem_inter] at hy
    refine mem_com.2 fun v hv hvk => ?_
    by_cases h1 : c v = b
    · exact mem_com.1 hy.2 v hv h1
    · refine mem_com.1 hy.1 v hv ?_
      simpa [c', h1] using hvk
  have hcomk : ∀ k, k ≠ a → k ≠ b → com N q c k ⊆ com N q c' k := by
    intro k hka hkb y hy
    refine mem_com.2 fun v hv hvk => ?_
    by_cases h1 : c v = b
    · simp [c', h1] at hvk
      exact absurd hvk.symm hka
    · refine mem_com.1 hy v hv ?_
      simpa [c', h1] using hvk
  have hcS : c' ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and]
    rw [himg]
    refine lt_of_le_of_lt ?_ hc'
    have hae : a ∈ ((low N q).image c).erase b := mem_erase.2 ⟨hab, ha⟩
    rw [← add_sum_erase _ _ hae, ← add_sum_erase _ _ hb, ← add_sum_erase _ _ hae]
    rw [← add_assoc]
    refine Nat.add_le_add ?_ (sum_le_sum fun k hk => ?_)
    · have h1 := card_union_add_card_inter (com N q c a) (com N q c b)
      have h2 := card_le_card hcoma
      have h3 := com_card_le ha
      have h4 := com_card_le hb
      omega
    · rw [mem_erase, mem_erase] at hk
      exact Nat.sub_le_sub_left (card_le_card (hcomk k hk.1 hk.2.1)) q
  have h5 := hmin c' hcS
  simp only [himg] at h5
  have h6 := card_erase_lt_of_mem hb
  omega

/-- Working context: a colouring with few, pairwise "far apart", classes. -/
structure Ctx (N : V → Finset V) (q : ℕ) (c : V → V) : Prop extends Crit N q where
  hsum : ∑ k ∈ (low N q).image c, (q - (com N q c k).card) < q
  far : ∀ a ∈ (low N q).image c, ∀ b ∈ (low N q).image c, a ≠ b →
        q + 1 ≤ (com N q c a ∪ com N q c b).card

variable {c : V → V}

lemma col_mem {v : V} (hv : v ∈ low N q) : c v ∈ (low N q).image c := mem_image_of_mem c hv

lemma eq_of_small (h : Ctx N q c) {u v : V} (hu : u ∈ low N q) (hv : v ∈ low N q)
    (hs : (N u ∪ N v).card ≤ q) : c u = c v := by
  by_contra hne
  have h1 := h.far _ (col_mem hu) _ (col_mem hv) hne
  have h2 := card_le_card (union_subset_union (com_subset (c := c) hu) (com_subset (c := c) hv))
  omega

lemma not_mem_com_self (h : Crit N q) {v : V} (hv : v ∈ low N q) : v ∉ com N q c (c v) :=
  fun hc => h.irr v (com_subset hv hc)

/-- Structure of an edge from a class to its common neighbourhood. -/
lemma clsEdge (h : Ctx N q c) {x y : V} (hx : x ∈ low N q) (hy : y ∈ com N q c (c x)) :
    y ∈ low N q ∧ c y ≠ c x ∧
    ((x ∈ com N q c (c y) ∧ N x ∪ N y = com N q c (c x) ∪ com N q c (c y) ∧
        (com N q c (c x) ∪ com N q c (c y)).card = q + 1) ∨
     (x ∉ com N q c (c y) ∧ ∃ w ∈ low N q, c w = c y ∧ x ∉ N w ∧ (N y ∪ N w).card ≤ q)) := by
  have hxy : y ∈ N x := com_subset hx hy
  have hyx : x ∈ N y := h.sym _ _ hxy
  have key : ∀ hyl : y ∈ low N q, c y ≠ c x := by
    intro hyl he
    exact not_mem_com_self h.toCrit hyl (he ▸ hy)
  rcases h.hb x y hxy with ⟨w, hwy, hwx, hs⟩ | ⟨w, hwy, hwx, hs⟩ | hs
  · exfalso
    have hwl : w ∈ low N q := mem_low.2 ((card_le_card subset_union_right).trans hs)
    have he := eq_of_small h hx hwl hs
    have : y ∈ N w := by
      rw [he] at hy
      exact com_subset hwl hy
    exact hwy (h.sym _ _ this)
  · have hwl : w ∈ low N q := mem_low.2 ((card_le_card subset_union_right).trans hs)
    have hyl : y ∈ low N q := mem_low.2 ((card_le_card subset_union_left).trans hs)
    have he := eq_of_small h hyl hwl hs
    have hxw : x ∉ N w := fun hh => hwx (h.sym _ _ hh)
    refine ⟨hyl, key hyl, Or.inr ⟨?_, w, hwl, he.symm, hxw, hs⟩⟩
    rw [he]
    exact fun hh => hxw (com_subset hwl hh)
  · have hyl : y ∈ low N q := by
      refine mem_low.2 ?_
      have : N y ⊂ N x ∪ N y := by
        refine (ssubset_iff_of_subset subset_union_right).2 ⟨y, mem_union_left _ hxy, h.irr y⟩
      have := card_lt_card this
      omega
    have hne := key hyl
    have hsub : com N q c (c x) ∪ com N q c (c y) ⊆ N x ∪ N y :=
      union_subset_union (com_subset hx) (com_subset hyl)
    have hfar := h.far _ (col_mem hx) _ (col_mem hyl) hne.symm
    have heq := eq_of_subset_of_card_le hsub (hs.trans hfar)
    refine ⟨hyl, hne, Or.inl ⟨?_, heq.symm, ?_⟩⟩
    · have : x ∈ com N q c (c x) ∪ com N q c (c y) := by
        rw [heq]; exact mem_union_right _ hyx
      rcases mem_union.1 this with h1 | h1
      · exact absurd h1 (not_mem_com_self h.toCrit hx)
      · exact h1
    · have := card_le_card hsub
      omega

/-- Strongly linked colours. -/
def Strong (N : V → Finset V) (q : ℕ) (c : V → V) (a b : V) : Prop :=
  ∃ x ∈ cls N q c a, ∃ y ∈ cls N q c b, x ∈ com N q c b ∧ y ∈ com N q c a

lemma Strong.symm {a b : V} (h : Strong N q c a b) : Strong N q c b a := by
  obtain ⟨x, hx, y, hy, h1, h2⟩ := h
  exact ⟨y, hy, x, hx, h2, h1⟩

lemma strong_pair (h : Ctx N q c) {a b : V} (hs : Strong N q c a b) :
    (∃ x ∈ cls N q c a, ∃ y ∈ cls N q c b, N x ∪ N y = com N q c a ∪ com N q c b) ∧
    (com N q c a ∪ com N q c b).card = q + 1 ∧ cls N q c a ⊆ com N q c b ∧
    cls N q c b ⊆ com N q c a := by
  obtain ⟨x, hx, y, hy, hxb, hya⟩ := hs
  obtain ⟨hxl, rfl⟩ := mem_cls.1 hx
  obtain ⟨hyl, rfl⟩ := mem_cls.1 hy
  obtain ⟨-, -, hcase⟩ := clsEdge h hxl hya
  rcases hcase with ⟨-, heq, hcard⟩ | ⟨hno, -⟩
  · refine ⟨⟨x, hx, y, hy, heq⟩, hcard, ?_, ?_⟩
    · intro z hz
      obtain ⟨hzl, hzc⟩ := mem_cls.1 hz
      have h1 : z ∈ N y := h.sym _ _ (mem_com.1 hya z hzl hzc)
      have h2 : z ∈ com N q c (c x) ∪ com N q c (c y) := heq ▸ mem_union_right _ h1
      rcases mem_union.1 h2 with h3 | h3
      · exact absurd (hzc ▸ h3) (not_mem_com_self h.toCrit hzl)
      · exact h3
    · intro z hz
      obtain ⟨hzl, hzc⟩ := mem_cls.1 hz
      have h1 : z ∈ N x := h.sym _ _ (mem_com.1 hxb z hzl hzc)
      have h2 : z ∈ com N q c (c x) ∪ com N q c (c y) := heq ▸ mem_union_left _ h1
      rcases mem_union.1 h2 with h3 | h3
      · exact h3
      · exact absurd (hzc ▸ h3) (not_mem_com_self h.toCrit hzl)
  · exact absurd hxb hno

lemma strong_union (h : Ctx N q c) {a b x y : V} (hs : Strong N q c a b)
    (hx : x ∈ cls N q c a) (hy : y ∈ cls N q c b) :
    N x ∪ N y = com N q c a ∪ com N q c b := by
  obtain ⟨-, -, h1, h2⟩ := strong_pair h hs
  obtain ⟨hxl, rfl⟩ := mem_cls.1 hx
  obtain ⟨hyl, rfl⟩ := mem_cls.1 hy
  obtain ⟨-, -, hcase⟩ := clsEdge h hxl (h2 hy)
  rcases hcase with ⟨-, heq, -⟩ | ⟨hno, -⟩
  · exact heq
  · exact absurd (h1 hx) hno

lemma cls_disj_com (h : Ctx N q c) (a : V) : Disjoint (cls N q c a) (com N q c a) := by
  rw [disjoint_left]
  intro z hz hzc
  obtain ⟨hzl, rfl⟩ := mem_cls.1 hz
  exact not_mem_com_self h.toCrit hzl hzc

lemma cls_disj {a b : V} (hab : a ≠ b) : Disjoint (cls N q c a) (cls N q c b) := by
  rw [disjoint_left]
  intro z hz hz'
  exact hab ((mem_cls.1 hz).2.symm.trans (mem_cls.1 hz').2)

lemma strong_card (h : Ctx N q c) {a b : V} (hs : Strong N q c a b) :
    (cls N q c b).card + (com N q c b).card ≤ q + 1 := by
  obtain ⟨-, h1, -, h3⟩ := strong_pair h hs
  rw [← card_union_of_disjoint (cls_disj_com h b), ← h1]
  exact card_le_card (union_subset (h3.trans subset_union_left) subset_union_right)

lemma strong_ne (h : Ctx N q c) {a b : V} (hs : Strong N q c a b) : a ≠ b := by
  rintro rfl
  obtain ⟨x, hx, -, -, hxb, -⟩ := hs
  exact disjoint_left.1 (cls_disj_com h a) hx hxb

lemma cls_nonempty {a : V} (ha : a ∈ (low N q).image c) : (cls N q c a).Nonempty := by
  obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
  exact ⟨v, mem_cls.2 ⟨hv, rfl⟩⟩

lemma mem_col_of_cls {a v : V} (hv : v ∈ cls N q c a) : a ∈ (low N q).image c := by
  obtain ⟨h1, rfl⟩ := mem_cls.1 hv
  exact col_mem h1

lemma com_low (h : Ctx N q c) {a : V} (ha : a ∈ (low N q).image c) :
    com N q c a ⊆ low N q := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
  exact (clsEdge h hv hy).1

/-- Structure of an arc (a non-strong link). -/
lemma arc (h : Ctx N q c) {a b y : V} (ha : a ∈ (low N q).image c) (hyb : y ∈ cls N q c b)
    (hy : y ∈ com N q c a) (hs : ¬ Strong N q c a b) :
    Disjoint (cls N q c a) (com N q c b) ∧ (∃ w ∈ cls N q c b, w ∉ com N q c a) ∧
    (cls N q c a).card + (com N q c b).card ≤ q := by
  have hd : Disjoint (cls N q c a) (com N q c b) := by
    rw [disjoint_left]
    intro x hx hxb
    exact hs ⟨x, hx, y, hyb, hxb, hy⟩
  obtain ⟨x, hx⟩ := cls_nonempty ha
  obtain ⟨hyl, rfl⟩ := mem_cls.1 hyb
  obtain ⟨hxl, rfl⟩ := mem_cls.1 hx
  obtain ⟨-, -, hcase⟩ := clsEdge h hxl hy
  rcases hcase with ⟨h1, -⟩ | ⟨-, w, hwl, hwc, hxw, hcard⟩
  · exact absurd h1 (disjoint_left.1 hd hx)
  · refine ⟨hd, ⟨w, mem_cls.2 ⟨hwl, hwc⟩, ?_⟩, ?_⟩
    · intro hw
      exact hxw (h.sym _ _ (com_subset hxl hw))
    · rw [← card_union_of_disjoint hd]
      refine (card_le_card (union_subset ?_ ?_)).trans hcard
      · intro z hz
        obtain ⟨hzl, hzc⟩ := mem_cls.1 hz
        exact mem_union_left _ (h.sym _ _ (mem_com.1 hy z hzl hzc))
      · exact (com_subset hyl).trans subset_union_left

/-- Counting the common neighbourhood of a class by colours. -/
lemma count (h : Ctx N q c) {a : V} (ha : a ∈ (low N q).image c) :
    (com N q c a).card =
      ∑ b ∈ ((low N q).image c).erase a, (cls N q c b ∩ com N q c a).card := by
  classical
  have h1 : com N q c a =
      (((low N q).image c).erase a).biUnion fun b => cls N q c b ∩ com N q c a := by
    ext y
    simp only [mem_biUnion, mem_erase, mem_inter]
    constructor
    · intro hy
      have hyl := com_low h ha hy
      refine ⟨c y, ⟨?_, col_mem hyl⟩, mem_cls.2 ⟨hyl, rfl⟩, hy⟩
      rintro rfl
      exact not_mem_com_self h.toCrit hyl hy
    · rintro ⟨b, -, -, hy⟩
      exact hy
  conv_lhs => rw [h1]
  refine card_biUnion ?_
  intro b _ b' _ hbb
  exact (cls_disj hbb).mono inter_subset_left inter_subset_left

/-- Some colour class meeting `com a` has deficiency smaller than the intersection. -/
lemma deficient (h : Ctx N q c) {a : V} (ha : a ∈ (low N q).image c) :
    ∃ b ∈ ((low N q).image c).erase a,
      q - (com N q c b).card < (cls N q c b ∩ com N q c a).card := by
  refine exists_lt_of_sum_lt ?_
  have h1 := h.hsum
  rw [← add_sum_erase _ _ ha] at h1
  have h2 := count h ha
  have h3 := com_card_le ha
  omega

lemma arc_inter (_h : Ctx N q c) {a b : V} (hw : ∃ w ∈ cls N q c b, w ∉ com N q c a) :
    (cls N q c b ∩ com N q c a).card < (cls N q c b).card := by
  obtain ⟨w, hw1, hw2⟩ := hw
  refine card_lt_card ((ssubset_iff_of_subset inter_subset_left).2 ⟨w, hw1, ?_⟩)
  exact fun hh => hw2 (mem_inter.1 hh).2

/-- Every colour has a strong partner. -/
lemma all_strong (h : Ctx N q c) {a : V} (ha : a ∈ (low N q).image c) :
    ∃ b ∈ (low N q).image c, Strong N q c a b := by
  classical
  by_contra hcon
  let T := ((low N q).image c).filter fun a => ¬ ∃ b ∈ (low N q).image c, Strong N q c a b
  have hT : T.Nonempty := ⟨a, mem_filter.2 ⟨ha, hcon⟩⟩
  obtain ⟨a, haT, hmax⟩ := exists_max_image T (fun a => (cls N q c a).card) hT
  obtain ⟨ha, hN⟩ := mem_filter.1 haT
  obtain ⟨b, hb, hdef⟩ := deficient h ha
  obtain ⟨hba, hb⟩ := mem_erase.1 hb
  have hpos : (cls N q c b ∩ com N q c a).Nonempty := by
    rw [← card_pos]; omega
  obtain ⟨y, hy⟩ := hpos
  obtain ⟨hyb, hya⟩ := mem_inter.1 hy
  have hns : ¬ Strong N q c a b := fun hs => hN ⟨b, hb, hs⟩
  obtain ⟨-, hw, hcard⟩ := arc h ha hyb hya hns
  have h1 := arc_inter h hw
  have h2 := com_card_le hb
  by_cases hbB : ∃ f ∈ (low N q).image c, Strong N q c b f
  · obtain ⟨f, -, hf⟩ := hbB
    have := strong_card h hf.symm
    omega
  · have := hmax b (mem_filter.2 ⟨hb, hbB⟩)
    omega

lemma cls_card_le (h : Ctx N q c) {b : V} (hb : b ∈ (low N q).image c) :
    (cls N q c b).card + (com N q c b).card ≤ q + 1 := by
  obtain ⟨f, -, hf⟩ := all_strong h hb
  exact strong_card h hf.symm

/-- Every colour has a strong partner which is "full". -/
lemma exists_full (h : Ctx N q c) {a : V} (ha : a ∈ (low N q).image c) :
    ∃ b ∈ (low N q).image c, Strong N q c a b ∧
      (cls N q c b).card + (com N q c b).card = q + 1 := by
  obtain ⟨b, hb, hdef⟩ := deficient h ha
  obtain ⟨hba, hb⟩ := mem_erase.1 hb
  have hpos : (cls N q c b ∩ com N q c a).Nonempty := by
    rw [← card_pos]; omega
  obtain ⟨y, hy⟩ := hpos
  obtain ⟨hyb, hya⟩ := mem_inter.1 hy
  have hle := cls_card_le h hb
  have h2 := com_card_le hb
  by_cases hs : Strong N q c a b
  · refine ⟨b, hb, hs, ?_⟩
    have := card_le_card (inter_subset_left (s₁ := cls N q c b) (s₂ := com N q c a))
    omega
  · obtain ⟨-, hw, -⟩ := arc h ha hyb hya hs
    have := arc_inter h hw
    omega

/-- The closed neighbourhood attached to a full colour. -/
lemma full_union (h : Ctx N q c) {K R : V} (hs : Strong N q c K R)
    (hK : (cls N q c K).card + (com N q c K).card = q + 1) :
    com N q c K ∪ com N q c R = cls N q c K ∪ com N q c K := by
  obtain ⟨-, h1, h2, -⟩ := strong_pair h hs
  symm
  refine eq_of_subset_of_card_le (union_subset (h2.trans subset_union_right) subset_union_left) ?_
  rw [h1, card_union_of_disjoint (cls_disj_com h K), hK]

/-- No arcs point into a full colour. -/
lemma no_arc (h : Ctx N q c) {K R y : V} (hKc : K ∈ (low N q).image c)
    (hK : (cls N q c K).card + (com N q c K).card = q + 1)
    (hyR : y ∈ cls N q c R) (hyK : y ∈ com N q c K) : Strong N q c K R := by
  classical
  by_contra hns
  have hRc := mem_col_of_cls hyR
  obtain ⟨-, ⟨w, hwR, hwK⟩, -⟩ := arc h hKc hyR hyK hns
  have hRK : R ≠ K := by
    rintro rfl
    exact disjoint_left.1 (cls_disj_com h R) hyR hyK
  let Θ := ((low N q).image c).filter fun g =>
    g = K ∨ (Strong N q c K g ∧ (cls N q c g).card + (com N q c g).card = q + 1)
  have hKΘ : K ∈ Θ := mem_filter.2 ⟨hKc, Or.inl rfl⟩
  have hRΘ : R ∉ Θ := by
    intro hh
    rcases (mem_filter.1 hh).2 with h1 | h1
    · exact hRK h1
    · exact hns h1.1
  -- for every g in Θ, the pair (g, R) is also an arc
  have hF : ∀ g ∈ Θ, cls N q c g ∪ com N q c g = cls N q c K ∪ com N q c K := by
    intro g hg
    rcases (mem_filter.1 hg).2 with rfl | ⟨h1, h2⟩
    · rfl
    · rw [← full_union h h1 hK, ← full_union h h1.symm h2, union_comm]
  have hyg : ∀ g ∈ Θ, y ∈ com N q c g := by
    intro g hg
    have h1 : y ∈ cls N q c g ∪ com N q c g := by
      rw [hF g hg]; exact mem_union_right _ hyK
    rcases mem_union.1 h1 with h2 | h2
    · exfalso
      have : g = R := (mem_cls.1 h2).2.symm.trans (mem_cls.1 hyR).2
      exact hRΘ (this ▸ hg)
    · exact h2
  have hgns : ∀ g ∈ Θ, ¬ Strong N q c g R := by
    intro g hg hs
    obtain ⟨-, -, -, h3⟩ := strong_pair h hs
    have h4 : w ∈ cls N q c K ∪ com N q c K := by
      rw [← hF g hg]; exact mem_union_right _ (h3 hwR)
    rcases mem_union.1 h4 with h5 | h5
    · exact hRK ((mem_cls.1 hwR).2.symm.trans (mem_cls.1 h5).2)
    · exact hwK h5
  obtain ⟨f, hfc, hf⟩ := all_strong h hRc
  obtain ⟨z, hz⟩ := cls_nonempty hfc
  obtain ⟨-, hcard, hRf, -⟩ := strong_pair h hf
  have hun := strong_union h hf hyR hz
  have hgf : ∀ g ∈ Θ, cls N q c g ⊆ com N q c f := by
    intro g hg x hx
    obtain ⟨hd, -, -⟩ := arc h (mem_filter.1 hg).1 hyR (hyg g hg) (hgns g hg)
    obtain ⟨hxl, hxc⟩ := mem_cls.1 hx
    have h1 : x ∈ N y := h.sym _ _ (mem_com.1 (hyg g hg) x hxl hxc)
    have h2 : x ∈ com N q c R ∪ com N q c f := hun ▸ mem_union_left _ h1
    rcases mem_union.1 h2 with h3 | h3
    · exact absurd h3 (disjoint_left.1 hd hx)
    · exact h3
  -- size bound for R
  have hbig : (Θ.card + (cls N q c R).card) + (com N q c R).card ≤ q + 1 := by
    have hd1 : ((Θ : Set V)).PairwiseDisjoint (fun g => cls N q c g) := by
      intro g _ g' _ hne
      exact cls_disj hne
    have hcΘ : Θ.card ≤ (Θ.biUnion fun g => cls N q c g).card := by
      rw [card_biUnion (fun g hg g' hg' hne => hd1 hg hg' hne)]
      rw [card_eq_sum_ones]
      refine sum_le_sum fun g hg => ?_
      exact card_pos.2 (cls_nonempty (mem_filter.1 hg).1)
    have hd2 : Disjoint (Θ.biUnion fun g => cls N q c g) (cls N q c R) := by
      rw [disjoint_biUnion_left]
      intro g hg
      refine cls_disj ?_
      rintro rfl
      exact hRΘ hg
    have hd3 : Disjoint ((Θ.biUnion fun g => cls N q c g) ∪ cls N q c R) (com N q c R) := by
      rw [disjoint_union_left]
      refine ⟨?_, cls_disj_com h R⟩
      rw [disjoint_biUnion_left]
      intro g hg
      exact (arc h (mem_filter.1 hg).1 hyR (hyg g hg) (hgns g hg)).1
    have hsub : ((Θ.biUnion fun g => cls N q c g) ∪ cls N q c R) ∪ com N q c R ⊆
        com N q c R ∪ com N q c f := by
      refine union_subset (union_subset ?_ (hRf.trans subset_union_right)) subset_union_left
      rw [biUnion_subset]
      intro g hg
      exact (hgf g hg).trans subset_union_right
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, hcard] at h1
    omega
  -- the final count
  have hterm : ∀ b ∈ ((low N q).image c).erase K,
      (cls N q c b ∩ com N q c K).card + (if b = R then Θ.card else 0) ≤
        (q - (com N q c b).card) + (if b ∈ Θ then 1 else 0) := by
    intro b hb
    obtain ⟨hbK, hb⟩ := mem_erase.1 hb
    have hle := cls_card_le h hb
    have hint := card_le_card (inter_subset_left (s₁ := cls N q c b) (s₂ := com N q c K))
    by_cases hbR : b = R
    · subst hbR
      have h1 := arc_inter h (a := K) ⟨w, hwR, hwK⟩
      simp only [ite_true, hRΘ, ite_false]
      omega
    · simp only [hbR, ite_false]
      by_cases hbΘ : b ∈ Θ
      · simp only [hbΘ, ite_true]
        omega
      · simp only [hbΘ, ite_false]
        by_cases hemp : (cls N q c b ∩ com N q c K).Nonempty
        · obtain ⟨z, hz⟩ := hemp
          obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
          by_cases hs : Strong N q c K b
          · have hne : (cls N q c b).card + (com N q c b).card ≠ q + 1 :=
              fun hh => hbΘ (mem_filter.2 ⟨hb, Or.inr ⟨hs, hh⟩⟩)
            omega
          · have := arc_inter h (arc h hKc hz1 hz2 hs).2.1
            omega
        · rw [not_nonempty_iff_eq_empty] at hemp
          simp [hemp]
  have hsumle := sum_le_sum hterm
  rw [sum_add_distrib, sum_add_distrib, ← count h hKc] at hsumle
  have hR1 : ∑ b ∈ ((low N q).image c).erase K, (if b = R then Θ.card else 0) = Θ.card := by
    rw [sum_ite_eq']
    simp [hRK, hRc]
  have hΘ1 : ∑ b ∈ ((low N q).image c).erase K, (if b ∈ Θ then 1 else 0) + 1 = Θ.card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have : (((low N q).image c).erase K).filter (fun b => b ∈ Θ) = Θ.erase K := by
      ext b
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, (mem_filter.1 h2).1⟩, h2⟩
    rw [this, card_erase_add_one hKΘ]
  have hs := h.hsum
  rw [← add_sum_erase _ _ hKc] at hs
  have hcl := card_pos.2 (cls_nonempty hKc)
  omega

/-- Every colour strongly linked to a full colour is full. -/
lemma strong_full (h : Ctx N q c) {K R : V} (hKc : K ∈ (low N q).image c)
    (hK : (cls N q c K).card + (com N q c K).card = q + 1) (hs : Strong N q c K R) :
    (cls N q c R).card + (com N q c R).card = q + 1 := by
  refine le_antisymm (strong_card h hs) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨-, h1, -, h3⟩ := strong_pair h hs
  have hcard : (cls N q c R ∪ com N q c R).card < (com N q c K ∪ com N q c R).card := by
    rw [card_union_of_disjoint (cls_disj_com h R), h1]; exact hlt
  obtain ⟨v, hv, hvn⟩ := exists_mem_notMem_of_card_lt_card hcard
  rw [mem_union, not_or] at hvn
  have hvK : v ∈ com N q c K := by
    rcases mem_union.1 hv with h4 | h4
    · exact h4
    · exact absurd h4 hvn.2
  have hvl := com_low h hKc hvK
  have hvS : v ∈ cls N q c (c v) := mem_cls.2 ⟨hvl, rfl⟩
  have hsS := no_arc h hKc hK hvS hvK
  have hSR : c v ≠ R := fun hh => hvn.1 (hh ▸ hvS)
  have hRc : R ∈ (low N q).image c := by
    obtain ⟨x, hx⟩ := hs.symm
    exact mem_col_of_cls hx.1
  have hF1 := full_union h hs hK
  have hF2 := full_union h hsS hK
  have hfar := h.far _ hRc _ (col_mem hvl) hSR.symm
  have heq : com N q c R ∪ com N q c (c v) = cls N q c K ∪ com N q c K := by
    refine eq_of_subset_of_card_le (union_subset ?_ ?_) ?_
    · rw [← hF1]; exact subset_union_right
    · rw [← hF2]; exact subset_union_right
    · rw [card_union_of_disjoint (cls_disj_com h K), hK]; exact hfar
  have hv2 : v ∈ com N q c R ∪ com N q c (c v) := by
    rw [heq]; exact mem_union_right _ hvK
  rcases mem_union.1 hv2 with h5 | h5
  · exact hvn.2 h5
  · exact not_mem_com_self h.toCrit hvl h5

/-- The closed set attached to a full colour is a complete component. -/
lemma full_complete (h : Ctx N q c) {K : V} (hKc : K ∈ (low N q).image c)
    (hK : (cls N q c K).card + (com N q c K).card = q + 1) :
    ∀ x ∈ cls N q c K ∪ com N q c K, N x = (cls N q c K ∪ com N q c K).erase x := by
  have hcardF : (cls N q c K ∪ com N q c K).card = q + 1 := by
    rw [card_union_of_disjoint (cls_disj_com h K), hK]
  have hcomne : (com N q c K).Nonempty := by
    rw [← card_pos]
    have h1 := h.hsum
    rw [← add_sum_erase _ _ hKc] at h1
    have := com_card_le hKc
    omega
  have hsub : ∀ x ∈ cls N q c K ∪ com N q c K, N x ⊆ cls N q c K ∪ com N q c K := by
    intro x hx
    rcases mem_union.1 hx with h1 | h1
    · obtain ⟨y, hy⟩ := hcomne
      have hyl := com_low h hKc hy
      have hyS : y ∈ cls N q c (c y) := mem_cls.2 ⟨hyl, rfl⟩
      have hs := no_arc h hKc hK hyS hy
      rw [← full_union h hs hK, ← strong_union h hs h1 hyS]
      exact subset_union_left
    · have hxl := com_low h hKc h1
      have hxS : x ∈ cls N q c (c x) := mem_cls.2 ⟨hxl, rfl⟩
      have hs := no_arc h hKc hK hxS h1
      obtain ⟨z, hz⟩ := cls_nonempty hKc
      rw [← full_union h hs hK, ← strong_union h hs hz hxS]
      exact subset_union_right
  intro x hx
  refine Subset.antisymm ?_ ?_
  · intro y hy
    refine mem_erase.2 ⟨?_, hsub x hx hy⟩
    rintro rfl
    exact h.irr _ hy
  · intro y hy
    obtain ⟨hyx, hyF⟩ := mem_erase.1 hy
    by_contra hno
    have h1 := h.ha x y hyx.symm hno
    have h2 : N x ∪ N y ⊆ ((cls N q c K ∪ com N q c K).erase x).erase y := by
      intro z hz
      refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, ?_⟩⟩
      · rintro rfl
        rcases mem_union.1 hz with h3 | h3
        · exact hno h3
        · exact h.irr _ h3
      · rintro rfl
        rcases mem_union.1 hz with h3 | h3
        · exact h.irr _ h3
        · exact hno (h.sym _ _ h3)
      · rcases mem_union.1 hz with h3 | h3
        · exact hsub x hx h3
        · exact hsub y hyF h3
    have h3 := card_le_card h2
    rw [card_erase_of_mem (mem_erase.2 ⟨hyx, hyF⟩), card_erase_of_mem hx, hcardF] at h3
    have h4 : 1 ≤ q := by
      have := h.hsum
      omega
    omega

/-- every edge has a low end -/
lemma edge_low (h : Crit N q) {x y : V} (hxy : y ∈ N x) : x ∈ low N q ∨ y ∈ low N q := by
  rcases h.hb x y hxy with ⟨w, -, -, hs⟩ | ⟨w, -, -, hs⟩ | hs
  · exact Or.inl (mem_low.2 ((card_le_card subset_union_left).trans hs))
  · exact Or.inr (mem_low.2 ((card_le_card subset_union_left).trans hs))
  · left
    refine mem_low.2 ?_
    have : N x ⊂ N x ∪ N y :=
      (ssubset_iff_of_subset subset_union_left).2
        ⟨x, mem_union_right _ (h.sym _ _ hxy), h.irr x⟩
    have := card_lt_card this
    omega

/-- **Deficiency lemma.**  Either the low vertices have total deficiency at least `q`, or the
graph is a disjoint union of copies of `K_{q+1}`. -/
theorem deficiency (h : Crit N q) :
    q ≤ ∑ v ∈ low N q, (q - (N v).card) ∨
    ∀ x, (N x).card = q ∧ ∀ y ∈ N x, insert x (N x) = insert y (N y) := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1
  apply h2
  obtain ⟨c, hc1, hc2⟩ := exists_min h1
  have hx : Ctx N q c := { h with hsum := hc1, far := hc2 }
  have main : ∀ x ∈ low N q, ∃ F : Finset V, F ⊆ low N q ∧ F.card = q + 1 ∧ x ∈ F ∧
      ∀ z ∈ F, N z = F.erase z := by
    intro x hxl
    obtain ⟨K, hKc, hs, hK⟩ := exists_full hx (col_mem (c := c) hxl)
    obtain ⟨-, -, h3, -⟩ := strong_pair hx hs
    refine ⟨cls N q c K ∪ com N q c K, ?_, ?_, ?_, full_complete hx hKc hK⟩
    · refine union_subset (filter_subset _ _) (com_low hx hKc)
    · rw [card_union_of_disjoint (cls_disj_com hx K), hK]
    · exact mem_union_right _ (h3 (mem_cls.2 ⟨hxl, rfl⟩))
  have hall : ∀ x, x ∈ low N q := by
    intro y
    by_contra hy
    have hy' : q < (N y).card := by
      by_contra hh
      exact hy (mem_low.2 (not_lt.1 hh))
    obtain ⟨x, hxy⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hy')
    rcases edge_low h hxy with h3 | h3
    · exact hy h3
    · obtain ⟨F, hF, -, hxF, hN⟩ := main x h3
      have : y ∈ N x := h.sym _ _ hxy
      rw [hN x hxF] at this
      exact hy (hF (mem_of_mem_erase this))
  intro x
  obtain ⟨F, -, hcard, hxF, hN⟩ := main x (hall x)
  refine ⟨?_, fun y hy => ?_⟩
  · rw [hN x hxF, card_erase_of_mem hxF, hcard]; rfl
  · rw [hN x hxF] at hy
    have hyF := mem_of_mem_erase hy
    rw [hN x hxF, hN y hyF, insert_erase hxF, insert_erase hyF]

/-- **Extremal bound** in complement form: `T = 2 e(H)`. -/
theorem extremal (h : Crit N q) (m : ℕ) (hm : 1 ≤ m) (hn : Fintype.card V = m + q + 1) :
    4 * ∑ v, (N v).card ≤ (2 * q + m) ^ 2 ∧
    (2 * q ≤ m → ∑ v, (N v).card ≤ 2 * (q * m)) := by
  classical
  rcases deficiency h with hdef | hcl
  · set D := low N q with hD
    set I : Finset V := univ.filter fun v => ¬ (N v).card ≤ q with hI
    have hsplit : ∑ v, (N v).card = ∑ v ∈ D, (N v).card + ∑ v ∈ I, (N v).card :=
      (sum_filter_add_sum_filter_not univ (fun v => (N v).card ≤ q) _).symm
    have hcards : D.card + I.card = m + q + 1 := by
      rw [← hn, ← card_univ]
      exact card_filter_add_card_filter_not (s := univ) (fun v => (N v).card ≤ q)
    have hID : ∀ y ∈ I, N y ⊆ D := by
      intro y hy x hx
      rcases edge_low h hx with h1 | h1
      · exact absurd (mem_low.1 h1) (mem_filter.1 hy).2
      · exact h1
    have hIle : ∀ y ∈ I, (N y).card + 1 ≤ D.card := by
      intro y hy
      have hyq : q < (N y).card := not_le.1 (mem_filter.1 hy).2
      obtain ⟨x, hx⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hyq)
      have hlow : ∃ w ∈ D, w ∉ N y := by
        rcases h.hb y x hx with ⟨w, -, -, hs⟩ | ⟨w, hw1, hw2, hs⟩ | hs
        · exact absurd ((card_le_card subset_union_left).trans hs) (not_le.2 hyq)
        · exact ⟨w, mem_low.2 ((card_le_card subset_union_right).trans hs), hw2⟩
        · exfalso
          have : N y ⊂ N y ∪ N x :=
            (ssubset_iff_of_subset subset_union_left).2
              ⟨y, mem_union_right _ (h.sym _ _ hx), h.irr y⟩
          have := card_lt_card this
          omega
      obtain ⟨w, hwD, hwy⟩ := hlow
      exact card_lt_card ((ssubset_iff_of_subset (hID y hy)).2 ⟨w, hwD, hwy⟩)
    have hDsum : ∑ v ∈ D, (N v).card + q ≤ q * D.card := by
      have h1 : ∑ v ∈ D, ((N v).card + (q - (N v).card)) = q * D.card := by
        rw [sum_congr rfl (fun v hv => Nat.add_sub_cancel' (mem_low.1 hv)), sum_const,
          smul_eq_mul, mul_comm]
      rw [sum_add_distrib] at h1
      omega
    have hDpos : 1 ≤ D.card := by
      by_contra hh
      have hD0 : D.card = 0 := by omega
      rw [card_eq_zero] at hD0
      have hI0 : I.card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro y hy
        have := hIle y hy
        rw [hD0, card_empty] at this
        omega
      rw [hD0, card_empty] at hcards
      omega
    have hIsum : ∑ v ∈ I, (N v).card ≤ I.card * (D.card - 1) := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun y hy => ?_
      have := hIle y hy
      omega
    have hIsum2 : ∑ v ∈ I, (N v).card ≤ ∑ v ∈ D, (N v).card := by
      have h1 : ∀ y ∈ I, (N y).card = ∑ x ∈ D, if x ∈ N y then 1 else 0 := by
        intro y hy
        rw [← sum_filter, ← card_eq_sum_ones]
        congr 1
        ext x
        simp only [mem_filter]
        exact ⟨fun hx => ⟨hID y hy hx, hx⟩, fun hx => hx.2⟩
      rw [sum_congr rfl h1, sum_comm]
      refine sum_le_sum fun x _ => ?_
      rw [← sum_filter, ← card_eq_sum_ones]
      refine card_le_card fun y hy => ?_
      exact h.sym _ _ (mem_filter.1 hy).2
    obtain ⟨a, ha⟩ : ∃ a, D.card = a + 1 := ⟨D.card - 1, by omega⟩
    have hia : I.card + a = m + q := by omega
    rw [ha] at hDsum hIsum
    simp only [Nat.add_sub_cancel] at hIsum
    have hDs : ∑ v ∈ D, (N v).card ≤ q * a := by
      have : q * (a + 1) = q * a + q := by ring
      omega
    have hT : ∑ v, (N v).card ≤ q * a + I.card * a := by rw [hsplit]; omega
    have hT2 : ∑ v, (N v).card ≤ 2 * (q * a) := by rw [hsplit]; omega
    generalize I.card = i at *
    generalize ∑ v, (N v).card = T at *
    constructor
    · have hi : (i : ℤ) = m + q - a := by omega
      zify at hT ⊢
      rw [hi] at hT
      nlinarith [sq_nonneg ((2 : ℤ) * a - (2 * q + m))]
    · intro hqm
      by_cases ham : a ≤ m
      · have : q * a ≤ q * m := Nat.mul_le_mul_left q ham
        omega
      · push Not at ham
        have hi : (i : ℤ) = m + q - a := by omega
        zify at hT ham hqm ⊢
        rw [hi] at hT
        nlinarith [mul_nonneg (sub_nonneg.2 ham.le) (by linarith : (0 : ℤ) ≤ a - 2 * q)]
  · have hT : ∑ v, (N v).card = (m + q + 1) * q := by
      rw [sum_congr rfl (fun v _ => (hcl v).1), sum_const, smul_eq_mul, card_univ, hn]
    have hmq : q + 1 ≤ m := by
      obtain ⟨x⟩ : Nonempty V := by
        rw [← Fintype.card_pos_iff]; omega
      have hcx : (insert x (N x)).card = q + 1 := by
        rw [card_insert_of_notMem (h.irr x), (hcl x).1]
      obtain ⟨z, hz⟩ : ∃ z, z ∉ insert x (N x) := by
        by_contra hh
        push Not at hh
        have : insert x (N x) = univ := eq_univ_iff_forall.2 hh
        rw [this, card_univ, hn] at hcx
        omega
      have hcz : (insert z (N z)).card = q + 1 := by
        rw [card_insert_of_notMem (h.irr z), (hcl z).1]
      have hclosed : ∀ t u, t ∈ insert u (N u) → insert u (N u) = insert t (N t) := by
        intro t u ht
        rcases mem_insert.1 ht with rfl | ht
        · rfl
        · exact (hcl u).2 t ht
      have hdisj : Disjoint (insert x (N x)) (insert z (N z)) := by
        rw [disjoint_left]
        intro t ht htz
        apply hz
        rw [hclosed t x ht, ← hclosed t z htz]
        exact mem_insert_self _ _
      have := card_le_univ (insert x (N x) ∪ insert z (N z))
      rw [card_union_of_disjoint hdisj, hcx, hcz, hn] at this
      omega
    rw [hT]
    constructor
    · zify at hmq ⊢
      nlinarith [sq_nonneg ((m : ℤ) - q - 1), sq_nonneg ((q : ℤ) - 1)]
    · intro _
      nlinarith

end core

end BookSaturation

namespace BookSaturation
open SimpleGraph

/-! ### Definitions (Pikhurko 2004, Sections 1 and 4) -/

/-- The generalised star `S_{l,m} = K_l + (complement of K_m)`: two distinct vertices are adjacent
unless both lie in the `m`-part. -/
def genStar (l m : ℕ) : SimpleGraph (Fin l ⊕ Fin m) where
  Adj x y := x ≠ y ∧ (x.isLeft = true ∨ y.isLeft = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `G` is `F`-saturated: `G` is `F`-free but the addition of any extra edge creates a copy of `F`
(as a not necessarily induced subgraph). -/
def IsSaturated {W V : Type*} (F : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  F.Free G ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → F ⊑ (G ⊔ edge u v)

/-- `sat(n, F)`: the smallest size of an `F`-saturated graph of order `n`. -/
noncomputable def sat {W : Type*} (n : ℕ) (F : SimpleGraph W) : ℕ :=
  sInf {k | ∃ G : SimpleGraph (Fin n), IsSaturated F G ∧ G.edgeSet.ncard = k}

/-- Formula (4) of the paper (Kászonyi–Tuza): the value of `sat(n, K_{1,m})`. -/
def kt (n m : ℕ) : ℕ :=
  if 2 * n + 1 ≤ 3 * m then m.choose 2 + (n - m).choose 2
  else (4 * (m - 1) * n - m ^ 2 + 7) / 8

/-! ### Transport along isomorphisms -/

lemma IsSaturated.iso {W V V' : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (φ : G ≃g G') (h : IsSaturated F G) : IsSaturated F G' := by
  refine ⟨fun hc => h.1 (hc.trans φ.symm.isContained), fun u v huv hn => ?_⟩
  have h1 : φ.symm u ≠ φ.symm v := fun he => huv (φ.symm.injective he)
  have h2 : ¬ G.Adj (φ.symm u) (φ.symm v) := by
    rwa [φ.symm.map_adj_iff]
  refine (h.2 _ _ h1 h2).trans ?_
  refine ⟨⟨⟨fun x => φ x, ?_⟩, φ.injective⟩⟩
  intro a b hab
  rw [sup_adj, edge_adj] at hab ⊢
  rcases hab with hab | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
  · exact Or.inl (φ.map_adj_iff.2 hab)
  · right
    simp [huv]
  · right
    simp [huv, huv.symm]

lemma ncard_edgeSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ v, G.degree v := by
  classical
  rw [sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, coe_edgeFinset]

lemma sat_le {W V : Type*} [Fintype V] {F : SimpleGraph W} {G : SimpleGraph V}
    (h : IsSaturated F G) : sat (Fintype.card V) F ≤ G.edgeSet.ncard := by
  let φ : G ≃g G.map (Fintype.equivFin V).toEmbedding := Iso.map (Fintype.equivFin V) G
  refine Nat.sInf_le ⟨_, h.iso φ, ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr φ.mapEdgeSet).symm

/-! ### Containment of generalised stars -/

section containment

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- common neighbours -/
def comm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  univ.filter fun w => G.Adj u w ∧ G.Adj v w

/-- non-neighbours -/
def nn (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ.filter fun w => w ≠ v ∧ ¬ G.Adj v w

lemma contains_iff (G : SimpleGraph V) [DecidableRel G.Adj] (l m : ℕ) :
    genStar l m ⊑ G ↔ ∃ f : Fin l → V, (∀ i j, i ≠ j → G.Adj (f i) (f j)) ∧
      m ≤ (univ.filter fun w => ∀ i, G.Adj (f i) w).card := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨fun i => φ (Sum.inl i), fun i j hij => φ.toHom.map_adj ⟨by simpa using hij, by simp⟩, ?_⟩
    have := card_le_card_of_injOn (s := (univ : Finset (Fin m)))
      (t := univ.filter fun w => ∀ i, G.Adj (φ (Sum.inl i)) w) (fun j => φ (Sum.inr j))
      (fun j _ => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        exact fun i => φ.toHom.map_adj ⟨by simp, by simp⟩)
      (fun a _ b _ hab => by simpa using φ.injective hab)
    simpa using this
  · rintro ⟨f, hf, hm⟩
    obtain ⟨g⟩ : Nonempty (Fin m ↪ {w // w ∈ univ.filter fun w => ∀ i, G.Adj (f i) w}) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_fin, Fintype.card_coe]
      exact hm
    have hg : ∀ j i, G.Adj (f i) (g j).1 := fun j i => (mem_filter.1 (g j).2).2 i
    refine ⟨⟨⟨Sum.elim f fun j => (g j).1, ?_⟩, ?_⟩⟩
    · rintro (a | a) (b | b) ⟨hne, hl⟩
      · exact hf _ _ fun h => hne (h ▸ rfl)
      · exact hg _ _
      · exact (hg _ _).symm
      · simp at hl
    · rintro (a | a) (b | b) hab
      · by_contra hne
        have hab' : f a = f b := hab
        exact (hf a b fun h => hne (h ▸ rfl)).ne hab'
      · exact absurd hab (hg b a).ne
      · exact absurd hab.symm (hg a b).ne
      · have hab' : (g a).1 = (g b).1 := hab
        rw [g.injective (Subtype.ext hab')]

lemma contains_two (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    genStar 2 m ⊑ G ↔ ∃ u v, G.Adj u v ∧ m ≤ (comm G u v).card := by
  rw [contains_iff]
  constructor
  · rintro ⟨f, hf, hm⟩
    refine ⟨f 0, f 1, hf 0 1 (by decide), hm.trans (card_le_card fun w hw => ?_)⟩
    have := (mem_filter.1 hw).2
    exact mem_filter.2 ⟨mem_univ _, this 0, this 1⟩
  · rintro ⟨u, v, huv, hm⟩
    refine ⟨![u, v], ?_, hm.trans (card_le_card fun w hw => ?_)⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [G.adj_comm]
    · have := (mem_filter.1 hw).2
      refine mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
      fin_cases i
      · exact this.1
      · exact this.2

lemma contains_one (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    genStar 1 m ⊑ G ↔ ∃ u, m ≤ G.degree u := by
  rw [contains_iff]
  constructor
  · rintro ⟨f, -, hm⟩
    refine ⟨f 0, hm.trans ?_⟩
    rw [← card_neighborFinset_eq_degree]
    refine card_le_card fun w hw => ?_
    rw [mem_neighborFinset]
    exact (mem_filter.1 hw).2 0
  · rintro ⟨u, hm⟩
    refine ⟨fun _ => u, fun i j hij => absurd (Subsingleton.elim i j) hij, hm.trans ?_⟩
    rw [← card_neighborFinset_eq_degree]
    refine card_le_card fun w hw => ?_
    rw [mem_neighborFinset] at hw
    exact mem_filter.2 ⟨mem_univ _, fun _ => hw⟩

lemma mem_nn {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ nn G v ↔ w ≠ v ∧ ¬ G.Adj v w := by simp [nn]

lemma mem_comm {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V} :
    w ∈ comm G u v ↔ G.Adj u w ∧ G.Adj v w := by simp [comm]

lemma card_comm_adj (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    (comm G u v).card + (nn G u ∪ nn G v).card + 2 = Fintype.card V := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun w => G.Adj u w ∧ G.Adj v w)
  have h2 : (univ.filter fun w => ¬ (G.Adj u w ∧ G.Adj v w)) =
      insert u (insert v (nn G u ∪ nn G v)) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union, mem_nn]
    constructor
    · intro hw
      by_cases hu : w = u
      · exact Or.inl hu
      · by_cases hv : w = v
        · exact Or.inr (Or.inl hv)
        · by_cases ha : G.Adj u w
          · exact Or.inr (Or.inr (Or.inr ⟨hv, fun hb => hw ⟨ha, hb⟩⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hu, ha⟩))
    · rintro (rfl | rfl | ⟨-, h3⟩ | ⟨-, h3⟩) ⟨h4, h5⟩
      · exact h4.ne rfl
      · exact h5.ne rfl
      · exact h3 h4
      · exact h3 h5
  have hv : v ∉ nn G u ∪ nn G v := by
    simp [mem_nn, h]
  have hu : u ∉ insert v (nn G u ∪ nn G v) := by
    simp [mem_nn, h.symm, h.ne]
  rw [h2, card_insert_of_notMem hu, card_insert_of_notMem hv, card_univ] at h1
  have : (comm G u v).card = (univ.filter fun w => G.Adj u w ∧ G.Adj v w).card := rfl
  omega

lemma card_comm_nadj (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hne : u ≠ v)
    (h : ¬ G.Adj u v) :
    (comm G u v).card + (nn G u ∪ nn G v).card = Fintype.card V := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun w => G.Adj u w ∧ G.Adj v w)
  have h2 : (univ.filter fun w => ¬ (G.Adj u w ∧ G.Adj v w)) = nn G u ∪ nn G v := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_nn]
    constructor
    · intro hw
      by_cases ha : G.Adj u w
      · refine Or.inr ⟨?_, fun hb => hw ⟨ha, hb⟩⟩
        rintro rfl
        exact h ha
      · by_cases hu : w = u
        · subst hu
          exact Or.inr ⟨hne, fun hb => h hb.symm⟩
        · exact Or.inl ⟨hu, ha⟩
    · rintro (⟨-, h3⟩ | ⟨-, h3⟩) ⟨h4, h5⟩
      · exact h3 h4
      · exact h3 h5
  rw [h2, card_univ] at h1
  exact h1

lemma card_nn (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v + (nn G v).card + 1 = Fintype.card V := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun w => G.Adj v w)
  have h2 : (univ.filter fun w => ¬ G.Adj v w) = insert v (nn G v) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_nn]
    by_cases hv : w = v
    · subst hv; simp
    · simp [hv]
  have h3 : (univ.filter fun w => G.Adj v w).card = G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  rw [h2, card_insert_of_notMem (by simp [mem_nn]), h3, card_univ] at h1
  omega

/-! ### From a saturated graph to the abstract hypotheses -/

lemma page_case (G : SimpleGraph V) [DecidableRel G.Adj] {m q : ℕ} (_hm : 1 ≤ m)
    (hV : Fintype.card V = m + q + 1) {x y v : V} (hxy : ¬ G.Adj x y) (hxv : G.Adj x v)
    (hvy : (G ⊔ edge x y).Adj v y) [DecidableRel (G ⊔ edge x y).Adj]
    (hc : m ≤ (comm (G ⊔ edge x y) x v).card) :
    v ∉ nn G y ∧ v ∉ nn G x ∧ (nn G x ∪ nn G v).card ≤ q := by
  have hvy' : v ≠ y := fun h => hxy (h ▸ hxv)
  have hGvy : G.Adj v y := by
    rw [sup_adj, edge_adj] at hvy
    rcases hvy with h | ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
    · exact h
    · exact absurd h.symm hxv.ne
    · exact absurd h hvy'
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_nn]; exact fun h => h.2 hGvy.symm
  · rw [mem_nn]; exact fun h => h.2 hxv
  · have hsub : comm (G ⊔ edge x y) x v ⊆ insert y (comm G x v) := by
      intro z hz
      rw [mem_comm, sup_adj, sup_adj, edge_adj, edge_adj] at hz
      rw [mem_insert, mem_comm]
      obtain ⟨h1, h2⟩ := hz
      by_cases hzy : z = y
      · exact Or.inl hzy
      · right
        constructor
        · rcases h1 with h | ⟨⟨-, h⟩ | ⟨-, h⟩, h3⟩
          · exact h
          · exact absurd h hzy
          · exact absurd h.symm h3
        · rcases h2 with h | ⟨⟨-, h⟩ | ⟨h, -⟩, -⟩
          · exact h
          · exact absurd h hzy
          · exact absurd h hvy'
    have h1 := card_le_card hsub
    have h2 := card_insert_le y (comm G x v)
    have h3 := card_comm_adj G hxv
    omega

lemma crit_of_saturated (G : SimpleGraph V) [DecidableRel G.Adj] {m q : ℕ} (hm : 1 ≤ m)
    (hV : Fintype.card V = m + q + 1) (h : IsSaturated (genStar 2 m) G) :
    Crit (nn G) q := by
  classical
  have hfree : ∀ u v, G.Adj u v → (comm G u v).card < m := by
    intro u v huv
    by_contra hlt
    exact h.1 ((contains_two G m).2 ⟨u, v, huv, not_lt.1 hlt⟩)
  refine ⟨fun x => by simp [mem_nn], ?_, ?_, ?_⟩
  · intro x y hy
    rw [mem_nn] at hy ⊢
    exact ⟨hy.1.symm, fun ha => hy.2 ha.symm⟩
  · intro u v huv hv
    have ha : G.Adj u v := by
      by_contra hn
      exact hv (mem_nn.2 ⟨huv.symm, hn⟩)
    have h1 := hfree u v ha
    have h2 := card_comm_adj G ha
    omega
  · intro x y hy
    obtain ⟨hyx, hxy⟩ := mem_nn.1 hy
    obtain ⟨u, v, huv, hc⟩ := (contains_two (G ⊔ edge x y) m).1 (h.2 x y hyx.symm hxy)
    by_cases hG : G.Adj u v
    · obtain ⟨w, hw, hwn⟩ := exists_mem_notMem_of_card_lt_card ((hfree u v hG).trans_le hc)
      obtain ⟨hw1, hw2⟩ := mem_comm.1 hw
      rw [mem_comm, not_and_or] at hwn
      have hcs : comm (G ⊔ edge x y) u v = comm (G ⊔ edge x y) v u := by
        ext z; rw [mem_comm, mem_comm, and_comm]
      -- one of the two edges at w is the new one
      have key : ∀ a b, G.Adj a b → (G ⊔ edge x y).Adj a w → (G ⊔ edge x y).Adj b w →
          ¬ G.Adj a w → m ≤ (comm (G ⊔ edge x y) a b).card →
          (∃ w, w ∉ nn G y ∧ w ∉ nn G x ∧ (nn G x ∪ nn G w).card ≤ q) ∨
          (∃ w, w ∉ nn G y ∧ w ∉ nn G x ∧ (nn G y ∪ nn G w).card ≤ q) := by
        intro a b hab ha hb hna hcab
        rw [sup_adj, edge_adj] at ha
        rcases ha with ha | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
        · exact absurd ha hna
        · exact Or.inl ⟨b, page_case G hm hV hxy hab hb hcab⟩
        · right
          have hcomm : (G ⊔ edge w a) = (G ⊔ edge a w) := by rw [edge_comm]
          have hb' : (G ⊔ edge a w).Adj b w := hcomm ▸ hb
          have hc' : m ≤ (comm (G ⊔ edge a w) a b).card := by
            refine hcab.trans (card_le_card fun z hz => ?_)
            rw [mem_comm] at hz ⊢
            rw [← hcomm]
            exact hz
          obtain ⟨h1, h2, h3⟩ := page_case G hm hV (fun hh => hxy hh.symm) hab hb' hc'
          exact ⟨b, h2, h1, h3⟩
      rcases hwn with hn | hn
      · rcases key u v hG hw1 hw2 hn hc with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
      · rcases key v u hG.symm hw2 hw1 hn (hcs ▸ hc) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
    · right; right
      have huv' : (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
        rw [sup_adj, edge_adj] at huv
        rcases huv with h1 | h1
        · exact absurd h1 hG
        · exact h1.1
      have hsub : comm (G ⊔ edge x y) u v ⊆ comm G x y := by
        intro z hz
        rw [mem_comm] at hz
        have hz' : (G ⊔ edge x y).Adj x z ∧ (G ⊔ edge x y).Adj y z := by
          rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz
          · exact hz.symm
        obtain ⟨h1, h2⟩ := hz'
        have hzx : z ≠ x := h1.ne.symm
        have hzy : z ≠ y := h2.ne.symm
        rw [sup_adj, edge_adj] at h1 h2
        rw [mem_comm]
        constructor
        · rcases h1 with h | ⟨⟨-, h⟩ | ⟨-, h⟩, -⟩
          · exact h
          · exact absurd h hzy
          · exact absurd h hzx
        · rcases h2 with h | ⟨⟨-, h⟩ | ⟨-, h⟩, -⟩
          · exact h
          · exact absurd h hzy
          · exact absurd h hzx
      have h1 := card_le_card hsub
      have h2 := card_comm_nadj G hyx.symm hxy
      omega

/-- **Lower bound.** -/
theorem lower (G : SimpleGraph V) {m n : ℕ} (hm : 1 ≤ m) (hn : m + 2 ≤ n)
    (hV : Fintype.card V = n) (h : IsSaturated (genStar 2 m) G) :
    kt (n - 1) m + (n - 1) ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, n = m + q + 1 := ⟨n - m - 1, by omega⟩
  obtain ⟨h1, h2⟩ := extremal (crit_of_saturated G hm hV h) m hm hV
  have h3 : 2 * G.edgeSet.ncard + ∑ v, (nn G v).card = (m + q + 1) * (m + q) := by
    rw [ncard_edgeSet, ← sum_add_distrib]
    have : ∀ v ∈ (univ : Finset V), G.degree v + (nn G v).card = m + q := by
      intro v _
      have := card_nn G v
      omega
    rw [sum_congr rfl this, sum_const, smul_eq_mul, card_univ, hV]
  generalize ∑ v, (nn G v).card = T at *
  generalize G.edgeSet.ncard = e at *
  have hn1 : m + q + 1 - 1 = m + q := rfl
  rw [hn1]
  unfold kt
  split_ifs with hc
  · have hq : 2 * q ≤ m := by omega
    have h4 := h2 hq
    have e1 : m.choose 2 * 2 + m = m * m := by
      rw [Nat.choose_two_right]
      have := Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
      rw [this]
      cases m with
      | zero => rfl
      | succ k => simp; ring
    have e2 : (m + q - m).choose 2 * 2 + q = q * q := by
      rw [Nat.add_sub_cancel_left, Nat.choose_two_right]
      have := Nat.div_mul_cancel (Nat.even_mul_pred_self q).two_dvd
      rw [this]
      cases q with
      | zero => rfl
      | succ k => simp; ring
    nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk : k + 1 - 1 = k := rfl
    rw [hk]
    have h5 : (k + 1) ^ 2 ≤ 4 * k * (k + 1 + q) + 1 := by nlinarith
    have h6 : 8 * e + 7 ≥ (4 * k * (k + 1 + q) - (k + 1) ^ 2 + 7) + 8 * (k + 1 + q) := by
      have : 4 * k * (k + 1 + q) - (k + 1) ^ 2 + (k + 1) ^ 2 ≤ 4 * k * (k + 1 + q) + 1 := by omega
      by_cases hk0 : k = 0
      · subst hk0
        have e1 : (2 * q + (0 + 1)) ^ 2 = 4 * (q * q + q) + 1 := by ring
        have e2 : (0 + 1 + q + 1) * (0 + 1 + q) = (q * q + q) + 2 * q + 2 := by ring
        have e3 : 4 * 0 * (0 + 1 + q) - (0 + 1) ^ 2 = 0 := by simp
        rw [e1] at h1
        rw [e2] at h3
        rw [e3]
        generalize q * q + q = Q at *
        omega
      · have : (k + 1) ^ 2 ≤ 4 * k * (k + 1 + q) := by
          have : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
          nlinarith
        zify [this]
        zify at h1 h3
        nlinarith
    omega

end containment

end BookSaturation

namespace BookSaturation
open SimpleGraph

/-! ### The star `K_{1,m}` and the cone over a saturated graph -/

section star

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma degree_sup_edge_le (G : SimpleGraph V) [DecidableRel G.Adj] (u v w : V)
    [DecidableRel (G ⊔ edge u v).Adj] :
    (G ⊔ edge u v).degree w ≤ G.degree w + (if w = u ∨ w = v then 1 else 0) := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hw : w = u ∨ w = v
  · rw [ite_eq_left hw]
    have hsub : (G ⊔ edge u v).neighborFinset w ⊆
        insert (if w = u then v else u) (G.neighborFinset w) := by
      intro z hz
      rw [mem_neighborFinset, sup_adj, edge_adj] at hz
      rw [mem_insert, mem_neighborFinset]
      rcases hz with hz | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩
      · exact Or.inr hz
      · left; simp
      · left; simp [hne]
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · rw [ite_eq_right hw, add_zero]
    refine card_le_card fun z hz => ?_
    rw [mem_neighborFinset, sup_adj, edge_adj] at hz
    rw [mem_neighborFinset]
    rcases hz with hz | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩
    · exact hz
    · exact absurd (Or.inl rfl) hw
    · exact absurd (Or.inr rfl) hw

lemma degree_sup_edge_ge (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v)
    (hn : ¬ G.Adj u v) [DecidableRel (G ⊔ edge u v).Adj] :
    G.degree u + 1 ≤ (G ⊔ edge u v).degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_insert_of_notMem (s := G.neighborFinset u) (a := v) (by simpa using hn)]
  refine card_le_card fun z hz => ?_
  rw [mem_neighborFinset, sup_adj, edge_adj]
  rw [mem_insert, mem_neighborFinset] at hz
  rcases hz with rfl | hz
  · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
  · exact Or.inl hz

lemma saturated_one_iff (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} :
    IsSaturated (genStar 1 m) G ↔ (∀ v, G.degree v < m) ∧
      ∀ u v, u ≠ v → ¬ G.Adj u v → m ≤ G.degree u + 1 ∨ m ≤ G.degree v + 1 := by
  classical
  constructor
  · rintro ⟨hf, hs⟩
    have hlt : ∀ v, G.degree v < m := by
      intro v
      by_contra h
      exact hf ((contains_one G m).2 ⟨v, not_lt.1 h⟩)
    refine ⟨hlt, fun u v huv hn => ?_⟩
    obtain ⟨w, hw⟩ := (contains_one _ m).1 (hs u v huv hn)
    have h1 := degree_sup_edge_le G u v w
    by_cases hc : w = u ∨ w = v
    · rw [ite_eq_left hc] at h1
      rcases hc with rfl | rfl
      · exact Or.inl (hw.trans h1)
      · exact Or.inr (hw.trans h1)
    · rw [ite_eq_right hc] at h1
      have := hlt w
      omega
  · rintro ⟨hlt, hs⟩
    refine ⟨fun hc => ?_, fun u v huv hn => ?_⟩
    · obtain ⟨u, hu⟩ := (contains_one G m).1 hc
      have := hlt u
      omega
    · rw [contains_one]
      rcases hs u v huv hn with h | h
      · exact ⟨u, h.trans (degree_sup_edge_ge G huv hn)⟩
      · refine ⟨v, h.trans ?_⟩
        have h1 := degree_sup_edge_ge G huv.symm (fun hh => hn hh.symm)
        refine h1.trans (le_of_eq ?_)
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        congr 1
        ext z
        rw [mem_neighborFinset, mem_neighborFinset, edge_comm]

/-- The cone (join with one new vertex). -/
def cone (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := x ≠ y ∧ ∀ a b, x = some a → y = some b → G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun a b ha hb => (h.2 b a hb ha).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma cone_some {G : SimpleGraph V} {a b : V} : (cone G).Adj (some a) (some b) ↔ G.Adj a b := by
  constructor
  · exact fun h => h.2 a b rfl rfl
  · intro h
    refine ⟨fun hh => h.ne (Option.some.inj hh), ?_⟩
    rintro a' b' ha hb
    rwa [← Option.some.inj ha, ← Option.some.inj hb]

omit [Fintype V] [DecidableEq V] in
lemma cone_none {G : SimpleGraph V} {a : V} : (cone G).Adj none (some a) := by
  refine ⟨by simp, ?_⟩
  intro a' b' ha
  simp at ha

lemma cone_saturated (G : SimpleGraph V) {m : ℕ} (h : IsSaturated (genStar 1 m) G) :
    IsSaturated (genStar 2 m) (cone G) := by
  classical
  obtain ⟨hlt, hs⟩ := (saturated_one_iff G).1 h
  constructor
  · intro hc
    obtain ⟨u, v, huv, hm⟩ := (contains_two _ m).1 hc
    have hone : ∀ b : V, ∀ x : Option V, comm (cone G) x (some b) ⊆
        insert none ((G.neighborFinset b).map Function.Embedding.some) := by
      intro b x z hz
      rw [mem_comm] at hz
      cases z with
      | none => exact mem_insert_self _ _
      | some z =>
        refine mem_insert_of_mem (mem_map_of_mem _ ?_)
        rw [mem_neighborFinset]
        exact cone_some.1 hz.2
    have hnone : ∀ b : V, (comm (cone G) none (some b)).card < m := by
      intro b
      refine lt_of_le_of_lt ?_ (hlt b)
      rw [← card_neighborFinset_eq_degree,
        ← card_map Function.Embedding.some (s := G.neighborFinset b)]
      refine card_le_card fun z hz => ?_
      rcases mem_insert.1 (hone b none hz) with rfl | h1
      · exact absurd rfl (mem_comm.1 hz).1.ne
      · exact h1
    cases u with
    | none =>
      cases v with
      | none => exact huv.ne rfl
      | some b => exact absurd hm (not_le.2 (hnone b))
    | some a =>
      cases v with
      | none =>
        have : comm (cone G) (some a) none = comm (cone G) none (some a) := by
          ext z; rw [mem_comm, mem_comm, and_comm]
        rw [this] at hm
        exact absurd hm (not_le.2 (hnone a))
      | some b =>
        have hab : G.Adj a b := cone_some.1 huv
        have hsub : comm (cone G) (some a) (some b) ⊆
            insert none (((G.neighborFinset b).erase a).map Function.Embedding.some) := by
          intro z hz
          rcases mem_insert.1 (hone b _ hz) with rfl | h1
          · exact mem_insert_self _ _
          · obtain ⟨y, hy, rfl⟩ := mem_map.1 h1
            refine mem_insert_of_mem (mem_map_of_mem _ (mem_erase.2 ⟨?_, hy⟩))
            rintro rfl
            exact (mem_comm.1 hz).1.ne rfl
        have h1 := (card_le_card hsub).trans (card_insert_le _ _)
        rw [card_map, card_erase_of_mem (by simpa using hab.symm),
          card_neighborFinset_eq_degree] at h1
        have h2 := hlt b
        have h3 : 0 < G.degree b := by
          rw [← card_neighborFinset_eq_degree, card_pos]
          exact ⟨a, by simpa using hab.symm⟩
        omega
  · intro u v huv hn
    cases u with
    | none =>
      cases v with
      | none => exact absurd rfl huv
      | some b => exact absurd cone_none hn
    | some a =>
      cases v with
      | none => exact absurd cone_none.symm hn
      | some b =>
        have hab : a ≠ b := fun hh => huv (hh ▸ rfl)
        have hnab : ¬ G.Adj a b := fun hh => hn (cone_some.2 hh)
        have key : ∀ a b : V, a ≠ b → ¬ G.Adj a b → m ≤ G.degree a + 1 →
            genStar 2 m ⊑ (cone G ⊔ edge (some a) (some b)) := by
          intro a b hab hnab hm
          rw [contains_two]
          refine ⟨none, some a, Or.inl cone_none, hm.trans ?_⟩
          rw [← card_neighborFinset_eq_degree,
            ← card_insert_of_notMem (s := G.neighborFinset a) (a := b) (by simpa using hnab),
            ← card_map Function.Embedding.some]
          refine card_le_card fun z hz => ?_
          obtain ⟨y, hy, rfl⟩ := mem_map.1 hz
          rw [mem_comm]
          refine ⟨Or.inl cone_none, ?_⟩
          rw [sup_adj, edge_adj]
          rcases mem_insert.1 hy with rfl | hy
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, fun hh => hab (Option.some.inj hh)⟩
          · rw [mem_neighborFinset] at hy
            exact Or.inl (cone_some.2 hy)
        rcases hs a b hab hnab with h1 | h1
        · exact key a b hab hnab h1
        · rw [edge_comm]
          exact key b a hab.symm (fun hh => hnab hh.symm) h1

lemma cone_edges (G : SimpleGraph V) :
    (cone G).edgeSet.ncard = G.edgeSet.ncard + Fintype.card V := by
  classical
  have h1 := ncard_edgeSet (cone G)
  have h2 := ncard_edgeSet G
  rw [Fintype.sum_option] at h1
  have h3 : (cone G).degree none = Fintype.card V := by
    rw [← card_neighborFinset_eq_degree, ← card_univ,
      ← card_map Function.Embedding.some (s := (univ : Finset V))]
    congr 1
    ext z
    rw [mem_neighborFinset]
    cases z with
    | none => simp
    | some z => simpa using (cone_none (G := G) (a := z))
  have h4 : ∀ v : V, (cone G).degree (some v) = G.degree v + 1 := by
    intro v
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      ← card_map Function.Embedding.some (s := G.neighborFinset v),
      ← card_insert_of_notMem (s := (G.neighborFinset v).map Function.Embedding.some)
        (a := none) (by simp)]
    congr 1
    ext z
    rw [mem_neighborFinset]
    cases z with
    | none => simpa using (cone_none (G := G) (a := v)).symm
    | some z => simpa using (cone_some (G := G) (a := v) (b := z))
  rw [h3, sum_congr rfl (fun v _ => h4 v), sum_add_distrib, ← h2, sum_const, smul_eq_mul,
    mul_one, card_univ] at h1
  omega

end star

/-! ### `K_{1,m}`-saturated graphs attaining formula (4) -/

lemma card_filter_fin (M : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun y : Fin M => P y.val).card = ((range M).filter P).card := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext z
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hz, hP⟩
    exact ⟨⟨z, hz⟩, hP, rfl⟩

/-- Band relation on `{0,…,M-1}`: cyclic distance between `1` and `k`, plus (if `b`) the matching
`{x, x+h}`, `x < h`. -/
def bandRel (M k h : ℕ) (b : Bool) (x y : ℕ) : Prop :=
  (x < y ∧ (y - x ≤ k ∨ M - k ≤ y - x ∨ (b = true ∧ y - x = h ∧ x < h))) ∨
  (y < x ∧ (x - y ≤ k ∨ M - k ≤ x - y ∨ (b = true ∧ x - y = h ∧ y < h)))

instance (M k h : ℕ) (b : Bool) (x y : ℕ) : Decidable (bandRel M k h b x y) := by
  unfold bandRel; infer_instance

/-- The band graph on `Fin M`. -/
def band (M k h : ℕ) (b : Bool) : SimpleGraph (Fin M) where
  Adj x y := bandRel M k h b x.val y.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact lt_irrefl _ h.1⟩

instance (M k h : ℕ) (b : Bool) : DecidableRel (band M k h b).Adj :=
  fun x y => inferInstanceAs (Decidable (bandRel M k h b x.val y.val))

lemma band_count {M k h : ℕ} {b : Bool} (hk : 2 * k < M)
    (hb : b = true → k < h ∧ 2 * h ≤ M) {x : ℕ} (hx : x < M) :
    ((range M).filter fun y => bandRel M k h b x y).card =
      2 * k + (if b = true ∧ x < 2 * h then 1 else 0) := by
  have e : (range M).filter (fun y => bandRel M k h b x y) =
      (Ico (x - k) x ∪ Ico (x + 1) (min (x + k + 1) M)) ∪
      (Ico 0 (x + k + 1 - M) ∪ Ico (x + M - k) M) ∪
      (if b = true ∧ x < 2 * h then {if x < h then x + h else x - h} else ∅) := by
    ext y
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    unfold bandRel
    cases b with
    | false =>
      simp only [Bool.false_eq_true, false_and, or_false, ite_false, notMem_empty]
      omega
    | true =>
      obtain ⟨h1, h2⟩ := hb rfl
      simp only [true_and]
      by_cases hx2 : x < 2 * h
      · rw [ite_eq_left hx2, mem_singleton]
        split_ifs with h3 <;> omega
      · rw [ite_eq_right hx2]
        simp only [notMem_empty, or_false]
        omega
  rw [e, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
    card_union_of_disjoint]
  · simp only [Nat.card_Ico]
    split_ifs <;> simp <;> omega
  · rw [Finset.disjoint_left]
    intro y
    simp only [mem_Ico]
    omega
  · rw [Finset.disjoint_left]
    intro y
    simp only [mem_Ico]
    omega
  · rw [Finset.disjoint_left]
    intro y
    simp only [mem_union, mem_Ico]
    omega
  · rw [Finset.disjoint_left]
    intro y
    simp only [mem_union, mem_Ico]
    split_ifs with h1 h2
    · obtain ⟨h3, h4⟩ := hb h1.1
      rw [mem_singleton]
      omega
    · obtain ⟨h3, h4⟩ := hb h1.1
      rw [mem_singleton]
      omega
    · simp

lemma band_degree {M k h : ℕ} {b : Bool} (hk : 2 * k < M)
    (hb : b = true → k < h ∧ 2 * h ≤ M) (x : Fin M) :
    (band M k h b).degree x = 2 * k + (if b = true ∧ x.val < 2 * h then 1 else 0) := by
  rw [← band_count hk hb x.2, ← card_filter_fin, ← card_neighborFinset_eq_degree]
  congr 1
  ext y
  rw [mem_neighborFinset, mem_filter]
  simp [band]

/-- A clique on `p` vertices next to a graph `R` on `M` vertices, with at most one extra edge
joining the first clique vertex to the vertex `s` of `R` (present iff `e`). -/
def glue (p M : ℕ) (R : SimpleGraph (Fin M)) (e : Bool) (s : ℕ) :
    SimpleGraph (Fin p ⊕ Fin M) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inr i, Sum.inr j => R.Adj i j
    | Sum.inl i, Sum.inr j => e = true ∧ i.val = 0 ∧ j.val = s
    | Sum.inr j, Sum.inl i => e = true ∧ i.val = 0 ∧ j.val = s
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact h rfl
    · exact R.irrefl h⟩

lemma glue_degree_inl (p M : ℕ) (R : SimpleGraph (Fin M)) (e : Bool) (s : ℕ) (hs : s < M)
    (i : Fin p) [DecidableRel (glue p M R e s).Adj] :
    (glue p M R e s).degree (Sum.inl i) + 1 = p + (if e = true ∧ i.val = 0 then 1 else 0) := by
  classical
  have h1 : (glue p M R e s).neighborFinset (Sum.inl i) =
      ((univ : Finset (Fin p)).erase i).map Function.Embedding.inl ∪
      (if e = true ∧ i.val = 0 then {Sum.inr ⟨s, hs⟩} else ∅) := by
    ext z
    rw [mem_neighborFinset, mem_union]
    rcases z with j | j
    · have : (glue p M R e s).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := Iff.rfl
      rw [this]
      split_ifs <;> simp [eq_comm]
    · have : (glue p M R e s).Adj (Sum.inl i) (Sum.inr j) ↔ (e = true ∧ i.val = 0 ∧ j.val = s) :=
        Iff.rfl
      rw [this]
      split_ifs with hc
      · simp [hc.1, hc.2, Fin.ext_iff]
      · simp only [mem_map, mem_erase, mem_univ, and_true, Function.Embedding.inl_apply,
          reduceCtorEq, and_false, exists_false, notMem_empty, or_false, iff_false]
        exact fun h => hc ⟨h.1, h.2.1⟩
  rw [← card_neighborFinset_eq_degree, h1, card_union_of_disjoint, card_map,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  · have := i.2
    split_ifs <;> simp <;> omega
  · rw [Finset.disjoint_left]
    intro z hz
    obtain ⟨j, -, rfl⟩ := mem_map.1 hz
    split_ifs <;> simp

lemma glue_degree_inr (p M : ℕ) (hp : 0 < p) (R : SimpleGraph (Fin M)) [DecidableRel R.Adj]
    (e : Bool) (s : ℕ) (j : Fin M) [DecidableRel (glue p M R e s).Adj] :
    (glue p M R e s).degree (Sum.inr j) = R.degree j + (if e = true ∧ j.val = s then 1 else 0) := by
  classical
  have h1 : (glue p M R e s).neighborFinset (Sum.inr j) =
      (R.neighborFinset j).map Function.Embedding.inr ∪
      (if e = true ∧ j.val = s then {Sum.inl ⟨0, hp⟩} else ∅) := by
    ext z
    rw [mem_neighborFinset, mem_union]
    rcases z with i | i
    · have : (glue p M R e s).Adj (Sum.inr j) (Sum.inl i) ↔ (e = true ∧ i.val = 0 ∧ j.val = s) :=
        Iff.rfl
      rw [this]
      split_ifs with hc
      · simp [hc.1, hc.2, Fin.ext_iff]
      · simp only [mem_map, Function.Embedding.inr_apply, reduceCtorEq, and_false, exists_false,
          notMem_empty, or_false, iff_false]
        exact fun h => hc ⟨h.1, h.2.2⟩
    · have : (glue p M R e s).Adj (Sum.inr j) (Sum.inr i) ↔ R.Adj j i := Iff.rfl
      rw [this]
      split_ifs <;> simp
  rw [← card_neighborFinset_eq_degree, h1, card_union_of_disjoint, card_map,
    card_neighborFinset_eq_degree]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro z hz
    obtain ⟨j, -, rfl⟩ := mem_map.1 hz
    split_ifs <;> simp

lemma sum_ite_val {p : ℕ} (e : Bool) (s : ℕ) (hs : s < p) :
    ∑ i : Fin p, (if e = true ∧ i.val = s then 1 else 0) = if e = true then 1 else 0 := by
  cases e with
  | false => simp
  | true =>
    simp only [true_and, ite_true]
    rw [sum_eq_single (⟨s, hs⟩ : Fin p)]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      exact fun h => hb (Fin.ext h)
    · simp

/-- A glued graph whose `R`-side vertices all have degree `m - 1` is `K_{1,m}`-saturated. -/
lemma glue_spec {p M m : ℕ} (hp : 0 < p) (R : SimpleGraph (Fin M)) [DecidableRel R.Adj] (e : Bool)
    (s : ℕ) (hs : s < M)
    (hR : ∀ j : Fin M, R.degree j + (if e = true ∧ j.val = s then 1 else 0) + 1 = m)
    (hpm : p + (if e = true then 1 else 0) ≤ m) :
    IsSaturated (genStar 1 m) (glue p M R e s) ∧
      2 * (glue p M R e s).edgeSet.ncard + p + M =
        p * p + (if e = true then 1 else 0) + M * m := by
  classical
  constructor
  · rw [saturated_one_iff]
    constructor
    · rintro (i | j)
      · have h1 := glue_degree_inl p M R e s hs i
        have : (if e = true ∧ i.val = 0 then 1 else 0) ≤ (if e = true then 1 else 0) := by
          split_ifs <;> simp_all
        omega
      · have h1 := glue_degree_inr p M hp R e s j
        have := hR j
        omega
    · rintro (i | i) (j | j) hne hn
      · exact absurd (fun h => hne (h ▸ rfl) : i ≠ j) hn
      · right
        have h1 := glue_degree_inr p M hp R e s j
        have := hR j
        omega
      · left
        have h1 := glue_degree_inr p M hp R e s i
        have := hR i
        omega
      · left
        have h1 := glue_degree_inr p M hp R e s i
        have := hR i
        omega
  · rw [ncard_edgeSet, Fintype.sum_sum_type]
    have h1 : ∑ i : Fin p, (glue p M R e s).degree (Sum.inl i) + p =
        p * p + (if e = true then 1 else 0) := by
      have : ∑ i : Fin p, ((glue p M R e s).degree (Sum.inl i) + 1) =
          ∑ i : Fin p, (p + (if e = true ∧ i.val = 0 then 1 else 0)) :=
        sum_congr rfl fun i _ => glue_degree_inl p M R e s hs i
      rw [sum_add_distrib, sum_add_distrib, sum_ite_val e 0 hp] at this
      simpa using this
    have h2 : ∑ j : Fin M, (glue p M R e s).degree (Sum.inr j) + M = M * m := by
      have : ∑ j : Fin M, ((glue p M R e s).degree (Sum.inr j) + 1) = ∑ j : Fin M, m :=
        sum_congr rfl fun j _ => by rw [glue_degree_inr p M hp R e s j, hR j]
      rw [sum_add_distrib] at this
      simpa using this
    omega

/-- Existence of `K_{1,m}`-saturated graphs with at most `kt N m` edges. -/
lemma exists_star {N m : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = N ∧
      IsSaturated (genStar 1 m) G ∧ G.edgeSet.ncard ≤ kt N m := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, N = m + q := ⟨N - m, by omega⟩
  have hq : 1 ≤ q := by omega
  unfold kt
  by_cases hc : 2 * (m + q) + 1 ≤ 3 * m
  · -- two cliques: `q` vertices and `m` vertices
    rw [ite_eq_left hc]
    have hR : ∀ j : Fin m, (⊤ : SimpleGraph (Fin m)).degree j +
        (if false = true ∧ j.val = 0 then 1 else 0) + 1 = m := by
      intro j
      have := j.2
      simp
      omega
    obtain ⟨h1, h2⟩ := glue_spec (p := q) (M := m) (m := m) hq ⊤ false 0 (by omega) hR
      (by simp; omega)
    refine ⟨_, inferInstance, glue q m ⊤ false 0, by simp [add_comm], h1, ?_⟩
    have e1 : m.choose 2 * 2 + m = m * m := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd]
      cases m with
      | zero => rfl
      | succ k => simp; ring
    have e2 : (m + q - m).choose 2 * 2 + q = q * q := by
      rw [Nat.add_sub_cancel_left, Nat.choose_two_right,
        Nat.div_mul_cancel (Nat.even_mul_pred_self q).two_dvd]
      cases q with
      | zero => rfl
      | succ k => simp; ring
    simp only [Bool.false_eq_true, ite_false] at h2
    omega
  · rw [ite_eq_right hc]
    have hmq : m ≤ 2 * q := by omega
    rcases Nat.even_or_odd' m with ⟨p, rfl | rfl⟩
    · -- m = 2p
      have hp : 0 < p := by omega
      obtain ⟨M, hM⟩ : ∃ M, M = q + p := ⟨_, rfl⟩
      obtain ⟨h, e, he, hMh⟩ : ∃ (h : ℕ) (e : Bool), h ≤ M ∧
          M = 2 * h + (if e = true then 1 else 0) := by
        rcases Nat.even_or_odd' M with ⟨h, hh | hh⟩
        · exact ⟨h, false, by omega, by simp [hh]⟩
        · exact ⟨h, true, by omega, by simp [hh]⟩
      have hph : p ≤ h := by
        split_ifs at hMh <;> omega
      have hdeg : ∀ j : Fin M, (band M (p - 1) h true).degree j +
          (if e = true ∧ j.val = M - 1 then 1 else 0) + 1 = 2 * p := by
        intro j
        have hj := j.2
        rw [band_degree (by split_ifs at hMh <;> omega)
          (fun _ => ⟨by omega, by split_ifs at hMh <;> omega⟩)]
        cases e with
        | false =>
          simp only [Bool.false_eq_true, ite_false, false_and, true_and] at hMh ⊢
          rw [ite_eq_left (by omega)]
          omega
        | true =>
          simp only [ite_true, true_and] at hMh ⊢
          split_ifs <;> omega
      obtain ⟨h1, h2⟩ := glue_spec (p := p) (M := M) (m := 2 * p) hp (band M (p - 1) h true) e
        (M - 1) (by omega) hdeg (by split_ifs <;> omega)
      refine ⟨_, inferInstance, glue p M (band M (p - 1) h true) e (M - 1), by
        simp; omega, h1, ?_⟩
      subst hM
      generalize (glue p (q + p) (band (q + p) (p - 1) h true) e (q + p - 1)).edgeSet.ncard = E at *
      have hθ : (if e = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
      generalize (if e = true then 1 else 0) = θ at *
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by omega⟩
      have e3 : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
      rw [e3]
      have hle : (2 * (t + 1)) ^ 2 ≤ 4 * (2 * t + 1) * (2 * (t + 1) + q) := by nlinarith
      zify [hle] at h2 hθ ⊢
      nlinarith
    · -- m = 2p+1
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · -- m = 1: the empty graph
        refine ⟨Fin (2 * 0 + 1 + q), inferInstance, ⊥, by simp, ?_, by simp⟩
        rw [saturated_one_iff]
        simp
      · have hdeg : ∀ j : Fin (q + p + 1), (band (q + p + 1) p 0 false).degree j +
            (if false = true ∧ j.val = 0 then 1 else 0) + 1 = 2 * p + 1 := by
          intro j
          rw [band_degree (by omega) (by simp)]
          simp
        obtain ⟨h1, h2⟩ := glue_spec (p := p) (M := q + p + 1) (m := 2 * p + 1) hp
          (band (q + p + 1) p 0 false) false 0 (by omega) hdeg (by simp; omega)
        refine ⟨_, inferInstance, glue p (q + p + 1) (band (q + p + 1) p 0 false) false 0, by
          simp; omega, h1, ?_⟩
        generalize (glue p (q + p + 1) (band (q + p + 1) p 0 false) false 0).edgeSet.ncard = E at *
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        have e3 : 2 * p + 1 - 1 = 2 * p := by omega
        rw [e3]
        have hle : (2 * p + 1) ^ 2 ≤ 4 * (2 * p) * (2 * p + 1 + q) := by nlinarith
        simp only [Bool.false_eq_true, ite_false] at h2
        zify [hle] at h2 ⊢
        nlinarith

/-! ### Main theorems -/

/-- `sat(n, K_{1,m})` is at most formula (4). -/
lemma sat_star_le {N m : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N) : sat N (genStar 1 m) ≤ kt N m := by
  obtain ⟨V, _, G, hV, hs, he⟩ := exists_star hm hN
  rw [← hV]
  rw [← hV] at he
  exact (sat_le hs).trans he

/-- Saturated graphs attaining `sat` exist (so `sat` is never the junk value of `sInf ∅`). -/
theorem exists_saturated_one {N m : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N) :
    ∃ G : SimpleGraph (Fin N), IsSaturated (genStar 1 m) G ∧
      G.edgeSet.ncard = sat N (genStar 1 m) := by
  classical
  obtain ⟨V, _, G, hV, hs, -⟩ := exists_star hm hN
  have hne : {k | ∃ G : SimpleGraph (Fin N), IsSaturated (genStar 1 m) G ∧
      G.edgeSet.ncard = k}.Nonempty := by
    subst hV
    exact ⟨_, _, hs.iso (Iso.map (Fintype.equivFin V) G), rfl⟩
  exact Nat.sInf_mem hne

/-- Inequality (5) of the paper for `l = 2`. -/
theorem sat_two_le {n m : ℕ} (hm : 1 ≤ m) (hn : m + 2 ≤ n) :
    sat n (genStar 2 m) ≤ sat (n - 1) (genStar 1 m) + (n - 1) := by
  classical
  obtain ⟨G, hs, he⟩ := exists_saturated_one (N := n - 1) (m := m) hm (by omega)
  have h1 := sat_le (cone_saturated G hs)
  rw [cone_edges, he, Fintype.card_option, Fintype.card_fin] at h1
  rwa [Nat.sub_add_cancel (by omega)] at h1

theorem exists_saturated_two {n m : ℕ} (hm : 1 ≤ m) (hn : m + 2 ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsSaturated (genStar 2 m) G ∧
      G.edgeSet.ncard = sat n (genStar 2 m) := by
  classical
  obtain ⟨G, hs, -⟩ := exists_saturated_one (N := n - 1) (m := m) hm (by omega)
  have hne : {k | ∃ G : SimpleGraph (Fin n), IsSaturated (genStar 2 m) G ∧
      G.edgeSet.ncard = k}.Nonempty := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : Fintype.card (Option (Fin (k + 1 - 1))) = k + 1 := by simp
    have h2 := (cone_saturated G hs).iso (Iso.map (Fintype.equivFinOfCardEq hk) (cone G))
    exact ⟨_, _, h2, rfl⟩
  exact Nat.sInf_mem hne

/-- **Main theorem.**  Equality holds in (5) for `l = 2`, every `m ≥ 1` and every `n ≥ m + 2`:
`sat(n, S_{2,m}) = sat(n - 1, K_{1,m}) + (n - 1)`. -/
theorem sat_generalised_star_two {n m : ℕ} (hm : 1 ≤ m) (hn : m + 2 ≤ n) :
    sat n (genStar 2 m) =
      sat (n - 2 + 1) (genStar 1 m) + (2 - 1).choose 2 + (2 - 1) * (n - 2 + 1) := by
  obtain ⟨G, hs, he⟩ := exists_saturated_two hm hn
  have h1 := lower G hm hn (Fintype.card_fin n) hs
  rw [he] at h1
  have h2 := sat_star_le (N := n - 1) (m := m) hm (by omega)
  have h3 := sat_two_le hm hn
  have e1 : n - 2 + 1 = n - 1 := by omega
  have e2 : (2 - 1).choose 2 = 0 := by decide
  rw [e1, e2]
  omega

/-- Explicit value (books `B_m = S_{2,m}`, all `n ≥ m + 2`). -/
theorem sat_book_explicit {n m : ℕ} (hm : 1 ≤ m) (hn : m + 2 ≤ n) :
    sat n (genStar 2 m) = kt (n - 1) m + (n - 1) := by
  obtain ⟨G, hs, he⟩ := exists_saturated_two hm hn
  have h1 := lower G hm hn (Fintype.card_fin n) hs
  rw [he] at h1
  have h2 := sat_star_le (N := n - 1) (m := m) hm (by omega)
  have h3 := sat_two_le hm hn
  omega

/-- Formula (4), the Kászonyi–Tuza theorem (known; recovered as a by-product). -/
theorem sat_star_explicit {N m : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N) :
    sat N (genStar 1 m) = kt N m := by
  have h1 := sat_book_explicit (n := N + 1) (m := m) hm (by omega)
  have h3 := sat_two_le (n := N + 1) (m := m) hm (by omega)
  have h2 := sat_star_le hm hN
  rw [Nat.add_sub_cancel] at h1 h3
  omega

end BookSaturation

namespace BookSaturation
open SimpleGraph

/-- **Conjecture 1.1 of Chen, Faudree and Gould (2008)** for books `B_p = S_{2,p}`, every `p ≥ 1`
and every `n ≥ p + 2`, with equality.  The right-hand sides are the values printed there for
`2 ‖G(n,p)‖`: first the range `n ≥ (3p+1)/2`, then the small order case `n = p + 1 + s < (3p+1)/2`.
The subtractions are moved to the left-hand side. -/
theorem book_values {n p : ℕ} (hp : 1 ≤ p) (hn : p + 2 ≤ n) :
    (3 * p + 1 ≤ 2 * n →
      2 * sat n (genStar 2 p) + (p / 2) * ((p + 1) / 2) =
        (p + 1) * (n - 1) + (if p % 2 = 0 ∧ (n - p / 2) % 2 = 0 then 1 else 0)) ∧
    (∀ s, n = p + 1 + s → 2 * n < 3 * p + 1 →
      2 * sat n (genStar 2 p) + s * (p - s) = (p + 1) * (n - 1)) := by
  rw [sat_book_explicit hp hn]
  have hch : ∀ a : ℕ, a.choose 2 * 2 + a = a * a := by
    intro a
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd]
    cases a with
    | zero => rfl
    | succ k => simp; ring
  constructor
  · intro hr
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    have hN : N + 1 - 1 = N := rfl
    rw [hN]
    rcases Nat.even_or_odd' p with ⟨a, rfl | rfl⟩
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      unfold kt
      rw [ite_eq_right (by omega)]
      have e1 : 2 * (b + 1) / 2 = b + 1 := by omega
      have e2 : (2 * (b + 1) + 1) / 2 = b + 1 := by omega
      have e3 : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
      rw [e1, e2, e3]
      obtain ⟨Y, hY⟩ : ∃ Y, (2 * b + 1) * N = (b + 1) * (b + 1) + Y :=
        Nat.exists_eq_add_of_le (by nlinarith)
      have e4 : 4 * (2 * b + 1) * N - (2 * (b + 1)) ^ 2 + 7 = 4 * Y + 7 := by
        have : 4 * (2 * b + 1) * N = (2 * (b + 1)) ^ 2 + 4 * Y := by
          have : 4 * (2 * b + 1) * N = 4 * ((2 * b + 1) * N) := by ring
          rw [this, hY]; ring
        omega
      rw [e4]
      have hpar : ((b + 1) * (b + 1)) % 2 = (b + 1) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one (b + 1) with h | h <;> simp [Nat.mul_mod, h]
      have e5 : (2 * (b + 1) + 1) * N = (2 * b + 1) * N + 2 * N := by ring
      have e6 : (2 * b + 1) * N = 2 * (b * N) + N := by ring
      have e7 : (2 * (b + 1)) % 2 = 0 := by omega
      rw [e5, hY]
      rw [hY] at e6
      simp only [e7, true_and]
      generalize (b + 1) * (b + 1) = A at *
      generalize b * N = B at *
      split_ifs <;> omega
    · have e1 : (2 * a + 1) / 2 = a := by omega
      have e2 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
      have e7 : ¬ ((2 * a + 1) % 2 = 0 ∧ (N + 1 - a) % 2 = 0) := by omega
      rw [e1, e2, ite_eq_right e7]
      unfold kt
      split_ifs with hc
      · have hNa : N = 2 * a + 1 + a := by omega
        subst hNa
        rw [Nat.add_sub_cancel_left]
        have h1 := hch (2 * a + 1)
        have h2 := hch a
        nlinarith
      · have e3 : 2 * a + 1 - 1 = 2 * a := by omega
        rw [e3]
        obtain ⟨Y, hY⟩ : ∃ Y, 2 * a * N = a * (a + 1) + Y :=
          Nat.exists_eq_add_of_le (by nlinarith)
        have hpar : (a * (a + 1)) % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
        have e4 : 4 * (2 * a) * N - (2 * a + 1) ^ 2 + 7 = 4 * Y + 6 ∨
            (4 * (2 * a) * N - (2 * a + 1) ^ 2 + 7 = 7 ∧ Y = 0) := by
          have h1 : 4 * (2 * a) * N = 4 * (a * (a + 1)) + 4 * Y := by
            have : 4 * (2 * a) * N = 4 * (2 * a * N) := by ring
            rw [this, hY]; ring
          have h2 : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
          rw [h1, h2]
          omega
        have e5 : (2 * a + 1 + 1) * N = 2 * a * N + 2 * N := by ring
        have e6 : 2 * a * N = 2 * (a * N) := by ring
        rw [e5, hY]
        rw [hY] at e6
        generalize a * (a + 1) = A at *
        generalize a * N = B at *
        rcases e4 with e4 | ⟨e4, rfl⟩ <;> rw [e4] <;> omega
  · rintro s rfl hs
    have hN : p + 1 + s - 1 = p + s := by omega
    rw [hN]
    unfold kt
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    obtain ⟨t, rfl⟩ : ∃ t, p = s + t := ⟨p - s, by omega⟩
    rw [Nat.add_sub_cancel_left]
    have h1 := hch (s + t)
    have h2 := hch s
    nlinarith

/-! ### Sanity checks -/

/-- The hypothesis bundle `Crit` is satisfiable for all `m ≥ 1`, `q ≥ 1`. -/
theorem crit_nonvacuous {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    ∃ N : Fin (m + q + 1) → Finset (Fin (m + q + 1)), Crit N q := by
  classical
  obtain ⟨G, hs, -⟩ := exists_saturated_two (n := m + q + 1) (m := m) hm (by omega)
  exact ⟨_, crit_of_saturated G hm (Fintype.card_fin _) hs⟩

/-- `S_{2,1}` is the triangle: `sat(n, K_3) = n - 1` (Erdős–Hajnal–Moon). -/
example : kt 6 1 + 6 = 6 := by decide
/-- `S_{2,2} = K_4 - e`, `n = 7`: value 9. -/
example : kt 6 2 + 6 = 9 := by decide
/-- `S_{2,3}`, `n = 8`: value 13. -/
example : kt 7 3 + 7 = 13 := by decide

end BookSaturation
