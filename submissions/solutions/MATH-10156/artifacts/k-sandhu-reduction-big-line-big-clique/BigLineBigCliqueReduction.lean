import Mathlib

/-!
# Formal Reduction for the Big-Line-Big-Clique Conjecture (MATH-10156)

The **Big-Line-Big-Clique Conjecture** (Kára, Pór, and Wood, 2005) asks whether for all integers
`k, l ≥ 2` there exists `N = N(k, l)` such that every finite planar point set `P ⊆ ℝ²` with
`|P| ≥ N` contains either `l` collinear points or `k` pairwise visible points (a `K_k` clique
in the point-visibility graph `G(P)`).

We formalize the exact planar point-visibility model in standalone Lean 4.36.0 + Mathlib v4.36.0
(zero `sorry`, standard axioms only) and prove:
1. `bigLineBigClique_l_three`: Sharp general-position case `N(k, 3) = k`.
2. `bigLineBigClique_k_two`: Sharp `k = 2` case `N(2, l) = 2` (closest pair is mutually visible).
3. `bigLineBigClique_k_three`: Sharp `k = 3` case `N(3, l) = l` (minimum-positive-area triangle
   has all three edges free of interior points of `P`, hence forms a `K_3` in `G(P)`).
4. `card_sub_one_le_mul_visDeg`: Exact ray-partition visibility-degree lower bound: if `P` has
   no `l` collinear points (`l ≥ 3`), then every point `a ∈ P` has
   `|P| - 1 ≤ (l - 2) * deg_{G(P)}(a)`.
5. `bigLineBigClique_iff_high_min_deg_clique`: Exact reduction of the full conjecture to finding
   a `K_k` clique in point-visibility graphs of `l`-collinear-free planar point sets with linear
   minimum degree `deg_{G(P)}(a) ≥ (|P| - 1) / (l - 2)`.
-/

open scoped BigOperators Classical

namespace MATH10156

/-- Points in the Euclidean plane `ℝ²`. -/
abbrev Pt := ℝ × ℝ

/-- Signed twice-area (2D cross product) of the triangle `(a, b, c)`. -/
def cross2 (a b c : Pt) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Three points are collinear iff their 2D cross product vanishes. -/
def AreCollinear (a b c : Pt) : Prop :=
  cross2 a b c = 0

/-- Squared Euclidean distance in `ℝ²`. -/
def distSq (a b : Pt) : ℝ :=
  (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2

/-- `p` lies on the open line segment between `a` and `b`. -/
def OnOpenSegment (p a b : Pt) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    p.1 = (1 - t) * a.1 + t * b.1 ∧ p.2 = (1 - t) * a.2 + t * b.2

/-- Two distinct points `a, b` are mutually visible in `P` iff no point of `P` lies on the
open segment between `a` and `b`. -/
def Visible (P : Finset Pt) (a b : Pt) : Prop :=
  a ≠ b ∧ ∀ p ∈ P, ¬ OnOpenSegment p a b

/-- `P` contains `l` collinear points. -/
def HasCollinear (P : Finset Pt) (l : ℕ) : Prop :=
  ∃ L : Finset Pt, L ⊆ P ∧ L.card = l ∧ ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, AreCollinear a b c

/-- `P` contains a `k`-clique in its point-visibility graph `G(P)`. -/
def HasVisClique (P : Finset Pt) (k : ℕ) : Prop :=
  ∃ K : Finset Pt, K ⊆ P ∧ K.card = k ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Visible P a b

/-- The Big-Line-Big-Clique statement for parameters `(k, l)`. -/
def BigLineBigClique (k l : ℕ) : Prop :=
  ∃ N : ℕ, ∀ P : Finset Pt, N ≤ P.card → HasCollinear P l ∨ HasVisClique P k

/-- Visibility neighborhood of `a` in `P`. -/
noncomputable def visNeighbors (P : Finset Pt) (a : Pt) : Finset Pt :=
  P.filter (fun b => Visible P a b)

lemma distSq_nonneg (a b : Pt) : 0 ≤ distSq a b := by
  unfold distSq
  positivity

lemma distSq_pos_iff {a b : Pt} : 0 < distSq a b ↔ a ≠ b := by
  constructor
  · intro h heq
    subst heq
    simp [distSq] at h
  · intro hne
    unfold distSq
    by_contra hle
    push Not at hle
    have h1 : (b.1 - a.1) ^ 2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have h2 : (b.2 - a.2) ^ 2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have hx : a.1 = b.1 := by nlinarith [sq_eq_zero_iff.mp h1]
    have hy : a.2 = b.2 := by nlinarith [sq_eq_zero_iff.mp h2]
    exact hne (Prod.ext hx hy)

lemma onOpenSegment_symm {p a b : Pt} (h : OnOpenSegment p a b) : OnOpenSegment p b a := by
  rcases h with ⟨t, ht0, ht1, hx, hy⟩
  refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩ <;> linarith

lemma onOpenSegment_collinear {p a b : Pt} (h : OnOpenSegment p a b) : AreCollinear a p b := by
  rcases h with ⟨t, _, _, hx, hy⟩
  unfold AreCollinear cross2
  rw [hx, hy]
  ring

lemma onOpenSegment_ne_left {p a b : Pt} (hab : a ≠ b) (h : OnOpenSegment p a b) : p ≠ a := by
  rcases h with ⟨t, ht0, _, hx, hy⟩
  intro hpa
  rw [hpa] at hx hy
  have h1 : t * (b.1 - a.1) = 0 := by linarith
  have h2 : t * (b.2 - a.2) = 0 := by linarith
  have hx' : a.1 = b.1 := by
    rcases mul_eq_zero.mp h1 with ht | hd
    · linarith
    · linarith
  have hy' : a.2 = b.2 := by
    rcases mul_eq_zero.mp h2 with ht | hd
    · linarith
    · linarith
  exact hab (Prod.ext hx' hy')

lemma onOpenSegment_ne_right {p a b : Pt} (hab : a ≠ b) (h : OnOpenSegment p a b) : p ≠ b :=
  onOpenSegment_ne_left hab.symm (onOpenSegment_symm h)

lemma onOpenSegment_distSq_lt {p a b : Pt} (hab : a ≠ b) (h : OnOpenSegment p a b) :
    distSq a p < distSq a b := by
  rcases h with ⟨t, ht0, ht1, hx, hy⟩
  have hpos : 0 < distSq a b := distSq_pos_iff.mpr hab
  have hrel : distSq a p = t ^ 2 * distSq a b := by
    unfold distSq
    rw [hx, hy]
    ring
  rw [hrel]
  have ht2 : t ^ 2 < 1 := by nlinarith
  nlinarith

lemma cross2_onOpenSegment {p a b c : Pt} (h : OnOpenSegment p a b) :
    cross2 a p c = (Classical.choose h) * cross2 a b c := by
  have hspec := Classical.choose_spec h
  set t := Classical.choose h
  rcases hspec with ⟨_, _, hx, hy⟩
  unfold cross2
  rw [hx, hy]
  ring

lemma cross2_abs_symm_12 (a b c : Pt) : |cross2 a b c| = |cross2 b a c| := by
  have : cross2 b a c = -cross2 a b c := by unfold cross2; ring
  rw [this, abs_neg]

lemma cross2_abs_cyc (a b c : Pt) : |cross2 a b c| = |cross2 b c a| := by
  have : cross2 b c a = cross2 a b c := by unfold cross2; ring
  rw [this]

/-- **Theorem 1 (Sharp General-Position Case `l = 3`):**
For every `k`, `BigLineBigClique k 3` holds with the sharp threshold `N = k`. -/
theorem bigLineBigClique_l_three (k : ℕ) : BigLineBigClique k 3 := by
  refine ⟨k, fun P hP => ?_⟩
  by_cases hcoll : HasCollinear P 3
  · exact Or.inl hcoll
  · right
    obtain ⟨K, hKP, hKcard⟩ := Finset.exists_subset_card_eq hP
    refine ⟨K, hKP, hKcard, fun a ha b hb hab => ⟨hab, fun p hp hseg => hcoll ?_⟩⟩
    have hpa : p ≠ a := onOpenSegment_ne_left hab hseg
    have hpb : p ≠ b := onOpenSegment_ne_right hab hseg
    refine ⟨{a, p, b}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hKP ha
      · exact hp
      · exact hKP hb
    · rw [Finset.card_insert_of_notMem (by simp [hpa.symm, hab]),
        Finset.card_insert_of_notMem (by simp [hpb]), Finset.card_singleton]
    · rcases hseg with ⟨t, _, _, hpx, hpy⟩
      intro x hx y hy z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      unfold AreCollinear cross2
      rcases hx with rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;>
        (try simp only [hpx, hpy]) <;> ring

/-- **Theorem 2 (Sharp `k = 2` Case):**
For every `l`, `BigLineBigClique 2 l` holds with the sharp threshold `N = 2`:
any point `a ∈ P` and a closest point `b ∈ P \ {a}` are mutually visible. -/
theorem bigLineBigClique_k_two (l : ℕ) : BigLineBigClique 2 l := by
  refine ⟨2, fun P hP => Or.inr ?_⟩
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  have hne' : (P.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (P.erase a) (fun x => distSq a x) hne'
  have hbP : b ∈ P := Finset.mem_of_mem_erase hb
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  have hvis : Visible P a b := by
    refine ⟨hab, fun p hp hseg => ?_⟩
    have hpa : p ≠ a := onOpenSegment_ne_left hab hseg
    have hp_er : p ∈ P.erase a := Finset.mem_erase.mpr ⟨hpa, hp⟩
    have hlt := onOpenSegment_distSq_lt hab hseg
    have hle := hmin p hp_er
    linarith
  refine ⟨{a, b}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hbP
  · rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hvis
    · exact ⟨hab.symm, fun p hp hseg => hvis.2 p hp (onOpenSegment_symm hseg)⟩
    · exact absurd rfl hxy

/-- **Theorem 3 (Sharp `k = 3` Case via Minimum-Positive-Area Triangle):**
For every `l`, `BigLineBigClique 3 l` holds with the sharp threshold `N = l`.
If `|P| ≥ l` and `P` has no `l` collinear points, then `P` contains a non-collinear triple,
and any triple `(a, b, c) ∈ P³` minimizing positive triangle area `|cross2 a b c|` forms a
`K_3` clique in `G(P)`. -/
theorem bigLineBigClique_k_three (l : ℕ) : BigLineBigClique 3 l := by
  refine ⟨l, fun P hP => ?_⟩
  by_cases hcoll : HasCollinear P l
  · exact Or.inl hcoll
  · right
    -- P cannot be all collinear, otherwise any l-element subset of P would be l collinear points.
    have hex_noncoll : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, cross2 a b c ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨L, hLP, hLcard⟩ := Finset.exists_subset_card_eq hP
      exact hcoll ⟨L, hLP, hLcard, fun a ha b hb c hc => hall a (hLP ha) b (hLP hb) c (hLP hc)⟩
    let T : Finset (Pt × Pt × Pt) :=
      (P ×ˢ (P ×ˢ P)).filter (fun t => cross2 t.1 t.2.1 t.2.2 ≠ 0)
    have hTne : T.Nonempty := by
      rcases hex_noncoll with ⟨a, ha, b, hb, c, hc, hne⟩
      exact ⟨(a, b, c), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, hne⟩⟩
    obtain ⟨⟨a, b, c⟩, habc_mem, hmin⟩ :=
      Finset.exists_min_image T (fun t => |cross2 t.1 t.2.1 t.2.2|) hTne
    rcases Finset.mem_filter.mp habc_mem with ⟨habc_prod, hne0⟩
    rcases Finset.mem_product.mp habc_prod with ⟨ha, hbc_prod⟩
    rcases Finset.mem_product.mp hbc_prod with ⟨hb, hc⟩
    have hab : a ≠ b := by
      intro h; subst h; apply hne0; unfold cross2; ring
    have hbc : b ≠ c := by
      intro h; subst h; apply hne0; unfold cross2; ring
    have hac : a ≠ c := by
      intro h; subst h; apply hne0; unfold cross2; ring
    have hpos : 0 < |cross2 a b c| := abs_pos.mpr hne0
    -- Helper: no p ∈ P can lie on the open segment between any two vertices of a min-area triangle.
    have hseg_empty : ∀ u v w : Pt, u ∈ P → v ∈ P → w ∈ P →
        |cross2 u v w| = |cross2 a b c| →
        ∀ p ∈ P, ¬ OnOpenSegment p u v := by
      intro u v w hu hv hw harea p hp hseg
      have hspec := Classical.choose_spec hseg
      set t := Classical.choose hseg
      have ht0 : 0 < t := hspec.1
      have ht1 : t < 1 := hspec.2.1
      have hcr : cross2 u p w = t * cross2 u v w := cross2_onOpenSegment hseg
      have hcr_ne : cross2 u p w ≠ 0 := by
        rw [hcr]
        have huvw_ne : cross2 u v w ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at harea
          linarith
        exact mul_ne_zero ht0.ne' huvw_ne
      have hmem : (u, p, w) ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hp, hw⟩⟩, hcr_ne⟩
      have hle := hmin (u, p, w) hmem
      have habs : |cross2 u p w| = t * |cross2 a b c| := by
        rw [hcr, abs_mul, abs_of_pos ht0, harea]
      nlinarith
    have hvis_ab : Visible P a b := ⟨hab, hseg_empty a b c ha hb hc rfl⟩
    have hvis_bc : Visible P b c := ⟨hbc, hseg_empty b c a hb hc ha (cross2_abs_cyc a b c).symm⟩
    have hvis_ca : Visible P c a :=
      ⟨hac.symm, hseg_empty c a b hc ha hb (by rw [cross2_abs_cyc a b c, cross2_abs_cyc b c a])⟩
    refine ⟨{a, b, c}, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hvis_ab
      · exact ⟨hac, fun p hp hseg => hvis_ca.2 p hp (onOpenSegment_symm hseg)⟩
      · exact ⟨hab.symm, fun p hp hseg => hvis_ab.2 p hp (onOpenSegment_symm hseg)⟩
      · exact absurd rfl hxy
      · exact hvis_bc
      · exact hvis_ca
      · exact ⟨hbc.symm, fun p hp hseg => hvis_bc.2 p hp (onOpenSegment_symm hseg)⟩
      · exact absurd rfl hxy

/-- Every point `q ∈ P \ {a}` lies on the closed ray from `a` through a unique closest
visible neighbor `v ∈ visNeighbors P a` (either `v = q` or `OnOpenSegment v a q`). -/
lemma exists_visible_on_ray {P : Finset Pt} {a q : Pt} (hq : q ∈ P) (haq : a ≠ q) :
    ∃ v ∈ visNeighbors P a, v = q ∨ OnOpenSegment v a q := by
  let S : Finset Pt := P.filter (fun p => p = q ∨ OnOpenSegment p a q)
  have hSne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, Or.inl rfl⟩⟩
  obtain ⟨v, hvS, hmin⟩ := Finset.exists_min_image S (fun p => distSq a p) hSne
  rcases Finset.mem_filter.mp hvS with ⟨hvP, hv_ray⟩
  have hav : a ≠ v := by
    rcases hv_ray with rfl | hseg
    · exact haq
    · exact (onOpenSegment_ne_left haq hseg).symm
  have hvis : Visible P a v := by
    refine ⟨hav, fun p hp hseg_av => ?_⟩
    -- Transitivity of open segments: p ∈ (a, v) and v ∈ (a, q] implies p ∈ (a, q).
    have hp_aq : OnOpenSegment p a q := by
      rcases hv_ray with rfl | hseg_vq
      · exact hseg_av
      · rcases hseg_av with ⟨s, hs0, hs1, hpx, hpy⟩
        rcases hseg_vq with ⟨t, ht0, ht1, hvx, hvy⟩
        refine ⟨s * t, mul_pos hs0 ht0, by nlinarith, ?_, ?_⟩
        · rw [hpx, hvx]; ring
        · rw [hpy, hvy]; ring
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp, Or.inr hp_aq⟩
    have hlt := onOpenSegment_distSq_lt hav hseg_av
    have hle := hmin p hpS
    linarith
  exact ⟨v, Finset.mem_filter.mpr ⟨hvP, hvis⟩, hv_ray⟩

/-- **Theorem 4 (Ray-Partition Visibility-Degree Lower Bound):**
If `P` contains no `l` collinear points (`l ≥ 3`), then for every `a ∈ P`,
`|P| - 1 ≤ (l - 2) * (visNeighbors P a).card`. -/
theorem card_sub_one_le_mul_visDeg {P : Finset Pt} {l : ℕ} (hl : 3 ≤ l)
    (hno : ¬ HasCollinear P l) {a : Pt} (ha : a ∈ P) :
    P.card - 1 ≤ (l - 2) * (visNeighbors P a).card := by
  -- For each visible neighbor v of a, define the ray fiber R(v) = {q ∈ P \ {a} : v = q ∨ v ∈ (a, q)}.
  let R : Pt → Finset Pt := fun v =>
    (P.erase a).filter (fun q => v = q ∨ OnOpenSegment v a q)
  have hcover : P.erase a ⊆ (visNeighbors P a).biUnion R := by
    intro q hq
    have hqP : q ∈ P := Finset.mem_of_mem_erase hq
    have haq : a ≠ q := (Finset.ne_of_mem_erase hq).symm
    obtain ⟨v, hv, hray⟩ := exists_visible_on_ray hqP haq
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hq, hray⟩⟩
  -- Every ray fiber R(v) has size ≤ l - 2 (otherwise {a} ∪ R(v) gives ≥ l collinear points!).
  have hfiber_le : ∀ v ∈ visNeighbors P a, (R v).card ≤ l - 2 := by
    intro v hv
    by_contra hgt
    push Not at hgt
    have hav : a ≠ v := (Finset.mem_filter.mp hv).2.1
    have hge : l - 1 ≤ (R v).card := by omega
    have ha_not_R : a ∉ R v := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have hcard_ins : l ≤ (insert a (R v)).card := by
      rw [Finset.card_insert_of_notMem ha_not_R]
      omega
    obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq hcard_ins
    apply hno
    refine ⟨L, ?_, hLcard, ?_⟩
    · intro x hx
      have hxi := hLsub hx
      rcases Finset.mem_insert.mp hxi with rfl | hxR
      · exact ha
      · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hxR).1
    · -- All points of insert a (R v) lie on the line through a and v!
      have hon_line : ∀ x ∈ insert a (R v), cross2 a v x = 0 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxR
        · unfold cross2; ring
        · rcases (Finset.mem_filter.mp hxR).2 with rfl | hseg
          · unfold cross2; ring
          · exact onOpenSegment_collinear hseg
      intro x hx y hy z hz
      have h1 := hon_line x (hLsub hx)
      have h2 := hon_line y (hLsub hy)
      have h3 := hon_line z (hLsub hz)
      -- Since a ≠ v, (v.1 - a.1) ≠ 0 or (v.2 - a.2) ≠ 0; in both cases cross2 x y z = 0.
      have hne_or : v.1 - a.1 ≠ 0 ∨ v.2 - a.2 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hav (Prod.ext (by linarith) (by linarith))
      unfold AreCollinear cross2 at h1 h2 h3 ⊢
      rcases hne_or with hdx | hdy
      · apply mul_left_cancel₀ hdx
        linear_combination (z.1 - y.1) * h1 + (x.1 - z.1) * h2 + (y.1 - x.1) * h3
      · apply mul_left_cancel₀ hdy
        linear_combination (z.2 - y.2) * h1 + (x.2 - z.2) * h2 + (y.2 - x.2) * h3
  calc P.card - 1
      = (P.erase a).card := (Finset.card_erase_of_mem ha).symm
    _ ≤ ((visNeighbors P a).biUnion R).card := Finset.card_le_card hcover
    _ ≤ ∑ v ∈ visNeighbors P a, (R v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ visNeighbors P a, (l - 2) := Finset.sum_le_sum hfiber_le
    _ = (l - 2) * (visNeighbors P a).card := by simp [mul_comm]

/-- **Theorem 5 (Exact High-Minimum-Degree Clique Reduction):**
For `l ≥ 3`, `BigLineBigClique k l` is equivalent to the existence of `N` such that every
`l`-collinear-free planar point set `P` of size `≥ N` (which automatically has linear minimum
visibility degree `(l - 2) * deg_{G(P)}(a) ≥ |P| - 1` at every `a ∈ P`) contains a `K_k` clique
in `G(P)`. -/
theorem bigLineBigClique_iff_high_min_deg_clique (k l : ℕ) (hl : 3 ≤ l) :
    BigLineBigClique k l ↔
      ∃ N : ℕ, ∀ P : Finset Pt, N ≤ P.card → ¬ HasCollinear P l →
        (∀ a ∈ P, P.card - 1 ≤ (l - 2) * (visNeighbors P a).card) →
        HasVisClique P k := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun P hP hno _ => ?_⟩
    rcases hN P hP with hcol | hclq
    · exact absurd hcol hno
    · exact hclq
  · rintro ⟨N, hN⟩
    refine ⟨N, fun P hP => ?_⟩
    by_cases hcol : HasCollinear P l
    · exact Or.inl hcol
    · exact Or.inr (hN P hP hcol (fun a ha => card_sub_one_le_mul_visDeg hl hcol ha))

end MATH10156
