import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Dist

import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic

namespace Imbalance
open Finset
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def weight : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => Nat.dist (G.degree u) (G.degree v), fun _ _ => Nat.dist_comm ..⟩

variable [DecidableEq V]

def values : Multiset ℕ := G.edgeFinset.val.map (weight G)

theorem even_sum : Even (values G).sum := by
  classical
  have hw : ∀ e ∈ G.edgeFinset, weight G e ≡
      ∑ v : V, (if v ∈ e then G.degree v else 0) [MOD 2] := by
    rintro ⟨u,v⟩ he
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hne := huv.ne
    have hs : ∑ w : V, (if w ∈ s(u,v) then G.degree w else 0) =
        G.degree u + G.degree v := by
      rw [← Finset.sum_filter]
      have hf : univ.filter (fun w : V => w ∈ s(u,v)) = {u,v} := by
        ext w
        simp [Sym2.mem_iff]
      rw [hf]
      simp [hne]
    rw [hs]
    change Nat.dist (G.degree u) (G.degree v) % 2 = (G.degree u + G.degree v) % 2
    unfold Nat.dist
    omega
  have hsum := Nat.ModEq.sum hw
  rw [Finset.sum_comm] at hsum
  have hinc (v : V) : (∑ e ∈ G.edgeFinset, if v ∈ e then G.degree v else 0) =
      G.degree v * G.degree v := by
    rw [← Finset.sum_filter, ← G.incidenceFinset_eq_filter]
    simp
  simp_rw [hinc] at hsum
  have hsq (v : V) : G.degree v * G.degree v ≡ G.degree v [MOD 2] := by
    unfold Nat.ModEq
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one (G.degree v) with h | h <;> simp [h]
  have h := hsum.trans (Nat.ModEq.sum fun v _ => hsq v)
  rw [G.sum_degrees_eq_twice_card_edges] at h
  change (∑ e ∈ G.edgeFinset, weight G e) % 2 = _ at h
  change Even (∑ e ∈ G.edgeFinset, weight G e)
  exact Nat.even_iff.mpr (by simpa using h)

private def spoke (x : V) (z : V) : Sym2 V := s(x,z)

omit [Fintype V] [DecidableEq V] in
private theorem spoke_injective (x : V) : Function.Injective (spoke x) := by
  intro u v h
  rcases Sym2.eq_iff.mp h with h | h <;> obtain ⟨h₁,h₂⟩ := h <;> simp_all

/-- Capacity outside an arbitrary set of edges, measured at any maximum-degree vertex. -/
theorem capacity (pos : ∀ u v, G.Adj u v → G.degree u ≠ G.degree v)
    (x : V) (hx : ∀ z, G.degree z ≤ G.degree x)
    (A : Finset (Sym2 V)) (hA : A ⊆ G.edgeFinset) :
    A.card * (G.degree x - A.card) ≤
      ∑ e ∈ G.edgeFinset \ A, min A.card (weight G e) := by
  classical
  let k := A.card
  let r := G.degree x - k
  let c := fun e => min k (weight G e)
  change k * r ≤ ∑ e ∈ G.edgeFinset \ A, c e
  by_cases hk : k = 0
  · simp [hk]
  by_cases hr : G.degree x ≤ k
  · simp [r, Nat.sub_eq_zero_of_le hr]
  have hsplit : r + k = G.degree x := by dsimp [r]; omega
  let N := G.neighborFinset x
  let bad := N.filter fun z => spoke x z ∈ A
  have hbad : bad.card ≤ k := by
    rw [← card_image_of_injective bad (spoke_injective x)]
    apply card_le_card
    exact fun e he => by obtain ⟨z,hz,rfl⟩ := mem_image.mp he; exact (mem_filter.mp hz).2
  have havail : r ≤ (N \ bad).card := by
    have := card_le_card_sdiff_add_card (s := N) (t := bad)
    change G.degree x ≤ _ at this
    omega
  obtain ⟨R,hR,hcard⟩ := exists_subset_card_eq havail
  have hn {z} (hz : z ∈ R) : G.Adj x z :=
    (G.mem_neighborFinset x z).mp (mem_sdiff.mp (hR hz)).1
  have hxR : x ∉ R := fun h => (hn h).ne rfl
  let B := R.image (spoke x)
  have hB : B ⊆ G.edgeFinset \ A := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    refine mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr (hn hz), fun ha => ?_⟩
    exact (mem_sdiff.mp (hR hz)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hR hz)).1,ha⟩)
  let T := fun z => G.neighborFinset z \ insert x R
  let F := fun z => (T z).image (spoke z)
  have hF {z w} (hw : w ∈ T z) : w ≠ x ∧ w ∉ R := by
    simpa [T] using (mem_sdiff.mp hw).2
  have hsize {z} (hz : z ∈ R) : G.degree z - r ≤ (F z).card := by
    rw [card_image_of_injective _ (spoke_injective z)]
    have hsub : G.neighborFinset z \ T z ⊆ (insert x R).erase z := by
      intro w hw
      obtain ⟨hw, hwt⟩ := mem_sdiff.mp hw
      exact mem_erase.mpr ⟨((G.mem_neighborFinset z w).mp hw).ne.symm,
        by by_contra h; exact hwt (mem_sdiff.mpr ⟨hw,h⟩)⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_insert_of_mem hz), card_insert_of_notMem hxR, hcard] at hle
    have := card_le_card_sdiff_add_card (s := G.neighborFinset z) (t := T z)
    rw [G.card_neighborFinset_eq_degree] at this
    omega
  have hdis : (R : Set V).PairwiseDisjoint F := by
    intro z hz y hy hzy
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,heq⟩ := mem_image.mp he'
    rcases Sym2.eq_iff.mp heq with h | h
    · exact hzy h.1.symm
    · exact (hF hv).2 (h.2.symm ▸ hz)
  have haway : Disjoint (G.incidenceFinset x) (R.biUnion F) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨z,hz,he'⟩ := mem_biUnion.mp hf
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he'
    rw [G.incidenceFinset_eq_filter] at he
    rcases Sym2.mem_iff.mp (mem_filter.mp he).2 with h | h
    · exact (hn hz).ne h
    · exact (hF hw).1 h.symm
  have htot : G.degree x + ∑ z ∈ R, (F z).card ≤ G.edgeFinset.card := by
    rw [← card_biUnion hdis, ← G.card_incidenceFinset_eq_degree, ← card_union_of_disjoint haway]
    apply card_le_card
    apply union_subset (G.incidenceFinset_subset x)
    intro e he
    obtain ⟨z,_,he⟩ := mem_biUnion.mp he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset z w).mp (mem_sdiff.mp hw).1)
  let D := (G.edgeFinset \ A) \ B
  have hrest : ∑ z ∈ R, (F z).card ≤ D.card := by
    have h₁ := card_sdiff_add_card_eq_card hA
    have h₂ := card_sdiff_add_card_eq_card hB
    have h₃ : B.card = r := (card_image_of_injective _ (spoke_injective x)).trans hcard
    change D.card + B.card = _ at h₂
    change _ + k = _ at h₁
    omega
  have hone : D.card ≤ ∑ e ∈ D, c e := by
    rw [card_eq_sum_ones]
    apply sum_le_sum
    rintro ⟨u,v⟩ he
    have huv : G.Adj u v := G.mem_edgeFinset.mp (mem_sdiff.mp (mem_sdiff.mp he).1).1
    have := pos u v huv
    change 1 ≤ min k (Nat.dist (G.degree u) (G.degree v))
    unfold Nat.dist
    omega
  have hlocal {z} (hz : z ∈ R) : k ≤ c (spoke x z) + (F z).card := by
    have := hsize hz
    have := hx z
    change k ≤ min k (Nat.dist (G.degree x) (G.degree z)) + _
    unfold Nat.dist
    omega
  have hsel : r * k ≤ (∑ e ∈ B, c e) + ∑ z ∈ R, (F z).card := by
    rw [Finset.sum_image (fun _ _ _ _ h => spoke_injective x h), ← sum_add_distrib]
    simpa [hcard] using (sum_le_sum fun z hz => hlocal hz)
  have hpart := sum_sdiff hB (f := c)
  change (∑ e ∈ D, c e) + _ = _ at hpart
  rw [mul_comm]
  omega

/-- All subset inequalities for the imbalance sequence, without sorting or tie breaking. -/
theorem subset_bound (pos : ∀ u v, G.Adj u v → G.degree u ≠ G.degree v)
    (A : Finset (Sym2 V)) (hA : A ⊆ G.edgeFinset) :
    ∑ e ∈ A, weight G e ≤ A.card * (A.card - 1) +
      ∑ e ∈ G.edgeFinset \ A, min A.card (weight G e) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | h
  · simp
  obtain ⟨⟨u,v⟩, _⟩ := (show A.Nonempty from h)
  obtain ⟨x,_,hx⟩ := univ.exists_max_image (G.degree ·) ⟨u, mem_univ _⟩
  have hmax (z : V) := hx z (mem_univ _)
  have hw {e} (he : e ∈ A) : weight G e ≤ G.degree x - 1 := by
    obtain ⟨a,b⟩ := e
    have hab : G.Adj a b := G.mem_edgeFinset.mp (hA he)
    have := hab.degree_pos_left
    have := hab.degree_pos_right
    have := hmax a
    have := hmax b
    change Nat.dist (G.degree a) (G.degree b) ≤ _
    unfold Nat.dist
    omega
  have h₁ : ∑ e ∈ A, weight G e ≤ A.card * (G.degree x - 1) := by
    simpa using sum_le_sum fun e he => hw he
  have h₂ := capacity G pos x hmax A hA
  have hpos := Finset.card_pos.mpr h
  have har : G.degree x - 1 ≤ (A.card - 1) + (G.degree x - A.card) := by omega
  have h₃ := Nat.mul_le_mul_left A.card har
  rw [Nat.mul_add] at h₃
  omega

/-- Lift a partition of a multiset of values back to the distinct labels carrying them. -/
private theorem lift_split {α β : Type*} [DecidableEq α] (f : α → β)
    (s : Finset α) (a b : Multiset β) (h : s.val.map f = a + b) :
    ∃ t ⊆ s, t.val.map f = a ∧ (s \ t).val.map f = b := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    have hz : a + b = 0 := by simpa using h.symm
    obtain ⟨rfl,rfl⟩ := add_eq_zero.mp hz
    exact ⟨∅, by simp⟩
  | @insert x s hx ih =>
    have hh : f x ::ₘ s.val.map f = a + b := by simpa [Finset.insert_val_of_notMem hx] using h
    have hm : f x ∈ a + b := hh ▸ Multiset.mem_cons_self ..
    rcases Multiset.mem_add.mp hm with ha | hb
    · obtain ⟨a',rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨t,ht,hta,htb⟩ := ih a' b (by simpa using hh)
      refine ⟨insert x t, insert_subset_insert _ ht, ?_, ?_⟩
      · simp [Finset.insert_val_of_notMem (fun hxt => hx (ht hxt)), hta]
      · have he : insert x s \ insert x t = s \ t := by
          ext y
          by_cases hy : y = x <;> simp_all
        rwa [he]
    · obtain ⟨b',rfl⟩ := Multiset.exists_cons_of_mem hb
      obtain ⟨t,ht,hta,htb⟩ := ih a b' (by simpa using hh)
      refine ⟨t, ht.trans (subset_insert _ _), hta, ?_⟩
      have he : insert x s \ t = insert x (s \ t) := by
        ext y
        by_cases hy : y = x <;> simp_all [show x ∉ t from fun hxt => hx (ht hxt)]
      rw [he]
      simp only [Multiset.map_cons, Finset.insert_val_of_notMem (show x ∉ s \ t from fun hh => hx (mem_sdiff.mp hh).1), htb]

/-- The numerical criterion directly on the exact multiset, with arbitrary multiplicities. -/
theorem multiset_conditions (pos : ∀ u v, G.Adj u v → G.degree u ≠ G.degree v) :
    Even (values G).sum ∧ ∀ a b : Multiset ℕ, values G = a + b →
    a.sum ≤ a.card * (a.card - 1) + (b.map (min a.card)).sum := by
  refine ⟨even_sum G, ?_⟩
  intro a b h
  obtain ⟨t, ht, rfl, rfl⟩ := lift_split (weight G) G.edgeFinset a b h
  simp only [Multiset.card_map, Multiset.map_map, Function.comp_def]
  exact subset_bound G pos t ht

end Imbalance

namespace DegreeRealization
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Linear form of the subset inequalities, with T containing A. -/
def Bounds (d : V → ℕ) : Prop := ∀ A T : Finset V, A ⊆ T →
  ∑ i ∈ A, d i ≤ A.card * (T.card - 1) + ∑ i ∈ Tᶜ, d i

private def inc (x i : V) : ℕ := if i = x then 1 else 0

omit [Fintype V] in
private theorem sum_inc (S : Finset V) (x : V) :
    ∑ i ∈ S, inc x i = if x ∈ S then 1 else 0 := by simp [inc]

omit [Fintype V] in
private theorem sum_dec (S : Finset V) (d r : V → ℕ) (x y : V)
    (h : ∀ i, d i = r i + inc x i + inc y i) :
    ∑ i ∈ S, d i = ∑ i ∈ S, r i + (if x ∈ S then 1 else 0) +
      (if y ∈ S then 1 else 0) := by simp only [h, sum_add_distrib, sum_inc]

omit [Fintype V] in
private theorem exchange_sum (S : Finset V) (d : V → ℕ) {a x : V}
    (ha : a ∈ S) (hx : x ∉ S) :
    (∑ i ∈ insert x (S.erase a), d i) + d a = (∑ i ∈ S, d i) + d x := by
  rw [sum_insert (fun h => hx (mem_of_mem_erase h))]
  have := sum_erase_add S d ha
  omega

private theorem lower_two {d r : V → ℕ} {x y : V} (hne : x ≠ y)
    (hm : ∀ i, d i ≤ d x) (hy : 0 < d y)
    (hr : ∀ i, d i = r i + inc x i + inc y i)
    (he : Even (∑ i, d i)) (b : Bounds d) : Bounds r := by
  classical
  intro A T hAT
  have ha := sum_dec A d r x y hr
  have ht := sum_dec Tᶜ d r x y hr
  simp only [mem_compl] at ht
  have old := b A T hAT
  by_cases hxa : x ∈ A
  · have hx := hAT hxa
    simp [hxa, hx] at ha ht
    split_ifs at ha ht <;> omega
  by_cases hya : y ∈ A
  · have hy' := hAT hya
    simp [hya, hy', hxa] at ha ht
    split_ifs at ht <;> omega
  simp [hxa, hya] at ha
  by_cases hem : A = ∅
  · simp [hem]
  have hk := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hem)
  have hkt := card_le_card hAT
  have hT : 1 ≤ T.card := by omega
  have hpred : T.card - 1 + 1 = T.card := by omega
  -- Exchanging a smaller member of A for x gives room for the decrements.
  by_cases small : ∃ a ∈ A, d a < d x
  · obtain ⟨a, haa, hax⟩ := small
    let A' := insert x (A.erase a)
    have ac : A'.card = A.card := by simp [A', hxa, Finset.card_erase_of_mem haa, Nat.sub_add_cancel hk]
    have sa := exchange_sum A d haa hxa
    change (∑ i ∈ A', d i) + d a = _ at sa
    by_cases hx : x ∈ T
    · have hh := b A' T (insert_subset hx ((erase_subset ..).trans hAT))
      rw [ac] at hh
      simp [hx] at ht
      split_ifs at ht <;> omega
    · let T' := insert x (T.erase a)
      have hat := hAT haa
      have tc : T'.card = T.card := by simp [T', hx, Finset.card_erase_of_mem hat, Nat.sub_add_cancel hT]
      have sub : A' ⊆ T' := by
        apply insert_subset_insert
        exact erase_subset_erase _ hAT
      have hcomp : T'ᶜ = insert a (Tᶜ.erase x) := by
        ext i
        simp [T', mem_compl]
        grind
      have sc := exchange_sum Tᶜ d (by simpa using hx : x ∈ Tᶜ) (by simpa using hat : a ∉ Tᶜ)
      have hh := b A' T' sub
      rw [ac, tc, hcomp] at hh
      simp [hx] at ht
      split_ifs at ht <;> omega
  -- The remaining nonempty A consists entirely of maximum entries.
  push Not at small
  have sa : ∑ i ∈ A, d i = A.card * d x := by
    calc
      _ = ∑ _i ∈ A, d x := sum_congr rfl fun i hi => le_antisymm (hm i) (small i hi)
      _ = _ := by simp
  rw [sa] at old ha
  by_cases hD : d x ≤ T.card - 1
  · exact le_trans (by omega : (∑ i ∈ A, r i) ≤ A.card * d x)
      (le_trans (Nat.mul_le_mul_left _ hD) (Nat.le_add_right ..))
  by_cases hx : x ∈ T
  · have hh := b (insert x A) T (insert_subset hx hAT)
    rw [sum_insert hxa, card_insert_of_notMem hxa, sa, Nat.add_mul] at hh
    simp [hx] at ht
    split_ifs at ht <;> omega
  have hh := b (insert x A) (insert x T) (insert_subset_insert _ hAT)
  have hc : (insert x T)ᶜ = Tᶜ.erase x := by ext; simp [mem_compl]
  have sc := sum_erase_add Tᶜ d (by simpa using hx : x ∈ Tᶜ)
  rw [card_insert_of_notMem hx, Nat.add_sub_cancel, card_insert_of_notMem hxa,
    sum_insert hxa, sa, hc, Nat.add_mul, Nat.one_mul] at hh
  have prod : A.card * T.card = A.card * (T.card - 1) + A.card := by
    conv_lhs => rw [← hpred]
    simp [Nat.mul_add]
  rw [prod] at hh
  simp [hx] at ht
  by_cases big : T.card < d x
  · split_ifs at ht <;> omega
  have eqD : d x = T.card := by omega
  have p : A.card * d x = A.card * (T.card - 1) + A.card := eqD ▸ prod
  have bx : d x ≤ ∑ i ∈ Tᶜ, d i := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (by simpa using hx)
  by_cases hyT : y ∈ T
  · simp [hyT] at ht
    have hlt : A.card < T.card := by
      apply card_lt_card
      exact ssubset_of_subset_of_ne hAT (fun e => hya (e ▸ hyT))
    omega
  simp [hyT] at ht
  have byx : d y ≤ ∑ i ∈ Tᶜ.erase x, d i :=
    single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (by simp [hne.symm, hyT])
  -- At the boundary A = T the even total rules out a shortfall of one.
  by_cases eq : A = T
  · subst T
    have total := sum_add_sum_compl A d
    rw [sa] at total
    obtain ⟨q,hq⟩ := he
    have evenprod : Even (A.card * (A.card - 1)) := by
      rcases Nat.even_or_odd A.card with h | h
      · exact h.mul_right _
      · exact Even.mul_left (by obtain ⟨j,hj⟩ := h; exact ⟨j, by omega⟩) _
    obtain ⟨j,hj⟩ := evenprod
    omega
  · have := card_lt_card (ssubset_of_subset_of_ne hAT eq)
    omega


open SimpleGraph
private theorem degree_add_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : a ≠ b) (hn : ¬ G.Adj a b) (i : V) :
    (G ⊔ edge a b).degree i = G.degree i + inc a i + inc b i := by
  classical
  by_cases h : i = a
  · subst i
    have hh : (G ⊔ edge a b).neighborFinset a = insert b (G.neighborFinset a) := by
      ext j
      simp only [mem_neighborFinset, sup_adj, edge_adj, mem_insert]
      grind
    simp [degree, -card_neighborFinset_eq_degree, hh, inc, hab, hn]
  by_cases h' : i = b
  · subst i
    have hh : (G ⊔ edge a b).neighborFinset b = insert a (G.neighborFinset b) := by
      ext j
      simp only [mem_neighborFinset, sup_adj, edge_adj, mem_insert]
      grind
    have hn' : ¬G.Adj b a := fun e => hn e.symm
    simp [degree, -card_neighborFinset_eq_degree, hh, inc, hab.symm, hn']
  have hh : (G ⊔ edge a b).neighborFinset i = G.neighborFinset i := by
    ext j
    simp [edge_adj, h, h']
  simp [degree, -card_neighborFinset_eq_degree, inc, h, h', hh]

omit [DecidableEq V] in
private theorem same_degree {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]
    (e : G = J) (i : V) : G.degree i = J.degree i := by
  subst J
  congr 1
  apply Subsingleton.elim

/-- Restore the two degrees in the induction, exchanging an edge when necessary. -/
private theorem restore (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hne : x ≠ y) (alt : G.Adj x y → ∃ m, m ≠ x ∧ ¬G.Adj x m ∧ G.degree y < G.degree m) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj,
      ∀ i, H.degree i = G.degree i + inc x i + inc y i := by
  classical
  by_cases hxy : G.Adj x y
  · obtain ⟨m, hmx, hxm, hd⟩ := alt hxy
    have hmy : m ≠ y := by rintro rfl; omega
    have hcard : ((G.neighborFinset y).erase m).card < ((G.neighborFinset m).erase y).card := by
      by_cases h : G.Adj m y
      · have h' := h.symm
        rw [card_erase_of_mem (by simpa using h'), card_erase_of_mem (by simpa using h),
          card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
        have := h.degree_pos_right
        omega
      · have h' : ¬G.Adj y m := fun e => h e.symm
        simpa [Finset.erase_eq_of_notMem, h, h'] using hd
    obtain ⟨n, hn, hn'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨hny, hmn⟩ := mem_erase.mp hn
    have hmn' : G.Adj m n := by simpa using hmn
    have hnm := hmn'.ne.symm
    have hyn : ¬G.Adj y n := fun e => hn' (mem_erase.mpr ⟨hnm, by simpa using e⟩)
    have hnx : n ≠ x := by rintro rfl; exact hxm hmn'.symm
    let K := G \ edge m n
    have no : ¬K.Adj m n := by simp [K, sdiff_adj, edge_adj, hmn'.ne]
    have undo : K ⊔ edge m n = G := by
      ext u v
      simp only [K, sup_adj, sdiff_adj, edge_adj]
      grind [SimpleGraph.adj_symm]
    have nd : ¬K.Adj x m := fun e => hxm e.1
    have nd' : ¬(K ⊔ edge x m).Adj y n := by
      simp only [sup_adj, sdiff_adj, K, edge_adj]
      grind
    refine ⟨(K ⊔ edge x m) ⊔ edge y n, inferInstance, fun i => ?_⟩
    have h := degree_add_edge K hmn'.ne no i
    have same := same_degree undo i
    have hdg : G.degree i = K.degree i + inc m i + inc n i := same.symm.trans h
    rw [degree_add_edge _ hny.symm nd', degree_add_edge _ hmx.symm nd]
    omega
  · exact ⟨G ⊔ edge x y, inferInstance, degree_add_edge G hne hxy⟩
/-- Erdős–Gallai sufficiency for labelled degrees in linear subset form. -/
theorem realize (d : V → ℕ) (he : Even (∑ i, d i)) (b : Bounds d) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, ∀ i, H.degree i = d i := by
  classical
  induction hsum : ∑ i, d i using Nat.strong_induction_on generalizing d with
  | ind s ih =>
    let P := univ.filter fun i => 0 < d i
    have memP (i : V) : i ∈ P ↔ 0 < d i := by simp [P]
    have zero : ∑ i ∈ Pᶜ, d i = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_compl.mp hi
      simpa [memP] using this
    have cap (i : V) (hi : i ∈ P) : d i ≤ P.card - 1 := by
      simpa [zero] using b {i} P (singleton_subset_iff.mpr hi)
    by_cases hP : P.Nonempty
    · obtain ⟨y, hy, hmin⟩ := P.exists_min_image d hP
      have hpy := (memP y).mp hy
      have c := cap y hy
      have hP' : (P.erase y).Nonempty := by
        rw [← card_pos, card_erase_of_mem hy]
        omega
      obtain ⟨x, hx, hmax⟩ := (P.erase y).exists_max_image d hP'
      obtain ⟨hne,hxp⟩ := mem_erase.mp hx
      have hpx := (memP x).mp hxp
      have hm : ∀ i, d i ≤ d x := by
        intro i
        by_cases hi : i ∈ P
        · by_cases e : i = y
          · subst i; exact hmin _ hxp
          · exact hmax _ (mem_erase.mpr ⟨e, hi⟩)
        · rw [memP] at hi; omega
      let r i := d i - inc x i - inc y i
      have hr : ∀ i, d i = r i + inc x i + inc y i := by
        intro i
        by_cases e : i = x <;> by_cases f : i = y <;>
          simp_all [r, inc] <;> omega
      have hs := sum_dec univ d r x y hr
      simp only [mem_univ, ite_true] at hs
      obtain ⟨q,hq⟩ := he
      have er : Even (∑ i, r i) := ⟨q-1, by omega⟩
      obtain ⟨G, inst, hg⟩ := ih (∑ i, r i) (by omega) r er
        (lower_two hne hm hpy hr ⟨q,hq⟩ b) rfl
      have dx := hr x
      have dy := hr y
      simp [inc, hne, hne.symm] at dx dy
      obtain ⟨H, instH, hh⟩ := restore G hne (by
        intro hxy
        have cx := cap x hxp
        have hc : (G.neighborFinset x).card < (P.erase x).card := by
          rw [G.card_neighborFinset_eq_degree, hg, card_erase_of_mem hxp]
          omega
        obtain ⟨m, hmP, hmN⟩ := exists_mem_notMem_of_card_lt_card hc
        obtain ⟨hmx, hmP⟩ := mem_erase.mp hmP
        have hxm : ¬G.Adj x m := by simpa using hmN
        have hmy : m ≠ y := by rintro rfl; contradiction
        have hdm := hr m
        simp [inc, hmx, hmy] at hdm
        have := hmin m hmP
        exact ⟨m, hmx, hxm, by rw [hg,hg]; omega⟩)
      exact ⟨H, instH, fun i => (hh i).trans (by rw [hg, ← hr])⟩
    · refine ⟨⊥, inferInstanceAs (DecidableRel (⊥ : SimpleGraph V).Adj), fun i => ?_⟩
      have hi : i ∉ P := fun h => hP ⟨i,h⟩
      rw [memP] at hi
      simp [show d i = 0 by omega, SimpleGraph.degree, -SimpleGraph.card_neighborFinset_eq_degree]

private theorem bounds_of_subset (d : V → ℕ)
    (hsub : ∀ A : Finset V, ∑ i ∈ A, d i ≤ A.card * (A.card - 1) +
      ∑ i ∈ Aᶜ, min A.card (d i)) : Bounds d := by
  intro A T sub
  have h := hsub A
  by_cases ha : A.Nonempty
  · have eq : Aᶜ = (T \ A) ∪ Tᶜ := by ext i; simp; grind
    have dis : Disjoint (T \ A) Tᶜ := disjoint_compl_right.mono_left sdiff_subset
    rw [eq, sum_union dis] at h
    have h₁ : (∑ i ∈ T \ A, min A.card (d i)) ≤ (T.card - A.card) * A.card := by
      simpa [card_sdiff_of_subset sub] using
        (sum_le_sum (s := T \ A) fun i _ => min_le_left A.card (d i))
    have h₂ := sum_le_sum (s := Tᶜ) fun i _ => min_le_right A.card (d i)
    have ht := card_le_card sub
    have hp := card_pos.mpr ha
    have eq' : T.card - 1 = (A.card - 1) + (T.card - A.card) := by omega
    rw [eq', Nat.mul_add, Nat.mul_comm A.card (T.card - A.card)]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

/-- A multiset satisfying the subset form of Erdős–Gallai has an exact realization. -/
theorem erdos_gallai (M : Multiset ℕ) (even : Even M.sum)
    (eg : ∀ a b : Multiset ℕ, M = a + b →
      a.sum ≤ a.card * (a.card - 1) + (b.map (min a.card)).sum) :
    ∃ H : SimpleGraph (Fin M.card), ∃ _ : DecidableRel H.Adj,
      univ.val.map (fun i => H.degree i) = M := by
  classical
  induction M using Quotient.inductionOn with
  | _ l =>
    let d : Fin l.length → ℕ := l.get
    have vals : univ.val.map d = (l : Multiset ℕ) := by
      rw [Fin.univ_val_map, List.ofFn_get]
    have ev : Even (∑ i, d i) := by
      change Even (l : Multiset ℕ).sum at even
      rwa [← vals] at even
    obtain ⟨H, inst, hh⟩ := realize d ev (by
      apply bounds_of_subset
      intro A
      have split : (l : Multiset ℕ) = A.val.map d + Aᶜ.val.map d := by
        rw [← vals, ← Multiset.map_add]
        congr 1
        change univ.val = (A.disjUnion Aᶜ disjoint_compl_right).val
        congr 1
        ext i
        simp
      have h := eg _ _ split
      simp only [Multiset.card_map, Multiset.map_map, Function.comp_def] at h
      exact h)
    exact ⟨H, inst, (congrArg (fun f => univ.val.map f) (funext hh)).trans vals⟩

/-- For a decreasing list, a prefix maximizes every fixed-size subsum. -/
private theorem prefix_max {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f)
    (A : Finset (Fin n)) (hk : A.card ≤ n) :
    ∑ i ∈ A, f i ≤ ∑ i : Fin A.card, f (Fin.castLE hk i) := by
  let e := A.orderEmbOfFin (k := A.card) rfl
  have lower (j : ℕ) (hj : j < A.card) : j ≤ (e ⟨j,hj⟩).val := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hj' : j < A.card := by omega
      have step := e.strictMono (show (⟨j,hj'⟩ : Fin A.card) < ⟨j+1,hj⟩ from Nat.lt_succ_self _)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hj') step)
  calc
    _ = ∑ i : Fin A.card, f (e i) := by
      conv_lhs => rw [← A.map_orderEmbOfFin_univ (k := A.card) rfl]
      rw [sum_map]
      rfl
    _ ≤ _ := sum_le_sum fun i _ => hf (lower i.val i.isLt)

/-- The usual sorted-list sufficiency criterion. At k the first k entries form the
left side and each of the remaining entries contributes at most k to the right side. -/
theorem erdos_gallai_sorted {n : ℕ} (d : Fin n → ℕ) (sorted : Antitone d)
    (even : Even (∑ i, d i))
    (eg : ∀ k (hk : k ≤ n), (∑ i : Fin k, d (Fin.castLE hk i)) ≤
      k * (k - 1) + ∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), min k (d i)) :
    ∃ H : SimpleGraph (Fin n), ∃ _ : DecidableRel H.Adj, ∀ i, H.degree i = d i := by
  apply realize d even
  apply bounds_of_subset
  intro A
  have hk : A.card ≤ n := by simpa using A.card_le_univ
  let P := univ.map (Fin.castLEEmb hk)
  have memP (i : Fin n) : i ∈ P ↔ i.val < A.card := by
    simp only [P, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨j,rfl⟩; exact j.isLt
    · intro h; exact ⟨⟨i.val,h⟩, rfl⟩
  have eq : univ.filter (fun i : Fin n => A.card ≤ i.val) = Pᶜ := by
    ext i; simp [memP]
  let f i := min A.card (d i)
  have htop := prefix_max f (fun _ _ h => min_le_min_left _ (sorted h)) A hk
  have total := sum_add_sum_compl A f
  have total' := sum_add_sum_compl P f
  have hp : ∑ i ∈ P, f i = ∑ i : Fin A.card, f (Fin.castLE hk i) := by
    simp [P]
  rw [hp] at total'
  have hb := eg A.card hk
  rw [eq] at hb
  have ha := prefix_max d sorted A hk
  change _ ≤ _ + ∑ i ∈ Aᶜ, f i
  change _ ≤ _ + ∑ i ∈ Pᶜ, f i at hb
  omega

end DegreeRealization

namespace Imbalance
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Theorem 1.1. The imbalance multiset of a graph with unequal endpoint degrees
on every edge is the full degree multiset of a simple graph on exactly one vertex per edge. -/
theorem imbalance_graphic (pos : ∀ u v, G.Adj u v → G.degree u ≠ G.degree v) :
    ∃ H : SimpleGraph (Fin G.edgeFinset.card), ∃ _ : DecidableRel H.Adj,
      univ.val.map (fun i => H.degree i) = values G := by
  obtain ⟨even, eg⟩ := multiset_conditions G pos
  have h := DegreeRealization.erdos_gallai (values G) even eg
  have hc : (values G).card = G.edgeFinset.card := Multiset.card_map ..
  exact hc ▸ h

end Imbalance
