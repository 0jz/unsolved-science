import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find

/-!
# Exact derivation lengths for oriented adjacent swaps

The rules are `ab → ba` for the edges `R a b` of an asymmetric relation on
the alphabet. For a finite alphabet, the parameter `r` is the largest length
of a list whose earlier letters all have rules with its later letters.
-/

namespace OrientedSwaps

open SimpleGraph Finset
open scoped BigOperators

variable {α : Type*} (R : α → α → Prop) [DecidableRel R]

/-- One application of a rule in arbitrary left and right contexts. -/
def Step (w v : List α) : Prop :=
  ∃ p q a b, R a b ∧ w = p ++ a :: b :: q ∧ v = p ++ b :: a :: q

/-- A derivation with exactly the indicated number of rule applications. -/
inductive Derives : ℕ → List α → List α → Prop
  | zero (w) : Derives 0 w w
  | succ {k w v z} : Step R w v → Derives k v z → Derives (k + 1) w z

/-- Pairs in word order that are eligible to swap if they become adjacent. -/
def inversions : List α → ℕ
  | [] => 0
  | a :: w => w.countP (fun b => decide (R a b)) + inversions w

private theorem inversions_swap (asym : ∀ {a b}, R a b → ¬ R b a)
    (p q : List α) {a b : α} (hab : R a b) :
    inversions R (p ++ a :: b :: q) =
      inversions R (p ++ b :: a :: q) + 1 := by
  induction p with
  | nil =>
    simp only [List.nil_append, inversions, List.countP_cons, decide_eq_true_eq,
      hab, asym hab, ite_true, ite_false]
    omega
  | cons c p ih =>
    simp only [List.cons_append, inversions, List.countP_append, List.countP_cons, ih]
    omega

private theorem inversions_step (asym : ∀ {a b}, R a b → ¬ R b a)
    {w v : List α} (h : Step R w v) : inversions R w = inversions R v + 1 := by
  obtain ⟨p, q, a, b, hab, rfl, rfl⟩ := h
  exact inversions_swap R asym p q hab

theorem derivation_length (asym : ∀ {a b}, R a b → ¬ R b a)
    {k : ℕ} {w z : List α} (h : Derives R k w z) :
    inversions R w = k + inversions R z := by
  induction h with
  | zero => simp
  | succ h _ ih => rw [inversions_step R asym h, ih]; omega

/-- The underlying undirected graph of the forward rule pairs in a word. -/
def pairGraph (w : List α) : SimpleGraph (Fin w.length) where
  Adj i j := (i < j ∧ R (w.get i) (w.get j)) ∨ (j < i ∧ R (w.get j) (w.get i))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i => by simp⟩

instance (w : List α) : DecidableRel (pairGraph R w).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private def forward (w : List α) (i j : Fin w.length) : ℕ :=
  if i < j ∧ R (w.get i) (w.get j) then 1 else 0

private theorem countP_eq_sum (p : α → Bool) (w : List α) :
    w.countP p = ∑ i : Fin w.length, (if p (w.get i) then 1 else 0) := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    change (x :: xs).countP p = ∑ i : Fin (xs.length + 1), (if p ((x :: xs).get i) then 1 else 0)
    rw [List.countP_cons, Fin.sum_univ_succ, ih]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ]
    exact Nat.add_comm _ _

private theorem inversions_eq_forward (w : List α) :
    inversions R w = ∑ i, ∑ j, forward R w i j := by
  induction w with
  | nil => simp [inversions]
  | cons a w ih =>
    change inversions R (a :: w) = ∑ i : Fin (w.length + 1), ∑ j : Fin (w.length + 1), forward R (a :: w) i j
    rw [inversions, Fin.sum_univ_succ, countP_eq_sum, ih]
    congr 1
    · rw [Fin.sum_univ_succ]
      simp [forward]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_succ]
      simp [forward]

private theorem edge_count (w : List α) :
    (pairGraph R w).edgeFinset.card = inversions R w := by
  apply Nat.eq_of_mul_eq_mul_left (n := 2) (by decide)
  rw [← sum_degrees_eq_twice_card_edges, inversions_eq_forward R]
  have h (i j : Fin w.length) :
      (if (pairGraph R w).Adj i j then 1 else 0) =
        forward R w i j + forward R w j i := by
    simp only [pairGraph, forward]
    by_cases a : i < j ∧ R (w.get i) (w.get j)
    · have b : ¬ (j < i ∧ R (w.get j) (w.get i)) :=
        fun h => (not_lt_of_ge a.1.le) h.1
      simp only [a, b, and_self, or_false, ite_true, ite_false, Nat.add_zero]
    · simp only [a, false_or, ite_false, Nat.zero_add]
  simp only [degree, neighborFinset_eq_filter, card_filter, h, sum_add_distrib]
  rw [sum_comm (f := fun i j => forward R w j i), two_mul]

omit [DecidableRel R] in
private theorem cliqueFree_pairGraph {r : ℕ}
    (cap : ∀ l : List α, l.Pairwise R → l.length ≤ r) (w : List α) :
    (pairGraph R w).CliqueFree (r + 1) := by
  intro s hs
  let ordered := s.sort
  have increasing : ordered.Pairwise (· < ·) := by
    have hle : ordered.Pairwise (· ≤ ·) := s.pairwise_sort _
    have hne : ordered.Pairwise (· ≠ ·) := s.sort_nodup _
    exact (hle.and hne).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have sorted : (ordered.map w.get).Pairwise R := by
    rw [List.pairwise_map]
    apply increasing.imp_of_mem
    intro i j hi hj hij
    have hi' : i ∈ s := by simpa [ordered] using hi
    have hj' : j ∈ s := by simpa [ordered] using hj
    have adj := hs.1 hi' hj' (ne_of_lt hij)
    exact adj.elim And.right (fun h => (not_lt_of_ge hij.le h.1).elim)
  have bound := cap _ sorted
  simp [ordered, hs.2] at bound

theorem upper_bound {r : ℕ}
    (asym : ∀ {a b}, R a b → ¬ R b a)
    (cap : ∀ l : List α, l.Pairwise R → l.length ≤ r)
    {k : ℕ} {w z : List α} (h : Derives R k w z) :
    k ≤ turanNumber w.length r := by
  have h₁ := derivation_length R asym h
  have h₂ := (cliqueFree_pairGraph R cap w).card_edgeFinset_le
  rw [Fintype.card_fin, edge_count R] at h₂
  omega

private theorem noStep_sorted {β : Type*} [LinearOrder β] (w : List β)
    (h : ¬ ∃ v, Step (· < ·) w v) : w.IsChain (· ≥ ·) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w =>
      rw [List.isChain_cons_cons]
      constructor
      · apply le_of_not_gt
        intro hab
        exact h ⟨b :: a :: w, [], w, a, b, hab, rfl, rfl⟩
      · apply ih
        rintro ⟨v, p, q, a', b', hp, he, hv⟩
        exact h ⟨a :: v, a :: p, q, a', b', hp, congrArg (List.cons a) he,
          congrArg (List.cons a) hv⟩

private theorem ordered_exhaustion {β : Type*} [LinearOrder β] (w : List β) :
    ∃ z, Derives (· < ·) (inversions (· < ·) w) w z := by
  induction hn : inversions (· < ·) w using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases h : ∃ v, Step (· < ·) w v
    · obtain ⟨v, h⟩ := h
      have hs := inversions_step (· < ·) (fun hab => not_lt_of_ge hab.le) h
      obtain ⟨z, hz⟩ := ih _ (by omega) v rfl
      refine ⟨z, ?_⟩
      rw [← hn, hs]
      exact .succ h hz
    · have sorted := (List.isChain_iff_pairwise.mp (noStep_sorted w h))
      have zero : inversions (· < ·) w = 0 := by
        rw [inversions_eq_forward]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        simp only [forward, ite_eq_right_iff, one_ne_zero, imp_false]
        exact fun ⟨hij, hr⟩ => (not_lt_of_ge (List.pairwise_iff_get.mp sorted i j hij)) hr
      refine ⟨w, ?_⟩
      rw [← hn, zero]
      exact .zero w

omit [DecidableRel R] in
private theorem map_derivation {β : Type*} {S : β → β → Prop} [DecidableRel S]
    (f : β → α) (hf : ∀ {a b}, S a b → R (f a) (f b))
    {k w z} (h : Derives S k w z) : Derives R k (w.map f) (z.map f) := by
  induction h with
  | zero => exact .zero _
  | succ step _ ih =>
    obtain ⟨p, q, a, b, hab, rfl, rfl⟩ := step
    exact .succ ⟨p.map f, q.map f, f a, f b, hf hab, by simp, by simp⟩ ih

/-- The sorted list of the vertices of the Turán graph, written as their part numbers. -/
private theorem balanced_word (n r : ℕ) (hr : 0 < r) :
    ∃ w : List (Fin r), w.length = n ∧ inversions (· < ·) w = turanNumber n r := by
  let part (i : Fin n) : Fin r := ⟨i.val % r, Nat.mod_lt _ hr⟩
  let indices := (List.finRange n).mergeSort (fun i j => decide (part i ≤ part j))
  have hperm : indices.Perm (List.finRange n) := List.mergeSort_perm _ _
  have hsorted : indices.Pairwise (fun i j => part i ≤ part j) := by
    have h := @List.pairwise_mergeSort _ (fun i j : Fin n => decide (part i ≤ part j))
      (fun a b c => by simpa using (@le_trans (Fin r) _ (part a) (part b) (part c)))
      (fun a b => by simpa using (le_total (part a) (part b))) (List.finRange n)
    simpa [indices] using h
  let w := indices.map part
  have hlen : w.length = n := by simpa [w] using hperm.length_eq
  let e : Fin w.length ≃ Fin n := Equiv.ofBijective
    (fun i => indices.get ⟨i.val, by simpa [w] using i.isLt⟩) (by
      have nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
      constructor
      · intro i j h
        apply Fin.ext
        exact congrArg (fun a : Fin indices.length => a.val) (nodup.injective_get h)
      · intro j
        have hj := hperm.mem_iff.mpr (List.mem_finRange j)
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hj
        exact ⟨⟨i.val, by simp [w, i.isLt]⟩, hi⟩)
  have get_part (i : Fin w.length) : w.get i = part (e i) := by
    simp [w, e, Equiv.ofBijective]
  have sorted (i j : Fin w.length) (hij : i < j) : part (e i) ≤ part (e j) :=
    (List.pairwise_iff_get.mp hsorted) _ _ hij
  let iso : pairGraph (· < ·) w ≃g turanGraph n r :=
    { e with
      map_rel_iff' := by
        intro i j
        change (e i).val % r ≠ (e j).val % r ↔ _
        simp only [pairGraph, get_part]
        change (part (e i)).val ≠ (part (e j)).val ↔ _
        rw [ne_eq, Fin.val_inj]
        rcases lt_trichotomy i j with hij | rfl | hji
        · constructor
          · intro h
            exact Or.inl ⟨hij, lt_of_le_of_ne (sorted i j hij) h⟩
          · rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact h.ne
            · exact (not_lt_of_ge hij.le h).elim
        · simp only [not_true_eq_false, lt_irrefl, false_and, or_self]
        · constructor
          · intro h
            exact Or.inr ⟨hji, lt_of_le_of_ne (sorted j i hji) (Ne.symm h)⟩
          · rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact (not_lt_of_ge hji.le h).elim
            · exact h.ne.symm }
  exact ⟨w, hlen, (edge_count (· < ·) w).symm.trans iso.card_edgeFinset_eq⟩

/-- Every derivation of an n-letter word has length at most the Turán number,
and some n-letter word has a derivation of exactly that length. -/
theorem sharp_bound {r : ℕ} (hr : 0 < r)
    (asym : ∀ {a b}, R a b → ¬ R b a)
    (cap : ∀ l : List α, l.Pairwise R → l.length ≤ r)
    (chain : ∃ f : Fin r → α, ∀ i j, i < j → R (f i) (f j)) (n : ℕ) :
    (∀ {w z : List α} {k}, w.length = n → Derives R k w z → k ≤ turanNumber n r) ∧
      ∃ w z : List α, w.length = n ∧ Derives R (turanNumber n r) w z := by
  constructor
  · intro w z k hw h
    simpa [hw] using upper_bound R asym cap h
  · obtain ⟨w, hw, hi⟩ := balanced_word n r hr
    obtain ⟨z, hz⟩ := ordered_exhaustion w
    obtain ⟨f, hf⟩ := chain
    exact ⟨w.map f, z.map f, by simpa using hw,
      hi ▸ map_derivation R f (fun h => hf _ _ h) hz⟩

omit [DecidableRel R] in
/-- For a finite nonempty alphabet, a longest forward-ordered pattern exists. -/
theorem exists_maximal_pattern [Fintype α] [Nonempty α]
    (asym : ∀ {a b}, R a b → ¬ R b a) :
    ∃ r, 0 < r ∧ (∀ l : List α, l.Pairwise R → l.length ≤ r) ∧
      (∃ f : Fin r → α, ∀ i j, i < j → R (f i) (f j)) := by
  classical
  let HasPattern (k : ℕ) := ∃ l : List α, l.length = k ∧ l.Pairwise R
  let r := Nat.findGreatest HasPattern (Fintype.card α)
  have one_pattern : HasPattern 1 := ⟨[Classical.arbitrary α], rfl, by simp⟩
  have one_le : 1 ≤ Fintype.card α := Fintype.card_pos
  have positive : 0 < r := Nat.le_findGreatest one_le one_pattern
  refine ⟨r, positive, ?_, ?_⟩
  · intro l h
    have nodup : l.Nodup := h.imp (fun hr heq => by subst_vars; exact asym hr hr)
    exact Nat.le_findGreatest (List.Nodup.length_le_card nodup) ⟨l, rfl, h⟩
  · obtain ⟨l, hlen, h⟩ := Nat.findGreatest_spec one_le one_pattern
    rw [← show l.length = r from hlen]
    exact ⟨l.get, List.pairwise_iff_get.mp h⟩

/-- Three cyclic rules: 01 → 10, 12 → 21, 20 → 02. -/
def cycleRule (a b : Fin 3) : Prop := b.val = (a.val + 1) % 3

instance : DecidableRel cycleRule := fun _ _ => Nat.decEq _ _

/-- Even for the cyclic rule set the longest derivation is exactly floor(n²/4). -/
theorem cycle_sharp_bound (n : ℕ) :
    (∀ {w z : List (Fin 3)} {k}, w.length = n → Derives cycleRule k w z → k ≤ n ^ 2 / 4) ∧
      ∃ w z : List (Fin 3), w.length = n ∧ Derives cycleRule (n ^ 2 / 4) w z := by
  have asym : ∀ a b, cycleRule a b → ¬ cycleRule b a := by decide
  have noTriple : ∀ a b c, cycleRule a b → cycleRule a c → ¬ cycleRule b c := by decide
  have cap (l : List (Fin 3)) (h : l.Pairwise cycleRule) : l.length ≤ 2 := by
    by_contra! hlen
    have h₀ : 0 < l.length := by omega
    have h₁ : 1 < l.length := by omega
    have h₂ : 2 < l.length := by omega
    have hp := List.pairwise_iff_getElem.mp h
    exact noTriple l[0] l[1] l[2]
      (hp 0 1 h₀ h₁ (by decide)) (hp 0 2 h₀ h₂ (by decide)) (hp 1 2 h₁ h₂ (by decide))
  have chain : ∃ f : Fin 2 → Fin 3, ∀ i j, i < j → cycleRule (f i) (f j) :=
    ⟨Fin.castLE (by decide : 2 ≤ 3), by decide⟩
  simpa only [turanNumber_two] using
    (sharp_bound cycleRule (r := 2) (by decide) (fun {a b} => asym a b) cap chain n)

end OrientedSwaps
