import Mathlib

/-!
# The MH-game of Abobala: the cases left open, and player B

M. Abobala, *A study of novel algebraic game over some finite groups and open problems*, Galoitica
J. Math. Struct. Appl. 1 (2022), 42-47 (FORM-21075).

Rules (Definition 3.1): players A, B, C choose the elements of a finite group in turn until none is
left. After every round of three choices (the last round may be shorter) the product of the elements
chosen in that round is computed; the player who owns that element at the end of the game gets a
point. Most points win; if two players have the same number of points, the player who chose the
identity wins. A group is an MH-group if some player has a winning strategy, that is, a strategy that
beats every behaviour of the two others (Definition 3.14).

The paper proves that A wins in some groups of small order, writes that "Z_9 maybe not" is an
MH-group, asks for an analysis of Z_2^3, Z_8, Z_4 x Z_2 and D_4, and asks to describe all MH-groups.

Proved here, for each of three readings of the tie rule:

* `A_wins_small`: A wins in every group of order at most 7 and in every group of order 10.
* `Z2xZ2xZ2_A_wins`: A wins in Z_2^3.
* `Z8_not_MH`, `Z4xZ2_not_MH`, `D4_not_MH`, `Q8_not_MH`, `Z9_not_MH`, `Z3xZ3_not_MH`,
  `order_11_not_MH`: these groups are not MH-groups. (Result 3.15 of the paper lists Z_8 as one.)
* `B_never_wins`: in no finite group does B have a winning strategy.

Together with the classification of groups of order at most 11 this decides every group of order at
most 11: the MH-groups are those of order at most 7, Z_2^3, and the two groups of order 10.
-/

set_option linter.unusedSectionVars false

namespace MHGame

/-- How to read "if any two players have the same number of points". -/
inductive TieRule
  | top      -- no unique leader: the owner of the identity wins
  | leaders  -- no unique leader: the owner of the identity wins if that player is one of the leaders
  | anyTwo   -- literally: whenever two of the three scores agree, the owner of the identity wins
  deriving DecidableEq

section Rules
variable {G : Type*} [Mul G] [One G] [DecidableEq G]

/-- Products of the successive rounds of three choices (the last round may be shorter). -/
def roundProducts : List G → List G
  | a :: b :: c :: l => (a * b * c) :: roundProducts l
  | [a, b] => [a * b]
  | [a] => [a]
  | [] => []

/-- `g` was chosen by player `p` (the choices alternate, so the position mod 3 tells the player). -/
def Owns (l : List G) (p : Fin 3) (g : G) : Prop := l.idxOf g % 3 = p.val

instance (l : List G) (p : Fin 3) : DecidablePred (Owns l p) := fun _ => by unfold Owns; infer_instance

/-- Points of player `p`: the rounds whose product is one of the choices of `p`. -/
def points (l : List G) (p : Fin 3) : ℕ := (roundProducts l).countP (fun g => decide (Owns l p g))

/-- `p` has more points than each of the others. -/
def Leads (l : List G) (p : Fin 3) : Prop := ∀ q, q ≠ p → points l q < points l p

/-- Player `p` wins the finished play `l`. -/
def Wins (r : TieRule) (l : List G) (p : Fin 3) : Prop :=
  match r with
  | .top => Leads l p ∨ ((∀ q, ¬ Leads l q) ∧ Owns l p 1)
  | .leaders => Leads l p ∨ ((∀ q, points l q ≤ points l p) ∧ Owns l p 1)
  | .anyTwo => if ∃ q q', q ≠ q' ∧ points l q = points l q' then Owns l p 1 else Leads l p

/-- A finished play: all the elements, each chosen once. -/
def IsPlay (l : List G) : Prop := l.Nodup ∧ ∀ g, g ∈ l

end Rules

section Strategies
variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- A strategy of player `p`: a legal choice at every position where it is the turn of `p`. -/
structure Strategy (p : Fin 3) where
  move : List G → G
  legal : ∀ l : List G, l.Nodup → l.length % 3 = p.val → l.length < Fintype.card G → move l ∉ l

variable {G}

/-- The play follows the strategy at all turns of `p`. -/
def Strategy.Follows {p : Fin 3} (s : Strategy G p) (l : List G) : Prop :=
  ∀ i (h : i < l.length), i % 3 = p.val → l[i] = s.move (l.take i)

variable (G) in
/-- Player `p` has a winning strategy: it beats every behaviour of the two other players. -/
def HasWinningStrategy (r : TieRule) (p : Fin 3) : Prop :=
  ∃ s : Strategy G p, ∀ l, IsPlay l → s.Follows l → Wins r l p

variable (G) in
/-- Definition 3.14: some player has a winning strategy. -/
def IsMH (r : TieRule) : Prop := ∃ p, HasWinningStrategy G r p

end Strategies

/-! ### Backward induction -/

section Backward
variable {G : Type*} [Mul G] [One G] [DecidableEq G]

/-- Player `p` can force a win from the position `l` with `k` elements left. -/
def Win (r : TieRule) (p : Fin 3) : ℕ → List G → Prop
  | 0, l => Wins r l p
  | k + 1, l => if l.length % 3 = p.val then ∃ g, g ∉ l ∧ Win r p k (l ++ [g])
      else ∀ g, g ∉ l → Win r p k (l ++ [g])

end Backward

section Equivalence
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

lemma isPlay_of_length {l : List G} (h : l.Nodup) (hl : l.length = Fintype.card G) : IsPlay l := by
  refine ⟨h, fun g => ?_⟩
  have h1 : l.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup h, hl]
  have : g ∈ l.toFinset := by rw [h1]; exact Finset.mem_univ g
  exact List.mem_toFinset.1 this

lemma length_of_isPlay {l : List G} (h : IsPlay l) : l.length = Fintype.card G := by
  rw [← List.toFinset_card_of_nodup h.1]
  have : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun g => List.mem_toFinset.2 (h.2 g)
  rw [this, Finset.card_univ]

lemma exists_notMem {l : List G} (hl : l.length < Fintype.card G) : ∃ g, g ∉ l := by
  by_contra h
  push Not at h
  have h1 : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun g => List.mem_toFinset.2 (h g)
  have h2 := List.toFinset_card_le l
  rw [h1, Finset.card_univ] at h2
  omega

lemma nodup_snoc {l : List G} {g : G} (h : l.Nodup) (hg : g ∉ l) : (l ++ [g]).Nodup := by
  rw [List.nodup_append]
  refine ⟨h, List.nodup_singleton g, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  rintro rfl
  exact hg (hb ▸ ha)

/-- A position from which `p` can force a win has a finished continuation that `p` wins. -/
lemma Win.exists_play {r : TieRule} {p : Fin 3} : ∀ (k : ℕ) (l : List G), l.Nodup →
    l.length + k = Fintype.card G → Win r p k l →
    ∃ s : List G, IsPlay (l ++ s) ∧ Wins r (l ++ s) p
  | 0, l, hn, hl, h => ⟨[], by
      rw [List.append_nil]; exact ⟨isPlay_of_length hn hl, h⟩⟩
  | k + 1, l, hn, hl, h => by
      have hstep : ∃ g, g ∉ l ∧ Win r p k (l ++ [g]) := by
        rw [Win] at h
        split_ifs at h with hp
        · exact h
        · obtain ⟨g, hg⟩ := exists_notMem (l := l) (by omega)
          exact ⟨g, hg, h g hg⟩
      obtain ⟨g, hg, hw⟩ := hstep
      obtain ⟨s, hs, hs'⟩ := Win.exists_play k (l ++ [g]) (nodup_snoc hn hg)
        (by rw [List.length_append, List.length_singleton]; omega) hw
      refine ⟨g :: s, ?_, ?_⟩
      · rwa [List.append_assoc, List.singleton_append] at hs
      · rwa [List.append_assoc, List.singleton_append] at hs'

/-- If every finished continuation is won by `p`, then `p` can force a win. -/
lemma Win.of_forall {r : TieRule} {p : Fin 3} : ∀ (k : ℕ) (l : List G), l.Nodup →
    l.length + k = Fintype.card G → (∀ s, IsPlay (l ++ s) → Wins r (l ++ s) p) → Win r p k l
  | 0, l, hn, hl, h => by
      have := h [] (by rw [List.append_nil]; exact isPlay_of_length hn hl)
      rwa [List.append_nil] at this
  | k + 1, l, hn, hl, h => by
      have hstep : ∀ g, g ∉ l → Win r p k (l ++ [g]) := fun g hg =>
        Win.of_forall k (l ++ [g]) (nodup_snoc hn hg)
          (by rw [List.length_append, List.length_singleton]; omega) fun s hs => by
            rw [List.append_assoc, List.singleton_append] at hs ⊢
            exact h _ hs
      rw [Win]
      split_ifs with hp
      · obtain ⟨g, hg⟩ := exists_notMem (l := l) (by omega)
        exact ⟨g, hg, hstep g hg⟩
      · exact hstep

open Classical in
/-- The move of the backward-induction strategy. -/
noncomputable def bestMove (r : TieRule) (p : Fin 3) (l : List G) : G :=
  if h : ∃ g, g ∉ l ∧ Win r p (Fintype.card G - l.length - 1) (l ++ [g]) then h.choose
  else if h' : ∃ g, g ∉ l then h'.choose else 1

noncomputable def bestStrategy (r : TieRule) (p : Fin 3) : Strategy G p where
  move := bestMove r p
  legal := by
    intro l _ _ hl
    unfold bestMove
    split_ifs with h h'
    · exact h.choose_spec.1
    · exact h'.choose_spec
    · exact absurd (exists_notMem hl) h'

lemma nodup_take {l : List G} (h : l.Nodup) (i : ℕ) : (l.take i).Nodup :=
  h.sublist (List.take_sublist i l)

lemma take_succ_snoc {l : List G} {i : ℕ} (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_succ_eq_append_getElem h]

theorem hasWinningStrategy_iff (r : TieRule) (p : Fin 3) :
    HasWinningStrategy G r p ↔ Win r p (Fintype.card G) ([] : List G) := by
  constructor
  · rintro ⟨s, hs⟩
    -- every position that follows `s` is winning
    have key : ∀ (k : ℕ) (l : List G), l.Nodup → l.length + k = Fintype.card G → s.Follows l →
        Win r p k l := by
      intro k
      induction k with
      | zero =>
          intro l hn hl hf
          exact hs l (isPlay_of_length hn hl) hf
      | succ k ih =>
          intro l hn hl hf
          have hext : ∀ g, g ∉ l → (l.length % 3 = p.val → g = s.move l) → Win r p k (l ++ [g]) := by
            intro g hg hm
            refine ih _ (nodup_snoc hn hg) (by rw [List.length_append, List.length_singleton]; omega) ?_
            intro i hi hip
            rw [List.length_append, List.length_singleton] at hi
            rcases Nat.lt_or_ge i l.length with h | h
            · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
              exact hf i h hip
            · have hi' : i = l.length := by omega
              subst hi'
              rw [List.getElem_concat_length rfl, List.take_left']
              · exact hm hip
              · rfl
          rw [Win]
          split_ifs with hp
          · exact ⟨s.move l, s.legal l hn hp (by omega), hext _ (s.legal l hn hp (by omega)) fun _ => rfl⟩
          · exact fun g hg => hext g hg fun h => absurd h hp
    exact key _ [] List.nodup_nil (by simp) (by intro i hi; simp at hi)
  · intro hw
    refine ⟨bestStrategy r p, fun l hl hf => ?_⟩
    have hlen := length_of_isPlay hl
    have key : ∀ i, i ≤ l.length → Win r p (Fintype.card G - i) (l.take i) := by
      intro i
      induction i with
      | zero => intro _; simpa using hw
      | succ i ih =>
          intro hi
          have h := ih (by omega)
          have hi' : i < l.length := by omega
          have hk : Fintype.card G - i = (Fintype.card G - (i + 1)) + 1 := by omega
          have hl' : (l.take i).length = i := by rw [List.length_take]; omega
          have hnot : l[i] ∉ l.take i := by
            intro hmem
            have h2 := nodup_take hl.1 (i + 1)
            rw [take_succ_snoc hi', List.nodup_append] at h2
            exact h2.2.2 _ hmem _ (List.mem_singleton_self _) rfl
          rw [hk, Win, hl'] at h
          rw [take_succ_snoc hi']
          split_ifs at h with hp
          · have hmv := hf i hi' hp
            have hb : (bestStrategy r p).move (l.take i) = bestMove r p (l.take i) := rfl
            have hex : ∃ g, g ∉ l.take i ∧
                Win r p (Fintype.card G - (l.take i).length - 1) (l.take i ++ [g]) := by
              rw [hl']; exact h
            have h3 := hex.choose_spec.2
            rw [hmv, hb, bestMove, dite_eq_left hex]
            generalize hex.choose = x at h3 ⊢
            rw [hl', show Fintype.card G - i - 1 = Fintype.card G - (i + 1) by omega] at h3
            exact h3
          · exact h _ hnot
    have := key l.length le_rfl
    rw [hlen, Nat.sub_self, ← hlen, List.take_length] at this
    exact this

end Equivalence

/-! ### Counting points -/

section Counting
variable {G : Type*} [Mul G] [One G] [DecidableEq G]

lemma roundProducts_append : ∀ (l₁ l₂ : List G), l₁.length % 3 = 0 →
    roundProducts (l₁ ++ l₂) = roundProducts l₁ ++ roundProducts l₂
  | [], l₂, _ => by simp [roundProducts]
  | [a], _, h => by simp at h
  | [a, b], _, h => by simp at h
  | a :: b :: c :: l, l₂, h => by
      have h' : l.length % 3 = 0 := by simp only [List.length_cons] at h; omega
      rw [List.cons_append, List.cons_append, List.cons_append, roundProducts,
        roundProducts_append l l₂ h', roundProducts, List.cons_append]

lemma length_roundProducts : ∀ l : List G, (roundProducts l).length = (l.length + 2) / 3
  | [] => by simp [roundProducts]
  | [a] => by simp [roundProducts]
  | [a, b] => by simp [roundProducts]
  | a :: b :: c :: l => by
      rw [roundProducts, List.length_cons, length_roundProducts l]
      simp only [List.length_cons]
      omega

lemma countP_owners (l : List G) : ∀ L : List G,
    L.countP (fun g => decide (Owns l 0 g)) + L.countP (fun g => decide (Owns l 1 g)) +
      L.countP (fun g => decide (Owns l 2 g)) = L.length
  | [] => by simp
  | g :: L => by
      have ih := countP_owners l L
      simp only [List.countP_cons, List.length_cons, decide_eq_true_eq]
      unfold Owns at ih ⊢
      have h3 : l.idxOf g % 3 < 3 := Nat.mod_lt _ (by norm_num)
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at ih ⊢
      split_ifs <;> omega

lemma points_sum (l : List G) :
    points l 0 + points l 1 + points l 2 = (l.length + 2) / 3 := by
  rw [← length_roundProducts]; exact countP_owners l _

lemma wins_of_ge {r : TieRule} {l : List G} {p : Fin 3} (h : ∀ q, points l q ≤ points l p)
    (h1 : Owns l p 1) : Wins r l p := by
  cases r with
  | top =>
      by_cases hl : Leads l p
      · exact Or.inl hl
      · refine Or.inr ⟨fun q hq => ?_, h1⟩
        by_cases hqp : q = p
        · exact hl (hqp ▸ hq)
        · have := hq p (Ne.symm hqp)
          have := h q
          omega
  | leaders => exact Or.inr ⟨h, h1⟩
  | anyTwo =>
      simp only [Wins]
      split_ifs with he
      · exact h1
      · intro q hq
        push Not at he
        have := he q p hq
        have := h q
        omega

/-- If somebody else owns the identity and at least as many points, then `p` does not win. -/
lemma not_wins {r : TieRule} {l : List G} {p q : Fin 3} (hqp : q ≠ p) (h : points l p ≤ points l q)
    (h1 : ¬ Owns l p 1) : ¬ Wins r l p := by
  have hlead : ¬ Leads l p := fun hl => by have := hl q hqp; omega
  cases r with
  | top => rintro (hl | hl); exacts [hlead hl, h1 hl.2]
  | leaders => rintro (hl | hl); exacts [hlead hl, h1 hl.2]
  | anyTwo =>
      simp only [Wins]
      split_ifs with he
      · exact h1
      · exact hlead

end Counting

section Groups
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

lemma idxOf_append_singleton {l : List G} {z : G} (h : (l ++ [z]).Nodup) :
    (l ++ [z]).idxOf z = l.length := by
  have hz : z ∉ l := by
    rw [List.nodup_append] at h
    intro hm
    exact h.2.2 z hm z (List.mem_singleton_self z) rfl
  rw [List.idxOf_append_of_notMem hz]
  simp

/-- With `n ≡ 1 mod 3` the last round is a single choice of `A`, which is a point for `A`. -/
lemma last_round {l : List G} (hl : l.Nodup) (h : l.length % 3 = 1) :
    ∃ t z, l = t ++ [z] ∧ t.length % 3 = 0 ∧ roundProducts l = roundProducts t ++ [z] ∧ Owns l 0 z := by
  have hne : l ≠ [] := by rintro rfl; simp at h
  obtain ⟨t, z, rfl⟩ := List.eq_nil_or_concat' l |>.resolve_left hne
  rw [List.length_append, List.length_singleton] at h
  have ht : t.length % 3 = 0 := by omega
  refine ⟨t, z, rfl, ht, ?_, ?_⟩
  · rw [roundProducts_append t [z] ht]; rfl
  · unfold Owns
    rw [idxOf_append_singleton hl, ht]; rfl

/-! ### Player `A` wins in every group of order 4, 5, 6, 7 and 10 -/

/-- The play opens `1, b, c` and then, if `bc` is still free, `A` takes it. -/
lemma A_wins_play {r : TieRule} {b c d : G} {s : List G} (hp : IsPlay (1 :: b :: c :: d :: s))
    (hd : b * c = 1 ∨ d = b * c)
    (hn : Fintype.card G ≤ 7 ∨ Fintype.card G = 10) : Wins r (1 :: b :: c :: d :: s) 0 := by
  set l := 1 :: b :: c :: d :: s with hl
  have hlen : l.length = Fintype.card G := length_of_isPlay hp
  have h1 : Owns l 0 1 := by simp [Owns, hl]
  have hm : Owns l 0 (1 * b * c) := by
    rw [one_mul]
    rcases hd with h | h
    · rw [h]; exact h1
    · have hnd := hp.1
      have hdn : l.idxOf d = 3 := by
        have := hnd
        simp only [hl, List.nodup_cons, List.mem_cons, not_or] at this
        rw [hl, List.idxOf_cons_ne _ this.1.2.2.1, List.idxOf_cons_ne _ this.2.1.2.1,
          List.idxOf_cons_ne _ this.2.2.1.1, List.idxOf_cons_self]
      rw [← h]; unfold Owns; rw [hdn]; rfl
  have hr : roundProducts l = (1 * b * c) :: roundProducts (d :: s) := by rw [hl, roundProducts]
  have hA : 1 ≤ points l 0 := by
    unfold points
    rw [hr, List.countP_cons, ite_eq_left (by simpa using hm)]
    omega
  have hA2 : l.length % 3 = 1 → 2 ≤ points l 0 := by
    intro h
    obtain ⟨t, z, hz, ht, hrp, hO⟩ := last_round hp.1 h
    have hds : roundProducts (d :: s) ≠ [] := by
      intro h0
      have := length_roundProducts (d :: s)
      rw [h0] at this
      simp only [List.length_nil, List.length_cons] at this
      omega
    obtain ⟨x, t', hx⟩ : ∃ x t', roundProducts t = x :: t' := by
      cases ht0 : roundProducts t with
      | nil =>
          rw [hr, ht0, List.nil_append] at hrp
          exact absurd (List.cons.inj hrp).2 hds
      | cons x t' => exact ⟨x, t', rfl⟩
    have hx1 : x = 1 * b * c := by
      rw [hr, hx, List.cons_append] at hrp
      exact (List.cons.inj hrp).1.symm
    unfold points
    have e1 : decide (Owns l 0 (1 * b * c)) = true := decide_eq_true hm
    have e2 : decide (Owns l 0 z) = true := decide_eq_true hO
    rw [hrp, hx, hx1, List.cons_append, List.countP_cons, List.countP_append, List.countP_singleton,
      e1, e2]
    simp only [ite_true]
    omega
  have hsum := points_sum l
  apply wins_of_ge _ h1
  intro q
  have hq : points l q + points l 0 ≤ (l.length + 2) / 3 ∨ q = 0 := by
    fin_cases q
    · right; rfl
    · left; change points l 1 + _ ≤ _; omega
    · left; change points l 2 + _ ≤ _; omega
  rcases hq with hq | rfl
  · by_cases h : l.length % 3 = 1
    · have := hA2 h
      rcases hn with h7 | h7 <;> omega
    · rcases hn with h7 | h7 <;> omega
  · exact le_rfl

theorem A_wins {r : TieRule} (h4 : 4 ≤ Fintype.card G)
    (hn : Fintype.card G ≤ 7 ∨ Fintype.card G = 10) : HasWinningStrategy G r 0 := by
  rw [hasWinningStrategy_iff]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card G = k + 4 := ⟨Fintype.card G - 4, by omega⟩
  rw [hk, Win]
  simp only [List.length_nil, Nat.zero_mod, Fin.val_zero, ite_true, List.nil_append]
  refine ⟨1, List.not_mem_nil, ?_⟩
  rw [Win, ite_eq_right (by simp)]
  intro b hb
  rw [Win, ite_eq_right (by simp)]
  intro c hc
  rw [Win, ite_eq_left (by simp)]
  simp only [List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hb hc ⊢
  have hnd : ([1, b, c] : List G).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨Ne.symm hb, Ne.symm hc.1⟩, Ne.symm hc.2⟩
  have hfin : ∀ d, d ∉ [1, b, c] → (b * c = 1 ∨ d = b * c) → Win r 0 k [1, b, c, d] := by
    intro d hd hor
    refine Win.of_forall k _ ?_ ?_ ?_
    · exact nodup_snoc (l := [1, b, c]) hnd hd
    · simp only [List.length_cons, List.length_nil]; omega
    · intro s hs
      exact A_wins_play hs hor hn
  by_cases hbc : b * c = 1
  · obtain ⟨d, hd⟩ := exists_notMem (l := [1, b, c]) (by simp only [List.length_cons, List.length_nil]; omega)
    refine ⟨d, ?_, hfin d hd (Or.inl hbc)⟩
    simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using hd
  · have hd : b * c ∉ [1, b, c] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hbc, fun h => hc.1 (by simpa using h), fun h => hb (by simpa using h)⟩
    refine ⟨b * c, ?_, hfin _ hd (Or.inr rfl)⟩
    simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using hd

/-! ### At most one player has a winning strategy -/

lemma Wins.unique {r : TieRule} {l : List G} {p q : Fin 3} (hp : Wins r l p) (hq : Wins r l q) :
    p = q := by
  have hO : Owns l p 1 → Owns l q 1 → p = q := fun h1 h2 => Fin.ext (h1.symm.trans h2)
  have hL : Leads l p → Leads l q → p = q := fun h1 h2 => by
    by_contra hne
    have := h1 q (Ne.symm hne)
    have := h2 p hne
    omega
  cases r with
  | top =>
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact hL hp hq
      · exact absurd hp (hq.1 p)
      · exact absurd hq (hp.1 q)
      · exact hO hp.2 hq.2
  | leaders =>
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact hL hp hq
      · by_contra hne
        have := hp q (Ne.symm hne)
        have := hq.1 p
        omega
      · by_contra hne
        have := hq p hne
        have := hp.1 q
        omega
      · exact hO hp.2 hq.2
  | anyTwo =>
      simp only [Wins] at hp hq
      split_ifs at hp hq with h
      · exact hO hp hq
      · exact hL hp hq

lemma Win.unique {r : TieRule} {p q : Fin 3} : ∀ (k : ℕ) (l : List G),
    l.length + k = Fintype.card G → Win r p k l → Win r q k l → p = q
  | 0, _, _, hp, hq => Wins.unique hp hq
  | k + 1, l, hl, hp, hq => by
      rw [Win] at hp hq
      have hlen : ∀ g, (l ++ [g]).length + k = Fintype.card G := fun g => by
        rw [List.length_append, List.length_singleton]; omega
      split_ifs at hp hq with h1 h2 h2
      · exact Fin.ext (h1.symm.trans h2)
      · obtain ⟨g, hg, h⟩ := hp
        exact Win.unique k _ (hlen g) h (hq g hg)
      · obtain ⟨g, hg, h⟩ := hq
        exact Win.unique k _ (hlen g) (hp g hg) h
      · obtain ⟨g, hg⟩ := exists_notMem (l := l) (by omega)
        exact Win.unique k _ (hlen g) (hp g hg) (hq g hg)

theorem HasWinningStrategy.unique {r : TieRule} {p q : Fin 3} (hp : HasWinningStrategy G r p)
    (hq : HasWinningStrategy G r q) : p = q := by
  rw [hasWinningStrategy_iff] at hp hq
  exact Win.unique _ [] (by simp) hp hq

end Groups

/-! ### Player `B` never has a winning strategy

`A` opens with the identity and afterwards takes the product of the last round if it is free. As long
as `n ≥ 4k`, player `C` can end round `k` so that the product does not belong to `B`. -/

section NoB
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- `C` can avoid giving the point to `B`. -/
lemma exists_safe (l : List G) (hl : l.Nodup) (x : G) (k : ℕ) (hlen : l.length = 3 * k + 2)
    (hn : 4 * k + 4 ≤ Fintype.card G) :
    ∃ c, c ∉ l ∧ ¬ (x * c ∈ l ∧ l.idxOf (x * c) % 3 = 1) := by
  by_contra hcon
  push Not at hcon
  -- the free elements inject into the indices of the choices of `B`
  let R : Finset G := Finset.univ \ l.toFinset
  let T : Finset ℕ := (Finset.range (k + 1)).image fun i => 3 * i + 1
  have hR : R.card = Fintype.card G - (3 * k + 2) := by
    rw [Finset.card_univ_sdiff, List.toFinset_card_of_nodup hl, hlen]
  have hT : T.card ≤ k + 1 := by
    simpa using Finset.card_image_le (s := Finset.range (k + 1)) (f := fun i => 3 * i + 1)
  have hmap : ∀ c ∈ R, l.idxOf (x * c) ∈ T := by
    intro c hc
    have hc' : c ∉ l := by
      simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset] at hc
      exact hc
    obtain ⟨h1, h2⟩ := hcon c hc'
    have h3 := List.idxOf_lt_length_of_mem h1
    rw [hlen] at h3
    refine Finset.mem_image.2 ⟨l.idxOf (x * c) / 3, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega
  have hinj : Set.InjOn (fun c => l.idxOf (x * c)) R := by
    intro c hc c' hc' h
    have hmem : ∀ c ∈ R, x * c ∈ l := fun c hc => by
      refine (hcon c ?_).1
      simpa only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset] using hc
    have := (List.idxOf_inj (hmem c hc)).1 h
    exact mul_left_cancel this
  have := Finset.card_le_card_of_injOn _ hmap hinj
  omega

/-- Position after `k` rounds and the next choice of `A`: the products so far belong to `A` or `C`. -/
def Safe (k : ℕ) (l : List G) : Prop :=
  l.Nodup ∧ ∃ t a, l = t ++ [a] ∧ t.length = 3 * k ∧ l.idxOf 1 = 0 ∧ 1 ∈ l ∧
    ∀ m ∈ roundProducts t, m ∈ l ∧ l.idxOf m % 3 ≠ 1

lemma safe_step {r : TieRule} {k : ℕ} (hn : 4 * k + 4 ≤ Fintype.card G) {l : List G} (hs : Safe k l)
    (hw : Win r 1 (Fintype.card G - (3 * k + 1)) l) :
    ∃ l' : List G, Safe (k + 1) l' ∧ Win r 1 (Fintype.card G - (3 * (k + 1) + 1)) l' := by
  obtain ⟨hnd, t, a, rfl, ht, h1, h1m, hm⟩ := hs
  have hk1 : Fintype.card G - (3 * k + 1) = (Fintype.card G - (3 * k + 4)) + 1 + 1 + 1 := by omega
  rw [hk1, Win, ite_eq_left (by simp [ht])] at hw
  obtain ⟨b, hb, hw⟩ := hw
  have hnd2 := nodup_snoc hnd hb
  obtain ⟨c, hc, hsafe⟩ := exists_safe (t ++ [a] ++ [b]) hnd2 (a * b) k (by simp [ht]) hn
  rw [Win, ite_eq_right (by simp [ht])] at hw
  have hw := hw c hc
  have hnd3 := nodup_snoc hnd2 hc
  rw [Win, ite_eq_right (by simp [ht])] at hw
  set l3 := t ++ [a] ++ [b] ++ [c] with hl3
  have hl3len : l3.length = 3 * (k + 1) := by simp [hl3, ht]; omega
  -- the next choice of `A`
  obtain ⟨d, hd, hdm⟩ : ∃ d, d ∉ l3 ∧ (a * b * c ∈ l3 ∨ d = a * b * c) := by
    by_cases h : a * b * c ∈ l3
    · obtain ⟨d, hd⟩ := exists_notMem (l := l3) (by omega)
      exact ⟨d, hd, Or.inl h⟩
    · exact ⟨_, h, Or.inr rfl⟩
  have hidx : ∀ m ∈ l3, (l3 ++ [d]).idxOf m = l3.idxOf m := fun m hm => List.idxOf_append_of_mem hm
  have hidx' : ∀ m ∈ t ++ [a], l3.idxOf m = (t ++ [a]).idxOf m := fun m hm => by
    rw [hl3, List.append_assoc, List.idxOf_append_of_mem hm]
  have hmem : ∀ m ∈ t ++ [a], m ∈ l3 := fun m hm => by
    rw [hl3, List.append_assoc]; exact List.mem_append_left _ hm
  refine ⟨l3 ++ [d], ⟨nodup_snoc hnd3 hd, l3, d, rfl, hl3len, ?_, ?_, ?_⟩, ?_⟩
  · rw [hidx _ (hmem _ h1m), hidx' _ h1m, h1]
  · exact List.mem_append_left _ (hmem _ h1m)
  · intro m hmm
    have hrp : roundProducts l3 = roundProducts t ++ [a * b * c] := by
      have : l3 = t ++ [a, b, c] := by simp [hl3]
      rw [this, roundProducts_append t _ (by omega)]
      rfl
    rw [hrp, List.mem_append, List.mem_singleton] at hmm
    rcases hmm with hmm | rfl
    · obtain ⟨h2, h3⟩ := hm m hmm
      exact ⟨List.mem_append_left _ (hmem m h2), by rw [hidx _ (hmem m h2), hidx' _ h2]; exact h3⟩
    · by_cases h : a * b * c ∈ l3
      · refine ⟨List.mem_append_left _ h, ?_⟩
        rw [hidx _ h]
        by_cases h2 : a * b * c ∈ t ++ [a] ++ [b]
        · rw [hl3, List.idxOf_append_of_mem h2]
          intro h3
          exact hsafe ⟨h2, h3⟩
        · have h3 : a * b * c = c := by
            rw [hl3, List.mem_append] at h
            exact List.mem_singleton.1 (h.resolve_left h2)
          rw [h3, hl3, idxOf_append_singleton hnd3]
          simp [ht]
      · have h3 := hdm.resolve_left h
        rw [← h3]
        refine ⟨List.mem_append_right _ (List.mem_singleton_self d), ?_⟩
        rw [idxOf_append_singleton (nodup_snoc hnd3 hd), hl3len]
        omega
  · have : Fintype.card G - (3 * k + 4) = Fintype.card G - (3 * (k + 1) + 1) := by omega
    rw [← this]
    exact hw d hd

lemma exists_safe_position {r : TieRule} (h0 : Win r 1 (Fintype.card G) ([] : List G)) :
    ∀ k, 4 * k ≤ Fintype.card G →
      ∃ l : List G, Safe k l ∧ Win r 1 (Fintype.card G - (3 * k + 1)) l
  | 0, _ => by
      have hpos : 0 < Fintype.card G := Fintype.card_pos
      obtain ⟨m, hm⟩ : ∃ m, Fintype.card G = m + 1 := ⟨Fintype.card G - 1, by omega⟩
      rw [hm, Win, ite_eq_right (by simp)] at h0
      refine ⟨[1], ⟨List.nodup_singleton 1, [], 1, rfl, rfl, by simp, by simp, ?_⟩, ?_⟩
      · intro m hm; simp [roundProducts] at hm
      · have := h0 1 List.not_mem_nil
        rw [List.nil_append] at this
        rw [hm]; exact this
  | k + 1, hk => by
      obtain ⟨l, hs, hw⟩ := exists_safe_position h0 k (by omega)
      exact safe_step (by omega) hs hw

/-- `B` has no winning strategy, except possibly in groups of order 2, 3 and 11. -/
theorem no_B_general {r : TieRule} (h2 : Fintype.card G ≠ 2) (h3 : Fintype.card G ≠ 3)
    (h11 : Fintype.card G ≠ 11) : ¬ HasWinningStrategy G r 1 := by
  rw [hasWinningStrategy_iff]
  intro h0
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  set n := Fintype.card G with hn
  obtain ⟨l, ⟨hnd, t, a, hl, ht, h1, h1m, hm⟩, hw⟩ := exists_safe_position h0 (n / 4) (by omega)
  have hllen : l.length = 3 * (n / 4) + 1 := by rw [hl]; simp [ht]
  obtain ⟨s, hs, hwin⟩ := Win.exists_play _ l hnd (by rw [hllen]; omega) hw
  set f := l ++ s with hf
  have hflen : f.length = n := length_of_isPlay hs
  have hidx : ∀ m ∈ l, f.idxOf m = l.idxOf m := fun m hm => List.idxOf_append_of_mem hm
  have hO1 : Owns f 0 1 := by unfold Owns; rw [hidx 1 h1m, h1]; rfl
  have hnot1 : ¬ Owns f 1 1 := by
    unfold Owns at hO1 ⊢
    rw [hO1]; decide
  have hsum := points_sum f
  rw [hflen] at hsum
  -- the first `n / 4` rounds give no point to `B`
  have hft : f = t ++ ([a] ++ s) := by rw [hf, hl, List.append_assoc]
  have hrp : roundProducts f = roundProducts t ++ roundProducts ([a] ++ s) := by
    rw [hft]; exact roundProducts_append t _ (by omega)
  have hB0 : (roundProducts t).countP (fun g => decide (Owns f 1 g)) = 0 := by
    rw [List.countP_eq_zero]
    intro m hmm
    obtain ⟨h4, h5⟩ := hm m hmm
    simp only [decide_eq_true_eq]
    unfold Owns
    rw [hidx m h4]
    exact h5
  have hrplen := length_roundProducts t
  have hflen' := length_roundProducts f
  have hrest : (roundProducts ([a] ++ s)).length + n / 4 = (n + 2) / 3 := by
    have := congrArg List.length hrp
    rw [List.length_append, hflen', hrplen, ht, hflen] at this
    omega
  have hB : points f 1 + n / 4 + (if n % 3 = 1 then 1 else 0) ≤ (n + 2) / 3 := by
    have hB1 : points f 1 = (roundProducts ([a] ++ s)).countP (fun g => decide (Owns f 1 g)) := by
      unfold points
      rw [hrp, List.countP_append, hB0, zero_add]
    split_ifs with h
    · obtain ⟨t', z, hz, ht', hrz, hOz⟩ := last_round hs.1 (by rw [hflen]; exact h)
      have hne : roundProducts ([a] ++ s) ≠ [] := by
        intro h6
        rw [h6, List.length_nil] at hrest
        omega
      obtain ⟨u, w, hu⟩ := (List.eq_nil_or_concat' (roundProducts ([a] ++ s))).resolve_left hne
      have hwz : w = z := by
        rw [hrp, hu, ← List.append_assoc] at hrz
        have := List.append_inj_right' hrz rfl
        exact (List.cons.inj this).1
      have hz1 : ¬ Owns f 1 z := by
        unfold Owns at hOz ⊢
        rw [hOz]; decide
      have hcount : points f 1 ≤ u.length := by
        rw [hB1, hu, hwz, List.countP_append, List.countP_singleton]
        simp only [hz1, decide_false, Bool.false_eq_true, ite_false, add_zero]
        exact List.countP_le_length
      have hul : u.length + 1 = (roundProducts ([a] ++ s)).length := by rw [hu]; simp
      omega
    · have := List.countP_le_length (p := fun g => decide (Owns f 1 g)) (l := roundProducts ([a] ++ s))
      omega
  have hmax : points f 1 ≤ points f 0 ∨ points f 1 ≤ points f 2 := by
    split_ifs at hB with h <;> omega
  rcases hmax with h | h
  · exact not_wins (q := 0) (by decide) h hnot1 hwin
  · exact not_wins (q := 2) (by decide) h hnot1 hwin

end NoB

/-! ### Exhaustive search on coded groups (evaluated by the kernel) -/

section Search

/-- Multiplication table as a number with 4 bits per entry. -/
def tmul (n T i j : ℕ) : ℕ := (T >>> (4 * (n * i + j))) % 16

def idxN (g : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => bif Nat.beq x g then 0 else idxN g l + 1

def memN (g : ℕ) : List ℕ → Bool
  | [] => false
  | x :: l => bif Nat.beq x g then true else memN g l

def lenN : List ℕ → ℕ
  | [] => 0
  | _ :: l => lenN l + 1

/-- One round product `m` of the play `l`, scored for player `p`. -/
def hit (l : List ℕ) (p m : ℕ) : ℕ := bif Nat.beq (idxN m l % 3) p then 1 else 0

def scoreN (n T : ℕ) (l : List ℕ) (p : ℕ) : List ℕ → ℕ
  | a :: b :: c :: s => hit l p (tmul n T (tmul n T a b) c) + scoreN n T l p s
  | [a, b] => hit l p (tmul n T a b)
  | [a] => hit l p a
  | [] => 0

/-- The verdict from the three scores (`a` is the score of the player in question). -/
def verdict (r : TieRule) (a b c : ℕ) (o : Bool) : Bool :=
  match r with
  | .top => (Nat.blt b a && Nat.blt c a) || (o && !(Nat.blt b a && Nat.blt c a) &&
      !(Nat.blt a b && Nat.blt c b) && !(Nat.blt a c && Nat.blt b c))
  | .leaders => (Nat.blt b a && Nat.blt c a) || (o && Nat.ble b a && Nat.ble c a)
  | .anyTwo => bif Nat.beq a b || Nat.beq b c || Nat.beq a c then o else
      Nat.blt b a && Nat.blt c a

/-- A win under at least one reading of the tie rule. -/
def verdictSome (a b c : ℕ) (o : Bool) : Bool :=
  verdict .top a b c o || verdict .leaders a b c o || verdict .anyTwo a b c o

/-- A win under every reading of the tie rule. -/
def verdictAll (a b c : ℕ) (o : Bool) : Bool :=
  verdict .top a b c o && verdict .leaders a b c o && verdict .anyTwo a b c o

abbrev Verdict := ℕ → ℕ → ℕ → Bool → Bool

def winsN (V : Verdict) (n T : ℕ) (l : List ℕ) (p : ℕ) : Bool :=
  V (scoreN n T l p l) (scoreN n T l ((p + 1) % 3) l) (scoreN n T l ((p + 2) % 3) l)
    (Nat.beq (idxN 0 l % 3) p)

def anyN (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | i + 1 => bif anyN f i then true else f i

/-- Backward induction on the coded group. -/
def winN (V : Verdict) (n T p : ℕ) : ℕ → List ℕ → Bool
  | 0, l => winsN V n T l p
  | k + 1, l => bif Nat.beq (lenN l % 3) p
      then anyN (fun g => bif memN g l then false else winN V n T p k (l ++ [g])) n
      else !(anyN (fun g => bif memN g l then false else !(winN V n T p k (l ++ [g]))) n)

end Search

/-- `f` identifies `0, …, n-1` with the elements of `G`, and `T` is the multiplication table. -/
structure Coding (G : Type*) [Mul G] [One G] (n T : ℕ) (f : ℕ → G) : Prop where
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  surj : ∀ g : G, ∃ i < n, f i = g
  one : f 0 = 1
  pos : 0 < n
  mul_lt : ∀ i < n, ∀ j < n, tmul n T i j < n
  mul : ∀ i < n, ∀ j < n, f (tmul n T i j) = f i * f j

section Correct
variable {G : Type*} [Group G] [DecidableEq G] {n T : ℕ} {f : ℕ → G}

lemma anyN_iff (q : ℕ → Bool) : ∀ m, anyN q m = true ↔ ∃ i < m, q i = true
  | 0 => by simp [anyN]
  | m + 1 => by
      rw [anyN]
      cases h : anyN q m
      · simp only [Bool.cond_false]
        constructor
        · exact fun hq => ⟨m, Nat.lt_succ_self m, hq⟩
        · rintro ⟨i, hi, hq⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
          · have := (anyN_iff q m).2 ⟨i, h', hq⟩
            rw [h] at this; exact absurd this (by simp)
          · exact hq
      · simp only [Bool.cond_true, true_iff]
        obtain ⟨i, hi, hq⟩ := (anyN_iff q m).1 h
        exact ⟨i, by omega, hq⟩

lemma beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]

lemma not_true_iff (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> simp

lemma beq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, beq_iff]

lemma memN_iff (g : ℕ) : ∀ l, memN g l = true ↔ g ∈ l
  | [] => by simp [memN]
  | x :: l => by
      rw [memN, List.mem_cons]
      cases h : Nat.beq x g
      · rw [beq_false_iff] at h
        simp only [Bool.cond_false, memN_iff g l, Ne.symm h, false_or]
      · rw [beq_iff] at h
        simp [h]

lemma lenN_eq : ∀ l, lenN l = l.length
  | [] => rfl
  | x :: l => by rw [lenN, lenN_eq l, List.length_cons]

lemma idxN_eq (hc : Coding G n T f) {g : ℕ} (hg : g < n) : ∀ l : List ℕ, (∀ x ∈ l, x < n) →
    idxN g l = (l.map f).idxOf (f g)
  | [], _ => by simp [idxN]
  | x :: l, hl => by
      rw [idxN, List.map_cons, List.idxOf_cons]
      have hx := hl x List.mem_cons_self
      cases h : Nat.beq x g
      · rw [beq_false_iff] at h
        have : (f x == f g) = false := by
          rw [beq_eq_false_iff_ne]
          exact fun h' => h (hc.inj x hx g hg h')
        rw [this, idxN_eq hc hg l fun y hy => hl y (List.mem_cons_of_mem _ hy)]
        rfl
      · rw [beq_iff] at h
        simp [h]

lemma hit_eq (hc : Coding G n T f) {l : List ℕ} (hl : ∀ x ∈ l, x < n) (p : Fin 3) {m : ℕ} (hm : m < n) :
    hit l p.val m = if Owns (l.map f) p (f m) then 1 else 0 := by
  unfold hit Owns
  rw [idxN_eq hc hm l hl]
  cases h : Nat.beq (((l.map f).idxOf (f m)) % 3) p.val
  · rw [beq_false_iff] at h; simp [h]
  · rw [beq_iff] at h; simp [h]

lemma scoreN_eq (hc : Coding G n T f) {l : List ℕ} (hl : ∀ x ∈ l, x < n) (p : Fin 3) :
    ∀ s : List ℕ, (∀ x ∈ s, x < n) → scoreN n T l p.val s =
      (roundProducts (s.map f)).countP (fun g => decide (Owns (l.map f) p g))
  | [], _ => by simp [scoreN, roundProducts]
  | [a], hs => by
      have ha := hs a (by simp)
      simp only [scoreN, List.map_cons, List.map_nil, roundProducts, hit_eq hc hl p ha,
        List.countP_singleton, decide_eq_true_eq]
  | [a, b], hs => by
      have ha := hs a (by simp)
      have hb := hs b (by simp)
      simp only [scoreN, List.map_cons, List.map_nil, roundProducts,
        hit_eq hc hl p (hc.mul_lt a ha b hb), hc.mul a ha b hb, List.countP_singleton, decide_eq_true_eq]
  | a :: b :: c :: s, hs => by
      have ha := hs a (by simp)
      have hb := hs b (by simp)
      have hc' := hs c (by simp)
      have hab := hc.mul_lt a ha b hb
      have ih := scoreN_eq hc hl p s fun x hx => hs x (by simp [hx])
      simp only [scoreN, List.map_cons, roundProducts, hit_eq hc hl p (hc.mul_lt _ hab c hc'),
        hc.mul _ hab c hc', hc.mul a ha b hb, List.countP_cons, decide_eq_true_eq, ih]
      omega

lemma verdict_iff (r : TieRule) {l : List G} (p q q' : Fin 3) (hq : q = p + 1) (hq' : q' = p + 2) (o : Bool)
    (ho : o = true ↔ Owns l p 1) :
    verdict r (points l p) (points l q) (points l q') o = true ↔ Wins r l p := by
  have hall : ∀ P : Fin 3 → Prop, (∀ x, P x) ↔ P p ∧ P q ∧ P q' := by
    intro P; subst hq hq'; fin_cases p <;> simp [Fin.forall_fin_succ] <;> tauto
  have hqp : q ≠ p := by subst hq; fin_cases p <;> decide
  have hqp' : q' ≠ p := by subst hq'; fin_cases p <;> decide
  have hqq : q ≠ q' := by subst hq hq'; fin_cases p <;> decide
  have L0 : Leads l p ↔ points l q < points l p ∧ points l q' < points l p := by
    unfold Leads; rw [hall]; simp [hqp, hqp']
  have L1 : Leads l q ↔ points l p < points l q ∧ points l q' < points l q := by
    unfold Leads; rw [hall]; simp [hqp.symm, hqq.symm]
  have L2 : Leads l q' ↔ points l p < points l q' ∧ points l q < points l q' := by
    unfold Leads; rw [hall]; simp [hqp'.symm, hqq]
  have hblt : ∀ a b : ℕ, Nat.blt a b = true ↔ a < b := fun a b => by
    rw [Nat.blt_eq]
  have hble : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun a b => by rw [Nat.ble_eq]
  cases r with
  | top =>
      simp only [verdict, Wins, Bool.or_eq_true, Bool.and_eq_true, not_true_iff, hblt, ho, L0,
        hall (fun x => ¬ Leads l x), L1, L2]
      constructor
      · rintro (h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
        exacts [Or.inl h, Or.inr ⟨⟨h2, h3, h4⟩, h1⟩]
      · rintro (h | ⟨⟨h2, h3, h4⟩, h1⟩)
        exacts [Or.inl h, Or.inr ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩]
  | leaders =>
      simp only [verdict, Wins, Bool.or_eq_true, Bool.and_eq_true, hblt, hble, ho, L0,
        hall (fun x => points l x ≤ points l p), le_refl, true_and]
      constructor
      · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
        exacts [Or.inl h, Or.inr ⟨⟨h2, h3⟩, h1⟩]
      · rintro (h | ⟨⟨h2, h3⟩, h1⟩)
        exacts [Or.inl h, Or.inr ⟨⟨h1, h2⟩, h3⟩]
  | anyTwo =>
      have hex : (∃ x x', x ≠ x' ∧ points l x = points l x') ↔
          (points l p = points l q ∨ points l q = points l q') ∨ points l p = points l q' := by
        constructor
        · rintro ⟨x, x', hne, he⟩
          by_contra hcon
          rw [not_or, not_or] at hcon
          obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
          have key := (hall (fun x => ∀ x', x ≠ x' → points l x ≠ points l x')).2
            ⟨(hall _).2 ⟨fun h => absurd rfl h, fun _ => c1, fun _ => c3⟩,
             (hall _).2 ⟨fun _ => Ne.symm c1, fun h => absurd rfl h, fun _ => c2⟩,
             (hall _).2 ⟨fun _ => Ne.symm c3, fun _ => Ne.symm c2, fun h => absurd rfl h⟩⟩
          exact key x x' hne he
        · rintro ((h | h) | h)
          exacts [⟨p, q, hqp.symm, h⟩, ⟨q, q', hqq, h⟩, ⟨p, q', hqp'.symm, h⟩]
      simp only [verdict, Wins]
      by_cases he : ∃ x x', x ≠ x' ∧ points l x = points l x'
      · have hb := hex.1 he
        rw [ite_eq_left he]
        have : (Nat.beq (points l p) (points l q) || Nat.beq (points l q) (points l q') ||
            Nat.beq (points l p) (points l q')) = true := by
          simpa only [Bool.or_eq_true, beq_iff] using hb
        rw [this, Bool.cond_true]; exact ho
      · have hb := fun h => he (hex.2 h)
        rw [ite_eq_right he]
        have : (Nat.beq (points l p) (points l q) || Nat.beq (points l q) (points l q') ||
            Nat.beq (points l p) (points l q')) = false := by
          rw [← Bool.not_eq_true]
          simpa only [Bool.or_eq_true, beq_iff] using hb
        rw [this, Bool.cond_false, Bool.and_eq_true, hblt, hblt, L0]

lemma winsN_iff (hc : Coding G n T f) (r : TieRule) {l : List ℕ} (hl : ∀ x ∈ l, x < n) (p : Fin 3) :
    winsN (verdict r) n T l p.val = true ↔ Wins r (l.map f) p := by
  have h1 : (p.val + 1) % 3 = (p + 1 : Fin 3).val := by fin_cases p <;> rfl
  have h2 : (p.val + 2) % 3 = (p + 2 : Fin 3).val := by fin_cases p <;> rfl
  unfold winsN
  rw [h1, h2, scoreN_eq hc hl p l hl, scoreN_eq hc hl _ l hl, scoreN_eq hc hl _ l hl]
  apply verdict_iff r p _ _ rfl rfl
  rw [beq_iff, idxN_eq hc hc.pos l hl, hc.one]
  rfl

theorem winN_iff (hc : Coding G n T f) (r : TieRule) (p : Fin 3) : ∀ (k : ℕ) (l : List ℕ),
    (∀ x ∈ l, x < n) → (winN (verdict r) n T p.val k l = true ↔ Win r p k (l.map f))
  | 0, l, hl => winsN_iff hc r hl p
  | k + 1, l, hl => by
      have hmem : ∀ g < n, (g ∈ l ↔ f g ∈ l.map f) := by
        intro g hg
        constructor
        · exact fun h => List.mem_map_of_mem h
        · intro h
          obtain ⟨x, hx, hxg⟩ := List.mem_map.1 h
          rwa [← hc.inj x (hl x hx) g hg hxg]
      have ih : ∀ g < n, (winN (verdict r) n T p.val k (l ++ [g]) = true ↔ Win r p k (l.map f ++ [f g])) := by
        intro g hg
        rw [winN_iff hc r p k (l ++ [g]) (by
          intro x hx
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          exacts [hl x hx, hg]), List.map_append, List.map_cons, List.map_nil]
      rw [winN, Win, List.length_map]
      cases h : Nat.beq (lenN l % 3) p.val
      · rw [beq_false_iff, lenN_eq] at h
        rw [Bool.cond_false, ite_eq_right h, Bool.not_eq_true', ← Bool.not_eq_true, anyN_iff]
        constructor
        · intro hn g hg
          obtain ⟨i, hi, rfl⟩ := hc.surj g
          by_contra hw
          refine hn ⟨i, hi, ?_⟩
          have h1 : memN i l = false := by
            rw [← Bool.not_eq_true, memN_iff, hmem i hi]; exact hg
          rw [h1, Bool.cond_false, Bool.not_eq_true', ← Bool.not_eq_true, ih i hi]
          exact hw
        · rintro hw ⟨i, hi, h1⟩
          cases h2 : memN i l
          · rw [h2, Bool.cond_false, Bool.not_eq_true', ← Bool.not_eq_true, ih i hi] at h1
            refine h1 (hw _ ?_)
            rw [← hmem i hi, ← memN_iff, h2]; simp
          · rw [h2, Bool.cond_true] at h1; exact absurd h1 (by simp)
      · rw [beq_iff, lenN_eq] at h
        rw [Bool.cond_true, ite_eq_left h, anyN_iff]
        constructor
        · rintro ⟨i, hi, h1⟩
          cases h2 : memN i l
          · rw [h2, Bool.cond_false, ih i hi] at h1
            refine ⟨f i, ?_, h1⟩
            rw [← hmem i hi, ← memN_iff, h2]; simp
          · rw [h2, Bool.cond_true] at h1; exact absurd h1 (by simp)
        · rintro ⟨g, hg, hw⟩
          obtain ⟨i, hi, rfl⟩ := hc.surj g
          refine ⟨i, hi, ?_⟩
          have h1 : memN i l = false := by
            rw [← Bool.not_eq_true, memN_iff, hmem i hi]; exact hg
          rw [h1, Bool.cond_false, ih i hi]
          exact hw

variable [Fintype G]

lemma Coding.card (hc : Coding G n T f) : Fintype.card G = n := by
  have : Function.Bijective (fun i : Fin n => f i.val) := by
    constructor
    · intro i j h; exact Fin.ext (hc.inj _ i.2 _ j.2 h)
    · intro g
      obtain ⟨i, hi, h⟩ := hc.surj g
      exact ⟨⟨i, hi⟩, h⟩
  rw [← Fintype.card_of_bijective this, Fintype.card_fin]

theorem Coding.hasWinningStrategy_iff (hc : Coding G n T f) (r : TieRule) (p : Fin 3) :
    HasWinningStrategy G r p ↔ winN (verdict r) n T p.val n [] = true := by
  rw [MHGame.hasWinningStrategy_iff, hc.card, winN_iff hc r p n [] (by simp), List.map_nil]

lemma anyN_mono {q q' : ℕ → Bool} (h : ∀ i, q i = true → q' i = true) (m : ℕ) (hq : anyN q m = true) :
    anyN q' m = true := by
  rw [anyN_iff] at hq ⊢
  obtain ⟨i, hi, hqi⟩ := hq
  exact ⟨i, hi, h i hqi⟩

/-- A more generous verdict at the leaves can only help the player. -/
lemma winN_mono {V V' : Verdict} (h : ∀ a b c o, V a b c o = true → V' a b c o = true) (n T p : ℕ) :
    ∀ k l, winN V n T p k l = true → winN V' n T p k l = true
  | 0, _, hw => h _ _ _ _ hw
  | k + 1, l, hw => by
      have ih := fun g => winN_mono h n T p k (l ++ [g])
      rw [winN] at hw ⊢
      cases hb : Nat.beq (lenN l % 3) p
      · rw [hb, Bool.cond_false, not_true_iff] at hw
        rw [Bool.cond_false, not_true_iff]
        intro hc
        refine hw (anyN_mono (fun i hi => ?_) n hc)
        cases hm : memN i l
        · rw [hm, Bool.cond_false, not_true_iff] at hi
          rw [Bool.cond_false, not_true_iff]
          exact fun hx => hi (ih i hx)
        · rw [hm, Bool.cond_true] at hi; exact absurd hi (by simp)
      · rw [hb, Bool.cond_true] at hw
        rw [Bool.cond_true]
        refine anyN_mono (fun i hi => ?_) n hw
        cases hm : memN i l
        · rw [hm, Bool.cond_false] at hi; rw [Bool.cond_false]; exact ih i hi
        · rw [hm, Bool.cond_true] at hi; exact absurd hi (by simp)

theorem Coding.not_hasWinningStrategy (hc : Coding G n T f) (p : Fin 3)
    (h : winN verdictSome n T p.val n [] = false) (r : TieRule) : ¬ HasWinningStrategy G r p := by
  rw [hc.hasWinningStrategy_iff]
  intro hw
  have := winN_mono (V' := verdictSome) (fun a b c o hv => by
    unfold verdictSome; cases r <;> simp [hv]) n T p.val n [] hw
  rw [h] at this
  exact absurd this (by simp)

theorem Coding.A_wins (hc : Coding G n T f) (h : winN verdictAll n T 0 n [] = true) (r : TieRule) :
    HasWinningStrategy G r 0 := by
  rw [hc.hasWinningStrategy_iff]
  refine winN_mono (fun a b c o hv => ?_) n T 0 n [] h
  unfold verdictAll at hv
  simp only [Bool.and_eq_true] at hv
  cases r
  exacts [hv.1.1, hv.1.2, hv.2]

/-- The codings can be moved along isomorphisms. -/
lemma Coding.map {H : Type*} [Group H] (hc : Coding G n T f) (e : G ≃* H) :
    Coding H n T (fun i => e (f i)) where
  inj := fun i hi j hj h => hc.inj i hi j hj (e.injective h)
  surj := fun h => by
    obtain ⟨i, hi, hf⟩ := hc.surj (e.symm h)
    exact ⟨i, hi, by rw [hf, MulEquiv.apply_symm_apply]⟩
  one := by rw [hc.one, map_one]
  pos := hc.pos
  mul_lt := hc.mul_lt
  mul := fun i hi j hj => by rw [hc.mul i hi j hj, map_mul]

end Correct

/-! ### The groups of order at most 13 that are not covered by `A_wins` -/

section Concrete

/-- Multiplication table of the cyclic group of order 2. -/
def TZ2 : ℕ := 0x110

lemma codingZ2 : Coding (Multiplicative (ZMod 2)) 2 TZ2 (fun i => Multiplicative.ofAdd (i : ZMod 2)) where
  inj := by decide +kernel
  surj := by decide +kernel
  one := by decide +kernel
  pos := by norm_num
  mul_lt := by decide +kernel
  mul := by decide +kernel

/-- Multiplication table of the cyclic group of order 3. -/
def TZ3 : ℕ := 0x102021210

lemma codingZ3 : Coding (Multiplicative (ZMod 3)) 3 TZ3 (fun i => Multiplicative.ofAdd (i : ZMod 3)) where
  inj := by decide +kernel
  surj := by decide +kernel
  one := by decide +kernel
  pos := by norm_num
  mul_lt := by decide +kernel
  mul := by decide +kernel

/-- Multiplication table of the cyclic group of order 8. -/
def TZ8 : ℕ := 0x6543210754321076432107653210765421076543107654320765432176543210

lemma codingZ8 : Coding (Multiplicative (ZMod 8)) 8 TZ8 (fun i => Multiplicative.ofAdd (i : ZMod 8)) where
  inj := by decide +kernel
  surj := by decide +kernel
  one := by decide +kernel
  pos := by norm_num
  mul_lt := by decide +kernel
  mul := by decide +kernel

/-- Multiplication table of the cyclic group of order 9. -/
def TZ9 : ℕ := 0x765432108654321087543210876432108765321087654210876543108765432087654321876543210

lemma codingZ9 : Coding (Multiplicative (ZMod 9)) 9 TZ9 (fun i => Multiplicative.ofAdd (i : ZMod 9)) where
  inj := by decide +kernel
  surj := by decide +kernel
  one := by decide +kernel
  pos := by norm_num
  mul_lt := by decide +kernel
  mul := by decide +kernel

/-- Multiplication table of the cyclic group of order 11. -/
def TZ11 : ℕ := 0x9876543210a876543210a976543210a986543210a987543210a987643210a987653210a987654210a987654310a987654320a987654321a9876543210

lemma codingZ11 : Coding (Multiplicative (ZMod 11)) 11 TZ11 (fun i => Multiplicative.ofAdd (i : ZMod 11)) where
  inj := by decide +kernel
  surj := by decide +kernel
  one := by decide +kernel
  pos := by norm_num
  mul_lt := by decide +kernel
  mul := by decide +kernel

/-- Multiplication table of `Z_4 × Z_2`. -/
def TZ4Z2 : ℕ := 0x4523016754321076230167453210765401674523107654326745230176543210

lemma codingZ4Z2 : Coding (Multiplicative (ZMod 4 × ZMod 2)) 8 TZ4Z2 (fun i => Multiplicative.ofAdd (((i / 2 : ℕ) : ZMod 4), ((i % 2 : ℕ) : ZMod 2))) where
  inj := by decide +kernel
  surj := by decide +kernel
  one := by decide +kernel
  pos := by norm_num
  mul_lt := by decide +kernel
  mul := by decide +kernel

/-- Multiplication table of `Z_3 × Z_3`. -/
def TZ3Z3 : ℕ := 0x435102768354021687543210876102768435021687354210876543768435102687354021876543210

lemma codingZ3Z3 : Coding (Multiplicative (ZMod 3 × ZMod 3)) 9 TZ3Z3 (fun i => Multiplicative.ofAdd (((i / 3 : ℕ) : ZMod 3), ((i % 3 : ℕ) : ZMod 3))) where
  inj := by decide +kernel
  surj := by decide +kernel
  one := by decide +kernel
  pos := by norm_num
  mul_lt := by decide +kernel
  mul := by decide +kernel

/-- Multiplication table of `Z_2 × Z_2 × Z_2`. -/
def TE8 : ℕ := 0x123456710325476230167453210765445670123547610326745230176543210

lemma codingE8 : Coding (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) 8 TE8 (fun i => Multiplicative.ofAdd (((i / 4 : ℕ) : ZMod 2), ((i / 2 : ℕ) : ZMod 2), ((i : ℕ) : ZMod 2))) where
  inj := by decide +kernel
  surj := by decide +kernel
  one := by decide +kernel
  pos := by norm_num
  mul_lt := by decide +kernel
  mul := by decide +kernel

/-- Multiplication table of the dihedral group of order 8. -/
def TD4 : ℕ := 0x321654710325476210347653210765447652103547610326547032176543210

lemma codingD4 : Coding (DihedralGroup 4) 8 TD4 (fun i => if i < 4 then DihedralGroup.r (i : ZMod 4) else DihedralGroup.sr ((i - 4 : ℕ) : ZMod 4)) where
  inj := by decide +kernel
  surj := by decide +kernel
  one := by decide +kernel
  pos := by norm_num
  mul_lt := by decide +kernel
  mul := by decide +kernel

/-- Multiplication table of the dicyclic group of order 8. -/
def TQ8 : ℕ := 0x2103654732105476032147651032765447652103547610326547032176543210

lemma codingQ8 : Coding (QuaternionGroup 2) 8 TQ8 (fun i => if i < 4 then QuaternionGroup.a (i : ZMod (2 * 2)) else QuaternionGroup.xa ((i - 4 : ℕ) : ZMod (2 * 2))) where
  inj := by decide +kernel
  surj := by decide +kernel
  one := by decide +kernel
  pos := by norm_num
  mul_lt := by decide +kernel
  mul := by decide +kernel

end Concrete

/-! ### Results

`0 = A`, `1 = B`, `2 = C`. Every statement holds for each reading `r` of the tie rule. -/

section Results
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- `A` wins in every group of order at most 7 and in every group of order 10. -/
theorem A_wins_small (h : Fintype.card G ≤ 7 ∨ Fintype.card G = 10) (r : TieRule) :
    HasWinningStrategy G r 0 := by
  by_cases h4 : 4 ≤ Fintype.card G
  · exact A_wins h4 h
  · have hpos : 0 < Fintype.card G := Fintype.card_pos
    have hc : Fintype.card G = 1 ∨ Fintype.card G = 2 ∨ Fintype.card G = 3 := by omega
    rcases hc with hc | hc | hc
    · have : Coding G 1 0 (fun _ => (1 : G)) := by
        have hsub := (Fintype.card_le_one_iff_subsingleton (α := G)).1 hc.le
        exact ⟨fun i hi j hj _ => by omega, fun g => ⟨0, by norm_num, Subsingleton.elim _ _⟩, rfl,
          by norm_num, by decide, fun _ _ _ _ => Subsingleton.elim _ _⟩
      exact this.A_wins (by decide +kernel) r
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have e : Multiplicative (ZMod 2) ≃* G :=
        mulEquivOfPrimeCardEq (p := 2) (by simp) (by rw [Nat.card_eq_fintype_card, hc])
      rw [(codingZ2.map e).hasWinningStrategy_iff]
      cases r <;> decide +kernel
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have e : Multiplicative (ZMod 3) ≃* G :=
        mulEquivOfPrimeCardEq (p := 3) (by simp) (by rw [Nat.card_eq_fintype_card, hc])
      exact (codingZ3.map e).A_wins (by decide +kernel) r

/-- **In no finite group does player `B` have a winning strategy.** -/
theorem B_never_wins (r : TieRule) : ¬ HasWinningStrategy G r 1 := by
  by_cases h7 : Fintype.card G ≤ 7
  · intro h
    exact absurd (HasWinningStrategy.unique h (A_wins_small (Or.inl h7) r)) (by decide)
  · by_cases h11 : Fintype.card G = 11
    · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
      have e : Multiplicative (ZMod 11) ≃* G :=
        mulEquivOfPrimeCardEq (p := 11) (by simp) (by rw [Nat.card_eq_fintype_card, h11])
      exact (codingZ11.map e).not_hasWinningStrategy 1 (by decide +kernel) r
    · exact no_B_general (by omega) (by omega) h11

/-- It is enough to look at `A` and `C`. -/
lemma not_isMH {r : TieRule} (hA : ¬ HasWinningStrategy G r 0) (hC : ¬ HasWinningStrategy G r 2) :
    ¬ IsMH G r := by
  rintro ⟨p, hp⟩
  fin_cases p
  exacts [hA hp, B_never_wins r hp, hC hp]

lemma not_isMH_of_coding {n T : ℕ} {f : ℕ → G} (hc : Coding G n T f)
    (hA : winN verdictSome n T 0 n [] = false) (hC : winN verdictSome n T 2 n [] = false)
    (r : TieRule) : ¬ IsMH G r :=
  not_isMH (hc.not_hasWinningStrategy 0 hA r) (hc.not_hasWinningStrategy 2 hC r)

/-- Result 3.15 lists `Z_8` as an MH-group. It is not one. -/
theorem Z8_not_MH (e : Multiplicative (ZMod 8) ≃* G) (r : TieRule) : ¬ IsMH G r :=
  not_isMH_of_coding (codingZ8.map e) (by decide +kernel) (by decide +kernel) r

theorem Z4xZ2_not_MH (e : Multiplicative (ZMod 4 × ZMod 2) ≃* G) (r : TieRule) : ¬ IsMH G r :=
  not_isMH_of_coding (codingZ4Z2.map e) (by decide +kernel) (by decide +kernel) r

theorem D4_not_MH (e : DihedralGroup 4 ≃* G) (r : TieRule) : ¬ IsMH G r :=
  not_isMH_of_coding (codingD4.map e) (by decide +kernel) (by decide +kernel) r

theorem Q8_not_MH (e : QuaternionGroup 2 ≃* G) (r : TieRule) : ¬ IsMH G r :=
  not_isMH_of_coding (codingQ8.map e) (by decide +kernel) (by decide +kernel) r

theorem Z2xZ2xZ2_A_wins (e : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) ≃* G) (r : TieRule) :
    HasWinningStrategy G r 0 :=
  (codingE8.map e).A_wins (by decide +kernel) r

/-- "`Z_9` maybe not" (Result 3.15): it is not an MH-group, whatever the first choice of `A`. -/
theorem Z9_not_MH (e : Multiplicative (ZMod 9) ≃* G) (r : TieRule) : ¬ IsMH G r :=
  not_isMH_of_coding (codingZ9.map e) (by decide +kernel) (by decide +kernel) r

theorem Z3xZ3_not_MH (e : Multiplicative (ZMod 3 × ZMod 3) ≃* G) (r : TieRule) : ¬ IsMH G r :=
  not_isMH_of_coding (codingZ3Z3.map e) (by decide +kernel) (by decide +kernel) r

/-- No group of order 11 is an MH-group. -/
theorem order_11_not_MH (h : Fintype.card G = 11) (r : TieRule) : ¬ IsMH G r := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have e : Multiplicative (ZMod 11) ≃* G :=
    mulEquivOfPrimeCardEq (p := 11) (by simp) (by rw [Nat.card_eq_fintype_card, h])
  exact not_isMH_of_coding (codingZ11.map e) (by decide +kernel) (by decide +kernel) r

/-- The first line of play in the proof of Theorem 3.12 (Z_9, A opens with 0; B and C answer 1, 3;
A takes 4, B and C answer 7, 8; A takes 2). The paper says that B wins; in fact A has two points and
B one, so A wins. The statement of Theorem 3.12 is still true, by `Z9_not_MH`. -/
theorem theorem_3_12_line (r : TieRule) :
    Wins r (([0, 1, 3, 4, 7, 8, 2, 5, 6] : List ℕ).map fun i => Multiplicative.ofAdd (i : ZMod 9)) 0 :=
  (winsN_iff codingZ9 r (l := [0, 1, 3, 4, 7, 8, 2, 5, 6]) (by decide) 0).1 (by cases r <;> decide +kernel)

end Results

end MHGame
