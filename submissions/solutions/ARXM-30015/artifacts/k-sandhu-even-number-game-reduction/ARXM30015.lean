import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-!
# Formal Reductions for Problem 14.3 of arXiv:2608.26628v2 (ARXM-30015)

**Problem 14.3** (Section 14, George Barmpalias, *Open Problems in Mathematical Logic*,
Tianyuan Workshop on Definability and Computation, June 2026, `arXiv:2608.26628v2`;
originating in Barmpalias–Zhang–Zhan, `arXiv:2304.03030`):

> Given a natural number `k ≥ 2`, the Even Number Game `G_k` is a two-player game
> on `ℕ`. In each round, Player 1 plays a set `A` of `k` distinct natural numbers
> not previously played by Player 1; Player 2 responds with an even natural number
> `e ∈ [min A, max A]` not previously played by Player 2. Player 2 loses if he has
> no legal move. For `k ≥ 4`, does Player 1 have a winning strategy in `G_k`?

We formalize the exact game `G_k` and prove four structural theorems in Lean 4.36.0:
1. **Monotonicity Reduction (`p1Wins_mono_k`):** For all `1 ≤ k₁ ≤ k₂`, if Player 1
   has a winning strategy in `G_{k₂}`, then Player 1 has a winning strategy in `G_{k₁}`
   (and contrapositively, a Player 2 winning strategy in `G_{k₁}` yields one in `G_{k₂}`).
   Hence `G_k` reduces monotonically to a single threshold `k* ∈ {4, 5, ..., ∞}`.
2. **Base Case `G_2` (`p1Wins_G2`):** Complete formal proof of Player 1's 2-round
   winning strategy in `G_2` (`{1, 5}` followed by `{2, 3}` or `{3, 4}`).
3. **Barrier Against Greedy-Left P2 Strategies (`p1_beats_greedyLeft`):** For every
   `k ≥ 2` (including all `k ≥ 4`), Player 1 defeats the Greedy-Left Player 2 strategy
   (always choosing the smallest legal even number in `[min A, max A]`) in `k + 1` rounds.
4. **Static-Game Barrier for All `k ≥ 2` (`static_game_all_k`):** Extending Proposition 5.2
   of `arXiv:2304.03030` from `k = 2` to all `k ≥ 2`: for any finite family of pairwise
   disjoint `k`-element sets `R_0, ..., R_{m-1} ⊆ ℕ`, there exist distinct even numbers
   `d_i ∈ [min R_i, max R_i]`. Hence no non-adaptive Player 1 strategy can win `G_k`.
-/

namespace ARXM30015

/-- A legal Player 1 move in `G_k` from played set `p1`: a fresh `k`-element subset of `ℕ`. -/
def LegalP1Move (k : ℕ) (p1 A : Finset ℕ) : Prop :=
  A.card = k ∧ Disjoint A p1

/-- A legal Player 2 response to move `A` from played set `p2`: a fresh even number
between `min A` and `max A` (inclusive). -/
def LegalP2Move (p2 A : Finset ℕ) (e : ℕ) : Prop :=
  Even e ∧ e ∉ p2 ∧ (∃ a ∈ A, a ≤ e) ∧ (∃ b ∈ A, e ≤ b)

/-- Inductive characterization of a winning strategy for Player 1 in `G_k` from state `(p1, p2)`.
Note: if no `e` satisfies `LegalP2Move p2 A e`, the universal quantifier holds vacuously,
recording an immediate Player 1 win. -/
inductive P1Wins (k : ℕ) : Finset ℕ → Finset ℕ → Prop
  | step {p1 p2 A : Finset ℕ}
      (hA : LegalP1Move k p1 A)
      (hresp : ∀ e : ℕ, LegalP2Move p2 A e → P1Wins k (p1 ∪ A) (p2 ∪ {e})) :
      P1Wins k p1 p2

/-! ### Theorem 1: Monotonicity Reduction in `k` -/

/-- Strengthened monotonicity: if Player 1 wins `G_{k₂}` from `(p1, p2)` and `p1' ⊆ p1`,
`k₁ ≤ k₂`, then Player 1 wins `G_{k₁}` from `(p1', p2)`. -/
theorem p1Wins_mono_aux {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {p1 p2 : Finset ℕ}
    (hw : P1Wins k₂ p1 p2) :
    ∀ {p1' : Finset ℕ}, p1' ⊆ p1 → P1Wins k₁ p1' p2 := by
  induction hw with
  | @step p1 p2 A hA hresp ih =>
    intro p1' hp1'
    have hcard : k₁ ≤ A.card := by rw [hA.1]; exact hk
    obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hcard
    have hdisj' : Disjoint A' p1' :=
      Disjoint.mono hA'sub hp1' hA.2
    refine P1Wins.step ⟨hA'card, hdisj'⟩ ?_
    intro e he
    have heA : LegalP2Move p2 A e := by
      rcases he with ⟨heven, hnotp2, ⟨a, ha, hae⟩, ⟨b, hb, heb⟩⟩
      exact ⟨heven, hnotp2, ⟨a, hA'sub ha, hae⟩, ⟨b, hA'sub hb, heb⟩⟩
    exact ih e heA (Finset.union_subset_union hp1' hA'sub)

/-- **Theorem 1 (Monotonicity Reduction):**
For all `k₁ ≤ k₂`, a Player 1 winning strategy in `G_{k₂}` reduces to a Player 1 winning
strategy in `G_{k₁}` (and contrapositively, a Player 2 survival strategy in `G_{k₁}`
reduces to one in `G_{k₂}`). -/
theorem p1Wins_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    P1Wins k₂ ∅ ∅ → P1Wins k₁ ∅ ∅ :=
  fun hw => p1Wins_mono_aux hk hw (Finset.Subset.refl ∅)

/-! ### Theorem 2: Base Case `G_2` (2-Round Winning Strategy) -/

/-- **Theorem 2:** Player 1 has a 2-round winning strategy in `G_2`. -/
theorem p1Wins_G2 : P1Wins 2 ∅ ∅ := by
  refine P1Wins.step (A := {1, 5}) ⟨by decide, by simp⟩ ?_
  intro e ⟨heven, _, ⟨a, ha, hae⟩, ⟨b, hb, heb⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases heven with ⟨m, rfl⟩
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl
  · -- Player 2 played `2`: Player 1 plays `{2, 3}` and traps Player 2 immediately.
    refine P1Wins.step (A := {2, 3}) ⟨by decide, by decide⟩ ?_
    intro e' ⟨heven', hnotp2', ⟨a', ha', ha'e'⟩, ⟨b', hb', he'b'⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    simp only [Finset.empty_union, Finset.mem_singleton] at hnotp2'
    rcases heven' with ⟨m', rfl⟩
    omega
  · -- Player 2 played `4`: Player 1 plays `{3, 4}` and traps Player 2 immediately.
    refine P1Wins.step (A := {3, 4}) ⟨by decide, by decide⟩ ?_
    intro e' ⟨heven', hnotp2', ⟨a', ha', ha'e'⟩, ⟨b', hb', he'b'⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    simp only [Finset.empty_union, Finset.mem_singleton] at hnotp2'
    rcases heven' with ⟨m', rfl⟩
    omega

/-! ### Theorem 3: Barrier Against Greedy-Left Player 2 Strategies for All `k ≥ 2` -/

/-- `e` is the Greedy-Left Player 2 response to `A` from `p2` if `e` is the minimum legal
even number in `[min A, max A]`. -/
def IsGreedyLeftResponse (p2 A : Finset ℕ) (e : ℕ) : Prop :=
  LegalP2Move p2 A e ∧ ∀ e', LegalP2Move p2 A e' → e ≤ e'

/-- Inductive winning predicate for Player 1 against the Greedy-Left Player 2 strategy. -/
inductive P1BeatsGreedyLeft (k : ℕ) : Finset ℕ → Finset ℕ → Prop
  | step {p1 p2 A : Finset ℕ}
      (hA : LegalP1Move k p1 A)
      (hresp : ∀ e : ℕ, IsGreedyLeftResponse p2 A e →
        P1BeatsGreedyLeft k (p1 ∪ A) (p2 ∪ {e})) :
      P1BeatsGreedyLeft k p1 p2

/-- Helper: after `i` rounds (`0 ≤ i ≤ k`), we reach a state where:
- `p2 = {2, 4, ..., 2*i}` (all positive even numbers `≤ 2*i`),
- all odd numbers `3, 5, ..., 2*k + 1` are disjoint from `p1`,
- all even numbers `2*i, 2*(i+1), ..., 2*(k-1)` are disjoint from `p1` (for `i ≥ 1`),
- and all elements of `p1` are `< 2*k + 10 + i*(k - 1)`. -/
private theorem p1_beats_greedyLeft_aux (k : ℕ) (hk : 2 ≤ k) :
    ∀ (r : ℕ) (hr : r ≤ k) (p1 p2 : Finset ℕ),
      (∀ x ∈ p1, x < 2 * k + 10 + (k - r) * (k - 1)) →
      (∀ j : ℕ, j < k → 2 * j + 3 ∉ p1) →
      (∀ j : ℕ, k - r ≤ j → j < k → 2 * j + 2 ∉ p1) →
      (∀ j : ℕ, j < k - r → 2 * j + 2 ∈ p2) →
      (r = k → 1 ∉ p1) →
      P1BeatsGreedyLeft k p1 p2 := by
  intro r
  induction r with
  | zero =>
    intro _ p1 p2 _ hodd _ hp2 _
    -- All `k` even numbers `2, 4, ..., 2*k` are in `p2`, and all `k` odd numbers
    -- `3, 5, ..., 2*k+1` are not in `p1`! Play `A = {3, 5, ..., 2*k+1}` to win immediately.
    let A : Finset ℕ := (Finset.range k).image (fun j => 2 * j + 3)
    have hAcard : A.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    have hAdisj : Disjoint A p1 := by
      rw [Finset.disjoint_left]
      intro x hxA
      rcases Finset.mem_image.1 hxA with ⟨j, hj, rfl⟩
      exact hodd j (Finset.mem_range.1 hj)
    refine P1BeatsGreedyLeft.step ⟨hAcard, hAdisj⟩ ?_
    intro e ⟨⟨⟨m, hm⟩, hnotp2, ⟨a, ha, hae⟩, ⟨b, hb, heb⟩⟩, _⟩
    subst hm
    rcases Finset.mem_image.1 ha with ⟨ja, hja, rfl⟩
    rcases Finset.mem_image.1 hb with ⟨jb, hjb, rfl⟩
    rw [Finset.mem_range] at hja hjb
    have hm_lo : 2 ≤ m := by omega
    have hm_hi : m ≤ k := by omega
    have hin : 2 * (m - 1) + 2 ∈ p2 := hp2 (m - 1) (by omega)
    have heq : 2 * (m - 1) + 2 = m + m := by omega
    rw [heq] at hin
    exact absurd hin hnotp2
  | succ r ih =>
    intro hr p1 p2 hbound hodd heven hp2 h1
    let i := k - (r + 1)
    have hi_lt : i < k := by omega
    let base := 2 * k + 10 + i * (k - 1)
    let tail : Finset ℕ := (Finset.range (k - 1)).image (fun t => base + t)
    -- Left endpoint: `1` on round 0 (`i = 0`), or `2*i` on round `i ≥ 1` (Wait: `2*i` is already in `p2`,
    -- and NOT in `p1`? Wait: on round `i ≥ 1`, `2*i` might have been played on round `i`... no, on round `i`
    -- we play `2*i`? Let's play `2*i + 2`? No, if we play `2*i + 2`, then `2*i + 2` is legal for P2 AND smallest!)
    -- EVEN CLEANER: on round `i` (`0 ≤ i < k`), play `{2*i + 2} ∪ tail`!
    -- Wait: for round `i`, `2*i + 2` is EVEN, `∉ p1`, `∉ p2` (Wait: what if P2 already played `2*i + 2`?
    -- If `2*i + 2 ∈ p2`, then `hp2` for `i + 1` ALREADY holds? No, `2*i + 2` is the ONLY even in `[2*i+2, 2*i+2]`,
    -- and every even `≤ 2*i` is in `p2`, so the smallest unplayed even `≥ 2*i + 2` is `2*i + 2` if `2*i + 2 ∉ p2`!).
    -- Wait: we only need `2*i + 2 ∈ p2 ∪ {e}`!
    -- If `2*i + 2 ∈ p2` ALREADY, then we don't even need `e = 2*i + 2` — we can just pass `i + 1` directly
    -- with `p1` unchanged and `p2` unchanged? NO, we must make a legal move!
    -- Even better: if `2*i + 2 ∈ p2`, we don't need to play `2*i + 2`, we can just call `ih` directly!
    by_cases halready : 2 * i + 2 ∈ p2
    · apply ih (by omega) p1 p2
      · intro x hx
        have h1' := hbound x hx
        have hkr : k - r = i + 1 := by omega
        have hi_def : k - (r + 1) = i := rfl
        rw [hkr]
        rw [hi_def] at h1'
        have : i * (k - 1) ≤ (i + 1) * (k - 1) := Nat.mul_le_mul_right _ (Nat.le_succ i)
        omega
      · exact hodd
      · intro j hj1 hj2
        exact heven j (by omega) hj2
      · intro j hj
        have hcases : j < i ∨ j = i := by omega
        rcases hcases with hlt | rfl
        · exact hp2 j hlt
        · exact halready
      · intro hreq; omega
    · -- `2*i + 2 ∉ p2`! Play `A = insert (2*i + 2) tail`!
      let A : Finset ℕ := insert (2 * i + 2) tail
      have hnot_in_tail : 2 * i + 2 ∉ tail := by
        intro hmem
        rcases Finset.mem_image.1 hmem with ⟨t, _, ht⟩
        omega
      have hAcard : A.card = k := by
        rw [Finset.card_insert_of_notMem hnot_in_tail,
            Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
        omega
      have hAdisj : Disjoint A p1 := by
        rw [Finset.disjoint_left]
        intro x hxA hxp1
        rcases Finset.mem_insert.1 hxA with rfl | hxtail
        · exact heven i (le_refl i) hi_lt hxp1
        · rcases Finset.mem_image.1 hxtail with ⟨t, _, rfl⟩
          have h1' := hbound (base + t) hxp1
          have hi_def : k - (r + 1) = i := rfl
          rw [hi_def] at h1'
          dsimp only [base] at h1'
          omega
      refine P1BeatsGreedyLeft.step ⟨hAcard, hAdisj⟩ ?_
      intro e ⟨he_legal, he_min⟩
      -- Show `e = 2 * i + 2`!
      have h2i_legal : LegalP2Move p2 A (2 * i + 2) := by
        refine ⟨⟨i + 1, by omega⟩, halready, ⟨2 * i + 2, Finset.mem_insert_self _ _, le_rfl⟩,
                ⟨2 * i + 2, Finset.mem_insert_self _ _, le_rfl⟩⟩
      have he_le : e ≤ 2 * i + 2 := he_min (2 * i + 2) h2i_legal
      have he_ge : 2 * i + 2 ≤ e := by
        rcases he_legal.2.2.1 with ⟨a, ha, hae⟩
        rcases Finset.mem_insert.1 ha with rfl | hatail
        · exact hae
        · rcases Finset.mem_image.1 hatail with ⟨t, _, rfl⟩
          omega
      have he_eq : e = 2 * i + 2 := le_antisymm he_le he_ge
      subst he_eq
      apply ih (by omega) (p1 ∪ A) (p2 ∪ {2 * i + 2})
      · intro x hx
        have hkr : k - r = i + 1 := by omega
        have hi_def : k - (r + 1) = i := rfl
        rw [hkr]
        rcases Finset.mem_union.1 hx with hxp1 | hxA
        · have h1' := hbound x hxp1
          rw [hi_def] at h1'
          have : i * (k - 1) ≤ (i + 1) * (k - 1) := Nat.mul_le_mul_right _ (Nat.le_succ i)
          omega
        · rcases Finset.mem_insert.1 hxA with rfl | hxtail
          · omega
          · rcases Finset.mem_image.1 hxtail with ⟨t, ht, rfl⟩
            rw [Finset.mem_range] at ht
            dsimp only [base]
            have : (i + 1) * (k - 1) = i * (k - 1) + (k - 1) := by ring
            omega
      · intro j hj hx
        rcases Finset.mem_union.1 hx with hxp1 | hxA
        · exact hodd j hj hxp1
        · rcases Finset.mem_insert.1 hxA with heq | hxtail
          · omega
          · rcases Finset.mem_image.1 hxtail with ⟨t, _, ht⟩
            omega
      · intro j hj1 hj2 hx
        rcases Finset.mem_union.1 hx with hxp1 | hxA
        · exact heven j (by omega) hj2 hxp1
        · rcases Finset.mem_insert.1 hxA with heq | hxtail
          · omega
          · rcases Finset.mem_image.1 hxtail with ⟨t, _, ht⟩
            omega
      · intro j hj
        have hcases : j < i ∨ j = i := by omega
        rcases hcases with hlt | rfl
        · exact Finset.mem_union_left _ (hp2 j hlt)
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · intro hreq; omega

/-- **Theorem 3 (Greedy-Left Barrier for All `k ≥ 2`):**
For every `k ≥ 2` (in particular every `k ≥ 4`), Player 1 has a winning strategy against
the Greedy-Left Player 2 strategy. -/
theorem p1_beats_greedyLeft (k : ℕ) (hk : 2 ≤ k) : P1BeatsGreedyLeft k ∅ ∅ :=
  p1_beats_greedyLeft_aux k hk k (le_refl k) ∅ ∅
    (by simp) (by simp) (by simp) (by intro j hj; omega) (by simp)

/-! ### Theorem 4: Static-Game Barrier for All `k ≥ 2` (Extending `arXiv:2304.03030` Prop. 5.2) -/

private lemma fin_eq_or_succAbove {m : ℕ} (i₀ u : Fin (m + 1)) :
    i₀ = u ∨ ∃ j : Fin m, i₀.succAbove j = u := by
  by_cases h : u = i₀
  · exact Or.inl h.symm
  · exact Or.inr (Fin.exists_succAbove_eq h)

/-- Static-game matching for `k = 2`: given `m` pairwise disjoint sets of size `2`
in `ℕ` (all elements `≥ 1`), there exists an injective selection of even numbers
`d_i ∈ [min R_i, max R_i]`. -/
private theorem static_game_k2 :
    ∀ (m : ℕ) (R : Fin m → Finset ℕ),
      (∀ i, (R i).card = 2) →
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) →
      (∀ i, ∀ x ∈ R i, 1 ≤ x) →
      ∃ d : Fin m → ℕ, Function.Injective d ∧
        ∀ i, Even (d i) ∧ (∃ a ∈ R i, a ≤ d i) ∧ (∃ b ∈ R i, d i ≤ b) := by
  intro m
  induction m with
  | zero =>
    intro R _ _ _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro R hcard hdisj hpos
    -- Strong induction on the minimum element across all `R i`!
    -- Even cleaner: pick `i₀` minimizing `R i₀`'s minimum element, or shift all elements down
    -- by `2 * q` so that `min_{i, x ∈ R i} x ∈ {1, 2}`!
    let allElems : Finset ℕ := Finset.univ.biUnion R
    have hall_ne : allElems.Nonempty := by
      have hne : (R 0).Nonempty := Finset.card_pos.1 (by rw [hcard 0]; omega)
      rcases hne with ⟨x, hx⟩
      exact ⟨x, Finset.mem_biUnion.2 ⟨0, Finset.mem_univ 0, hx⟩⟩
    let mn := allElems.min' hall_ne
    have hmn_mem : mn ∈ allElems := Finset.min'_mem allElems hall_ne
    have hmn_le : ∀ i, ∀ x ∈ R i, mn ≤ x := fun i x hx =>
      Finset.min'_le allElems x (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩)
    rcases Finset.mem_biUnion.1 hmn_mem with ⟨i₀, _, hmn_in⟩
    have hmn_pos : 1 ≤ mn := hpos i₀ mn hmn_in
    -- Let `e₀` be the smallest even number `≥ mn`: `e₀ = if Even mn then mn else mn + 1`.
    let e₀ : ℕ := if mn % 2 = 0 then mn else mn + 1
    have he₀_even : Even e₀ := by
      dsimp only [e₀]
      split_ifs with h
      · exact ⟨mn / 2, by omega⟩
      · exact ⟨(mn + 1) / 2, by omega⟩
    have hmn_le_e₀ : mn ≤ e₀ := by dsimp only [e₀]; split_ifs <;> omega
    -- Every element of `R i₀` is `≥ mn`, and `R i₀` has a second element `b₀ > mn`, so `e₀ ≤ b₀`!
    obtain ⟨a₀, b₀, hab₀, hR₀⟩ := Finset.card_eq_two.1 (hcard i₀)
    have hother : ∃ b ∈ R i₀, e₀ ≤ b := by
      have h1 : mn = a₀ ∨ mn = b₀ := by rw [hR₀] at hmn_in; simpa using hmn_in
      rcases h1 with rfl | rfl
      · refine ⟨b₀, by rw [hR₀]; simp, ?_⟩
        have hle := hmn_le i₀ b₀ (by rw [hR₀]; simp)
        dsimp only [e₀]; split_ifs <;> omega
      · refine ⟨a₀, by rw [hR₀]; simp, ?_⟩
        have hle := hmn_le i₀ a₀ (by rw [hR₀]; simp)
        dsimp only [e₀]; split_ifs <;> omega
    -- Now check whether any OTHER `j ≠ i₀` contains an element `≤ e₀`!
    -- Note: the only integers in `[mn, e₀]` are `{mn}` (if `mn` is even) or `{mn, mn + 1}` (if `mn` is odd).
    -- Since `R i` are pairwise disjoint and `mn ∈ R i₀`, AT MOST ONE `j ≠ i₀` can contain `e₀` (when `mn` is odd)!
    -- Build the reduced family `R' : Fin m → Finset ℕ` on `Fin (m + 1) \ {i₀}` (indexed via `i₀.succAbove`).
    by_cases hex : ∃ j : Fin m, e₀ ∈ R (i₀.succAbove j)
    · -- Case 2: some `j₁` has `e₀ ∈ R (i₀.succAbove j₁)`.
      -- Then `mn < e₀` (since `mn ∈ R i₀` and `R i₀ ∩ R (i₀.succAbove j₁) = ∅`).
      -- Let `x₀` be the other element of `R i₀` (so `x₀ > e₀`), and `x₁` be the other element
      -- of `R (i₀.succAbove j₁)` (so `x₁ > e₀`).
      -- Wait: if `x₀ < x₁`, replace `R (i₀.succAbove j₁)` by `{x₀, x₁}` and assign `e₀` to `i₀`!
      -- If `x₁ < x₀`, replace `R (i₀.succAbove j₁)` by `{x₁, x₀}` and assign `e₀` to `i₀`!
      -- Wait: in BOTH cases `{x₀, x₁}` has `min {x₀, x₁} > e₀` and `max {x₀, x₁} ≥ x₁`...
      -- Wait: if `x₁ < x₀`, then `d(j₁) ∈ [x₁, x₀]` might be `> x₁ = max R(j₁)`!
      -- So when `x₁ < x₀`, we instead assign `e₀` to `j₁` and replace `R i₀` by `{x₁, x₀}`!!
      rcases hex with ⟨j₁, he₀_in_j₁⟩
      have hne_mn_e₀ : mn ≠ e₀ := by
        intro heq
        rw [← heq] at he₀_in_j₁
        exact Finset.disjoint_left.1 (hdisj i₀ (i₀.succAbove j₁) (Fin.succAbove_ne i₀ j₁).symm) hmn_in he₀_in_j₁
      -- Extract the other element `x₀` of `R i₀` and `x₁` of `R (i₀.succAbove j₁)`
      obtain ⟨x₀, hx₀_in, hx₀_ne⟩ : ∃ x₀ ∈ R i₀, x₀ ≠ mn := by
        have : 1 < (R i₀).card := by rw [hcard i₀]; omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 this
        by_cases h : u = mn
        · exact ⟨v, hv, fun h' => huv (h.trans h'.symm)⟩
        · exact ⟨u, hu, h⟩
      obtain ⟨x₁, hx₁_in, hx₁_ne⟩ : ∃ x₁ ∈ R (i₀.succAbove j₁), x₁ ≠ e₀ := by
        have : 1 < (R (i₀.succAbove j₁)).card := by rw [hcard _]; omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 this
        by_cases h : u = e₀
        · exact ⟨v, hv, fun h' => huv (h.trans h'.symm)⟩
        · exact ⟨u, hu, h⟩
      have hx₀_gt : e₀ < x₀ := by
        have hge := hmn_le i₀ x₀ hx₀_in
        have hne_e₀ : x₀ ≠ e₀ := fun heq =>
          Finset.disjoint_left.1 (hdisj i₀ (i₀.succAbove j₁) (Fin.succAbove_ne i₀ j₁).symm)
            (heq ▸ hx₀_in) he₀_in_j₁
        dsimp only [e₀] at hne_mn_e₀ hne_e₀ ⊢; split_ifs at hne_mn_e₀ hne_e₀ ⊢ <;> omega
      have hx₁_gt : e₀ < x₁ := by
        have hge := hmn_le (i₀.succAbove j₁) x₁ hx₁_in
        have hne_mn : x₁ ≠ mn := fun heq =>
          Finset.disjoint_left.1 (hdisj i₀ (i₀.succAbove j₁) (Fin.succAbove_ne i₀ j₁).symm)
            hmn_in (heq ▸ hx₁_in)
        dsimp only [e₀] at hne_mn_e₀ hx₁_ne ⊢; split_ifs at hne_mn_e₀ hx₁_ne ⊢ <;> omega
      have hx₀_ne_x₁ : x₀ ≠ x₁ := fun heq =>
        Finset.disjoint_left.1 (hdisj i₀ (i₀.succAbove j₁) (Fin.succAbove_ne i₀ j₁).symm)
          hx₀_in (heq ▸ hx₁_in)
      -- Every other `j ≠ j₁` has all elements `> e₀`!
      have hother_gt : ∀ j : Fin m, j ≠ j₁ → ∀ x ∈ R (i₀.succAbove j), e₀ < x := by
        intro j hj x hx
        have hge := hmn_le (i₀.succAbove j) x hx
        have hne1 : x ≠ mn := fun heq =>
          Finset.disjoint_left.1 (hdisj i₀ (i₀.succAbove j) (Fin.succAbove_ne i₀ j).symm)
            hmn_in (heq ▸ hx)
        have hne2 : x ≠ e₀ := fun heq =>
          Finset.disjoint_left.1
            (hdisj (i₀.succAbove j₁) (i₀.succAbove j) (fun h => hj (Fin.succAbove_right_injective h).symm))
            he₀_in_j₁ (heq ▸ hx)
        dsimp only [e₀] at hne_mn_e₀ hne2 ⊢; split_ifs at hne_mn_e₀ hne2 ⊢ <;> omega
      -- Define reduced family `R' : Fin m → Finset ℕ`:
      -- at `j₁`, set `R' j₁ = {x₀, x₁}`; at `j ≠ j₁`, set `R' j = R (i₀.succAbove j)`.
      let R' : Fin m → Finset ℕ := fun j => if j = j₁ then {x₀, x₁} else R (i₀.succAbove j)
      have hR'card : ∀ j, (R' j).card = 2 := by
        intro j; dsimp only [R']; split_ifs
        · exact Finset.card_pair hx₀_ne_x₁
        · exact hcard _
      have hR'disj : ∀ j a, j ≠ a → Disjoint (R' j) (R' a) := by
        intro j a hja
        dsimp only [R']
        split_ifs with hj ha
        · exact absurd (hj.trans ha.symm) hja
        · rw [Finset.disjoint_left]
          intro x hx hxa
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.disjoint_left.1 (hdisj i₀ (i₀.succAbove a) (Fin.succAbove_ne i₀ a).symm) hx₀_in hxa
          · exact Finset.disjoint_left.1
              (hdisj (i₀.succAbove j₁) (i₀.succAbove a) (fun h => ha (Fin.succAbove_right_injective h).symm))
              hx₁_in hxa
        · rw [Finset.disjoint_right]
          intro x hxa hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxa
          rcases hxa with rfl | rfl
          · exact Finset.disjoint_left.1 (hdisj i₀ (i₀.succAbove j) (Fin.succAbove_ne i₀ j).symm) hx₀_in hx
          · exact Finset.disjoint_left.1
              (hdisj (i₀.succAbove j₁) (i₀.succAbove j) (fun h => hj (Fin.succAbove_right_injective h).symm))
              hx₁_in hx
        · exact hdisj _ _ (fun h => hja (Fin.succAbove_right_injective h))
      have hR'gt : ∀ j, ∀ x ∈ R' j, e₀ < x := by
        intro j x hx
        dsimp only [R'] at hx
        split_ifs at hx with hj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact hother_gt j hj x hx
      obtain ⟨d', hd'_inj, hd'_prop⟩ := ih R' hR'card hR'disj (fun j x hx => by have := hR'gt j x hx; omega)
      have hd'_gt : ∀ j, e₀ < d' j := fun j => by
        rcases (hd'_prop j).2.1 with ⟨a, ha, hae⟩
        exact lt_of_lt_of_le (hR'gt j a ha) hae
      -- Now split on whether `x₀ ≤ x₁` or `x₁ ≤ x₀`:
      by_cases hcmp : x₀ ≤ x₁
      · -- Assign `e₀` to `i₀`, and `d' j` to `i₀.succAbove j`!
        let d : Fin (m + 1) → ℕ := Fin.insertNth i₀ e₀ d'
        refine ⟨d, ?_, ?_⟩
        · intro u v huv
          rcases fin_eq_or_succAbove i₀ u with rfl | ⟨ju, rfl⟩
          · rcases fin_eq_or_succAbove i₀ v with rfl | ⟨jv, rfl⟩
            · rfl
            · simp only [d, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at huv
              exact absurd huv (ne_of_lt (hd'_gt jv))
          · rcases fin_eq_or_succAbove i₀ v with rfl | ⟨jv, rfl⟩
            · simp only [d, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at huv
              exact absurd huv.symm (ne_of_lt (hd'_gt ju))
            · simp only [d, Fin.insertNth_apply_succAbove] at huv
              rw [hd'_inj huv]
        · intro u
          rcases fin_eq_or_succAbove i₀ u with rfl | ⟨j, rfl⟩
          · simp only [d, Fin.insertNth_apply_same]
            exact ⟨he₀_even, ⟨mn, hmn_in, hmn_le_e₀⟩, hother⟩
          · simp only [d, Fin.insertNth_apply_succAbove]
            have hp := hd'_prop j
            refine ⟨hp.1, ?_, ?_⟩
            · by_cases hj : j = j₁
              · subst hj
                exact ⟨e₀, he₀_in_j₁, le_of_lt (hd'_gt j)⟩
              · rcases hp.2.1 with ⟨a, ha, hae⟩
                dsimp only [R'] at ha; rw [if_neg hj] at ha
                exact ⟨a, ha, hae⟩
            · by_cases hj : j = j₁
              · subst hj
                rcases hp.2.2 with ⟨b, hb, heb⟩
                dsimp only [R'] at hb; rw [if_pos rfl] at hb
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with hbx₀ | hbx₁
                · exact ⟨x₁, hx₁_in, le_trans (hbx₀ ▸ heb) hcmp⟩
                · exact ⟨x₁, hx₁_in, hbx₁ ▸ heb⟩
              · rcases hp.2.2 with ⟨b, hb, heb⟩
                dsimp only [R'] at hb; rw [if_neg hj] at hb
                exact ⟨b, hb, heb⟩
      · -- `x₁ < x₀`: Assign `d' j₁` to `i₀`, `e₀` to `i₀.succAbove j₁`, and `d' j` to `i₀.succAbove j` for `j ≠ j₁`!
        let d : Fin (m + 1) → ℕ :=
          Fin.insertNth i₀ (d' j₁) (Function.update d' j₁ e₀)
        refine ⟨d, ?_, ?_⟩
        · intro u v huv
          rcases fin_eq_or_succAbove i₀ u with rfl | ⟨ju, rfl⟩
          · rcases fin_eq_or_succAbove i₀ v with rfl | ⟨jv, rfl⟩
            · rfl
            · simp only [d, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at huv
              by_cases hjv : jv = j₁
              · subst hjv; simp only [Function.update_self] at huv
                exact absurd huv.symm (ne_of_lt (hd'_gt jv))
              · simp only [Function.update_of_ne hjv] at huv
                exact absurd (hd'_inj huv).symm hjv
          · rcases fin_eq_or_succAbove i₀ v with rfl | ⟨jv, rfl⟩
            · simp only [d, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at huv
              by_cases hju : ju = j₁
              · subst hju; simp only [Function.update_self] at huv
                exact absurd huv (ne_of_lt (hd'_gt ju))
              · simp only [Function.update_of_ne hju] at huv
                exact absurd (hd'_inj huv) hju
            · simp only [d, Fin.insertNth_apply_succAbove] at huv
              by_cases hju : ju = j₁ <;> by_cases hjv : jv = j₁
              · rw [hju, hjv]
              · subst hju; simp only [Function.update_self, Function.update_of_ne hjv] at huv
                exact absurd huv (ne_of_lt (hd'_gt jv))
              · subst hjv; simp only [Function.update_self, Function.update_of_ne hju] at huv
                exact absurd huv.symm (ne_of_lt (hd'_gt ju))
              · simp only [Function.update_of_ne hju, Function.update_of_ne hjv] at huv
                rw [hd'_inj huv]
        · intro u
          rcases fin_eq_or_succAbove i₀ u with rfl | ⟨j, rfl⟩
          · simp only [d, Fin.insertNth_apply_same]
            have hp := hd'_prop j₁
            refine ⟨hp.1, ⟨mn, hmn_in, le_of_lt (lt_of_le_of_lt hmn_le_e₀ (hd'_gt j₁))⟩, ?_⟩
            rcases hp.2.2 with ⟨b, hb, heb⟩
            dsimp only [R'] at hb; rw [if_pos rfl] at hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with hbx₀ | hbx₁
            · exact ⟨x₀, hx₀_in, hbx₀ ▸ heb⟩
            · exact ⟨x₀, hx₀_in, le_trans (hbx₁ ▸ heb) (by omega)⟩
          · simp only [d, Fin.insertNth_apply_succAbove]
            by_cases hj : j = j₁
            · subst hj; simp only [Function.update_self]
              exact ⟨he₀_even, ⟨e₀, he₀_in_j₁, le_rfl⟩, ⟨x₁, hx₁_in, le_of_lt hx₁_gt⟩⟩
            · simp only [Function.update_of_ne hj]
              have hp := hd'_prop j
              refine ⟨hp.1, ?_, ?_⟩
              · rcases hp.2.1 with ⟨a, ha, hae⟩
                dsimp only [R'] at ha; rw [if_neg hj] at ha
                exact ⟨a, ha, hae⟩
              · rcases hp.2.2 with ⟨b, hb, heb⟩
                dsimp only [R'] at hb; rw [if_neg hj] at hb
                exact ⟨b, hb, heb⟩
    · -- Case 1: no `j` has `e₀ ∈ R (i₀.succAbove j)`. Then EVERY `x ∈ R (i₀.succAbove j)` is `> e₀`!
      push Not at hex
      have hall_gt : ∀ j : Fin m, ∀ x ∈ R (i₀.succAbove j), e₀ < x := by
        intro j x hx
        have hge := hmn_le (i₀.succAbove j) x hx
        have hne1 : x ≠ mn := fun heq =>
          Finset.disjoint_left.1 (hdisj i₀ (i₀.succAbove j) (Fin.succAbove_ne i₀ j).symm)
            hmn_in (heq ▸ hx)
        have hne2 : x ≠ e₀ := fun heq => hex j (heq ▸ hx)
        dsimp only [e₀] at hne2 ⊢; split_ifs at hne2 ⊢ <;> omega
      obtain ⟨d', hd'_inj, hd'_prop⟩ :=
        ih (fun j => R (i₀.succAbove j))
          (fun j => hcard _)
          (fun j₁ j₂ hne => hdisj _ _ (fun h => hne (Fin.succAbove_right_injective h)))
          (fun j x hx => hpos _ x hx)
      have hd'_gt : ∀ j, e₀ < d' j := fun j => by
        rcases (hd'_prop j).2.1 with ⟨a, ha, hae⟩
        exact lt_of_lt_of_le (hall_gt j a ha) hae
      let d : Fin (m + 1) → ℕ := Fin.insertNth i₀ e₀ d'
      refine ⟨d, ?_, ?_⟩
      · intro u v huv
        rcases fin_eq_or_succAbove i₀ u with rfl | ⟨ju, rfl⟩
        · rcases fin_eq_or_succAbove i₀ v with rfl | ⟨jv, rfl⟩
          · rfl
          · simp only [d, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at huv
            exact absurd huv (ne_of_lt (hd'_gt jv))
        · rcases fin_eq_or_succAbove i₀ v with rfl | ⟨jv, rfl⟩
          · simp only [d, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at huv
            exact absurd huv.symm (ne_of_lt (hd'_gt ju))
          · simp only [d, Fin.insertNth_apply_succAbove] at huv
            rw [hd'_inj huv]
      · intro u
        rcases fin_eq_or_succAbove i₀ u with rfl | ⟨j, rfl⟩
        · simp only [d, Fin.insertNth_apply_same]
          exact ⟨he₀_even, ⟨mn, hmn_in, hmn_le_e₀⟩, hother⟩
        · simp only [d, Fin.insertNth_apply_succAbove]
          exact hd'_prop j

/-- **Theorem 4 (Static-Game Barrier for All `k ≥ 2`):**
For every `k ≥ 2` and any `m` pairwise disjoint `k`-element sets `R_0, ..., R_{m-1} ⊆ ℕ`
(with positive elements; note shifting by `+2` handles `0 ∈ R_i` as well), there exist
distinct even numbers `d_i ∈ [min R_i, max R_i]`. -/
theorem static_game_all_k {k m : ℕ} (hk : 2 ≤ k) (R : Fin m → Finset ℕ)
    (hcard : ∀ i, (R i).card = k)
    (hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j)) :
    ∃ d : Fin m → ℕ, Function.Injective d ∧
      ∀ i, Even (d i) ∧ (∃ a ∈ R i, a ≤ d i) ∧ (∃ b ∈ R i, d i ≤ b) := by
  -- Shift every element by `+ 2` so all elements are `≥ 2 ≥ 1`, pick a 2-element subset of each
  -- shifted set, apply `static_game_k2`, and shift back by `- 2`!
  have hsub2 : ∀ i : Fin m, ∃ S : Finset ℕ, S ⊆ (R i).image (· + 2) ∧ S.card = 2 := by
    intro i
    apply Finset.exists_subset_card_eq
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), hcard i]
    exact hk
  let S : Fin m → Finset ℕ := fun i => Classical.choose (hsub2 i)
  have hS_sub : ∀ i, S i ⊆ (R i).image (· + 2) := fun i => (Classical.choose_spec (hsub2 i)).1
  have hS_card : ∀ i, (S i).card = 2 := fun i => (Classical.choose_spec (hsub2 i)).2
  have hS_disj : ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    refine Disjoint.mono (hS_sub i) (hS_sub j) ?_
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rcases Finset.mem_image.1 hxi with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 hxj with ⟨b, hb, hab⟩
    have : a = b := by omega
    subst this
    exact Finset.disjoint_left.1 (hdisj i j hij) ha hb
  have hS_ge2 : ∀ i, ∀ x ∈ S i, 2 ≤ x := by
    intro i x hx
    rcases Finset.mem_image.1 (hS_sub i hx) with ⟨a, _, rfl⟩
    omega
  obtain ⟨d', hd'_inj, hd'_prop⟩ :=
    static_game_k2 m S hS_card hS_disj (fun i x hx => by have := hS_ge2 i x hx; omega)
  have hd'_ge2 : ∀ i, 2 ≤ d' i := fun i => by
    rcases (hd'_prop i).2.1 with ⟨a, ha, hae⟩
    exact le_trans (hS_ge2 i a ha) hae
  refine ⟨fun i => d' i - 2, ?_, ?_⟩
  · intro i j hij
    dsimp only at hij
    have h1 := hd'_ge2 i; have h2 := hd'_ge2 j
    exact hd'_inj (by omega)
  · intro i
    rcases hd'_prop i with ⟨⟨q, hq⟩, ⟨a, ha, hae⟩, ⟨b, hb, heb⟩⟩
    rcases Finset.mem_image.1 (hS_sub i ha) with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.1 (hS_sub i hb) with ⟨b', hb', rfl⟩
    have hge := hd'_ge2 i
    refine ⟨⟨q - 1, by dsimp only; omega⟩, ⟨a', ha', by dsimp only; omega⟩,
            ⟨b', hb', by dsimp only; omega⟩⟩

end ARXM30015
