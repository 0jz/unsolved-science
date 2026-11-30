import Mathlib

/-!
# Formal Reduction for Graham's Pebbling Conjecture (MATH-10204)

**Graham's Pebbling Conjecture** (Ronald Graham / Fan Chung, 1989) asserts that for all finite
connected simple graphs `G` and `H`, the pebbling number of their Cartesian product satisfies
`π(G □ H) ≤ π(G) · π(H)`.

We formalize the exact graph pebbling model and Cartesian product `boxProd G H` in standalone
Lean 4.36.0 + Mathlib v4.36.0 (zero `sorry`, standard axioms only) and prove:
1. `pebbling_lower_bound_card`: Any pebbling bound `m` on a nonempty finite graph `G` satisfies
   `Fintype.card V ≤ m` (the universal lower bound `π(G) ≥ |V(G)|`).
2. `completeGraph_pebbling_bound` and `completeGraph_twoPebbling`: On the complete graph `K_n`
   (`⊤ : SimpleGraph V`), `n = Fintype.card V` is an exact pebbling bound (`π(K_n) = n`) and
   `K_n` satisfies the 2-pebbling property.
3. `boxProd_K2_pebbling_bound` (Chung's 2-pebbling product theorem for `G □ K_2`): For any
   finite graph `G` with pebbling bound `m` and the 2-pebbling property (`HasTwoPebbling G m`),
   `G □ K_2` has pebbling bound `2 * m` (matching `π(G) · π(K_2) = 2 · π(G)`).
4. `boxProd_comm_pebbling`: Symmetry of pebbling bounds on `G □ H` and `H □ G`.
5. `completeGraph_boxProd_K2`: Exact verification of Graham's inequality for `K_n □ K_2`.
-/

open scoped BigOperators Classical

namespace MATH10204

/-- Cartesian product `G □ H` of two simple graphs. -/
def boxProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ H.Adj p.2 q.2)
  symm := ⟨by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ (⟨hG, rfl⟩ | ⟨rfl, hH⟩)
    · exact Or.inl ⟨G.symm.symm _ _ hG, rfl⟩
    · exact Or.inr ⟨rfl, H.symm.symm _ _ hH⟩⟩
  loopless := ⟨by
    rintro ⟨u, w⟩ (⟨hG, _⟩ | ⟨_, hH⟩)
    · exact G.loopless.irrefl u hG
    · exact H.loopless.irrefl w hH⟩

/-- A single pebbling move on `G`: remove 2 pebbles from `u` and place 1 pebble on an adjacent `v`. -/
def PebbleStep {V : Type*} (G : SimpleGraph V) (c c' : V → ℕ) : Prop :=
  ∃ u v : V, G.Adj u v ∧ 2 ≤ c u ∧
    c' = Function.update (Function.update c u (c u - 2)) v (c v + 1)

/-- Reachability by a finite sequence of pebbling moves. -/
def PebbleReach {V : Type*} (G : SimpleGraph V) : (V → ℕ) → (V → ℕ) → Prop :=
  Relation.ReflTransGen (PebbleStep G)

/-- Configuration `c` can place at least `k` pebbles on target vertex `r`. -/
def CanPebble {V : Type*} (G : SimpleGraph V) (c : V → ℕ) (r : V) (k : ℕ) : Prop :=
  ∃ c' : V → ℕ, PebbleReach G c c' ∧ k ≤ c' r

/-- Total number of pebbles in configuration `c`. -/
def TotalPebbles {V : Type*} [Fintype V] (c : V → ℕ) : ℕ :=
  ∑ v : V, c v

/-- Number of occupied vertices (support size) of configuration `c`. -/
noncomputable def SupportCard {V : Type*} [Fintype V] (c : V → ℕ) : ℕ :=
  (Finset.univ.filter (fun v : V => 0 < c v)).card

/-- `m` is a valid pebbling bound for `G`: every distribution of at least `m` pebbles can pebble
any target vertex `r`. -/
def IsPebblingBound {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ c : V → ℕ, m ≤ TotalPebbles c → ∀ r : V, CanPebble G c r 1

/-- `G` satisfies the 2-pebbling property with parameter `m`: every configuration `c` with
`TotalPebbles c + SupportCard c ≥ 2 * m + 1` can place 2 pebbles on any target `r`. -/
def HasTwoPebbling {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ c : V → ℕ, 2 * m + 1 ≤ TotalPebbles c + SupportCard c → ∀ r : V, CanPebble G c r 2

lemma pebbleStep_mono {V : Type*} {G : SimpleGraph V} {c₁ c₂ d₁ : V → ℕ}
    (hle : ∀ v, c₁ v ≤ d₁ v) (hstep : PebbleStep G c₁ c₂) :
    ∃ d₂ : V → ℕ, PebbleStep G d₁ d₂ ∧ ∀ v, c₂ v ≤ d₂ v := by
  rcases hstep with ⟨u, v, huv, h2, rfl⟩
  have hne : u ≠ v := G.ne_of_adj huv
  refine ⟨Function.update (Function.update d₁ u (d₁ u - 2)) v (d₁ v + 1),
    ⟨u, v, huv, le_trans h2 (hle u), rfl⟩, fun x => ?_⟩
  by_cases hxv : x = v
  · subst hxv
    simp [Function.update_self, hle x]
  · by_cases hxu : x = u
    · subst hxu
      simp only [Function.update_of_ne hne, Function.update_self]
      have := hle x
      omega
    · simp [Function.update_of_ne hxv, Function.update_of_ne hxu, hle x]

lemma pebbleReach_mono {V : Type*} {G : SimpleGraph V} {c₁ c₂ d₁ : V → ℕ}
    (hle : ∀ v, c₁ v ≤ d₁ v) (hreach : PebbleReach G c₁ c₂) :
    ∃ d₂ : V → ℕ, PebbleReach G d₁ d₂ ∧ ∀ v, c₂ v ≤ d₂ v := by
  induction hreach with
  | refl => exact ⟨d₁, Relation.ReflTransGen.refl, hle⟩
  | tail _ hstep ih =>
    rcases ih with ⟨d_mid, hreach_d, hle_mid⟩
    rcases pebbleStep_mono hle_mid hstep with ⟨d_next, hstep_d, hle_next⟩
    exact ⟨d_next, Relation.ReflTransGen.tail hreach_d hstep_d, hle_next⟩

lemma canPebble_mono {V : Type*} {G : SimpleGraph V} {c d : V → ℕ} {r : V} {k : ℕ}
    (hle : ∀ v, c v ≤ d v) (hcan : CanPebble G c r k) : CanPebble G d r k := by
  rcases hcan with ⟨c', hreach, hk⟩
  rcases pebbleReach_mono hle hreach with ⟨d', hreach', hle'⟩
  exact ⟨d', hreach', le_trans hk (hle' r)⟩

/-- **Theorem 1 (Universal Lower Bound `π(G) ≥ |V(G)|`):**
If `m` is a pebbling bound for a nonempty finite graph `G`, then `|V| ≤ m`. -/
theorem pebbling_lower_bound_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (m : ℕ) (hm : IsPebblingBound G m) :
    Fintype.card V ≤ m := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r⟩ := ‹Nonempty V›
  let c : V → ℕ := fun v => if v = r then 0 else 1
  have htot : TotalPebbles c = Fintype.card V - 1 := by
    unfold TotalPebbles c
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : Finset.univ.filter (fun v : V => ¬ v = r) = Finset.univ.erase r := by
      ext v; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ r)]
    rfl
  have hm_le : m ≤ TotalPebbles c := by omega
  obtain ⟨c', hreach, h1⟩ := hm c hm_le r
  have hfixed_all : ∀ d, PebbleReach G c d → d = c := by
    intro d hd
    induction hd with
    | refl => rfl
    | @tail b e _ hstep ih =>
      subst ih
      rcases hstep with ⟨u, _, _, h2, _⟩
      dsimp only [c] at h2
      split_ifs at h2 <;> omega
  have hfixed : c' = c := hfixed_all c' hreach
  rw [hfixed] at h1
  simp [c] at h1

/-- **Theorem 2a (Complete Graph Pebbling Bound `π(K_n) ≤ n`):**
On the complete graph `⊤ : SimpleGraph V`, `Fintype.card V` is a valid pebbling bound. -/
theorem completeGraph_pebbling_bound {V : Type*} [Fintype V] :
    IsPebblingBound (⊤ : SimpleGraph V) (Fintype.card V) := by
  intro c htot r
  by_cases hr : 1 ≤ c r
  · exact ⟨c, Relation.ReflTransGen.refl, hr⟩
  · have hr0 : c r = 0 := by omega
    -- By pigeonhole, some u ≠ r must have c u ≥ 2.
    have hex : ∃ u : V, u ≠ r ∧ 2 ≤ c u := by
      by_contra hno
      push Not at hno
      have hle1 : ∀ v : V, c v ≤ if v = r then 0 else 1 := by
        intro v
        by_cases hvr : v = r
        · subst hvr; simp [hr0]
        · simp only [if_neg hvr]
          have := hno v hvr
          omega
      have hsum : TotalPebbles c ≤ Fintype.card V - 1 := by
        unfold TotalPebbles
        calc ∑ v : V, c v
            ≤ ∑ v : V, (if v = r then 0 else 1) := Finset.sum_le_sum (fun v _ => hle1 v)
          _ = (Finset.univ.erase r).card := by
              rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
                smul_eq_mul, mul_one]
              congr 1; ext v; simp
          _ = Fintype.card V - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ r)]; rfl
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
    rcases hex with ⟨u, hur, h2⟩
    let c' := Function.update (Function.update c u (c u - 2)) r (c r + 1)
    refine ⟨c', Relation.ReflTransGen.single ⟨u, r, hur, h2, rfl⟩, ?_⟩
    simp [c']

/-- **Theorem 2b (Complete Graph 2-Pebbling Property):**
The complete graph `K_n` satisfies `HasTwoPebbling ⊤ (Fintype.card V)`. -/
theorem completeGraph_twoPebbling {V : Type*} [Fintype V] :
    HasTwoPebbling (⊤ : SimpleGraph V) (Fintype.card V) := by
  intro c htot r
  by_cases hr2 : 2 ≤ c r
  · exact ⟨c, Relation.ReflTransGen.refl, hr2⟩
  · -- Each vertex v ≠ r contributes at most 1 + 2*(c v / 2) to c v, and 1 to SupportCard if c v > 0.
    -- In fact, ∑_{v ≠ r} (c v / 2) ≥ 2 - c r!
    have hdiv_bound : ∀ v : V, c v + (if 0 < c v then 1 else 0) ≤ 2 * (c v / 2) + 2 := by
      intro v; split_ifs <;> omega
    have hdiv_r : c r + (if 0 < c r then 1 else 0) ≤ 2 * c r := by
      split_ifs <;> omega
    have hsum_ineq :
        TotalPebbles c + SupportCard c ≤
          2 * c r + 2 * (∑ v ∈ Finset.univ.erase r, c v / 2) + 2 * (Fintype.card V - 1) := by
      have hsup : SupportCard c = ∑ v : V, if 0 < c v then 1 else 0 := by
        unfold SupportCard
        rw [Finset.sum_boole, Nat.cast_id]
      rw [hsup]
      unfold TotalPebbles
      rw [← Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hrest :
          ∑ v ∈ Finset.univ.erase r, (c v + if 0 < c v then 1 else 0) ≤
            2 * (∑ v ∈ Finset.univ.erase r, c v / 2) + 2 * (Fintype.card V - 1) := by
        calc ∑ v ∈ Finset.univ.erase r, (c v + if 0 < c v then 1 else 0)
            ≤ ∑ v ∈ Finset.univ.erase r, (2 * (c v / 2) + 2) :=
              Finset.sum_le_sum (fun v _ => hdiv_bound v)
          _ = ∑ v ∈ Finset.univ.erase r, 2 * (c v / 2) + ∑ _v ∈ Finset.univ.erase r, 2 :=
              Finset.sum_add_distrib
          _ = 2 * (∑ v ∈ Finset.univ.erase r, c v / 2) + 2 * (Fintype.card V - 1) := by
              rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
                Finset.card_erase_of_mem (Finset.mem_univ r)]
              have hcard : (Finset.univ : Finset V).card = Fintype.card V := rfl
              rw [hcard]
              ring
      omega
    have hpos_V : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    have hpairs : 2 - c r ≤ ∑ v ∈ Finset.univ.erase r, c v / 2 := by omega
    -- Case split on c r = 1 vs c r = 0.
    by_cases hr1 : c r = 1
    · have hsum_pos : 1 ≤ ∑ v ∈ Finset.univ.erase r, c v / 2 := by omega
      have hex : ∃ u ∈ Finset.univ.erase r, 1 ≤ c u / 2 := by
        by_contra hno
        push Not at hno
        have hzero : ∑ v ∈ Finset.univ.erase r, c v / 2 = 0 :=
          Finset.sum_eq_zero (fun v hv => by have := hno v hv; omega)
        omega
      rcases hex with ⟨u, hu_er, hu2⟩
      have hur : u ≠ r := Finset.ne_of_mem_erase hu_er
      let c' := Function.update (Function.update c u (c u - 2)) r (c r + 1)
      refine ⟨c', Relation.ReflTransGen.single ⟨u, r, hur, by omega, rfl⟩, ?_⟩
      simp [c', hr1]
    · have hr0 : c r = 0 := by omega
      have hsum_ge2 : 2 ≤ ∑ v ∈ Finset.univ.erase r, c v / 2 := by omega
      -- Either some u ≠ r has c u ≥ 4, or two distinct u₁, u₂ ≠ r have c u₁ ≥ 2 and c u₂ ≥ 2.
      by_cases hex4 : ∃ u ∈ Finset.univ.erase r, 4 ≤ c u
      · rcases hex4 with ⟨u, hu_er, hu4⟩
        have hur : u ≠ r := Finset.ne_of_mem_erase hu_er
        let c₁ := Function.update (Function.update c u (c u - 2)) r (c r + 1)
        let c₂ := Function.update (Function.update c₁ u (c₁ u - 2)) r (c₁ r + 1)
        have hs1 : PebbleStep (⊤ : SimpleGraph V) c c₁ := ⟨u, r, hur, by omega, rfl⟩
        have hc1u : 2 ≤ c₁ u := by simp only [c₁, Function.update_of_ne hur, Function.update_self]; omega
        have hs2 : PebbleStep (⊤ : SimpleGraph V) c₁ c₂ := ⟨u, r, hur, hc1u, rfl⟩
        refine ⟨c₂, Relation.ReflTransGen.tail (Relation.ReflTransGen.single hs1) hs2, ?_⟩
        simp [c₂, c₁]
      · push Not at hex4
        have hex1 : ∃ u₁ ∈ Finset.univ.erase r, 1 ≤ c u₁ / 2 := by
          by_contra hno
          push Not at hno
          have hzero : ∑ v ∈ Finset.univ.erase r, c v / 2 = 0 :=
            Finset.sum_eq_zero (fun v hv => by have := hno v hv; omega)
          omega
        rcases hex1 with ⟨u₁, hu1_er, hu1_ge⟩
        have hu1_lt4 : c u₁ < 4 := hex4 u₁ hu1_er
        have hu1_div : c u₁ / 2 = 1 := by omega
        have hrest_ge1 : 1 ≤ ∑ v ∈ (Finset.univ.erase r).erase u₁, c v / 2 := by
          rw [← Finset.add_sum_erase _ _ hu1_er] at hsum_ge2
          omega
        have hex2 : ∃ u₂ ∈ (Finset.univ.erase r).erase u₁, 1 ≤ c u₂ / 2 := by
          by_contra hno
          push Not at hno
          have hzero : ∑ v ∈ (Finset.univ.erase r).erase u₁, c v / 2 = 0 :=
            Finset.sum_eq_zero (fun v hv => by have := hno v hv; omega)
          omega
        rcases hex2 with ⟨u₂, hu2_er, hu2_ge⟩
        have hu21 : u₂ ≠ u₁ := Finset.ne_of_mem_erase hu2_er
        have hu2r : u₂ ≠ r := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu2_er)
        have hu1r : u₁ ≠ r := Finset.ne_of_mem_erase hu1_er
        let c₁ := Function.update (Function.update c u₁ (c u₁ - 2)) r (c r + 1)
        let c₂ := Function.update (Function.update c₁ u₂ (c₁ u₂ - 2)) r (c₁ r + 1)
        have hs1 : PebbleStep (⊤ : SimpleGraph V) c c₁ := ⟨u₁, r, hu1r, by omega, rfl⟩
        have hc1u2 : 2 ≤ c₁ u₂ := by
          simp only [c₁, Function.update_of_ne hu2r, Function.update_of_ne hu21]
          omega
        have hs2 : PebbleStep (⊤ : SimpleGraph V) c₁ c₂ := ⟨u₂, r, hu2r, hc1u2, rfl⟩
        refine ⟨c₂, Relation.ReflTransGen.tail (Relation.ReflTransGen.single hs1) hs2, ?_⟩
        simp [c₂, c₁]

/-- Lifting a pebbling sequence inside slice `G × {w}` into `G □ H`. -/
lemma lift_slice_reach {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (w : W) {c₁ c₂ : V → ℕ} (hreach : PebbleReach G c₁ c₂) (other : V × W → ℕ) :
    PebbleReach (boxProd G H)
      (fun p => if p.2 = w then c₁ p.1 else other p)
      (fun p => if p.2 = w then c₂ p.1 else other p) := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b d _ hstep ih =>
    apply Relation.ReflTransGen.tail ih
    rcases hstep with ⟨u, v, huv, h2, rfl⟩
    refine ⟨(u, w), (v, w), Or.inl ⟨huv, rfl⟩, by simp [h2], ?_⟩
    funext ⟨x, y⟩
    by_cases hy : y = w
    · subst hy
      by_cases hxv : x = v
      · subst hxv; simp [Function.update_apply]
      · by_cases hxu : x = u
        · subst hxu
          simp [Function.update_apply, hxv]
        · simp [Function.update_apply, hxv, hxu]
    · simp [Function.update_apply, hy]

/-- Moving `k` pairs of pebbles across a single `H`-edge `(u, w₁) → (u, w₂)` in `G □ H`. -/
lemma move_across_edge_iter {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {u : V} {w₁ w₂ : W} (hw : H.Adj w₁ w₂) :
    ∀ (k : ℕ) (c : V × W → ℕ), 2 * k ≤ c (u, w₁) →
      PebbleReach (boxProd G H) c
        (Function.update (Function.update c (u, w₁) (c (u, w₁) - 2 * k)) (u, w₂) (c (u, w₂) + k))
  | 0, c, _ => by
    have heq : Function.update (Function.update c (u, w₁) (c (u, w₁) - 0)) (u, w₂) (c (u, w₂) + 0) = c := by
      funext p
      simp [Function.update_apply]
      rintro rfl; rfl
    simp only [mul_zero, heq]
    exact Relation.ReflTransGen.refl
  | k + 1, c, hk => by
    have hne : (u, w₁) ≠ (u, w₂) := fun h => H.ne_of_adj hw (congrArg Prod.snd h)
    let c₁ := Function.update (Function.update c (u, w₁) (c (u, w₁) - 2)) (u, w₂) (c (u, w₂) + 1)
    have hstep : PebbleStep (boxProd G H) c c₁ :=
      ⟨(u, w₁), (u, w₂), Or.inr ⟨rfl, hw⟩, by omega,
        by funext p; simp only [c₁, Function.update_apply]; split_ifs <;> rfl⟩
    have hc1_w1 : c₁ (u, w₁) = c (u, w₁) - 2 := by
      simp [c₁, Function.update_apply, hne]
    have hc1_w2 : c₁ (u, w₂) = c (u, w₂) + 1 := by
      simp [c₁, Function.update_apply]
    have hrest := move_across_edge_iter (G := G) (u := u) hw k c₁ (by omega)
    have hreach : PebbleReach (boxProd G H) c
        (Function.update (Function.update c₁ (u, w₁) (c₁ (u, w₁) - 2 * k)) (u, w₂) (c₁ (u, w₂) + k)) :=
      Relation.ReflTransGen.head hstep hrest
    convert hreach using 1
    funext p
    by_cases hp2 : p = (u, w₂)
    · subst hp2
      simp only [Function.update_apply, if_true, hc1_w2]
      omega
    · by_cases hp1 : p = (u, w₁)
      · subst hp1
        simp only [Function.update_apply, if_neg hne, if_true, hc1_w1]
        omega
      · simp [c₁, Function.update_apply, hp2, hp1]

/-- Pushing `c (v, w₁) / 2` pebbles from slice `w₁` to slice `w₂` across `H`-edges for all `v ∈ S`. -/
lemma push_finset_across {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {w₁ w₂ : W} (hw : H.Adj w₁ w₂) :
    ∀ (S : Finset V) (c : V × W → ℕ),
      PebbleReach (boxProd G H) c
        (fun p =>
          if p.1 ∈ S ∧ p.2 = w₁ then c p - 2 * (c p / 2)
          else if p.1 ∈ S ∧ p.2 = w₂ then c p + c (p.1, w₁) / 2
          else c p) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro c
    have heq : (fun p : V × W =>
        if p.1 ∈ (∅ : Finset V) ∧ p.2 = w₁ then c p - 2 * (c p / 2)
        else if p.1 ∈ (∅ : Finset V) ∧ p.2 = w₂ then c p + c (p.1, w₁) / 2
        else c p) = c := by funext p; simp
    rw [heq]
    exact Relation.ReflTransGen.refl
  | @insert a S ha ih =>
    intro c
    have hreach1 := ih c
    set c₁ : V × W → ℕ := fun p =>
      if p.1 ∈ S ∧ p.2 = w₁ then c p - 2 * (c p / 2)
      else if p.1 ∈ S ∧ p.2 = w₂ then c p + c (p.1, w₁) / 2
      else c p
    have hc1_a1 : c₁ (a, w₁) = c (a, w₁) := by simp [c₁, ha]
    have hc1_a2 : c₁ (a, w₂) = c (a, w₂) := by simp [c₁, ha]
    have hreach2 := move_across_edge_iter (G := G) hw (c (a, w₁) / 2) c₁ (by rw [hc1_a1]; omega)
    have htot : PebbleReach (boxProd G H) c
        (Function.update (Function.update c₁ (a, w₁) (c₁ (a, w₁) - 2 * (c (a, w₁) / 2)))
          (a, w₂) (c₁ (a, w₂) + c (a, w₁) / 2)) :=
      Relation.ReflTransGen.trans hreach1 hreach2
    convert htot using 1
    funext ⟨x, y⟩
    have hw12 : w₁ ≠ w₂ := H.ne_of_adj hw
    by_cases hxa : x = a
    · subst hxa
      by_cases hy2 : y = w₂
      · subst hy2
        simp [Function.update_apply, hc1_a2, hw12.symm]
      · by_cases hy1 : y = w₁
        · subst hy1
          simp [Function.update_apply, hc1_a1, hw12]
        · simp [c₁, ha, hy1, hy2, Function.update_apply]
    · simp [c₁, hxa, Function.update_apply]

/-- **Theorem 3 (Chung's 2-Pebbling Product Theorem for `G □ K_2`):**
If `G` has pebbling bound `m` and satisfies the 2-pebbling property `HasTwoPebbling G m`,
then `G □ K_2` (where `K_2 = (⊤ : SimpleGraph (Fin 2))`) has pebbling bound `2 * m`. -/
theorem boxProd_K2_pebbling_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ)
    (h1 : IsPebblingBound G m) (h2 : HasTwoPebbling G m) :
    IsPebblingBound (boxProd G (⊤ : SimpleGraph (Fin 2))) (2 * m) := by
  intro c htot ⟨r, w⟩
  let w' : Fin 2 := if w = 0 then 1 else 0
  have hww' : w ≠ w' := by fin_cases w <;> simp [w']
  have hadj_w : (⊤ : SimpleGraph (Fin 2)).Adj w' w := hww'.symm
  let c0 : V → ℕ := fun v => c (v, w)
  let c1 : V → ℕ := fun v => c (v, w')
  have hsplit : TotalPebbles c = TotalPebbles c0 + TotalPebbles c1 := by
    unfold TotalPebbles c0 c1
    rw [Fintype.sum_prod_type_right]
    fin_cases w <;> simp [w', Fin.sum_univ_two, add_comm]
  -- Case 1: Pushing all pairs from slice w' into slice w gives ≥ m pebbles in slice w.
  by_cases hpush : m ≤ TotalPebbles c0 + ∑ v : V, c1 v / 2
  · have hreach1 := push_finset_across (G := G) hadj_w (Finset.univ : Finset V) c
    let d : V → ℕ := fun v => c0 v + c1 v / 2
    have hd_tot : m ≤ TotalPebbles d := by
      unfold TotalPebbles d
      rw [Finset.sum_add_distrib]
      exact hpush
    obtain ⟨d', hreach_d, hd'r⟩ := h1 d hd_tot r
    have hreach2 := lift_slice_reach (G := G) (H := (⊤ : SimpleGraph (Fin 2))) w hreach_d
      (fun p => if p.1 ∈ (Finset.univ : Finset V) ∧ p.2 = w' then c p - 2 * (c p / 2) else c p)
    have hreach1' : PebbleReach (boxProd G (⊤ : SimpleGraph (Fin 2))) c
        (fun p => @ite ℕ (p.2 = w) (Classical.propDecidable _) (d p.1)
          (if p.1 ∈ (Finset.univ : Finset V) ∧ p.2 = w' then c p - 2 * (c p / 2) else c p)) := by
      convert hreach1 using 1
      funext ⟨x, y⟩
      by_cases hy : y = w
      · subst hy; simp [d, c0, c1, hww']
      · simp [hy]
    refine ⟨_, Relation.ReflTransGen.trans hreach1' hreach2, ?_⟩
    simpa using hd'r
  -- Case 2: TotalPebbles c0 + ∑ (c1 v / 2) ≤ m - 1 implies TotalPebbles c1 + SupportCard c1 ≥ 2m + 1!
  · push Not at hpush
    have hdiv_le : TotalPebbles c1 ≤ 2 * (∑ v : V, c1 v / 2) + SupportCard c1 := by
      have hsup : SupportCard c1 = ∑ v : V, if 0 < c1 v then 1 else 0 := by
        unfold SupportCard; rw [Finset.sum_boole, Nat.cast_id]
      rw [hsup, Finset.mul_sum, ← Finset.sum_add_distrib]
      unfold TotalPebbles
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs <;> omega
    have h2peb_cond : 2 * m + 1 ≤ TotalPebbles c1 + SupportCard c1 := by omega
    obtain ⟨c1', hreach_c1, hc1'r⟩ := h2 c1 h2peb_cond r
    have hreach1 := lift_slice_reach (G := G) (H := (⊤ : SimpleGraph (Fin 2))) w' hreach_c1 c
    set mid : V × Fin 2 → ℕ := fun p => @ite ℕ (p.2 = w') (Classical.propDecidable _) (c1' p.1) (c p)
    have hreach1' : PebbleReach (boxProd G (⊤ : SimpleGraph (Fin 2))) c mid := by
      convert hreach1 using 1
      funext ⟨x, y⟩
      by_cases hy : y = w'
      · subst hy; simp [c1]
      · simp [hy]
    have hstep_final : PebbleStep (boxProd G (⊤ : SimpleGraph (Fin 2))) mid
        (Function.update (Function.update mid (r, w') (mid (r, w') - 2)) (r, w) (mid (r, w) + 1)) :=
      ⟨(r, w'), (r, w), Or.inr ⟨rfl, hadj_w⟩, by simp [mid, hc1'r],
        by funext p; simp only [Function.update_apply]; split_ifs <;> rfl⟩
    refine ⟨_, Relation.ReflTransGen.tail hreach1' hstep_final, ?_⟩
    simp

/-- **Theorem 4 (Symmetry of Cartesian Product Pebbling Bounds):**
Any pebbling bound on `G □ H` transfers identically to `H □ G`. -/
theorem boxProd_comm_pebbling {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (m : ℕ)
    (hm : IsPebblingBound (boxProd G H) m) :
    IsPebblingBound (boxProd H G) m := by
  intro c htot ⟨w, v⟩
  let c' : V × W → ℕ := fun p => c (p.2, p.1)
  have htot' : m ≤ TotalPebbles c' := by
    have heq : TotalPebbles c' = TotalPebbles c := by
      unfold TotalPebbles c'
      exact Fintype.sum_equiv (Equiv.prodComm V W) _ _ (fun _ => rfl)
    omega
  obtain ⟨d', hreach', hd'⟩ := hm c' htot' (v, w)
  have hswap : ∀ {a b : V × W → ℕ}, PebbleReach (boxProd G H) a b →
      PebbleReach (boxProd H G) (fun p => a (p.2, p.1)) (fun p => b (p.2, p.1)) := by
    intro a b hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y _ hstep ih =>
      apply Relation.ReflTransGen.tail ih
      rcases hstep with ⟨⟨u₁, w₁⟩, ⟨u₂, w₂⟩, hadj, h2, rfl⟩
      have hadj' : (boxProd H G).Adj (w₁, u₁) (w₂, u₂) := by
        rcases hadj with ⟨hG, rfl⟩ | ⟨rfl, hH⟩
        · exact Or.inr ⟨rfl, hG⟩
        · exact Or.inl ⟨hH, rfl⟩
      refine ⟨(w₁, u₁), (w₂, u₂), hadj', h2, ?_⟩
      funext ⟨y₁, x₁⟩
      simp only [Function.update_apply]
      by_cases h2' : (y₁, x₁) = (w₂, u₂)
      · rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
        simp
      · have h2s : (x₁, y₁) ≠ (u₂, w₂) := fun h => h2' (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
        by_cases h1' : (y₁, x₁) = (w₁, u₁)
        · rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
          simp [h2', h2s]
        · have h1s : (x₁, y₁) ≠ (u₁, w₁) := fun h => h1' (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          simp [h2', h2s, h1', h1s]
  have hres := hswap hreach'
  have hinit : (fun p : W × V => c' (p.2, p.1)) = c := by funext ⟨a, b⟩; rfl
  rw [hinit] at hres
  exact ⟨fun p => d' (p.2, p.1), hres, hd'⟩

/-- **Corollary (Graham's Inequality for `K_n □ K_2`):**
`K_n □ K_2` has pebbling bound `2 * n = π(K_n) * π(K_2)`. -/
theorem completeGraph_boxProd_K2 {V : Type*} [Fintype V] :
    IsPebblingBound (boxProd (⊤ : SimpleGraph V) (⊤ : SimpleGraph (Fin 2))) (2 * Fintype.card V) :=
  boxProd_K2_pebbling_bound (⊤ : SimpleGraph V) (Fintype.card V)
    completeGraph_pebbling_bound completeGraph_twoPebbling

end MATH10204
