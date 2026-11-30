import Mathlib

/-!
# Formal Reduction for Conway's 99-Graph Problem (MATH-10230)

**Conway's 99-Graph Problem** asks whether there exists a strongly regular graph with parameters
`srg(99, 14, 1, 2)` — a simple undirected graph on `99` vertices in which every edge lies in a
unique triangle (`λ = 1`) and every non-edge is the diagonal of a unique 4-cycle (`μ = 2`).

We formalize strongly regular graphs and prove five exact structural theorems in standalone
Lean 4.36.0 + Mathlib v4.36.0 (zero `sorry`, standard axioms only):
1. `srg_basic_identity` & `srg_1_2_params`: For any `srg(n, k, λ, μ)`, `k * (k - λ - 1) = μ * (n - k - 1)`.
   When `λ = 1, μ = 2`, `2 * n = k ^ 2 + 2` and `Even k`; at `n = 99`, this uniquely forces `k = 14`.
2. `srg_adjMatrix_sq_eq`: For any `srg(n, k, 1, 2)`, its `{0, 1}` adjacency matrix `A` over `ℤ`
   satisfies `A ^ 2 + A - (k - 2) • 1 = 2 • J` (for Conway 99: `A ^ 2 + A - 12 • 1 = 2 • J`).
3. `conway99_neighborhood_matching`: For every vertex `v` in an `srg(99, 14, 1, 2)`, the induced
   neighborhood `N(v)` has size `14` and is `1`-regular (`7` disjoint edges = `7K_2`).
4. `conway99_outer_bijection`: For every vertex `v`, the `84` non-neighbors `w ∉ {v} ∪ N(v)` map
   **bijectively** via `w ↦ N(v) ∩ N(w)` onto the `84 = C(14, 2) - 7` non-adjacent 2-element
   subsets of `N(v)`. Thus any Conway 99-graph is uniquely decomposed as `{v} ⊔ 7K_2 ⊔ NonEdges(7K_2)`.
5. `srg_3_2_1_2_exists` & `srg_9_4_1_2_exists`: Explicit kernel-verified realizations of the two
   smaller feasible `srg(n, k, 1, 2)` orders: `K_3` (`srg(3, 2, 1, 2)`) and the Rook's graph
   `K_3 □ K_3` (`srg(9, 4, 1, 2)`).
-/

open scoped BigOperators Classical

namespace MATH10230

/-- Neighborhood of `v` in `G` as a `Finset`. -/
noncomputable def nbrs {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.Adj v u)

/-- Common neighborhood of `u` and `v` in `G`. -/
noncomputable def commonNbrs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) : Finset V :=
  nbrs G u ∩ nbrs G v

/-- A finite simple graph `G` on `V` is strongly regular with parameters `(n, k, lam, mu)`. -/
structure IsSRG {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n k lam mu : ℕ) : Prop where
  card_eq : Fintype.card V = n
  regular : ∀ v : V, (nbrs G v).card = k
  adj_common : ∀ u v : V, G.Adj u v → (commonNbrs G u v).card = lam
  nonadj_common : ∀ u v : V, u ≠ v → ¬ G.Adj u v → (commonNbrs G u v).card = mu

/-- Conway's 99-graph existence problem (`MATH-10230`). -/
def Conway99Exists : Prop :=
  ∃ G : SimpleGraph (Fin 99), IsSRG G 99 14 1 2

/-- **Theorem 1a (Fundamental SRG Counting Identity):**
In any `srg(n, k, lam, mu)` with `n ≥ 1`, `k * (k - lam - 1) = mu * (n - k - 1)`. -/
theorem srg_basic_identity {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {n k lam mu : ℕ} (h : IsSRG G n k lam mu) :
    k * (k - lam - 1) = mu * (n - k - 1) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let N := nbrs G v
  let M := (Finset.univ.erase v) \ N
  have hN_card : N.card = k := h.regular v
  have hv_not_N : v ∉ N := fun hv => G.loopless.irrefl v (Finset.mem_filter.mp hv).2
  have hN_sub_er : N ⊆ Finset.univ.erase v := fun u hu =>
    Finset.mem_erase.mpr ⟨fun hEq => hv_not_N (hEq ▸ hu), Finset.mem_univ u⟩
  have hM_card : M.card = n - k - 1 := by
    have h1 : M.card = (Finset.univ.erase v).card - N.card :=
      Finset.card_sdiff_of_subset hN_sub_er
    have h2 : (Finset.univ.erase v).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, h.card_eq]
    rw [h1, h2, hN_card]
    omega
  -- Double-count ordered edges (u, w) with u ∈ N, w ∈ M, G.Adj u w via Finset.sum_product.
  let E : Finset (V × V) := (N ×ˢ M).filter (fun p => G.Adj p.1 p.2)
  have hfromN : E.card = k * (k - lam - 1) := by
    have hfiber : ∀ u ∈ N, (M.filter (fun w => G.Adj u w)).card = k - lam - 1 := by
      intro u hu
      have huv : G.Adj v u := (Finset.mem_filter.mp hu).2
      have hvu : G.Adj u v := G.symm.symm _ _ huv
      have hNu : (nbrs G u).card = k := h.regular u
      have hcomm : (nbrs G u ∩ N).card = lam := by
        have := h.adj_common v u huv
        unfold commonNbrs at this
        rwa [Finset.inter_comm] at this
      have hv_in_Nu : v ∈ nbrs G u := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvu⟩
      have hsplit : M.filter (fun w => G.Adj u w) = ((nbrs G u).erase v) \ (nbrs G u ∩ N) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_inter,
          M, nbrs, Finset.mem_univ, true_and]
        tauto
      have hsub_inter : nbrs G u ∩ N ⊆ (nbrs G u).erase v := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwu, hwN⟩
        exact Finset.mem_erase.mpr ⟨fun hEq => hv_not_N (hEq ▸ hwN), hwu⟩
      rw [hsplit, Finset.card_sdiff_of_subset hsub_inter,
        Finset.card_erase_of_mem hv_in_Nu, hNu, hcomm]
      omega
    have hE_eq : E.card = ∑ u ∈ N, (M.filter (fun w => G.Adj u w)).card := by
      rw [show E = (N ×ˢ M).filter (fun p => G.Adj p.1 p.2) from rfl,
        Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_filter]
    rw [hE_eq, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hN_card]
  have hfromM : E.card = mu * (n - k - 1) := by
    have hfiber : ∀ w ∈ M, (N.filter (fun u => G.Adj u w)).card = mu := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hw_er, hw_notN⟩
      have hvw : v ≠ w := (Finset.ne_of_mem_erase hw_er).symm
      have hnadj : ¬ G.Adj v w := fun hadj =>
        hw_notN (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩)
      have hcomm := h.nonadj_common v w hvw hnadj
      have heq : N.filter (fun u => G.Adj u w) = commonNbrs G v w := by
        ext u
        simp only [Finset.mem_filter, commonNbrs, Finset.mem_inter, N, nbrs,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, G.symm.symm _ _ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, G.symm.symm _ _ h2⟩⟩
      rw [heq, hcomm]
    have hE_eq : E.card = ∑ w ∈ M, (N.filter (fun u => G.Adj u w)).card := by
      rw [show E = (N ×ˢ M).filter (fun p => G.Adj p.1 p.2) from rfl,
        Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.card_filter]
    rw [hE_eq, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hM_card, mul_comm]
  omega

/-- **Theorem 1b (Parameter Characterization for `srg(n, k, 1, 2)` and Uniqueness of `k = 14` at `n = 99`):**
Any `srg(n, k, 1, 2)` with `k ≥ 2` satisfies `2 * n = k ^ 2 + 2` and `Even k`.
In particular, if `n = 99` and `k ≥ 2`, then `k = 14`. -/
theorem srg_1_2_params {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {n k : ℕ} (h : IsSRG G n k 1 2) (hk : 2 ≤ k) :
    2 * n = k ^ 2 + 2 ∧ Even k ∧ (n = 99 → k = 14) := by
  have hid := srg_basic_identity h
  have hle_n : k + 1 ≤ n := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hv_not : v ∉ nbrs G v := fun hv => G.loopless.irrefl v (Finset.mem_filter.mp hv).2
    have hcard : (insert v (nbrs G v)).card ≤ n := by
      rw [← h.card_eq]
      exact Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hv_not, h.regular v] at hcard
    omega
  have hsq : 2 * n = k ^ 2 + 2 := by
    have h1 : k * (k - 2) = 2 * (n - (k + 1)) := by
      rw [Nat.sub_sub, Nat.sub_sub] at hid
      exact hid
    zify [hk, hle_n] at h1 ⊢
    nlinarith
  have heven : Even k := by
    have h2 : 2 ∣ k ^ 2 := ⟨n - 1, by omega⟩
    have h2k : 2 ∣ k := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    exact even_iff_two_dvd.mpr h2k
  refine ⟨hsq, heven, fun hn => ?_⟩
  subst hn
  nlinarith

/-- **Theorem 2 (Exact Adjacency Matrix Equation `A² + A - (k - 2)I = 2J`):**
For any `srg(n, k, 1, 2)`, its `{0, 1}` adjacency matrix `A : Matrix V V ℤ` satisfies
`A * A + A - (k - 2 : ℤ) • 1 = 2 • J` (where `J` is the all-ones matrix). -/
theorem srg_adjMatrix_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n k : ℕ} (h : IsSRG G n k 1 2) :
    let A : Matrix V V ℤ := G.adjMatrix ℤ
    let J : Matrix V V ℤ := Matrix.of (fun _ _ => (1 : ℤ))
    A * A + A - ((k : ℤ) - 2) • (1 : Matrix V V ℤ) = (2 : ℤ) • J := by
  intro A J
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_one, A, J, SimpleGraph.adjMatrix_apply]
  have hmul : ∑ w : V, (if G.Adj u w then (1 : ℤ) else 0) * (if G.Adj w v then (1 : ℤ) else 0) =
      ((commonNbrs G u v).card : ℤ) := by
    have hterm : ∀ w : V,
        (if G.Adj u w then (1 : ℤ) else 0) * (if G.Adj w v then (1 : ℤ) else 0) =
        if w ∈ commonNbrs G u v then 1 else 0 := by
      intro w
      by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj w v
      · have h2' : G.Adj v w := G.symm.symm _ _ h2
        simp [h1, h2, commonNbrs, nbrs, h2']
      · have h2' : ¬ G.Adj v w := fun h => h2 (G.symm.symm _ _ h)
        simp [h1, h2, commonNbrs, nbrs, h2']
      · simp [h1, h2, commonNbrs, nbrs]
      · simp [h1, h2, commonNbrs, nbrs]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    simp
  rw [hmul]
  by_cases huv : u = v
  · subst huv
    have hself : commonNbrs G u u = nbrs G u := by unfold commonNbrs; simp
    have hnadj : ¬ G.Adj u u := G.loopless.irrefl u
    rw [hself, h.regular u, if_neg hnadj, if_pos rfl]
    ring
  · rw [if_neg huv]
    by_cases hadj : G.Adj u v
    · rw [h.adj_common u v hadj, if_pos hadj]
      norm_num
    · rw [h.nonadj_common u v huv hadj, if_neg hadj]
      norm_num

/-- **Theorem 3 (1-Regular Neighborhood `7K_2`):**
For every vertex `v` in an `srg(99, 14, 1, 2)`, every neighbor `u ∈ N(v)` has a unique neighbor
inside `N(v)`. -/
theorem conway99_neighborhood_matching {G : SimpleGraph (Fin 99)} (h : IsSRG G 99 14 1 2)
    (v : Fin 99) :
    (nbrs G v).card = 14 ∧ ∀ u ∈ nbrs G v, (nbrs G v ∩ nbrs G u).card = 1 := by
  refine ⟨h.regular v, fun u hu => ?_⟩
  simpa [commonNbrs] using h.adj_common v u (Finset.mem_filter.mp hu).2

/-- **Theorem 4 (The 84-Outer-Vertex Bijection onto Non-Edges of `N(v) ≅ 7K_2`):**
For every vertex `v` in a Conway 99-graph `srg(99, 14, 1, 2)`, the `84` outer vertices
`M(v) = (univ \ {v}) \ N(v)` map **bijectively** via `w ↦ N(v) ∩ N(w)` onto the `84`
non-adjacent 2-element subsets of `N(v)`. -/
theorem conway99_outer_bijection {G : SimpleGraph (Fin 99)} (h : IsSRG G 99 14 1 2)
    (v : Fin 99) :
    let N := nbrs G v
    let M := (Finset.univ.erase v) \ N
    let NonEdgePairs := (N.powersetCard 2).filter (fun S => ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    M.card = 84 ∧
      NonEdgePairs.card = 84 ∧
      Set.BijOn (fun w => N ∩ nbrs G w) (M : Set (Fin 99)) (NonEdgePairs : Set (Finset (Fin 99))) := by
  intro N M NonEdgePairs
  have hN_card : N.card = 14 := h.regular v
  have hv_not_N : v ∉ N := fun hv => G.loopless.irrefl v (Finset.mem_filter.mp hv).2
  have hN_sub_er : N ⊆ Finset.univ.erase v := fun u hu =>
    Finset.mem_erase.mpr ⟨fun hEq => hv_not_N (hEq ▸ hu), Finset.mem_univ u⟩
  have hM_card : M.card = 84 := by
    rw [Finset.card_sdiff_of_subset hN_sub_er, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, h.card_eq, hN_card]
  -- Map w ↦ N ∩ nbrs G w lands in NonEdgePairs.
  have hmaps : Set.MapsTo (fun w => N ∩ nbrs G w) (M : Set (Fin 99))
      (NonEdgePairs : Set (Finset (Fin 99))) := by
    intro w hw
    simp only [Finset.mem_coe] at hw ⊢
    rcases Finset.mem_sdiff.mp hw with ⟨hw_er, hw_notN⟩
    have hvw : v ≠ w := (Finset.ne_of_mem_erase hw_er).symm
    have hnadj : ¬ G.Adj v w := fun ha =>
      hw_notN (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ha⟩)
    have hcard2 : (N ∩ nbrs G w).card = 2 := by
      simpa [commonNbrs, N] using h.nonadj_common v w hvw hnadj
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hcard2⟩, ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_inter.mp ha with ⟨haN, haw⟩
    rcases Finset.mem_inter.mp hb with ⟨hbN, hbw⟩
    have hv_comm : v ∈ commonNbrs G a b := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, G.symm.symm _ _ (Finset.mem_filter.mp haN).2⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ v, G.symm.symm _ _ (Finset.mem_filter.mp hbN).2⟩⟩
    have hw_comm : w ∈ commonNbrs G a b := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, G.symm.symm _ _ (Finset.mem_filter.mp haw).2⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ w, G.symm.symm _ _ (Finset.mem_filter.mp hbw).2⟩⟩
    have hsub2 : ({v, w} : Finset (Fin 99)) ⊆ commonNbrs G a b := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2le : 2 ≤ (commonNbrs G a b).card := by
      have := Finset.card_le_card hsub2
      rwa [Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton] at this
    have h1 := h.adj_common a b hab
    omega
  -- Map w ↦ N ∩ nbrs G w is injective on M: otherwise a non-adjacent pair {a, b} in N
  -- would have 3 distinct common neighbors {v, w₁, w₂}, contradicting μ = 2!
  have hinj : Set.InjOn (fun w => N ∩ nbrs G w) (M : Set (Fin 99)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    dsimp only at heq
    by_contra hne
    have hmem1 := hmaps hw₁
    simp only [Finset.mem_coe, NonEdgePairs, Finset.mem_filter, Finset.mem_powersetCard] at hmem1
    rcases Finset.card_eq_two.mp hmem1.1.2 with ⟨a, b, hab_ne, hpair⟩
    have hab_nadj : ¬ G.Adj a b := hmem1.2 a (by rw [hpair]; simp) b (by rw [hpair]; simp)
    have ha1 : a ∈ N ∩ nbrs G w₁ := by rw [hpair]; simp
    have hb1 : b ∈ N ∩ nbrs G w₁ := by rw [hpair]; simp
    have ha2 : a ∈ N ∩ nbrs G w₂ := by rw [← heq]; exact ha1
    have hb2 : b ∈ N ∩ nbrs G w₂ := by rw [← heq]; exact hb1
    have hv_comm : v ∈ commonNbrs G a b := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_inter.mp ha1).1).2⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ v, G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).1).2⟩⟩
    have hw1_comm : w₁ ∈ commonNbrs G a b := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_inter.mp ha1).2).2⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_inter.mp hb1).2).2⟩⟩
    have hw2_comm : w₂ ∈ commonNbrs G a b := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_inter.mp ha2).2).2⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_inter.mp hb2).2).2⟩⟩
    have hv1 : v ≠ w₁ := (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hw₁).1).symm
    have hv2 : v ≠ w₂ := (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hw₂).1).symm
    have hsub3 : ({v, w₁, w₂} : Finset (Fin 99)) ⊆ commonNbrs G a b := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3le : 3 ≤ (commonNbrs G a b).card := by
      have := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp [hv1, hv2]),
        Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at this
      exact this
    have h2 := h.nonadj_common a b hab_ne hab_nadj
    omega
  -- Count NonEdgePairs = C(14, 2) - 7 = 91 - 7 = 84.
  have hNonEdge_card : NonEdgePairs.card = 84 := by
    let EdgePairs := (N.powersetCard 2).filter (fun S => ∃ a ∈ S, ∃ b ∈ S, G.Adj a b)
    have hpart : NonEdgePairs.card + EdgePairs.card = (N.powersetCard 2).card := by
      have hdisj : Disjoint NonEdgePairs EdgePairs := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        rcases (Finset.mem_filter.mp h2).2 with ⟨a, ha, b, hb, hab⟩
        exact (Finset.mem_filter.mp h1).2 a ha b hb hab
      have hunion : NonEdgePairs ∪ EdgePairs = N.powersetCard 2 := by
        ext S
        simp only [Finset.mem_union, NonEdgePairs, EdgePairs, Finset.mem_filter]
        constructor
        · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
        · intro hS
          by_cases hE : ∃ a ∈ S, ∃ b ∈ S, G.Adj a b
          · exact Or.inr ⟨hS, hE⟩
          · push Not at hE; exact Or.inl ⟨hS, hE⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hEdge_double : 2 * EdgePairs.card = 14 := by
      let OrderedEdges := (N ×ˢ N).filter (fun p => G.Adj p.1 p.2)
      have hOE_14 : OrderedEdges.card = 14 := by
        have hsum : OrderedEdges.card = ∑ u ∈ N, (N ∩ nbrs G u).card := by
          rw [show OrderedEdges = (N ×ˢ N).filter (fun p => G.Adj p.1 p.2) from rfl,
            Finset.card_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext w
          simp [nbrs]
        rw [hsum, Finset.sum_congr rfl (fun u hu => (conway99_neighborhood_matching h v).2 u hu),
          Finset.sum_const, smul_eq_mul, mul_one, hN_card]
      have hOE_2E : OrderedEdges.card = 2 * EdgePairs.card := by
        have hbi : OrderedEdges = EdgePairs.biUnion (fun S => (S ×ˢ S).filter (fun p => p.1 ≠ p.2)) := by
          ext ⟨a, b⟩
          simp only [OrderedEdges, EdgePairs, Finset.mem_filter, Finset.mem_product,
            Finset.mem_biUnion, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨haN, hbN⟩, hab⟩
            refine ⟨{a, b}, ⟨⟨?_, ?_⟩, a, by simp, b, by simp, hab⟩, ⟨by simp, by simp⟩, G.ne_of_adj hab⟩
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hab]), Finset.card_singleton]
          · rintro ⟨S, ⟨⟨hSN, hScard⟩, x, hx, y, hy, hxy⟩, ⟨haS, hbS⟩, hab_ne⟩
            rcases Finset.card_eq_two.mp hScard with ⟨p, q, hpq, rfl⟩
            have ha_pq : a = p ∨ a = q := by simpa using haS
            have hb_pq : b = p ∨ b = q := by simpa using hbS
            have hx_pq : x = p ∨ x = q := by simpa using hx
            have hy_pq : y = p ∨ y = q := by simpa using hy
            have hpq_adj : G.Adj p q := by
              rcases hx_pq with rfl | rfl <;> rcases hy_pq with rfl | rfl
              · exact absurd hxy (G.loopless.irrefl _)
              · exact hxy
              · exact G.symm.symm _ _ hxy
              · exact absurd hxy (G.loopless.irrefl _)
            refine ⟨⟨hSN haS, hSN hbS⟩, ?_⟩
            rcases ha_pq with rfl | rfl <;> rcases hb_pq with rfl | rfl
            · exact absurd rfl hab_ne
            · exact hpq_adj
            · exact G.symm.symm _ _ hpq_adj
            · exact absurd rfl hab_ne
        rw [hbi, Finset.card_biUnion]
        · have h2 : ∀ S ∈ EdgePairs, ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card = 2 := by
            intro S hS
            have hScard : S.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
            rcases Finset.card_eq_two.mp hScard with ⟨p, q, hpq, rfl⟩
            have heq : (({p, q} : Finset (Fin 99)) ×ˢ {p, q}).filter (fun x => x.1 ≠ x.2) =
                {(p, q), (q, p)} := by
              ext ⟨a, b⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hne⟩
                · exact absurd rfl hne
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact absurd rfl hne
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hpq⟩
                · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, hpq.symm⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [hpq]), Finset.card_singleton]
          rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro S₁ hS₁ S₂ hS₂ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro ⟨a, b⟩ h1 h2
          rcases Finset.mem_filter.mp h1 with ⟨h1p, hab_ne⟩
          rcases Finset.mem_filter.mp h2 with ⟨h2p, _⟩
          have hsub1 : ({a, b} : Finset (Fin 99)) ⊆ S₁ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (Finset.mem_product.mp h1p).1
            · exact (Finset.mem_product.mp h1p).2
          have hsub2 : ({a, b} : Finset (Fin 99)) ⊆ S₂ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (Finset.mem_product.mp h2p).1
            · exact (Finset.mem_product.mp h2p).2
          have hcard2 : ({a, b} : Finset (Fin 99)).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hab_ne]), Finset.card_singleton]
          have hS1_eq : ({a, b} : Finset (Fin 99)) = S₁ :=
            Finset.eq_of_subset_of_card_le hsub1 (by
              rw [hcard2, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).2])
          have hS2_eq : ({a, b} : Finset (Fin 99)) = S₂ :=
            Finset.eq_of_subset_of_card_le hsub2 (by
              rw [hcard2, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).2])
          exact hne (hS1_eq.symm.trans hS2_eq)
      omega
    have hpow : (N.powersetCard 2).card = 91 := by
      rw [Finset.card_powersetCard, hN_card]
      decide
    omega
  -- Equal cardinalities (84 = 84) + MapsTo + InjOn gives BijOn!
  have hsurj : Set.SurjOn (fun w => N ∩ nbrs G w) (M : Set (Fin 99))
      (NonEdgePairs : Set (Finset (Fin 99))) := by
    have himg_sub : M.image (fun w => N ∩ nbrs G w) ⊆ NonEdgePairs := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨w, hw, rfl⟩
      exact hmaps hw
    have himg_card : (M.image (fun w => N ∩ nbrs G w)).card = NonEdgePairs.card := by
      rw [Finset.card_image_of_injOn hinj, hM_card, hNonEdge_card]
    have himg_eq : M.image (fun w => N ∩ nbrs G w) = NonEdgePairs :=
      Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
    intro S hS
    have hmem : S ∈ M.image (fun w => N ∩ nbrs G w) := by rw [himg_eq]; exact hS
    rcases Finset.mem_image.mp hmem with ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩
  exact ⟨hM_card, hNonEdge_card, hmaps, hinj, hsurj⟩

/-- **Theorem 5a (Smallest Feasible `srg(n, k, 1, 2)` — `K_3 = srg(3, 2, 1, 2)`):** -/
theorem srg_3_2_1_2_exists : IsSRG (⊤ : SimpleGraph (Fin 3)) 3 2 1 2 where
  card_eq := by simp
  regular v := by
    have heq : nbrs (⊤ : SimpleGraph (Fin 3)) v = Finset.univ.erase v := by
      ext u
      simp [nbrs, eq_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp
  adj_common u v huv := by
    have huv' : u ≠ v := huv
    have hex : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
      fin_cases u <;> fin_cases v <;>
        first | exact absurd rfl huv' | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
    rcases hex with ⟨w, hwu, hwv⟩
    have heq : commonNbrs (⊤ : SimpleGraph (Fin 3)) u v = {w} := by
      ext x
      simp only [commonNbrs, nbrs, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, SimpleGraph.top_adj, Finset.mem_singleton]
      constructor
      · rintro ⟨hux, hvx⟩
        fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases x <;> simp_all
      · rintro rfl
        exact ⟨hwu.symm, hwv.symm⟩
    rw [heq, Finset.card_singleton]
  nonadj_common u v hne hnadj := by
    exact absurd hne hnadj

/-- The 9-vertex Rook's graph `K_3 □ K_3` on `Fin 3 × Fin 3` (`srg(9, 4, 1, 2)`). -/
def rook9 : SimpleGraph (Fin 3 × Fin 3) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2)
  symm := ⟨by rintro ⟨a, b⟩ ⟨c, d⟩ (⟨rfl, h⟩ | ⟨h, rfl⟩); exact Or.inl ⟨rfl, h.symm⟩; exact Or.inr ⟨h.symm, rfl⟩⟩
  loopless := ⟨by rintro ⟨a, b⟩ (⟨_, h⟩ | ⟨h, _⟩) <;> exact h rfl⟩

lemma rook9_adj_iff (p q : Fin 3 × Fin 3) :
    rook9.Adj p q ↔ (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2) := Iff.rfl

/-- **Theorem 5b (Second Feasible `srg(n, k, 1, 2)` — Rook's Graph `srg(9, 4, 1, 2)`):** -/
theorem srg_9_4_1_2_exists : IsSRG rook9 9 4 1 2 where
  card_eq := by simp
  regular := by
    rintro ⟨a, b⟩
    have heq : nbrs rook9 (a, b) =
        (Finset.univ.erase b).image (fun y => (a, y)) ∪
        (Finset.univ.erase a).image (fun x => (x, b)) := by
      ext ⟨x, y⟩
      simp only [nbrs, rook9_adj_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, Finset.mem_erase, and_true, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, hne⟩ | ⟨hne, rfl⟩)
        · exact Or.inl ⟨y, hne.symm, rfl, rfl⟩
        · exact Or.inr ⟨x, hne.symm, rfl, rfl⟩
      · rintro (⟨y', hne, rfl, rfl⟩ | ⟨x', hne, rfl, rfl⟩)
        · exact Or.inl ⟨rfl, hne.symm⟩
        · exact Or.inr ⟨hne.symm, rfl⟩
    rw [heq, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_erase_of_mem (Finset.mem_univ b),
        Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp
    · rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨y', hy', rfl, rfl⟩
      rcases h2 with ⟨x', _, _, h2eq⟩
      exact hy' h2eq.symm
  adj_common := by
    rintro ⟨a, b⟩ ⟨c, d⟩ (⟨rfl, hbd⟩ | ⟨hac, rfl⟩)
    · dsimp only at hbd
      have hex : ∃ y : Fin 3, y ≠ b ∧ y ≠ d := by
        fin_cases b <;> fin_cases d <;>
          first | exact absurd rfl hbd | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      rcases hex with ⟨y, hyb, hyd⟩
      have heq : commonNbrs rook9 (a, b) (a, d) = {(a, y)} := by
        ext ⟨x, z⟩
        simp only [commonNbrs, nbrs, rook9_adj_iff, Finset.mem_inter, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨(⟨rfl, h1⟩ | ⟨h1, rfl⟩), (⟨h2, h3⟩ | ⟨h2, rfl⟩)⟩
          · refine ⟨rfl, ?_⟩
            fin_cases b <;> fin_cases d <;> fin_cases y <;> fin_cases z <;> simp_all
          · exact absurd rfl h2
          · exact absurd h2 h1
          · exact absurd rfl hbd
        · rintro ⟨rfl, rfl⟩
          exact ⟨Or.inl ⟨rfl, hyb.symm⟩, Or.inl ⟨rfl, hyd.symm⟩⟩
      rw [heq, Finset.card_singleton]
    · dsimp only at hac
      have hex : ∃ x : Fin 3, x ≠ a ∧ x ≠ c := by
        fin_cases a <;> fin_cases c <;>
          first | exact absurd rfl hac | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      rcases hex with ⟨x, hxa, hxc⟩
      have heq : commonNbrs rook9 (a, b) (c, b) = {(x, b)} := by
        ext ⟨z, y⟩
        simp only [commonNbrs, nbrs, rook9_adj_iff, Finset.mem_inter, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨(⟨rfl, h1⟩ | ⟨h1, rfl⟩), (⟨h2, h3⟩ | ⟨h2, h3⟩)⟩
          · exact absurd h2.symm hac
          · exact absurd h3 h1
          · exact absurd rfl h3
          · refine ⟨?_, rfl⟩
            fin_cases a <;> fin_cases c <;> fin_cases x <;> fin_cases z <;> simp_all
        · rintro ⟨rfl, rfl⟩
          exact ⟨Or.inr ⟨hxa.symm, rfl⟩, Or.inr ⟨hxc.symm, rfl⟩⟩
      rw [heq, Finset.card_singleton]
  nonadj_common := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hne hnadj
    have hac : a ≠ c := fun h => hnadj (Or.inl ⟨h, fun h2 => hne (Prod.ext h h2)⟩)
    have hbd : b ≠ d := fun h => hnadj (Or.inr ⟨hac, h⟩)
    have heq : commonNbrs rook9 (a, b) (c, d) = {(a, d), (c, b)} := by
      ext ⟨x, y⟩
      simp only [commonNbrs, nbrs, rook9_adj_iff, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨rfl, h1⟩ | ⟨h1, rfl⟩), (⟨h2, h3⟩ | ⟨h2, rfl⟩)⟩
        · exact absurd h2.symm hac
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨h2.symm, rfl⟩
        · exact absurd rfl hbd
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl ⟨rfl, hbd⟩, Or.inr ⟨hac.symm, rfl⟩⟩
        · exact ⟨Or.inr ⟨hac, rfl⟩, Or.inl ⟨rfl, hbd.symm⟩⟩
    have hpair_ne : (a, d) ≠ (c, b) := fun h => hac (Prod.mk.inj h).1
    rw [heq, Finset.card_insert_of_notMem (by simp [hpair_ne]), Finset.card_singleton]

end MATH10230
