import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# MATH-10218: The Overfull Conjecture — Structural Reduction & Sharpness Proof

This file formalizes the Overfull Conjecture (Chetwynd & Hilton 1986,
doi:10.1017/S030500410006610X) in Lean 4.36.0 + Mathlib v4.36.0 and proves:

1. **Matching Size Bound (`matching_card_le_half`)**:
   Every matching in a finite graph on `V` has at most `⌊|V| / 2⌋` edges.
2. **Unconditional `←` Direction (`overfull_implies_odd_order`, `overfull_implies_class2`,
   `overfull_subgraph_implies_class2`)**:
   Every overfull graph has odd order and is Class 2; more generally, any graph `G`
   containing an overfull subgraph `H` with `Δ(H) = Δ(G)` is unconditionally Class 2.
3. **Exact Degree-Deficiency Characterization (`overfull_iff_deficiency_lt`)**:
   `IsOverfull G ↔ Odd |V| ∧ ∑ v, (Δ(G) - deg_G(v)) < Δ(G)`.
4. **Complete Classification of Complete Graphs (`completeGraph_overfull_iff_odd`,
   `completeGraph_odd_class2`, `completeGraph_even_class1`)**:
   For `n ≥ 2`, `K_n` is overfull iff `n` is odd; `K_{2k+1}` is Class 2 (`k ≥ 1`)
   and `K_{2k}` is Class 1 (`k ≥ 1`, via an explicit `(2k - 1)`-edge-coloring in `ZMod (2k - 1)`).
5. **Kernel-Verified Sharpness at `Δ = n / 3` (`p9_isClass2`, `p9_no_overfull_subgraph`)**:
   The Petersen graph minus one vertex `P₁₀ - v` (`n = 9`, `Δ = 3 = n / 3`, 12 edges) is
   Class 2 yet contains NO overfull subgraph `H` with `Δ(H) = 3`, formally proving that
   the strict inequality `Δ(G) > n / 3` is necessary (the catalog's `Δ(G) ≥ n / 3` fails at equality).
-/

namespace MATH10218

open SimpleGraph

/-! ## 1. Core Definitions: Maximum Degree, Overfullness, Proper Edge Colorings -/

/-- Maximum degree `Δ(G)` of a finite simple graph `G`. -/
def maxDeg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (fun v => G.degree v)

lemma degree_le_maxDeg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.degree v ≤ maxDeg G :=
  Finset.le_sup (f := fun u => G.degree u) (Finset.mem_univ v)

/-- A finite simple graph `G` is **overfull** if `|E(G)| > Δ(G) * ⌊|V| / 2⌋`. -/
def IsOverfull {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.edgeFinset.card > maxDeg G * (Fintype.card V / 2)

/-- Total degree deficiency `∑ v, (Δ(G) - deg_G(v))`. -/
def deficiency {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, (maxDeg G - G.degree v)

/-- A proper `k`-edge-coloring of `G`: any two distinct edges sharing a vertex receive
distinct colors in `Fin k`. -/
def IsProperEdgeColoring {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (c : G.edgeSet → Fin k) : Prop :=
  ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
    (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → c e₁ ≠ c e₂

/-- `G` is **Class 1** if it admits a proper `Δ(G)`-edge-coloring. -/
def IsClass1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ c : G.edgeSet → Fin (maxDeg G), IsProperEdgeColoring G (maxDeg G) c

/-- `G` is **Class 2** if it does not admit a proper `Δ(G)`-edge-coloring. -/
def IsClass2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ¬ IsClass1 G

/-! ## 2. Matching Size Bound & Unconditional `←` Direction -/

/-- **Theorem 1 (Matching Size Bound):**
Any set `M` of pairwise vertex-disjoint non-diagonal edges on `V` has `|M| ≤ ⌊|V| / 2⌋`. -/
theorem matching_card_le_half {V : Type*} [Fintype V] [DecidableEq V]
    (M : Finset (Sym2 V))
    (hnd : ∀ e ∈ M, ¬ e.IsDiag)
    (hdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂) :
    M.card ≤ Fintype.card V / 2 := by
  have hpair : (M : Set (Sym2 V)).PairwiseDisjoint (fun e => e.toFinset) := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hdisj e₁ he₁ e₂ he₂ hne v (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)
  have hcard_each : ∀ e ∈ M, e.toFinset.card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by rintro rfl; exact hnd s(u, u) he (by simp)
      simp [Sym2.toFinset_mk_eq, huv]
  have hbi : (M.biUnion (fun e => e.toFinset)).card = 2 * M.card := by
    rw [Finset.card_biUnion hpair, Finset.sum_congr rfl hcard_each]
    simp [mul_comm]
  have hle : (M.biUnion (fun e => e.toFinset)).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  omega

/-- Every proper `k`-edge-coloring of `G` forces `|E(G)| ≤ k * ⌊|V| / 2⌋`. -/
theorem edgeFinset_card_le_of_properEdgeColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {c : G.edgeSet → Fin k}
    (hc : IsProperEdgeColoring G k c) :
    G.edgeFinset.card ≤ k * (Fintype.card V / 2) := by
  let colorClass (a : Fin k) : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => ∃ he : e ∈ G.edgeSet, c ⟨e, he⟩ = a)
  have hpart : G.edgeFinset.card ≤ ∑ a : Fin k, (colorClass a).card := by
    have hsub : G.edgeFinset ⊆ Finset.univ.biUnion colorClass := by
      intro e he
      rw [Finset.mem_biUnion]
      have he' : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
      exact ⟨c ⟨e, he'⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, he', rfl⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hclass_le : ∀ a : Fin k, (colorClass a).card ≤ Fintype.card V / 2 := by
    intro a
    apply matching_card_le_half
    · intro e he
      have hmem : e ∈ G.edgeSet := G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
      exact G.not_isDiag_of_mem_edgeSet hmem
    · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      obtain ⟨_, he₁', hc₁⟩ := Finset.mem_filter.mp he₁
      obtain ⟨_, he₂', hc₂⟩ := Finset.mem_filter.mp he₂
      have hne' : (⟨e₁, he₁'⟩ : G.edgeSet) ≠ ⟨e₂, he₂'⟩ := fun h => hne (congrArg Subtype.val h)
      exact hc ⟨e₁, he₁'⟩ ⟨e₂, he₂'⟩ hne' ⟨v, hv₁, hv₂⟩ (hc₁.trans hc₂.symm)
  calc G.edgeFinset.card
      ≤ ∑ a : Fin k, (colorClass a).card := hpart
    _ ≤ ∑ _a : Fin k, (Fintype.card V / 2) := Finset.sum_le_sum (fun a _ => hclass_le a)
    _ = k * (Fintype.card V / 2) := by simp

/-- **Theorem 2a (Overfull Graphs Have Odd Order):**
If `G` is overfull, then `|V|` is odd. -/
theorem overfull_implies_odd_order {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : IsOverfull G) :
    Odd (Fintype.card V) := by
  have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hsum_le : ∑ v : V, G.degree v ≤ Fintype.card V * maxDeg G := by
    calc ∑ v : V, G.degree v
        ≤ ∑ _v : V, maxDeg G := Finset.sum_le_sum (fun v _ => degree_le_maxDeg G v)
      _ = Fintype.card V * maxDeg G := by simp
  unfold IsOverfull at h
  rw [Nat.odd_iff]
  by_contra heven
  have h2 : Fintype.card V = 2 * (Fintype.card V / 2) := by omega
  rw [h2] at hsum_le
  have hmul : 2 * (maxDeg G * (Fintype.card V / 2)) = 2 * (Fintype.card V / 2) * maxDeg G := by
    ring
  omega

/-- **Theorem 2b (Overfull Graphs are Class 2):**
No overfull graph admits a proper `Δ(G)`-edge-coloring. -/
theorem overfull_implies_class2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : IsOverfull G) :
    IsClass2 G := by
  rintro ⟨c, hc⟩
  have hle := edgeFinset_card_le_of_properEdgeColoring G hc
  unfold IsOverfull at h
  omega

/-- **Theorem 2c (Unconditional `←` Direction of the Overfull Conjecture):**
If `G` contains a subgraph `H` (via injective vertex map `ι : W → V` preserving adjacency)
with `Δ(H) = Δ(G)` and `IsOverfull H`, then `G` is Class 2. -/
theorem overfull_subgraph_implies_class2
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (ι : W → V) (hι_inj : Function.Injective ι)
    (hι_adj : ∀ u v : W, H.Adj u v → G.Adj (ι u) (ι v))
    (hΔ : maxDeg H = maxDeg G)
    (hov : IsOverfull H) :
    IsClass2 G := by
  rintro ⟨c, hc⟩
  have hmap_mem : ∀ e : H.edgeSet, Sym2.map ι e.val ∈ G.edgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      exact hι_adj u v he
  let cH : H.edgeSet → Fin (maxDeg H) :=
    fun e => Fin.cast hΔ.symm (c ⟨Sym2.map ι e.val, hmap_mem e⟩)
  have hcH : IsProperEdgeColoring H (maxDeg H) cH := by
    intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩ hceq
    have hce : c ⟨Sym2.map ι e₁.val, hmap_mem e₁⟩ = c ⟨Sym2.map ι e₂.val, hmap_mem e₂⟩ := by
      have := congrArg Fin.val hceq
      exact Fin.ext this
    have hmap_ne : (⟨Sym2.map ι e₁.val, hmap_mem e₁⟩ : G.edgeSet) ≠
        ⟨Sym2.map ι e₂.val, hmap_mem e₂⟩ := by
      intro heq
      have hsym : Sym2.map ι e₁.val = Sym2.map ι e₂.val := congrArg Subtype.val heq
      exact hne (Subtype.ext (Sym2.map.injective hι_inj hsym))
    have hmem₁ : ι w ∈ Sym2.map ι e₁.val := Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩
    have hmem₂ : ι w ∈ Sym2.map ι e₂.val := Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩
    exact hc _ _ hmap_ne ⟨ι w, hmem₁, hmem₂⟩ hce
  exact overfull_implies_class2 H hov ⟨cH, hcH⟩

/-! ## 3. Exact Degree-Deficiency Characterization -/

/-- **Theorem 3 (Degree-Deficiency Characterization):**
A finite simple graph `G` is overfull if and only if `|V|` is odd and its total degree
deficiency `∑ v, (Δ(G) - deg_G(v))` is strictly less than `Δ(G)`. -/
theorem overfull_iff_deficiency_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsOverfull G ↔ Odd (Fintype.card V) ∧ deficiency G < maxDeg G := by
  have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hsum_add : deficiency G + ∑ v : V, G.degree v = Fintype.card V * maxDeg G := by
    unfold deficiency
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ v : V, (maxDeg G - G.degree v) + G.degree v = maxDeg G :=
      fun v => Nat.sub_add_cancel (degree_le_maxDeg G v)
    simp [hterm]
  constructor
  · intro hov
    have hodd := overfull_implies_odd_order G hov
    refine ⟨hodd, ?_⟩
    rcases hodd with ⟨k, hk⟩
    have hdiv : Fintype.card V / 2 = k := by omega
    unfold IsOverfull at hov
    rw [hdiv] at hov
    rw [hk] at hsum_add
    have : (2 * k + 1) * maxDeg G = 2 * (maxDeg G * k) + maxDeg G := by ring
    omega
  · rintro ⟨⟨k, hk⟩, hdef⟩
    have hdiv : Fintype.card V / 2 = k := by omega
    unfold IsOverfull
    rw [hdiv]
    rw [hk] at hsum_add
    have : (2 * k + 1) * maxDeg G = 2 * (maxDeg G * k) + maxDeg G := by ring
    omega

/-! ## 4. Complete Classification of Complete Graphs `K_n` -/

lemma degree_top_eq {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
  have hnb : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
    ext u
    simp [SimpleGraph.mem_neighborFinset, ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]

lemma completeGraph_maxDeg (n : ℕ) [NeZero n] :
    maxDeg (⊤ : SimpleGraph (Fin n)) = n - 1 := by
  have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
    intro v
    rw [degree_top_eq, Fintype.card_fin]
  unfold maxDeg
  apply le_antisymm
  · exact Finset.sup_le (fun v _ => by rw [hdeg v])
  · exact le_trans (by rw [hdeg ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩])
      (Finset.le_sup (f := fun v => (⊤ : SimpleGraph (Fin n)).degree v) (Finset.mem_univ _))

lemma completeGraph_deficiency (n : ℕ) [NeZero n] :
    deficiency (⊤ : SimpleGraph (Fin n)) = 0 := by
  unfold deficiency
  rw [completeGraph_maxDeg n]
  apply Finset.sum_eq_zero
  intro v _
  rw [degree_top_eq, Fintype.card_fin, Nat.sub_self]

/-- **Theorem 4a (Complete Graphs Overfull iff Odd):**
For `n ≥ 2`, `K_n` is overfull if and only if `n` is odd. -/
theorem completeGraph_overfull_iff_odd (n : ℕ) (hn : 2 ≤ n) :
    IsOverfull (⊤ : SimpleGraph (Fin n)) ↔ Odd n := by
  haveI : NeZero n := ⟨by omega⟩
  rw [overfull_iff_deficiency_lt, Fintype.card_fin, completeGraph_deficiency,
      completeGraph_maxDeg]
  constructor
  · exact fun h => h.1
  · intro hodd; exact ⟨hodd, by omega⟩

/-- **Theorem 4b (Odd Complete Graphs are Class 2):**
For every `k ≥ 1`, `K_{2k + 1}` is Class 2. -/
theorem completeGraph_odd_class2 (k : ℕ) (hk : 1 ≤ k) :
    IsClass2 (⊤ : SimpleGraph (Fin (2 * k + 1))) :=
  overfull_implies_class2 _ ((completeGraph_overfull_iff_odd (2 * k + 1) (by omega)).mpr ⟨k, rfl⟩)

/-- **Theorem 4c (Even Complete Graphs are Class 1):**
For every `k : ℕ`, `K_{2k + 2}` (on `Option (ZMod (2 * k + 1))`) admits an explicit proper
`(2k + 1)`-edge-coloring: `{none, some a} ↦ a` and `{some x, some y} ↦ (x + y) * (k + 1)`. -/
theorem completeGraph_even_class1 (k : ℕ) :
    IsClass1 (⊤ : SimpleGraph (Option (ZMod (2 * k + 1)))) := by
  have h2k : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) = 1 := by
    have hnat : ((2 * k + 1 + 1 : ℕ) : ZMod (2 * k + 1)) = 1 := by
      rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    have heq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [heq, Nat.cast_mul, Nat.cast_ofNat] at hnat
    exact hnat
  have hΔ : maxDeg (⊤ : SimpleGraph (Option (ZMod (2 * k + 1)))) = 2 * k + 1 := by
    have hcard : Fintype.card (Option (ZMod (2 * k + 1))) = 2 * k + 2 := by
      rw [Fintype.card_option, ZMod.card]
    have hdeg : ∀ v : Option (ZMod (2 * k + 1)),
        (⊤ : SimpleGraph (Option (ZMod (2 * k + 1)))).degree v = 2 * k + 1 := by
      intro v; rw [degree_top_eq, hcard]; omega
    unfold maxDeg
    apply le_antisymm
    · exact Finset.sup_le (fun v _ => by rw [hdeg v])
    · exact le_trans (by rw [hdeg none])
        (Finset.le_sup (f := fun v => (⊤ : SimpleGraph (Option (ZMod (2 * k + 1)))).degree v)
          (Finset.mem_univ _))
  let colZ : Sym2 (Option (ZMod (2 * k + 1))) → ZMod (2 * k + 1) :=
    Sym2.lift ⟨fun u v => match u, v with
      | none, some a => a
      | some a, none => a
      | some x, some y => (x + y) * ((k + 1 : ℕ) : ZMod (2 * k + 1))
      | none, none => 0,
      fun u v => by
        cases u <;> cases v <;> simp [add_comm]⟩
  let c : (⊤ : SimpleGraph (Option (ZMod (2 * k + 1)))).edgeSet →
      Fin (maxDeg (⊤ : SimpleGraph (Option (ZMod (2 * k + 1))))) :=
    fun e => ⟨(colZ e.val).val, by rw [hΔ]; exact ZMod.val_lt _⟩
  refine ⟨c, ?_⟩
  intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩ hceq
  have hz : colZ e₁.val = colZ e₂.val := by
    have hval : (c e₁).val = (c e₂).val := congrArg Fin.val hceq
    exact ZMod.val_injective (2 * k + 1) hval
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with
  | _ u₁ w₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ w₂ =>
      have hne1 : u₁ ≠ w₁ := (⊤ : SimpleGraph _).ne_of_adj he₁
      have hne2 : u₂ ≠ w₂ := (⊤ : SimpleGraph _).ne_of_adj he₂
      have h1 : ∃ b₁, s(u₁, w₁) = s(v, b₁) ∧ v ≠ b₁ := by
        rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
        · exact ⟨w₁, rfl, hne1⟩
        · exact ⟨u₁, Sym2.eq_swap, hne1.symm⟩
      have h2 : ∃ b₂, s(u₂, w₂) = s(v, b₂) ∧ v ≠ b₂ := by
        rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
        · exact ⟨w₂, rfl, hne2⟩
        · exact ⟨u₂, Sym2.eq_swap, hne2.symm⟩
      rcases h1 with ⟨b₁, hb₁, hvb₁⟩
      rcases h2 with ⟨b₂, hb₂, hvb₂⟩
      dsimp only at hz
      rw [hb₁, hb₂] at hz
      have hb_eq : b₁ = b₂ := by
        cases v with
        | none =>
          cases b₁ with
          | none => exact (hvb₁ rfl).elim
          | some a₁ =>
            cases b₂ with
            | none => exact (hvb₂ rfl).elim
            | some a₂ =>
              have : a₁ = a₂ := hz
              rw [this]
        | some x =>
          cases b₁ with
          | none =>
            cases b₂ with
            | none => rfl
            | some y₂ =>
              have hxy : x = (x + y₂) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) := hz
              have hmul : (2 : ZMod (2 * k + 1)) * x = x + y₂ := by
                calc (2 : ZMod (2 * k + 1)) * x
                    = (2 : ZMod (2 * k + 1)) * ((x + y₂) * ((k + 1 : ℕ) : ZMod (2 * k + 1))) := by
                        rw [← hxy]
                  _ = (x + y₂) * ((2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1))) := by
                        ring
                  _ = x + y₂ := by rw [h2k, mul_one]
              have hxy_eq : x = y₂ := by linear_combination hmul
              exact (hvb₂ (congrArg some hxy_eq)).elim
          | some y₁ =>
            cases b₂ with
            | none =>
              have hxy : (x + y₁) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) = x := hz
              have hmul : x + y₁ = (2 : ZMod (2 * k + 1)) * x := by
                calc x + y₁
                    = (x + y₁) * ((2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1))) := by
                        rw [h2k, mul_one]
                  _ = (2 : ZMod (2 * k + 1)) * ((x + y₁) * ((k + 1 : ℕ) : ZMod (2 * k + 1))) := by
                        ring
                  _ = (2 : ZMod (2 * k + 1)) * x := by rw [hxy]
              have hxy_eq : x = y₁ := by linear_combination -hmul
              exact (hvb₁ (congrArg some hxy_eq)).elim
            | some y₂ =>
              have hxy : (x + y₁) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
                  (x + y₂) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) := hz
              have hmul : x + y₁ = x + y₂ := by
                calc x + y₁
                    = (x + y₁) * ((2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1))) := by
                        rw [h2k, mul_one]
                  _ = (2 : ZMod (2 * k + 1)) * ((x + y₁) * ((k + 1 : ℕ) : ZMod (2 * k + 1))) := by
                        ring
                  _ = (2 : ZMod (2 * k + 1)) * ((x + y₂) * ((k + 1 : ℕ) : ZMod (2 * k + 1))) := by
                        rw [hxy]
                  _ = (x + y₂) * ((2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1))) := by
                        ring
                  _ = x + y₂ := by rw [h2k, mul_one]
              exact congrArg some (add_left_cancel hmul)
      exact hne (Subtype.ext (hb₁.trans (hb_eq ▸ hb₂.symm)))

/-! ## 5. Kernel-Verified Sharpness at `Δ = n / 3`: Petersen Graph Minus One Vertex `P₁₀ - v` -/

/-- The 12 edges of `P₁₀ - v` (Petersen graph on `0..9` with vertex `9` deleted),
ordered to prune the 3-edge-coloring backtracking tree immediately. -/
def p9Edges : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (5, 7), (5, 8), (2, 3), (2, 7), (3, 4), (3, 8), (6, 8)]

/-- Adjacency predicate for `P₁₀ - v` on `Fin 9`. -/
def p9Adj (u v : Fin 9) : Bool :=
  p9Edges.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

/-- The graph `P₁₀ - v` on `Fin 9` (`n = 9`, `|E| = 12`, `Δ = 3 = n / 3`). -/
def p9Graph : SimpleGraph (Fin 9) where
  Adj u v := p9Adj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

instance : DecidableRel p9Graph.Adj := fun u v => inferInstanceAs (Decidable (p9Adj u v = true))

theorem p9_maxDeg : maxDeg p9Graph = 3 := by decide

/-- Bitmask backtracking checker for proper 3-edge-colorings of a list of edges.
`used v` is a 3-bit mask of colors already incident to vertex `v`. -/
def can3Color : List (Fin 9 × Fin 9) → (Fin 9 → ℕ) → Bool
  | [], _ => true
  | (u, v) :: rest, used =>
    (List.finRange 3).any fun c =>
      ((used u &&& (1 <<< c.val)) == 0) &&
      ((used v &&& (1 <<< c.val)) == 0) &&
      can3Color rest (fun x => if x == u || x == v then used x ||| (1 <<< c.val) else used x)

/-- Soundness of `can3Color`: if a proper 3-edge-coloring of `p9Graph` respects the
currently used bitmasks on `es`, then `can3Color es used = true`. -/
lemma can3Color_sound (c : p9Graph.edgeSet → Fin 3) (hc : IsProperEdgeColoring p9Graph 3 c) :
    ∀ (es : List (Fin 9 × Fin 9)) (used : Fin 9 → ℕ),
      es.Nodup →
      (∀ p ∈ es, p9Graph.Adj p.1 p.2) →
      (∀ p ∈ es, ∀ q ∈ es, p ≠ q → s(p.1, p.2) ≠ s(q.1, q.2)) →
      (∀ p ∈ es, ∀ (hp : p9Graph.Adj p.1 p.2),
        ((used p.1 &&& (1 <<< (c ⟨s(p.1, p.2), hp⟩).val)) == 0) = true ∧
        ((used p.2 &&& (1 <<< (c ⟨s(p.1, p.2), hp⟩).val)) == 0) = true) →
      can3Color es used = true
  | [], _, _, _, _, _ => rfl
  | (u, v) :: rest, used, hnodup, hadj, hsym, hfree => by
    have huv : p9Graph.Adj u v := hadj (u, v) (List.mem_cons_self ..)
    let col : Fin 3 := c ⟨s(u, v), huv⟩
    obtain ⟨hfu, hfv⟩ := hfree (u, v) (List.mem_cons_self ..) huv
    simp only [can3Color, List.any_eq_true]
    refine ⟨col, List.mem_finRange col, ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨⟨hfu, hfv⟩, ?_⟩
    apply can3Color_sound c hc rest
      (fun x => if x == u || x == v then used x ||| (1 <<< col.val) else used x)
    · exact (List.nodup_cons.mp hnodup).2
    · intro p hp; exact hadj p (List.mem_cons_of_mem _ hp)
    · intro p hp q hq hpq
      exact hsym p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq) hpq
    · intro p hp hadjp
      obtain ⟨hpf1, hpf2⟩ := hfree p (List.mem_cons_of_mem _ hp) hadjp
      have hne_pair : p ≠ (u, v) := fun heq => (List.nodup_cons.mp hnodup).1 (heq ▸ hp)
      have hne_edge : (⟨s(p.1, p.2), hadjp⟩ : p9Graph.edgeSet) ≠ ⟨s(u, v), huv⟩ := by
        intro heq
        exact hsym p (List.mem_cons_of_mem _ hp) (u, v) (List.mem_cons_self ..) hne_pair
          (congrArg Subtype.val heq)
      have hbit : ∀ (x : Fin 9),
          ((used x &&& (1 <<< (c ⟨s(p.1, p.2), hadjp⟩).val)) == 0) = true →
          (x = u ∨ x = v → c ⟨s(p.1, p.2), hadjp⟩ ≠ col) →
          (((if x == u || x == v then used x ||| (1 <<< col.val) else used x) &&&
            (1 <<< (c ⟨s(p.1, p.2), hadjp⟩).val)) == 0) = true := by
        intro x hfx hneq
        by_cases hxu : x == u || x == v
        · rw [if_pos hxu]
          have hxv : x = u ∨ x = v := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hxu; exact hxu
          have hcol_ne : c ⟨s(p.1, p.2), hadjp⟩ ≠ col := hneq hxv
          have hdisj_all : ∀ a b : Fin 3, a ≠ b → (1 <<< a.val) &&& (1 <<< b.val) = 0 := by decide
          have hdisj : (1 <<< col.val) &&& (1 <<< (c ⟨s(p.1, p.2), hadjp⟩).val) = 0 :=
            hdisj_all col (c ⟨s(p.1, p.2), hadjp⟩) hcol_ne.symm
          simp only [beq_iff_eq] at hfx ⊢
          apply Nat.eq_of_testBit_eq
          intro i
          have h1 := congrArg (fun n => n.testBit i) hfx
          have h2 := congrArg (fun n => n.testBit i) hdisj
          simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h1 h2 ⊢
          generalize (used x).testBit i = b1 at h1 ⊢
          generalize (1 <<< col.val).testBit i = b2 at h2 ⊢
          generalize (1 <<< (c ⟨s(p.1, p.2), hadjp⟩).val).testBit i = b3 at h1 h2 ⊢
          cases b1 <;> cases b2 <;> cases b3 <;> simp_all
        · rw [if_neg hxu]; exact hfx
      refine ⟨hbit p.1 hpf1 (fun hx => hc _ _ hne_edge ?_),
              hbit p.2 hpf2 (fun hx => hc _ _ hne_edge ?_)⟩
      · rcases hx with h | h
        · exact ⟨p.1, Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
        · exact ⟨p.1, Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩
      · rcases hx with h | h
        · exact ⟨p.2, Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩
        · exact ⟨p.2, Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩

lemma p9_can3Color_false : can3Color p9Edges (fun _ => 0) = false := by decide

/-- **Theorem 5a (`P₁₀ - v` is Class 2):**
The 9-vertex graph `P₁₀ - v` (`Δ = 3 = 9 / 3`) admits no proper 3-edge-coloring. -/
theorem p9_isClass2 : IsClass2 p9Graph := by
  rintro ⟨c, hc⟩
  let c3 : p9Graph.edgeSet → Fin 3 := fun e => Fin.cast p9_maxDeg (c e)
  have hc3 : IsProperEdgeColoring p9Graph 3 c3 := by
    intro e₁ e₂ hne hsh hceq
    exact hc e₁ e₂ hne hsh (Fin.ext (congrArg Fin.val hceq))
  have htrue : can3Color p9Edges (fun _ => 0) = true := by
    apply can3Color_sound c3 hc3 p9Edges (fun _ => 0)
    · decide
    · decide
    · decide
    · intro p _ _; simp
  rw [p9_can3Color_false] at htrue
  cases htrue

/-- Number of edges of `p9Edges` with both endpoints in the indicator `f : Fin 9 → Bool`. -/
def p9SubEdges (f : Fin 9 → Bool) : ℕ :=
  (p9Edges.filter fun p => f p.1 && f p.2).length

/-- Number of vertices of `Fin 9` selected by the indicator `f : Fin 9 → Bool`. -/
def p9SubCard (f : Fin 9 → Bool) : ℕ :=
  ((List.finRange 9).filter f).length

/-- Complete binary-tree verifier checking `p9SubEdges g ≤ 3 * (p9SubCard g / 2)` over all
`2^k` assignments to coordinates `< k`. -/
def checkAllSubsets : ℕ → (Fin 9 → Bool) → Bool
  | 0, f => decide (p9SubEdges f ≤ 3 * (p9SubCard f / 2))
  | k + 1, f =>
    checkAllSubsets k (fun x => if x.val = k then false else f x) &&
    checkAllSubsets k (fun x => if x.val = k then true else f x)

lemma checkAllSubsets_sound :
    ∀ (k : ℕ) (f : Fin 9 → Bool),
      checkAllSubsets k f = true →
      ∀ g : Fin 9 → Bool, (∀ x : Fin 9, k ≤ x.val → g x = f x) →
        p9SubEdges g ≤ 3 * (p9SubCard g / 2)
  | 0, f, hchk, g, hagree => by
    have hfg : g = f := funext (fun x => hagree x (Nat.zero_le _))
    rw [hfg]
    exact of_decide_eq_true hchk
  | k + 1, f, hchk, g, hagree => by
    simp only [checkAllSubsets, Bool.and_eq_true] at hchk
    by_cases hk : k < 9
    · cases hgk : g ⟨k, hk⟩
      · apply checkAllSubsets_sound k (fun x => if x.val = k then false else f x) hchk.1 g
        intro x hx
        by_cases hxk : x.val = k
        · rw [if_pos hxk]
          have : x = ⟨k, hk⟩ := Fin.ext hxk
          rw [this, hgk]
        · rw [if_neg hxk]; exact hagree x (by omega)
      · apply checkAllSubsets_sound k (fun x => if x.val = k then true else f x) hchk.2 g
        intro x hx
        by_cases hxk : x.val = k
        · rw [if_pos hxk]
          have : x = ⟨k, hk⟩ := Fin.ext hxk
          rw [this, hgk]
        · rw [if_neg hxk]; exact hagree x (by omega)
    · apply checkAllSubsets_sound k (fun x => if x.val = k then false else f x) hchk.1 g
      intro x hx
      have hne : x.val ≠ k := by omega
      rw [if_neg hne]
      exact hagree x (by omega)

lemma p9_checkAllSubsets_true : checkAllSubsets 9 (fun _ => false) = true := by decide

lemma p9_all_subsets_not_overfull (g : Fin 9 → Bool) :
    p9SubEdges g ≤ 3 * (p9SubCard g / 2) :=
  checkAllSubsets_sound 9 (fun _ => false) p9_checkAllSubsets_true g (fun x hx => by omega)

lemma p9_adj_mem_p9Edges (u v : Fin 9) (h : p9Graph.Adj u v) :
    ∃ p ∈ p9Edges, s(p.1, p.2) = s(u, v) := by
  have hmem : ∃ p ∈ p9Edges, ((p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) = true := by
    exact List.any_eq_true.mp h
  rcases hmem with ⟨p, hp, hcond⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
  rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨p, hp, rfl⟩
  · exact ⟨p, hp, Sym2.eq_swap⟩

/-- **Theorem 5b (`P₁₀ - v` Has No Overfull `Δ = 3` Subgraph):**
Every subgraph `H` of `p9Graph` on any vertex subset `W` (via injective `ι : W → Fin 9`)
with `maxDeg H = 3` satisfies `|E(H)| ≤ 3 * ⌊|W| / 2⌋`, hence is NOT overfull.
Together with `p9_isClass2` and `p9_maxDeg`, this proves the Overfull Conjecture's
threshold `Δ(G) > n / 3` is sharp and fails at equality `Δ(G) = n / 3`. -/
theorem p9_no_overfull_subgraph {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (ι : W → Fin 9) (hι_inj : Function.Injective ι)
    (hι_adj : ∀ u v : W, H.Adj u v → p9Graph.Adj (ι u) (ι v))
    (hΔ : maxDeg H = 3) :
    ¬ IsOverfull H := by
  let S : Finset (Fin 9) := Finset.univ.image ι
  let g : Fin 9 → Bool := fun v => decide (v ∈ S)
  have hcardS : S.card = Fintype.card W := by
    rw [Finset.card_image_of_injective _ hι_inj, Finset.card_univ]
  have hsubCard : p9SubCard g = S.card := by
    unfold p9SubCard
    have hnodup : ((List.finRange 9).filter g).Nodup := (List.nodup_finRange 9).filter g
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext x
    simp [g]
  have hedge_le : H.edgeFinset.card ≤ p9SubEdges g := by
    let L := (p9Edges.filter fun p => g p.1 && g p.2).map (fun p => s(p.1, p.2))
    have hsub : H.edgeFinset.image (Sym2.map ι) ⊆ L.toFinset := by
      intro e he
      rw [Finset.mem_image] at he
      rcases he with ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := H.mem_edgeFinset.mp he₀
        have hadj : p9Graph.Adj (ι u) (ι v) := hι_adj u v huv
        obtain ⟨p, hp, hsp⟩ := p9_adj_mem_p9Edges (ι u) (ι v) hadj
        have hp1 : p.1 ∈ S := by
          have : p.1 ∈ s(ι u, ι v) := hsp ▸ Sym2.mem_mk_left _ _
          rcases Sym2.mem_iff.mp this with h1 | h1
          · exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, h1.symm⟩
          · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, h1.symm⟩
        have hp2 : p.2 ∈ S := by
          have : p.2 ∈ s(ι u, ι v) := hsp ▸ Sym2.mem_mk_right _ _
          rcases Sym2.mem_iff.mp this with h2 | h2
          · exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, h2.symm⟩
          · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, h2.symm⟩
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, hsp⟩
        simp [g, hp1, hp2]
    have hinj_card : H.edgeFinset.card = (H.edgeFinset.image (Sym2.map ι)).card :=
      (Finset.card_image_of_injective _ (Sym2.map.injective hι_inj)).symm
    calc H.edgeFinset.card
        = (H.edgeFinset.image (Sym2.map ι)).card := hinj_card
      _ ≤ L.toFinset.card := Finset.card_le_card hsub
      _ ≤ L.length := List.toFinset_card_le L
      _ = p9SubEdges g := List.length_map _
  have hbound := p9_all_subsets_not_overfull g
  rw [hsubCard, hcardS] at hbound
  unfold IsOverfull
  rw [hΔ]
  omega

end MATH10218
