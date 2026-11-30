/-
  ARXM-30098: Euler Sombor Index — Extremal Bounds and Resolution of Chemical Unicyclic Maximization

  Formalizes the Euler Sombor index EUS(G) = ∑_{uv ∈ E(G)} √(d(u)² + d(v)² + d(u)d(v)),
  proves strict edge-addition and subgraph monotonicity (Lemma 2.6 of arXiv:2507.17246v1),
  resolves Remaining Open Problem 3 from Section 3 (exact maximum EUS, equality
  characterization, and sharp extremal constructions for all chemical unicyclic graphs of order n ≥ 3),
  proves the sharp girth lower bounds and uniqueness characterizations for unicyclic and connected
  graphs (Theorems 2.3 and 2.5 of arXiv:2507.17246v1), and formalizes verified errata witnesses
  for Theorems 2.5 and 2.9 of arXiv:2507.17246v1.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

noncomputable section

open SimpleGraph Finset

namespace EulerSombor

/-! ## 1. Definition and Basic Identities -/

/-- The edge weight function `√(a² + b² + ab)` for vertex degrees `a, b : ℕ`. -/
def eusWeight (a b : ℕ) : ℝ :=
  Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (a : ℝ) * (b : ℝ))

lemma eusWeight_comm (a b : ℕ) : eusWeight a b = eusWeight b a := by
  simp only [eusWeight]
  ring_nf

lemma eusWeight_nonneg (a b : ℕ) : 0 ≤ eusWeight a b :=
  Real.sqrt_nonneg _

lemma eusWeight_pos_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < eusWeight a b := by
  unfold eusWeight
  apply Real.sqrt_pos.mpr
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  positivity

lemma eusWeight_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    eusWeight a b ≤ eusWeight a' b' := by
  unfold eusWeight
  apply Real.sqrt_le_sqrt
  have ha' : (a : ℝ) ≤ a' := Nat.cast_le.mpr ha
  have hb' : (b : ℝ) ≤ b' := Nat.cast_le.mpr hb
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  nlinarith

/-- Symmetric lift of `eusWeight` on `Sym2 V`. -/
def edgeWeight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => eusWeight (G.degree u) (G.degree v),
    fun _ _ => eusWeight_comm _ _⟩

@[simp]
lemma edgeWeight_mk {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    edgeWeight G s(u, v) = eusWeight (G.degree u) (G.degree v) := rfl

/-- The Euler Sombor index `EUS(G) = ∑_{uv ∈ E(G)} √(d(u)² + d(v)² + d(u)d(v))`. -/
def eus {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ e ∈ G.edgeFinset, edgeWeight G e

lemma eus_congr_decidable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @eus V _ _ G d₁ = @eus V _ _ G d₂ := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h
  rfl

/-- Weighted handshaking identity: summing `w(u) + w(v)` over all edges `s(u, v) ∈ E(G)`
equals `∑ v, d(v) * w(v)`. -/
theorem sum_edge_add_eq_sum_degree_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => w u + w v, fun _ _ => add_comm _ _⟩ e) =
      ∑ v : V, (G.degree v : ℝ) * w v := by
  let f : Sym2 V → ℝ := Sym2.lift ⟨fun u v => w u + w v, fun _ _ => add_comm _ _⟩
  have h_edge : ∑ d : G.Dart, f d.edge = 2 * ∑ e ∈ G.edgeFinset, f e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge)
      (fun d _ => G.mem_edgeFinset.mpr d.edge_mem)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hcard : #{d : G.Dart | d.edge = e} = 2 :=
      G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he)
    have hconst : ∀ d ∈ univ.filter (fun d : G.Dart => d.edge = e), f d.edge = f e := by
      intro d hd
      rw [(Finset.mem_filter.mp hd).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  have h_dart_symm : ∑ d : G.Dart, w d.snd = ∑ d : G.Dart, w d.fst := by
    refine Fintype.sum_equiv (Equiv.mk Dart.symm Dart.symm Dart.symm_symm Dart.symm_symm)
      _ _ fun d => rfl
  have h_dart_sum : ∑ d : G.Dart, f d.edge = 2 * ∑ d : G.Dart, w d.fst := by
    have hfe : ∀ d : G.Dart, f d.edge = w d.fst + w d.snd := by
      intro d
      cases d with | mk p hp => cases p with | mk u v => rfl
    simp_rw [hfe, Finset.sum_add_distrib, h_dart_symm, two_mul]
  have h_fst : ∑ d : G.Dart, w d.fst = ∑ v : V, (G.degree v : ℝ) * w v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart => d.fst)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hcard : #{d : G.Dart | d.fst = v} = G.degree v :=
      G.dart_fst_fiber_card_eq_degree v
    have hconst : ∀ d ∈ univ.filter (fun d : G.Dart => d.fst = v), w d.fst = w v := by
      intro d hd
      rw [(Finset.mem_filter.mp hd).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
  linarith

/-- Isomorphic graphs have identical Euler Sombor index. -/
theorem Iso.eus_eq {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) : eus G = eus H := by
  unfold eus
  refine Finset.sum_bij (fun e _ => Sym2.map φ e) ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he ⊢
    rcases e with ⟨u, v⟩
    exact φ.map_rel_iff.mpr he
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective φ.injective h
  · intro e he
    rw [mem_edgeFinset] at he
    rcases e with ⟨u', v'⟩
    refine ⟨s(φ.symm u', φ.symm v'), mem_edgeFinset.mpr ?_, ?_⟩
    · exact φ.symm.map_rel_iff.mpr he
    · simp
  · intro e _
    rcases e with ⟨u, v⟩
    simp only [Sym2.map_mk, edgeWeight_mk, φ.degree_eq u, φ.degree_eq v]

/-! ## 2. Lemma 2.6 (`arXiv:2507.17246v1`): Subgraph & Edge-Addition Monotonicity -/

lemma degree_le_of_le {V : Type*} [Fintype V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) (v : V) :
    H.degree v ≤ G.degree v :=
  Finset.card_le_card fun w hw => by
    rw [mem_neighborFinset] at hw ⊢
    exact hHG hw

lemma degree_pos_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (h : G.Adj u v) : 0 < G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

theorem eus_le_of_le {V : Type*} [Fintype V] [DecidableEq V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) :
    eus H ≤ eus G := by
  unfold eus
  calc
    ∑ e ∈ H.edgeFinset, edgeWeight H e
      ≤ ∑ e ∈ H.edgeFinset, edgeWeight G e := by
        refine Finset.sum_le_sum fun e _ => ?_
        rcases e with ⟨u, v⟩
        exact eusWeight_mono (degree_le_of_le hHG u) (degree_le_of_le hHG v)
    _ ≤ ∑ e ∈ G.edgeFinset, edgeWeight G e := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_mono hHG) ?_
        intro e _ _
        rcases e with ⟨u, v⟩
        exact eusWeight_nonneg _ _

theorem eus_lt_of_lt {V : Type*} [Fintype V] [DecidableEq V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H < G) :
    eus H < eus G := by
  have hle : H ≤ G := hHG.le
  have hss : H.edgeFinset ⊂ G.edgeFinset := edgeFinset_strict_mono hHG
  obtain ⟨e₀, he₀G, he₀H⟩ := Finset.exists_of_ssubset hss
  have h1 : ∑ e ∈ H.edgeFinset, edgeWeight H e ≤ ∑ e ∈ H.edgeFinset, edgeWeight G e := by
    refine Finset.sum_le_sum fun e _ => ?_
    rcases e with ⟨u, v⟩
    exact eusWeight_mono (degree_le_of_le hle u) (degree_le_of_le hle v)
  have hpos : 0 < edgeWeight G e₀ := by
    rcases e₀ with ⟨u, v⟩
    have hadj : G.Adj u v := mem_edgeFinset.mp he₀G
    exact eusWeight_pos_of_pos (degree_pos_of_adj hadj) (degree_pos_of_adj hadj.symm)
  have h2 : ∑ e ∈ H.edgeFinset, edgeWeight G e < ∑ e ∈ G.edgeFinset, edgeWeight G e := by
    have hsplit : ∑ e ∈ G.edgeFinset, edgeWeight G e =
        (∑ e ∈ G.edgeFinset.erase e₀, edgeWeight G e) + edgeWeight G e₀ := by
      rw [← Finset.sum_erase_add _ _ he₀G]
    rw [hsplit]
    have hsub : H.edgeFinset ⊆ G.edgeFinset.erase e₀ :=
      Finset.subset_erase.mpr ⟨edgeFinset_mono hle, he₀H⟩
    have hsum : ∑ e ∈ H.edgeFinset, edgeWeight G e ≤ ∑ e ∈ G.edgeFinset.erase e₀, edgeWeight G e := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro e _ _
      rcases e with ⟨u, v⟩
      exact eusWeight_nonneg _ _
    linarith
  unfold eus
  linarith

theorem eus_eq_iff_eq_of_le {V : Type*} [Fintype V] [DecidableEq V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) :
    eus H = eus G ↔ H = G := by
  constructor
  · intro heq
    by_contra hne
    exact absurd heq (ne_of_lt (eus_lt_of_lt (lt_of_le_of_ne hHG hne)))
  · rintro rfl
    exact eus_congr_decidable _ _ _

/-- Lemma 2.6 of Das & Bera (`arXiv:2507.17246v1`): adding any missing edge strictly increases `EUS`. -/
theorem eus_lt_add_edge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hadj : ¬G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    eus G < eus (G ⊔ SimpleGraph.edge u v) := by
  apply eus_lt_of_lt
  refine lt_of_le_of_ne le_sup_left ?_
  intro heq
  have h1 : (G ⊔ SimpleGraph.edge u v).Adj u v :=
    Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
  rw [← heq] at h1
  exact hadj h1

/-! ## 3. Resolution of Open Problem 3 (`arXiv:2507.17246v1`, Section 3):
Maximal Chemical Unicyclic Graphs -/

/-- A finite simple graph is unicyclic if it is connected and has `|E(G)| = |V(G)|`. -/
def IsUnicyclic {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ #G.edgeFinset = Fintype.card V

/-- A graph is chemical (molecular) if its maximum vertex degree is at most 4. -/
def IsChemical {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v ≤ 4

lemma IsUnicyclic.not_isAcyclic {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsUnicyclic G) : ¬G.IsAcyclic := by
  intro hacyc
  have ht : G.IsTree := ⟨hG.1, hacyc⟩
  have hcard : #G.edgeFinset + 1 = Fintype.card V := by
    convert ht.card_edgeFinset
  have hpos := Fintype.card_pos_iff.mpr hG.1.nonempty
  have h2 := hG.2
  omega

lemma connected_degree_pos_of_nontrivial {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] (v : V) : 0 < G.degree v := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG w v
  have hnil : ¬p.Nil := Walk.not_nil_of_ne hw
  exact degree_pos_of_adj (p.adj_penultimate hnil).symm

lemma connected_not_adj_both_degree_one {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    {u v : V} (hadj : G.Adj u v) (hu : G.degree u = 1) (hv : G.degree v = 1) : False := by
  have hle : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
  have hcard : ({u, v} : Finset V).card < Fintype.card V := by omega
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ ({u, v} : Finset V) := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ ⊆ ({u, v} : Finset V) := fun x _ => hall x
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_univ] at hcard_le
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨x, _, huniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hu
  have hxv : x = v := (huniq v hadj).symm
  obtain ⟨y, _, huniq_v⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hv
  have hyu : y = u := (huniq_v u hadj.symm).symm
  obtain ⟨q, hq⟩ := hG.exists_isPath u w
  cases q with
  | nil => exact hw.1 rfl
  | @cons _ s _ hus q' =>
    have hsv : s = v := (huniq s hus).trans hxv
    subst hsv
    cases q' with
    | nil => exact hw.2 rfl
    | @cons _ t _ hvt q'' =>
      have htu : t = u := (huniq_v t hvt).trans hyu
      subst htu
      have hnd := hq.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inr q''.start_mem_support)

/-- Vertex potential for the chemical unicyclic maximization proof. -/
def wPot : ℕ → ℝ
  | 1 => Real.sqrt 21 - 2 * Real.sqrt 3
  | 2 => Real.sqrt 28 - 2 * Real.sqrt 3
  | 3 => Real.sqrt 37 - 2 * Real.sqrt 3
  | 4 => 2 * Real.sqrt 3
  | _ => 0

lemma eusWeight_1_1_lt : eusWeight 1 1 < wPot 1 + wPot 1 := by
  simp only [eusWeight, wPot]
  norm_num
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsq : (Real.sqrt 3 + 4 * Real.sqrt 3) ^ 2 < (2 * Real.sqrt 21) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num)]
  nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 21]

lemma eusWeight_2_1_lt : eusWeight 2 1 < wPot 2 + wPot 1 := by
  simp only [eusWeight, wPot]
  norm_num
  have h28 : Real.sqrt 28 = 2 * Real.sqrt 7 := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h28]
  have h147 : (10 : ℝ) < Real.sqrt 147 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hmul : Real.sqrt 7 * Real.sqrt 21 = Real.sqrt 147 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq : (4 * Real.sqrt 3) ^ 2 < (Real.sqrt 7 + Real.sqrt 21) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num)]
  nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 7, Real.sqrt_nonneg 21]

lemma eusWeight_2_2_lt : eusWeight 2 2 < wPot 2 + wPot 2 := by
  simp only [eusWeight, wPot]
  norm_num
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h12]
  have hsq : (6 * Real.sqrt 3) ^ 2 < (2 * Real.sqrt 28) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 28 by norm_num)]
  nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 28]

lemma eusWeight_3_1_lt : eusWeight 3 1 < wPot 3 + wPot 1 := by
  simp only [eusWeight, wPot]
  norm_num
  have hmul1 : Real.sqrt 13 * Real.sqrt 3 = Real.sqrt 39 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hmul2 : Real.sqrt 37 * Real.sqrt 21 = Real.sqrt 777 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hlt : Real.sqrt 39 < 6.25 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hstep : 3 + 8 * Real.sqrt 39 < 2 * Real.sqrt 777 := by
    have hsq : (3 + 8 * Real.sqrt 39) ^ 2 < (2 * Real.sqrt 777) ^ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 39 by norm_num),
        Real.sq_sqrt (show (0 : ℝ) ≤ 777 by norm_num)]
    nlinarith [Real.sqrt_nonneg 39, Real.sqrt_nonneg 777]
  have hsq : (Real.sqrt 13 + 4 * Real.sqrt 3) ^ 2 < (Real.sqrt 37 + Real.sqrt 21) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 37 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num)]
  nlinarith [Real.sqrt_nonneg 13, Real.sqrt_nonneg 3, Real.sqrt_nonneg 37, Real.sqrt_nonneg 21]

lemma eusWeight_3_2_lt : eusWeight 3 2 < wPot 3 + wPot 2 := by
  simp only [eusWeight, wPot]
  norm_num
  have hmul1 : Real.sqrt 19 * Real.sqrt 3 = Real.sqrt 57 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hmul2 : Real.sqrt 37 * Real.sqrt 28 = Real.sqrt 1036 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hlt : Real.sqrt 57 < 7.6 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hstep : 2 + 8 * Real.sqrt 57 < 2 * Real.sqrt 1036 := by
    have hsq : (2 + 8 * Real.sqrt 57) ^ 2 < (2 * Real.sqrt 1036) ^ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 57 by norm_num),
        Real.sq_sqrt (show (0 : ℝ) ≤ 1036 by norm_num)]
    nlinarith [Real.sqrt_nonneg 57, Real.sqrt_nonneg 1036]
  have hsq : (Real.sqrt 19 + 4 * Real.sqrt 3) ^ 2 < (Real.sqrt 37 + Real.sqrt 28) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 19 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 37 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 28 by norm_num)]
  nlinarith [Real.sqrt_nonneg 19, Real.sqrt_nonneg 3, Real.sqrt_nonneg 37, Real.sqrt_nonneg 28]

lemma eusWeight_3_3_lt : eusWeight 3 3 < wPot 3 + wPot 3 := by
  simp only [eusWeight, wPot]
  norm_num
  have h27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
    rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h27]
  have hsq : (7 * Real.sqrt 3) ^ 2 < (2 * Real.sqrt 37) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 37 by norm_num)]
  nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 37]

lemma eusWeight_four_eq {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    eusWeight 4 j = wPot 4 + wPot j := by
  interval_cases j <;> simp [eusWeight, wPot]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
    rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring

lemma eusWeight_le_wPot {i j : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    eusWeight i j ≤ wPot i + wPot j := by
  interval_cases i <;> interval_cases j
  · exact eusWeight_1_1_lt.le
  · rw [eusWeight_comm, add_comm]; exact eusWeight_2_1_lt.le
  · rw [eusWeight_comm, add_comm]; exact eusWeight_3_1_lt.le
  · rw [eusWeight_comm, add_comm]; exact (eusWeight_four_eq (by omega) (by omega)).le
  · exact eusWeight_2_1_lt.le
  · exact eusWeight_2_2_lt.le
  · rw [eusWeight_comm, add_comm]; exact eusWeight_3_2_lt.le
  · rw [eusWeight_comm, add_comm]; exact (eusWeight_four_eq (by omega) (by omega)).le
  · exact eusWeight_3_1_lt.le
  · exact eusWeight_3_2_lt.le
  · exact eusWeight_3_3_lt.le
  · rw [eusWeight_comm, add_comm]; exact (eusWeight_four_eq (by omega) (by omega)).le
  · exact (eusWeight_four_eq (by omega) (by omega)).le
  · exact (eusWeight_four_eq (by omega) (by omega)).le
  · exact (eusWeight_four_eq (by omega) (by omega)).le
  · exact (eusWeight_four_eq (by omega) (by omega)).le

lemma eusWeight_lt_wPot_of_le_three {i j : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    eusWeight i j < wPot i + wPot j := by
  interval_cases i <;> interval_cases j
  · exact eusWeight_1_1_lt
  · rw [eusWeight_comm, add_comm]; exact eusWeight_2_1_lt
  · rw [eusWeight_comm, add_comm]; exact eusWeight_3_1_lt
  · exact eusWeight_2_1_lt
  · exact eusWeight_2_2_lt
  · rw [eusWeight_comm, add_comm]; exact eusWeight_3_2_lt
  · exact eusWeight_3_1_lt
  · exact eusWeight_3_2_lt
  · exact eusWeight_3_3_lt

lemma eusWeight_eq_wPot_iff {i j : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    eusWeight i j = wPot i + wPot j ↔ i = 4 ∨ j = 4 := by
  constructor
  · intro heq
    by_contra h
    push Not at h
    exact absurd heq (ne_of_lt (eusWeight_lt_wPot_of_le_three hi1 (by omega) hj1 (by omega)))
  · rintro (rfl | rfl)
    · exact eusWeight_four_eq hj1 hj4
    · rw [eusWeight_comm, add_comm]; exact eusWeight_four_eq hi1 hi4

/-- Slope and penalty constants for chemical unicyclic maximization. -/
def chemSlope : ℝ := (4 * Real.sqrt 3 + 2 * Real.sqrt 21) / 3
def delta2 : ℝ := chemSlope - (2 * Real.sqrt 28 - 4 * Real.sqrt 3)
def delta3 : ℝ := 2 * chemSlope - (3 * Real.sqrt 37 + Real.sqrt 21 - 8 * Real.sqrt 3)

lemma delta2_pos : 0 < delta2 := by
  unfold delta2 chemSlope
  have h28 : Real.sqrt 28 = 2 * Real.sqrt 7 := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hmul : Real.sqrt 3 * Real.sqrt 21 = 3 * Real.sqrt 7 := by
    rw [← Real.sqrt_mul (by norm_num), show (3 * 21 : ℝ) = 3 ^ 2 * 7 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h7 : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (12 * Real.sqrt 7) ^ 2 < (16 * Real.sqrt 3 + 2 * Real.sqrt 21) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)]
  have hlt : 12 * Real.sqrt 7 < 16 * Real.sqrt 3 + 2 * Real.sqrt 21 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 21, Real.sqrt_nonneg 7]
  rw [h28]
  linarith

lemma delta3_pos : 0 < delta3 := by
  unfold delta3 chemSlope
  have hsq : (9 * Real.sqrt 37) ^ 2 < (32 * Real.sqrt 3 + Real.sqrt 21) ^ 2 := by
    have hmul : 0 ≤ Real.sqrt 3 * Real.sqrt 21 := by positivity
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 37 by norm_num)]
  have hlt : 9 * Real.sqrt 37 < 32 * Real.sqrt 3 + Real.sqrt 21 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 21, Real.sqrt_nonneg 37]
  linarith

lemma delta2_lt_two_delta3 : delta2 < 2 * delta3 := by
  unfold delta2 delta3 chemSlope
  have h28 : Real.sqrt 28 = 2 * Real.sqrt 7 := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hmul : Real.sqrt 3 * Real.sqrt 7 = Real.sqrt 21 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h21 : (4 : ℝ) < Real.sqrt 21 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq : (3 * Real.sqrt 37) ^ 2 < (8 * Real.sqrt 3 + 2 * Real.sqrt 7) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 37 by norm_num)]
  have hlt : 3 * Real.sqrt 37 < 8 * Real.sqrt 3 + 2 * Real.sqrt 7 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 7, Real.sqrt_nonneg 37]
  rw [h28]
  linarith

lemma delta3_lt_two_delta2 : delta3 < 2 * delta2 := by
  unfold delta2 delta3 chemSlope
  have h28 : Real.sqrt 28 = 2 * Real.sqrt 7 := by
    rw [show (28 : ℝ) = 2 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hmul : Real.sqrt 21 * Real.sqrt 37 = Real.sqrt 777 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h777 : (20 : ℝ) < Real.sqrt 777 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq : (8 * Real.sqrt 7) ^ 2 < (Real.sqrt 21 + 3 * Real.sqrt 37) ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 37 by norm_num)]
  have hlt : 8 * Real.sqrt 7 < Real.sqrt 21 + 3 * Real.sqrt 37 := by
    nlinarith [Real.sqrt_nonneg 7, Real.sqrt_nonneg 21, Real.sqrt_nonneg 37]
  rw [h28]
  linarith

/-- Degree counts `(n₁, n₂, n₃, n₄)` for a chemical graph. -/
def degCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : ℕ :=
  #{v : V | G.degree v = d}

/-- Exact vertex-potential formula in terms of degree counts `(n₁, n₂, n₃, n₄)`. -/
theorem sum_degree_wPot_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (huni : IsUnicyclic G) (hchem : IsChemical G) (hn : 3 ≤ Fintype.card V) :
    let n := Fintype.card V
    let n₁ := degCount G 1
    let n₂ := degCount G 2
    let n₃ := degCount G 3
    let n₄ := degCount G 4
    n₁ + n₂ + n₃ + n₄ = n ∧
    n₁ = n₃ + 2 * n₄ ∧
    n₂ + 2 * n₃ + 3 * n₄ = n ∧
    (∑ v : V, (G.degree v : ℝ) * wPot (G.degree v)) =
      chemSlope * n - delta2 * n₂ - delta3 * n₃ := by
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let n := Fintype.card V
  let n₁ := degCount G 1
  let n₂ := degCount G 2
  let n₃ := degCount G 3
  let n₄ := degCount G 4
  have hdeg_range : ∀ v : V, G.degree v ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    intro v
    have hpos := connected_degree_pos_of_nontrivial huni.1 v
    have hle := hchem v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hpart : n₁ + n₂ + n₃ + n₄ = n := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun v : V => G.degree v) (s := Finset.univ)
      (t := {1, 2, 3, 4}) fun v _ => by simpa using hdeg_range v
    rw [Finset.card_univ] at hsum
    have h14 : ∑ d ∈ ({1, 2, 3, 4} : Finset ℕ), #{v : V | G.degree v = d} =
        n₁ + n₂ + n₃ + n₄ := by
      simp only [degCount, n₁, n₂, n₃, n₄, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
        Finset.sum_singleton]
      ring
    linarith
  have hdeg_sum_nat : ∑ v : V, G.degree v = 2 * n := by
    rw [G.sum_degrees_eq_twice_card_edges, huni.2]
  have hdeg_decomp : ∑ v : V, G.degree v = n₁ + 2 * n₂ + 3 * n₃ + 4 * n₄ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : V => G.degree v) (s := Finset.univ)
      (t := ({1, 2, 3, 4} : Finset ℕ)) (fun v _ => by simpa using hdeg_range v)]
    have hcongr : ∀ d ∈ ({1, 2, 3, 4} : Finset ℕ),
        ∑ v ∈ Finset.univ.filter (fun v : V => G.degree v = d), G.degree v = d * degCount G d := by
      intro d _
      have hc : ∀ v ∈ Finset.univ.filter (fun v : V => G.degree v = d), G.degree v = d :=
        fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    rw [Finset.sum_congr rfl hcongr]
    simp only [degCount, n₁, n₂, n₃, n₄, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton]
    ring
  have hn1 : n₁ = n₃ + 2 * n₄ := by omega
  have hn_mod : n₂ + 2 * n₃ + 3 * n₄ = n := by omega
  refine ⟨hpart, hn1, hn_mod, ?_⟩
  have hw_decomp : (∑ v : V, (G.degree v : ℝ) * wPot (G.degree v)) =
      (n₁ : ℝ) * wPot 1 + 2 * (n₂ : ℝ) * wPot 2 + 3 * (n₃ : ℝ) * wPot 3 + 4 * (n₄ : ℝ) * wPot 4 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : V => G.degree v) (s := Finset.univ)
      (t := ({1, 2, 3, 4} : Finset ℕ)) (fun v _ => by simpa using hdeg_range v)]
    have hcongr : ∀ d ∈ ({1, 2, 3, 4} : Finset ℕ),
        ∑ v ∈ Finset.univ.filter (fun v : V => G.degree v = d), (G.degree v : ℝ) * wPot (G.degree v) =
          (degCount G d : ℝ) * ((d : ℝ) * wPot d) := by
      intro d _
      have hc : ∀ v ∈ Finset.univ.filter (fun v : V => G.degree v = d),
          (G.degree v : ℝ) * wPot (G.degree v) = (d : ℝ) * wPot d := by
        intro v hv
        rw [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [Finset.sum_congr rfl hcongr]
    simp only [degCount, n₁, n₂, n₃, n₄, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton]
    push_cast
    ring
  rw [hw_decomp]
  have hn1R : (n₁ : ℝ) = n₃ + 2 * n₄ := by exact_mod_cast hn1
  have hnR : (n : ℝ) = n₂ + 2 * n₃ + 3 * n₄ := by exact_mod_cast hn_mod.symm
  rw [hn1R, hnR]
  unfold delta2 delta3 chemSlope wPot
  norm_num
  ring

/-- Core non-leaf size bound: in a connected unicyclic graph of order `n ≥ 3`,
there are at least 3 vertices of degree `≥ 2`. -/
lemma three_le_card_nonleaves {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (huni : IsUnicyclic G) (hn : 3 ≤ Fintype.card V) :
    3 ≤ #{v : V | 2 ≤ G.degree v} := by
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let S : Finset V := Finset.univ.filter (fun v : V => 2 ≤ G.degree v)
  let L : Finset V := Finset.univ.filter (fun v : V => G.degree v = 1)
  have hpart : #S + #L = Fintype.card V := by
    have hdisj : Disjoint S L := by
      rw [Finset.disjoint_filter]
      intro v _ hv1 hv2; omega
    have hunion : S ∪ L = Finset.univ := by
      ext v
      simp only [S, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have hpos := connected_degree_pos_of_nontrivial huni.1 v
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  let EL : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∃ v ∈ L, v ∈ e)
  let ES : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)
  have hdisjE : Disjoint ES EL := by
    rw [Finset.disjoint_filter]
    intro e _ hES ⟨v, hvL, hv_mem⟩
    have hvS := hES v hv_mem
    simp only [S, L, Finset.mem_filter] at hvS hvL
    omega
  have hunionE : ES ∪ EL = G.edgeFinset := by
    ext e
    simp only [ES, EL, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro he
      rcases e with ⟨u, v⟩
      by_cases hu : u ∈ S
      · by_cases hv : v ∈ S
        · left
          refine ⟨he, fun x hx => ?_⟩
          simp only [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> assumption
        · right
          refine ⟨he, v, ?_, Sym2.mem_mk_right u v⟩
          have hpos := connected_degree_pos_of_nontrivial huni.1 v
          simp only [S, L, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          omega
      · right
        refine ⟨he, u, ?_, Sym2.mem_mk_left u v⟩
        have hpos := connected_degree_pos_of_nontrivial huni.1 u
        simp only [S, L, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        omega
  have hEL_le : #EL ≤ #L := by
    have hsurj : EL ⊆ L.image (fun v =>
        if h : ∃ w, G.Adj v w then s(v, h.choose) else s(v, v)) := by
      intro e he
      obtain ⟨heG, v, hvL, hv_mem⟩ := Finset.mem_filter.mp he
      refine Finset.mem_image.mpr ⟨v, hvL, ?_⟩
      rcases e with ⟨a, b⟩
      have hadj : G.Adj a b := mem_edgeFinset.mp heG
      have hv1 : G.degree v = 1 := (Finset.mem_filter.mp hvL).2
      obtain ⟨w0, hw0, hwuniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hv1
      have hex : ∃ w, G.Adj v w := ⟨w0, hw0⟩
      rw [dif_pos hex]
      have hch : hex.choose = w0 := hwuniq _ hex.choose_spec
      rw [hch]
      simp only [Sym2.mem_iff] at hv_mem
      rcases hv_mem with rfl | rfl
      · rw [hwuniq b hadj]
      · rw [hwuniq a hadj.symm, Sym2.eq_swap]
    exact (Finset.card_le_card hsurj).trans Finset.card_image_le
  have hES_le : #ES ≤ (#S).choose 2 := by
    let G_S : SimpleGraph S := G.induce (S : Set V)
    have hsub : ES ⊆ G_S.edgeFinset.image (Sym2.map Subtype.val) := by
      intro e he
      obtain ⟨heG, hES⟩ := Finset.mem_filter.mp he
      rcases e with ⟨u, v⟩
      have hu : u ∈ S := hES u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := hES v (Sym2.mem_mk_right u v)
      have hadj : G_S.Adj ⟨u, hu⟩ ⟨v, hv⟩ := mem_edgeFinset.mp heG
      refine Finset.mem_image.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr hadj, by simp⟩
    calc
      #ES ≤ #(G_S.edgeFinset.image (Sym2.map Subtype.val)) := Finset.card_le_card hsub
      _ ≤ #G_S.edgeFinset := Finset.card_image_le
      _ ≤ (Fintype.card S).choose 2 := G_S.card_edgeFinset_le_card_choose_two
      _ = (#S).choose 2 := by simp [Fintype.card_coe]
  have htotal : Fintype.card V ≤ #ES + #EL := by
    rw [← huni.2, ← hunionE, Finset.card_union_of_disjoint hdisjE]
  have hcS : #S ≤ (#S).choose 2 := by omega
  by_contra hlt
  have hltS : #S < 3 := by simpa [S] using Nat.lt_of_not_le hlt
  have hcases : #S = 0 ∨ #S = 1 ∨ #S = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · obtain ⟨v0⟩ := huni.1.nonempty
    have hv0_pos : 0 < G.degree v0 := connected_degree_pos_of_nontrivial huni.1 v0
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp h0
    have hv0_notS : v0 ∉ S := hS_empty ▸ Finset.notMem_empty v0
    have hv0_1 : G.degree v0 = 1 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv0_notS; omega
    obtain ⟨w0, hw0, _⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hv0_1
    have hw0_pos : 0 < G.degree w0 := connected_degree_pos_of_nontrivial huni.1 w0
    have hw0_notS : w0 ∉ S := hS_empty ▸ Finset.notMem_empty w0
    have hw0_1 : G.degree w0 = 1 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw0_notS; omega
    exact connected_not_adj_both_degree_one huni.1 hn hw0 hv0_1 hw0_1
  · rw [h1] at hcS; simp at hcS
  · rw [h2] at hcS; simp at hcS

/-! ### 3.1 Master Potential Inequality and Exact Small-Core Formula -/

private lemma sqrt_bounds_helper {x lo hi : ℝ} (hlo0 : 0 ≤ lo) (hlo : lo ^ 2 < x) (hhi : x < hi ^ 2)
    (hhi0 : 0 < hi) : lo < Real.sqrt x ∧ Real.sqrt x < hi :=
  ⟨(Real.lt_sqrt hlo0).mpr hlo, (Real.sqrt_lt' hhi0).mpr hhi⟩

lemma sqrt3_bounds : (1.732 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.733 :=
  sqrt_bounds_helper (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma sqrt7_bounds : (2.645 : ℝ) < Real.sqrt 7 ∧ Real.sqrt 7 < 2.646 :=
  sqrt_bounds_helper (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma sqrt13_bounds : (3.605 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < 3.606 :=
  sqrt_bounds_helper (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma sqrt19_bounds : (4.358 : ℝ) < Real.sqrt 19 ∧ Real.sqrt 19 < 4.359 :=
  sqrt_bounds_helper (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma sqrt21_bounds : (4.582 : ℝ) < Real.sqrt 21 ∧ Real.sqrt 21 < 4.583 :=
  sqrt_bounds_helper (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma sqrt28_bounds : (5.291 : ℝ) < Real.sqrt 28 ∧ Real.sqrt 28 < 5.292 :=
  sqrt_bounds_helper (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma sqrt37_bounds : (6.082 : ℝ) < Real.sqrt 37 ∧ Real.sqrt 37 < 6.083 :=
  sqrt_bounds_helper (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma eus_le_sum_wPot {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (huni : IsUnicyclic G) (hchem : IsChemical G) (hn : 3 ≤ Fintype.card V) :
    eus G ≤ chemSlope * (Fintype.card V) - delta2 * (degCount G 2) - delta3 * (degCount G 3) := by
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let w : V → ℝ := fun v => wPot (G.degree v)
  have hsum := sum_edge_add_eq_sum_degree_mul G w
  have hedge : ∀ e ∈ G.edgeFinset, edgeWeight G e ≤
      Sym2.lift ⟨fun u v => w u + w v, fun _ _ => add_comm _ _⟩ e := by
    intro e he
    rcases e with ⟨u, v⟩
    simp only [edgeWeight_mk, Sym2.lift_mk, w]
    exact eusWeight_le_wPot (connected_degree_pos_of_nontrivial huni.1 u) (hchem u)
      (connected_degree_pos_of_nontrivial huni.1 v) (hchem v)
  have hle := Finset.sum_le_sum hedge
  rw [hsum] at hle
  obtain ⟨_, _, _, hpot⟩ := sum_degree_wPot_eq G huni hchem hn
  unfold eus
  linarith

lemma eus_eq_sum_wPot_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (huni : IsUnicyclic G) (hchem : IsChemical G) (hn : 3 ≤ Fintype.card V) :
    eus G = chemSlope * (Fintype.card V) - delta2 * (degCount G 2) - delta3 * (degCount G 3) ↔
      ∀ e ∈ G.edgeFinset, ∃ v ∈ e, G.degree v = 4 := by
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let w : V → ℝ := fun v => wPot (G.degree v)
  let liftW : Sym2 V → ℝ := Sym2.lift ⟨fun u v => w u + w v, fun _ _ => add_comm _ _⟩
  have hsum := sum_edge_add_eq_sum_degree_mul G w
  obtain ⟨_, _, _, hpot⟩ := sum_degree_wPot_eq G huni hchem hn
  have hdiff : chemSlope * (Fintype.card V) - delta2 * (degCount G 2) - delta3 * (degCount G 3) -
      eus G = ∑ e ∈ G.edgeFinset, (liftW e - edgeWeight G e) := by
    rw [← hpot, ← hsum, Finset.sum_sub_distrib]
    rfl
  have hnonneg : ∀ e ∈ G.edgeFinset, 0 ≤ liftW e - edgeWeight G e := by
    intro e _
    rcases e with ⟨u, v⟩
    simp only [liftW, edgeWeight_mk, Sym2.lift_mk, w, sub_nonneg]
    exact eusWeight_le_wPot (connected_degree_pos_of_nontrivial huni.1 u) (hchem u)
      (connected_degree_pos_of_nontrivial huni.1 v) (hchem v)
  rw [show eus G = chemSlope * (Fintype.card V) - delta2 * (degCount G 2) - delta3 * (degCount G 3) ↔
      chemSlope * (Fintype.card V) - delta2 * (degCount G 2) - delta3 * (degCount G 3) - eus G = 0 by
      constructor <;> intro h <;> linarith]
  rw [hdiff, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine forall₂_congr fun e he => ?_
  rcases e with ⟨u, v⟩
  simp only [liftW, edgeWeight_mk, Sym2.lift_mk, w]
  rw [sub_eq_zero, eq_comm, eusWeight_eq_wPot_iff (connected_degree_pos_of_nontrivial huni.1 u) (hchem u)
    (connected_degree_pos_of_nontrivial huni.1 v) (hchem v)]
  simp [Sym2.mem_iff]

/-- Exact formula for `eus G` when there are exactly 3 non-pendant vertices (`#{v | 2 ≤ deg v} = 3`). -/
lemma eus_of_card_nonleaves_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (huni : IsUnicyclic G) (hn : 3 ≤ Fintype.card V)
    (h3 : #{v : V | 2 ≤ G.degree v} = 3) :
    ∃ (a b c : V), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ({a, b, c} : Finset V) = Finset.univ.filter (fun v => 2 ≤ G.degree v) ∧
      eus G = eusWeight (G.degree a) (G.degree b) +
              eusWeight (G.degree a) (G.degree c) +
              eusWeight (G.degree b) (G.degree c) +
              ((G.degree a - 2 : ℕ) : ℝ) * eusWeight (G.degree a) 1 +
              ((G.degree b - 2 : ℕ) : ℝ) * eusWeight (G.degree b) 1 +
              ((G.degree c - 2 : ℕ) : ℝ) * eusWeight (G.degree c) 1 := by
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let S : Finset V := Finset.univ.filter (fun v : V => 2 ≤ G.degree v)
  let L : Finset V := Finset.univ.filter (fun v : V => G.degree v = 1)
  have hS3 : #S = 3 := h3
  have hpart : #S + #L = Fintype.card V := by
    have hdisj : Disjoint S L := by
      rw [Finset.disjoint_filter]
      intro v _ hv1 hv2; omega
    have hunion : S ∪ L = Finset.univ := by
      ext v
      simp only [S, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := connected_degree_pos_of_nontrivial huni.1 v
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  let EL : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∃ v ∈ L, v ∈ e)
  let ES : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)
  have hdisjE : Disjoint ES EL := by
    rw [Finset.disjoint_filter]
    intro e _ hES ⟨v, hvL, hv_mem⟩
    have hvS := hES v hv_mem
    simp only [S, L, Finset.mem_filter] at hvS hvL
    omega
  have hunionE : ES ∪ EL = G.edgeFinset := by
    ext e
    simp only [ES, EL, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro he
      rcases e with ⟨u, v⟩
      by_cases hu : u ∈ S
      · by_cases hv : v ∈ S
        · left; refine ⟨he, fun x hx => ?_⟩
          simp only [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> assumption
        · right; refine ⟨he, v, ?_, Sym2.mem_mk_right u v⟩
          have := connected_degree_pos_of_nontrivial huni.1 v
          simp only [S, L, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega
      · right; refine ⟨he, u, ?_, Sym2.mem_mk_left u v⟩
        have := connected_degree_pos_of_nontrivial huni.1 u
        simp only [S, L, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega
  have hEL_le : #EL ≤ #L := by
    have hsurj : EL ⊆ L.image (fun v =>
        if h : ∃ w, G.Adj v w then s(v, h.choose) else s(v, v)) := by
      intro e he
      obtain ⟨heG, v, hvL, hv_mem⟩ := Finset.mem_filter.mp he
      refine Finset.mem_image.mpr ⟨v, hvL, ?_⟩
      rcases e with ⟨x, y⟩
      have hadj : G.Adj x y := mem_edgeFinset.mp heG
      have hv1 : G.degree v = 1 := (Finset.mem_filter.mp hvL).2
      obtain ⟨w0, hw0, hwuniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hv1
      have hex : ∃ w, G.Adj v w := ⟨w0, hw0⟩
      rw [dif_pos hex]
      rw [hwuniq _ hex.choose_spec]
      simp only [Sym2.mem_iff] at hv_mem
      rcases hv_mem with rfl | rfl
      · rw [hwuniq y hadj]
      · rw [hwuniq x hadj.symm, Sym2.eq_swap]
    exact (Finset.card_le_card hsurj).trans Finset.card_image_le
  let G_S : SimpleGraph S := G.induce (S : Set V)
  have hES_sub : ES ⊆ G_S.edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    obtain ⟨heG, hES⟩ := Finset.mem_filter.mp he
    rcases e with ⟨u, v⟩
    have hu : u ∈ S := hES u (Sym2.mem_mk_left u v)
    have hv : v ∈ S := hES v (Sym2.mem_mk_right u v)
    have hadj : G_S.Adj ⟨u, hu⟩ ⟨v, hv⟩ := mem_edgeFinset.mp heG
    refine Finset.mem_image.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr hadj, by simp⟩
  have hES_le : #ES ≤ 3 := by
    calc #ES ≤ #(G_S.edgeFinset.image (Sym2.map Subtype.val)) := Finset.card_le_card hES_sub
      _ ≤ #G_S.edgeFinset := Finset.card_image_le
      _ ≤ (Fintype.card S).choose 2 := G_S.card_edgeFinset_le_card_choose_two
      _ = 3 := by simp [Fintype.card_coe, hS3]
  have htotal : #ES + #EL = #S + #L := by
    rw [← Finset.card_union_of_disjoint hdisjE, hunionE, huni.2, hpart]
  have hES3 : #ES = 3 := by omega
  have hEL_eq : #EL = #L := by omega
  have hGS_card : #G_S.edgeFinset = 3 := by
    have h1 : 3 ≤ #G_S.edgeFinset := by
      calc 3 = #ES := hES3.symm
        _ ≤ #(G_S.edgeFinset.image (Sym2.map Subtype.val)) := Finset.card_le_card hES_sub
        _ ≤ #G_S.edgeFinset := Finset.card_image_le
    have h2 : #G_S.edgeFinset ≤ 3 := by
      calc #G_S.edgeFinset ≤ (Fintype.card S).choose 2 := G_S.card_edgeFinset_le_card_choose_two
        _ = 3 := by simp [Fintype.card_coe, hS3]
    omega
  have hGS_top : G_S = ⊤ := by
    rw [← SimpleGraph.edgeFinset_inj]
    refine Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono le_top) ?_
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe, hS3, hGS_card]
    norm_num
  have hS_adj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v := by
    intro u hu v hv huv
    have htop : (⊤ : SimpleGraph S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := fun h => huv (congrArg Subtype.val h)
    rw [← hGS_top] at htop
    exact htop
  -- Extract the 3 distinct vertices of S
  obtain ⟨a, b, c, hab, hac, hbc, hS_eq⟩ := Finset.card_eq_three.mp hS3
  have haS : a ∈ S := by rw [hS_eq]; simp
  have hbS : b ∈ S := by rw [hS_eq]; simp
  have hcS : c ∈ S := by rw [hS_eq]; simp
  have hadj_ab : G.Adj a b := hS_adj a haS b hbS hab
  have hadj_ac : G.Adj a c := hS_adj a haS c hcS hac
  have hadj_bc : G.Adj b c := hS_adj b hbS c hcS hbc
  have hES_eq : ES = {s(a, b), s(a, c), s(b, c)} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e he
      obtain ⟨_, hES⟩ := Finset.mem_filter.mp he
      rcases e with ⟨u, v⟩
      have hne : u ≠ v := (mem_edgeFinset.mp (Finset.mem_filter.mp he).1).ne
      have hu : u ∈ ({a, b, c} : Finset V) := by rw [← hS_eq]; exact hES u (Sym2.mem_mk_left u v)
      have hv : v ∈ ({a, b, c} : Finset V) := by rw [← hS_eq]; exact hES v (Sym2.mem_mk_right u v)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals try exact absurd rfl hne
      · left; rfl
      · right; left; rfl
      · left; exact Sym2.eq_swap
      · right; right; rfl
      · right; left; exact Sym2.eq_swap
      · right; right; exact Sym2.eq_swap
    · rw [hES3]
      have hcard3 : #{s(a, b), s(a, c), s(b, c)} = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · rw [ne_eq, Sym2.eq_iff]; tauto
        · rw [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff]; tauto
      rw [hcard3]
  have hsum_ES : ∑ e ∈ ES, edgeWeight G e =
      eusWeight (G.degree a) (G.degree b) + eusWeight (G.degree a) (G.degree c) +
        eusWeight (G.degree b) (G.degree c) := by
    rw [hES_eq]
    rw [Finset.sum_insert (by rw [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff]; tauto),
      Finset.sum_insert (by rw [Finset.mem_singleton, Sym2.eq_iff]; tauto),
      Finset.sum_singleton]
    simp only [edgeWeight_mk]
    ring
  -- Now evaluate ∑ e ∈ EL, edgeWeight G e by splitting L according to unique neighbor in S!
  have hleaf_nbr : ∀ x ∈ L, ∃! u : V, G.Adj x u := by
    intro x hx
    exact G.degree_eq_one_iff_existsUnique_adj.mp (Finset.mem_filter.mp hx).2
  have hnbr_in_S : ∀ x ∈ L, ∀ u, G.Adj x u → u ∈ S := by
    intro x hx u hadj
    by_contra huS
    have hu1 : G.degree u = 1 := by
      have := connected_degree_pos_of_nontrivial huni.1 u
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huS; omega
    exact connected_not_adj_both_degree_one huni.1 hn hadj (Finset.mem_filter.mp hx).2 hu1
  have hEL_sum : ∑ e ∈ EL, edgeWeight G e =
      ((G.degree a - 2 : ℕ) : ℝ) * eusWeight (G.degree a) 1 +
      ((G.degree b - 2 : ℕ) : ℝ) * eusWeight (G.degree b) 1 +
      ((G.degree c - 2 : ℕ) : ℝ) * eusWeight (G.degree c) 1 := by
    have hbij : ∑ x ∈ L, (if h : ∃ u, G.Adj x u then edgeWeight G s(x, h.choose) else 0) =
        ∑ e ∈ EL, edgeWeight G e := by
      refine Finset.sum_bij (fun x hx => if h : ∃ u, G.Adj x u then s(x, h.choose) else s(x, x))
        ?_ ?_ ?_ ?_
      · intro x hx
        have hex : ∃ u, G.Adj x u := by
          obtain ⟨u, hu, _⟩ := hleaf_nbr x hx
          exact ⟨u, hu⟩
        rw [dif_pos hex]
        exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hex.choose_spec, x, hx, Sym2.mem_mk_left _ _⟩
      · intro x hx y hy hxy
        have hxex : ∃ u, G.Adj x u := by obtain ⟨u, hu, _⟩ := hleaf_nbr x hx; exact ⟨u, hu⟩
        have hyex : ∃ u, G.Adj y u := by obtain ⟨u, hu, _⟩ := hleaf_nbr y hy; exact ⟨u, hu⟩
        rw [dif_pos hxex, dif_pos hyex, Sym2.eq_iff] at hxy
        rcases hxy with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exfalso
          have hyS := hnbr_in_S x hx y (h2 ▸ hxex.choose_spec)
          have hy1 : G.degree y = 1 := (Finset.mem_filter.mp hy).2
          simp only [S, Finset.mem_filter] at hyS
          omega
      · intro e he
        obtain ⟨heG, x, hx, hxmem⟩ := Finset.mem_filter.mp he
        refine ⟨x, hx, ?_⟩
        have hex : ∃ u, G.Adj x u := by obtain ⟨u, hu, _⟩ := hleaf_nbr x hx; exact ⟨u, hu⟩
        rw [dif_pos hex]
        rcases e with ⟨p, q⟩
        have hadj : G.Adj p q := mem_edgeFinset.mp heG
        obtain ⟨u0, hu0, huniq⟩ := hleaf_nbr x hx
        rw [huniq _ hex.choose_spec]
        simp only [Sym2.mem_iff] at hxmem
        rcases hxmem with rfl | rfl
        · rw [huniq q hadj]
        · rw [huniq p hadj.symm, Sym2.eq_swap]
      · intro x hx
        have hex : ∃ u, G.Adj x u := by obtain ⟨u, hu, _⟩ := hleaf_nbr x hx; exact ⟨u, hu⟩
        simp only [dif_pos hex]
    have hL_deg_sum : ∀ u ∈ S, #{x ∈ L | G.Adj u x} = G.degree u - 2 := by
      intro u hu
      have hsub : L.filter (fun x => G.Adj u x) = (G.neighborFinset u).filter (fun x => x ∉ S) := by
        ext x
        simp only [Finset.mem_filter, G.mem_neighborFinset, S, L, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hx1, hadj⟩; exact ⟨hadj, by omega⟩
        · rintro ⟨hadj, hxS⟩; have := connected_degree_pos_of_nontrivial huni.1 x; exact ⟨by omega, hadj⟩
      rw [hsub]
      have hS_nbr : (G.neighborFinset u).filter (fun x => x ∈ S) = S.erase u := by
        ext x
        simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨hadj, hxS⟩; exact ⟨hadj.ne.symm, hxS⟩
        · rintro ⟨hxne, hxS⟩; exact ⟨hS_adj u hu x hxS hxne.symm, hxS⟩
      have hpart_nbr : #{x ∈ G.neighborFinset u | x ∈ S} + #{x ∈ G.neighborFinset u | x ∉ S} =
          #(G.neighborFinset u) := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      rw [hS_nbr, Finset.card_erase_of_mem hu, hS3, G.card_neighborFinset_eq_degree] at hpart_nbr
      omega
    have hL_val : (∑ x ∈ L, if h : ∃ u, G.Adj x u then edgeWeight G s(x, h.choose) else 0) =
        ((G.degree a - 2 : ℕ) : ℝ) * eusWeight (G.degree a) 1 +
        ((G.degree b - 2 : ℕ) : ℝ) * eusWeight (G.degree b) 1 +
        ((G.degree c - 2 : ℕ) : ℝ) * eusWeight (G.degree c) 1 := by
      have hmap : ∀ x ∈ L, (if h : ∃ u, G.Adj x u then edgeWeight G s(x, h.choose) else 0) =
          (if G.Adj a x then eusWeight (G.degree a) 1 else 0) +
          (if G.Adj b x then eusWeight (G.degree b) 1 else 0) +
          (if G.Adj c x then eusWeight (G.degree c) 1 else 0) := by
        intro x hx
        have hex : ∃ u, G.Adj x u := by obtain ⟨u, hu, _⟩ := hleaf_nbr x hx; exact ⟨u, hu⟩
        rw [dif_pos hex]
        have hx1 : G.degree x = 1 := (Finset.mem_filter.mp hx).2
        have huS : hex.choose ∈ S := hnbr_in_S x hx _ hex.choose_spec
        rw [hS_eq] at huS
        obtain ⟨u0, hu0, huniq⟩ := hleaf_nbr x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at huS
        have hadj_x : ∀ y, G.Adj y x ↔ y = hex.choose := fun y =>
          ⟨fun hy => huniq y hy.symm |>.trans (huniq _ hex.choose_spec).symm,
           fun hy => hy ▸ hex.choose_spec.symm⟩
        rcases huS with h | h | h
        · rw [if_pos ((hadj_x a).mpr h.symm), if_neg (by rw [hadj_x b, h]; exact hab.symm),
            if_neg (by rw [hadj_x c, h]; exact hac.symm)]
          simp [edgeWeight_mk, hx1, eusWeight_comm, h]
        · rw [if_neg (by rw [hadj_x a, h]; exact hab), if_pos ((hadj_x b).mpr h.symm),
            if_neg (by rw [hadj_x c, h]; exact hbc.symm)]
          simp [edgeWeight_mk, hx1, eusWeight_comm, h]
        · rw [if_neg (by rw [hadj_x a, h]; exact hac),
            if_neg (by rw [hadj_x b, h]; exact hbc), if_pos ((hadj_x c).mpr h.symm)]
          simp [edgeWeight_mk, hx1, eusWeight_comm, h]
      rw [Finset.sum_congr rfl hmap, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hterm : ∀ u ∈ S, (∑ x ∈ L, if G.Adj u x then eusWeight (G.degree u) 1 else 0) =
          ((G.degree u - 2 : ℕ) : ℝ) * eusWeight (G.degree u) 1 := by
        intro u hu
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hL_deg_sum u hu]
      rw [hterm a haS, hterm b hbS, hterm c hcS]
    exact hbij.symm.trans hL_val
  refine ⟨a, b, c, hab, hac, hbc, hS_eq.symm, ?_⟩
  unfold eus
  rw [← hunionE, Finset.sum_union hdisjE, hsum_ES, hEL_sum]
  ring

/-! ### 3.2 Exact Upper Bound & Equality Characterization for All `n ≥ 3` -/

/-- Exact maximum `EUS` index among all connected chemical unicyclic graphs of order `n ≥ 3`. -/
def chemUnicyclicMaxBound (n : ℕ) : ℝ :=
  if n = 3 then 6 * Real.sqrt 3
  else if n = 4 then 2 * Real.sqrt 19 + Real.sqrt 13 + 2 * Real.sqrt 3
  else if n = 5 then 2 * Real.sqrt 28 + 2 * Real.sqrt 21 + 2 * Real.sqrt 3
  else if n = 6 then Real.sqrt 37 + Real.sqrt 28 + 2 * Real.sqrt 21 + Real.sqrt 19 + Real.sqrt 13
  else if n = 8 then 4 * Real.sqrt 3 + 2 * Real.sqrt 37 + Real.sqrt 13 + 4 * Real.sqrt 21
  else if n % 3 = 0 then ((n / 3 : ℕ) : ℝ) * (4 * Real.sqrt 3 + 2 * Real.sqrt 21)
  else if n % 3 = 1 then
    ((n / 3 - 1 : ℕ) : ℝ) * (4 * Real.sqrt 3) + 2 * Real.sqrt 28 + ((2 * (n / 3) : ℕ) : ℝ) * Real.sqrt 21
  else
    ((n / 3 - 2 : ℕ) : ℝ) * (4 * Real.sqrt 3) + 3 * Real.sqrt 37 + ((2 * (n / 3) + 1 : ℕ) : ℝ) * Real.sqrt 21

private lemma chemUnicyclicMaxBound_6 :
    chemUnicyclicMaxBound 6 = Real.sqrt 37 + Real.sqrt 28 + 2 * Real.sqrt 21 + Real.sqrt 19 + Real.sqrt 13 := by
  unfold chemUnicyclicMaxBound; norm_num

private lemma chemUnicyclicMaxBound_mod0 {n : ℕ} (hn : 7 ≤ n) (hmod : n % 3 = 0) :
    chemUnicyclicMaxBound n = chemSlope * n := by
  have hk : n = 3 * (n / 3) := by omega
  simp only [chemUnicyclicMaxBound, if_neg (by omega : n ≠ 3), if_neg (by omega : n ≠ 4),
    if_neg (by omega : n ≠ 5), if_neg (by omega : n ≠ 6), if_neg (by omega : n ≠ 8), if_pos hmod]
  have hm : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hk
  rw [hm]
  unfold chemSlope
  ring

private lemma chemUnicyclicMaxBound_mod1 {n : ℕ} (hn : 7 ≤ n) (hmod : n % 3 = 1) :
    chemUnicyclicMaxBound n = chemSlope * n - delta2 := by
  have hk1 : 2 ≤ n / 3 := by omega
  have hk : n = 3 * (n / 3) + 1 := by omega
  simp only [chemUnicyclicMaxBound, if_neg (by omega : n ≠ 3), if_neg (by omega : n ≠ 4),
    if_neg (by omega : n ≠ 5), if_neg (by omega : n ≠ 6), if_neg (by omega : n ≠ 8),
    if_neg (by omega : n % 3 ≠ 0), if_pos hmod]
  have hm : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) + 1 := by exact_mod_cast hk
  have hsub : ((n / 3 - 1 : ℕ) : ℝ) = ((n / 3 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [hm, hsub]
  push_cast
  unfold delta2 chemSlope
  ring

private lemma chemUnicyclicMaxBound_mod2 {n : ℕ} (hn : 11 ≤ n) (hmod : n % 3 = 2) :
    chemUnicyclicMaxBound n = chemSlope * n - delta3 := by
  have hk2 : 3 ≤ n / 3 := by omega
  have hk : n = 3 * (n / 3) + 2 := by omega
  simp only [chemUnicyclicMaxBound, if_neg (by omega : n ≠ 3), if_neg (by omega : n ≠ 4),
    if_neg (by omega : n ≠ 5), if_neg (by omega : n ≠ 6), if_neg (by omega : n ≠ 8),
    if_neg (by omega : n % 3 ≠ 0), if_neg (by omega : n % 3 ≠ 1)]
  have hm : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hk
  have hsub : ((n / 3 - 2 : ℕ) : ℝ) = ((n / 3 : ℕ) : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [hm, hsub]
  push_cast
  unfold delta3 chemSlope
  ring

private lemma card_nonleaves_eq_sum_degCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hchem : IsChemical G) :
    #{v : V | 2 ≤ G.degree v} = degCount G 2 + degCount G 3 + degCount G 4 := by
  let S : Finset V := Finset.univ.filter (fun v : V => 2 ≤ G.degree v)
  have hmem : ∀ v ∈ S, G.degree v ∈ ({2, 3, 4} : Finset ℕ) := by
    intro v hv
    have hv2 : 2 ≤ G.degree v := (Finset.mem_filter.mp hv).2
    have hv4 : G.degree v ≤ 4 := hchem v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun v : V => G.degree v) (s := S) (t := {2, 3, 4})
    (fun v hv => by simpa using hmem v hv)
  have hfilt : ∀ d ∈ ({2, 3, 4} : Finset ℕ), #{v ∈ S | G.degree v = d} = degCount G d := by
    intro d hd
    congr 1
    ext v
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    constructor
    · intro h; exact h.2
    · intro h; refine ⟨?_, h⟩; rcases hd with rfl | rfl | rfl <;> omega
  rw [Finset.sum_congr rfl hfilt] at hsum
  simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton] at hsum
  rw [hsum]; ring

/-- Helper to evaluate `eusWeight` on concrete small degrees `1..4`. -/
private lemma eusWeight_4_4 : eusWeight 4 4 = 4 * Real.sqrt 3 := by
  simp [eusWeight]; norm_num
  rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
private lemma eusWeight_4_3 : eusWeight 4 3 = Real.sqrt 37 := by simp [eusWeight]; norm_num
private lemma eusWeight_3_4 : eusWeight 3 4 = Real.sqrt 37 := by rw [eusWeight_comm]; exact eusWeight_4_3
private lemma eusWeight_4_2 : eusWeight 4 2 = Real.sqrt 28 := by simp [eusWeight]; norm_num
private lemma eusWeight_2_4 : eusWeight 2 4 = Real.sqrt 28 := by rw [eusWeight_comm]; exact eusWeight_4_2
private lemma eusWeight_4_1 : eusWeight 4 1 = Real.sqrt 21 := by simp [eusWeight]; norm_num
private lemma eusWeight_1_4 : eusWeight 1 4 = Real.sqrt 21 := by rw [eusWeight_comm]; exact eusWeight_4_1
private lemma eusWeight_3_2 : eusWeight 3 2 = Real.sqrt 19 := by simp [eusWeight]; norm_num
private lemma eusWeight_2_3 : eusWeight 2 3 = Real.sqrt 19 := by rw [eusWeight_comm]; exact eusWeight_3_2
private lemma eusWeight_3_1 : eusWeight 3 1 = Real.sqrt 13 := by simp [eusWeight]; norm_num
private lemma eusWeight_1_3 : eusWeight 1 3 = Real.sqrt 13 := by rw [eusWeight_comm]; exact eusWeight_3_1
private lemma eusWeight_2_2 : eusWeight 2 2 = 2 * Real.sqrt 3 := by
  simp [eusWeight]; norm_num
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
private lemma eusWeight_2_1 : eusWeight 2 1 = Real.sqrt 7 := by simp [eusWeight]; norm_num
private lemma eusWeight_1_2 : eusWeight 1 2 = Real.sqrt 7 := by rw [eusWeight_comm]; exact eusWeight_2_1

private lemma eus_core3_234_eq {da db dc : ℕ}
    (ha : da = 2 ∨ da = 3 ∨ da = 4)
    (hb : db = 2 ∨ db = 3 ∨ db = 4)
    (hc : dc = 2 ∨ dc = 3 ∨ dc = 4)
    (hdif : da ≠ db ∧ da ≠ dc ∧ db ≠ dc) :
    eusWeight da db + eusWeight da dc + eusWeight db dc +
      ((da - 2 : ℕ) : ℝ) * eusWeight da 1 + ((db - 2 : ℕ) : ℝ) * eusWeight db 1 +
      ((dc - 2 : ℕ) : ℝ) * eusWeight dc 1 =
      Real.sqrt 37 + Real.sqrt 28 + 2 * Real.sqrt 21 + Real.sqrt 19 + Real.sqrt 13 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hdif.1 | exact absurd rfl hdif.2.1 | exact absurd rfl hdif.2.2
    | (norm_num; simp only [eusWeight_4_3, eusWeight_3_4, eusWeight_4_2, eusWeight_2_4,
        eusWeight_4_1, eusWeight_3_2, eusWeight_2_3, eusWeight_3_1]; ring)

/-- **Main Resolution of Open Problem 3 (`arXiv:2507.17246v1`, Section 3)**:
For every connected chemical unicyclic graph `G` of order `n ≥ 3`,
`eus G ≤ chemUnicyclicMaxBound n`. -/
theorem eus_le_chemUnicyclicMaxBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (huni : IsUnicyclic G) (hchem : IsChemical G) (hn : 3 ≤ Fintype.card V) :
    eus G ≤ chemUnicyclicMaxBound (Fintype.card V) := by
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hmaster := eus_le_sum_wPot G huni hchem hn
  obtain ⟨hpart, hn1, hn_mod, _⟩ := sum_degree_wPot_eq G huni hchem hn
  have hcore : 3 ≤ degCount G 2 + degCount G 3 + degCount G 4 := by
    rw [← card_nonleaves_eq_sum_degCount G hchem]
    exact three_le_card_nonleaves G huni hn
  have hd2 := delta2_pos
  have hd3 := delta3_pos
  have hd23 := delta2_lt_two_delta3
  have hd32 := delta3_lt_two_delta2
  have h3 := sqrt3_bounds; have h7 := sqrt7_bounds; have h13 := sqrt13_bounds
  have h19 := sqrt19_bounds; have h21 := sqrt21_bounds; have h28 := sqrt28_bounds
  have h37 := sqrt37_bounds
  by_cases hn7 : 7 ≤ Fintype.card V
  · by_cases h8 : Fintype.card V = 8
    · -- Case n = 8
      rw [h8] at hn_mod hmaster ⊢
      have h4_le : degCount G 4 ≤ 2 := by omega
      rcases Nat.lt_or_eq_of_le h4_le with h4lt | h4eq
      · have hmod8 : 5 ≤ degCount G 2 + 2 * degCount G 3 := by omega
        have hlin : 5 / 2 * delta3 ≤ delta2 * (degCount G 2 : ℝ) + delta3 * (degCount G 3 : ℝ) := by
          have h1 : (5 : ℝ) ≤ (degCount G 2 : ℝ) + 2 * (degCount G 3 : ℝ) := by exact_mod_cast hmod8
          nlinarith
        simp only [chemUnicyclicMaxBound]
        norm_num
        simp only [delta2, delta3, chemSlope] at hmaster hlin ⊢
        linarith
      · have hcases23 : (degCount G 2 = 2 ∧ degCount G 3 = 0) ∨
            (degCount G 2 = 0 ∧ degCount G 3 = 1) := by omega
        rcases hcases23 with ⟨h2, h3c⟩ | ⟨h2, h3c⟩
        · rw [h2, h3c] at hmaster
          simp only [chemUnicyclicMaxBound]
          norm_num
          simp only [delta2, delta3, chemSlope] at hmaster ⊢
          linarith
        · have hS3 : #{v : V | 2 ≤ G.degree v} = 3 := by
            rw [card_nonleaves_eq_sum_degCount G hchem, h2, h3c, h4eq]
          obtain ⟨a, b, c, hab, hac, hbc, hS_eq, heus⟩ :=
            eus_of_card_nonleaves_eq_three G huni (by omega) hS3
          have haS : a ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v) := by rw [← hS_eq]; simp
          have hbS : b ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v) := by rw [← hS_eq]; simp
          have hcS : c ∈ Finset.univ.filter (fun v : V => 2 ≤ G.degree v) := by rw [← hS_eq]; simp
          have hmemS : ∀ v ∈ ({a, b, c} : Finset V), 2 ≤ G.degree v := fun v hv => by
            rw [hS_eq] at hv; exact (Finset.mem_filter.mp hv).2
          have hleS : ∀ v ∈ ({a, b, c} : Finset V), G.degree v ≤ 4 := fun v _ => hchem v
          have hcardS : #({a, b, c} : Finset V) = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
          have hsum_deg_S : G.degree a + G.degree b + G.degree c = 11 := by
            have ha_mem : G.degree a = 3 ∨ G.degree a = 4 := by
              have h0 := hmemS a (by simp); have h1 := hleS a (by simp)
              by_contra hnot
              have ha2 : G.degree a = 2 := by omega
              have hpos : 0 < degCount G 2 := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩⟩
              omega
            have hb_mem : G.degree b = 3 ∨ G.degree b = 4 := by
              have h0 := hmemS b (by simp); have h1 := hleS b (by simp)
              by_contra hnot
              have hb2 : G.degree b = 2 := by omega
              have hpos : 0 < degCount G 2 := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩⟩
              omega
            have hc_mem : G.degree c = 3 ∨ G.degree c = 4 := by
              have h0 := hmemS c (by simp); have h1 := hleS c (by simp)
              by_contra hnot
              have hc2 : G.degree c = 2 := by omega
              have hpos : 0 < degCount G 2 := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩⟩
              omega
            rcases ha_mem with ha3 | ha4 <;> rcases hb_mem with hb3 | hb4 <;> rcases hc_mem with hc3 | hc4
            · have hcard : 1 < (Finset.univ.filter (fun v : V => G.degree v = 3)).card :=
                Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha3⟩,
                  b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb3⟩, hab⟩
              change 1 < degCount G 3 at hcard; omega
            · have hcard : 1 < (Finset.univ.filter (fun v : V => G.degree v = 3)).card :=
                Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha3⟩,
                  b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb3⟩, hab⟩
              change 1 < degCount G 3 at hcard; omega
            · have hcard : 1 < (Finset.univ.filter (fun v : V => G.degree v = 3)).card :=
                Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha3⟩,
                  c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3⟩, hac⟩
              change 1 < degCount G 3 at hcard; omega
            · omega
            · have hcard : 1 < (Finset.univ.filter (fun v : V => G.degree v = 3)).card :=
                Finset.one_lt_card.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb3⟩,
                  c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3⟩, hbc⟩
              change 1 < degCount G 3 at hcard; omega
            · omega
            · omega
            · have hsub : ({a, b, c} : Finset V) ⊆ Finset.univ.filter (fun v => G.degree v = 4) := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases hx with rfl | rfl | rfl <;> assumption
              have hcard := Finset.card_le_card hsub
              rw [hcardS] at hcard
              change 3 ≤ degCount G 4 at hcard; omega
          have ha4 := hchem a; have hb4 := hchem b; have hc4 := hchem c
          have ha_r : G.degree a = 3 ∨ G.degree a = 4 := by
            have := (Finset.mem_filter.mp haS).2; omega
          have hb_r : G.degree b = 3 ∨ G.degree b = 4 := by
            have := (Finset.mem_filter.mp hbS).2; omega
          have hc_r : G.degree c = 3 ∨ G.degree c = 4 := by
            have := (Finset.mem_filter.mp hcS).2; omega
          rw [heus]
          simp only [chemUnicyclicMaxBound]; norm_num
          rcases ha_r with ha3 | ha4 <;> rcases hb_r with hb3 | hb4 <;> rcases hc_r with hc3 | hc4 <;>
            try omega
          · rw [ha3, hb4, hc4]; norm_num
            simp only [eusWeight_4_4, eusWeight_3_4, eusWeight_4_1, eusWeight_3_1]
            ring_nf; exact le_rfl
          · rw [ha4, hb3, hc4]; norm_num
            simp only [eusWeight_4_4, eusWeight_4_3, eusWeight_3_4, eusWeight_4_1, eusWeight_3_1]
            ring_nf; exact le_rfl
          · rw [ha4, hb4, hc3]; norm_num
            simp only [eusWeight_4_4, eusWeight_4_3, eusWeight_4_1, eusWeight_3_1]
            ring_nf; exact le_rfl
    · -- General case: n ≥ 7 and n ≠ 8
      have hmod_cases : Fintype.card V % 3 = 0 ∨ Fintype.card V % 3 = 1 ∨ Fintype.card V % 3 = 2 := by omega
      rcases hmod_cases with hm0 | hm1 | hm2
      · rw [chemUnicyclicMaxBound_mod0 hn7 hm0]
        nlinarith [show (0 : ℝ) ≤ degCount G 2 by positivity, show (0 : ℝ) ≤ degCount G 3 by positivity]
      · rw [chemUnicyclicMaxBound_mod1 hn7 hm1]
        by_cases h2 : 1 ≤ degCount G 2
        · have h2R : (1 : ℝ) ≤ degCount G 2 := by exact_mod_cast h2
          nlinarith [show (0 : ℝ) ≤ degCount G 3 by positivity]
        · have h20 : degCount G 2 = 0 := by omega
          have h3ge2 : 2 ≤ degCount G 3 := by omega
          have h3R : (2 : ℝ) ≤ degCount G 3 := by exact_mod_cast h3ge2
          rw [h20] at hmaster
          nlinarith
      · have hn11 : 11 ≤ Fintype.card V := by omega
        rw [chemUnicyclicMaxBound_mod2 hn11 hm2]
        by_cases h3c : 1 ≤ degCount G 3
        · have h3R : (1 : ℝ) ≤ degCount G 3 := by exact_mod_cast h3c
          nlinarith [show (0 : ℝ) ≤ degCount G 2 by positivity]
        · have h30 : degCount G 3 = 0 := by omega
          have h2ge2 : 2 ≤ degCount G 2 := by omega
          have h2R : (2 : ℝ) ≤ degCount G 2 := by exact_mod_cast h2ge2
          rw [h30] at hmaster
          nlinarith
  · -- Small cases: n ∈ {3, 4, 5, 6}
    have hcases_n : Fintype.card V = 3 ∨ Fintype.card V = 4 ∨ Fintype.card V = 5 ∨ Fintype.card V = 6 := by omega
    rcases hcases_n with hn3 | hn4 | hn5 | hn6
    · -- n = 3
      rw [hn3] at hn_mod ⊢
      have h23 : degCount G 2 = 3 ∧ degCount G 3 = 0 ∧ degCount G 4 = 0 := by omega
      have hS3 : #{v : V | 2 ≤ G.degree v} = 3 := by
        rw [card_nonleaves_eq_sum_degCount G hchem, h23.1, h23.2.1, h23.2.2]
      obtain ⟨a, b, c, _, _, _, _, heus⟩ := eus_of_card_nonleaves_eq_three G huni hn hS3
      have hdeg2 : ∀ v : V, G.degree v = 2 := by
        intro v
        have hpos := connected_degree_pos_of_nontrivial huni.1 v
        have hle := hchem v
        by_contra hne
        have h34 : G.degree v = 3 ∨ G.degree v = 4 ∨ G.degree v = 1 := by omega
        rcases h34 with h3v | h4v | h1v
        · have : 0 < degCount G 3 := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3v⟩⟩; omega
        · have : 0 < degCount G 4 := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4v⟩⟩; omega
        · have : 0 < degCount G 1 := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1v⟩⟩; omega
      rw [heus, hdeg2 a, hdeg2 b, hdeg2 c]
      simp only [chemUnicyclicMaxBound]; norm_num
      simp only [eusWeight_2_2]
      ring_nf; exact le_rfl
    · -- n = 4
      rw [hn4] at hn_mod hmaster ⊢
      have h40 : degCount G 4 = 0 := by omega
      have h23 : (degCount G 2 = 4 ∧ degCount G 3 = 0) ∨ (degCount G 2 = 2 ∧ degCount G 3 = 1) := by omega
      rcases h23 with ⟨h2, h3c⟩ | ⟨h2, h3c⟩
      · rw [h2, h3c] at hmaster
        simp only [chemUnicyclicMaxBound]; norm_num
        simp only [delta2, delta3, chemSlope] at hmaster ⊢
        linarith
      · have hS3 : #{v : V | 2 ≤ G.degree v} = 3 := by
          rw [card_nonleaves_eq_sum_degCount G hchem, h2, h3c, h40]
        obtain ⟨a, b, c, hab, hac, hbc, hS_eq, heus⟩ := eus_of_card_nonleaves_eq_three G huni hn hS3
        have hmemS : ∀ v ∈ ({a, b, c} : Finset V), G.degree v = 2 ∨ G.degree v = 3 := by
          intro v hv
          rw [hS_eq] at hv
          have h0 := (Finset.mem_filter.mp hv).2
          have h1 := hchem v
          by_contra hnot
          have hv4 : G.degree v = 4 := by omega
          have : 0 < degCount G 4 := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv4⟩⟩
          omega
        have hsum_deg : G.degree a + G.degree b + G.degree c = 7 := by
          have ha := hmemS a (by simp); have hb := hmemS b (by simp); have hc := hmemS c (by simp)
          have hno33 : ¬(G.degree a = 3 ∧ G.degree b = 3) ∧ ¬(G.degree a = 3 ∧ G.degree c = 3) ∧
              ¬(G.degree b = 3 ∧ G.degree c = 3) := by
            refine ⟨?_, ?_, ?_⟩
            · rintro ⟨ha3, hb3⟩
              have hcard : 1 < (Finset.univ.filter (fun v : V => G.degree v = 3)).card :=
                Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha3⟩,
                  b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb3⟩, hab⟩
              change 1 < degCount G 3 at hcard; omega
            · rintro ⟨ha3, hc3⟩
              have hcard : 1 < (Finset.univ.filter (fun v : V => G.degree v = 3)).card :=
                Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha3⟩,
                  c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3⟩, hac⟩
              change 1 < degCount G 3 at hcard; omega
            · rintro ⟨hb3, hc3⟩
              have hcard : 1 < (Finset.univ.filter (fun v : V => G.degree v = 3)).card :=
                Finset.one_lt_card.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb3⟩,
                  c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc3⟩, hbc⟩
              change 1 < degCount G 3 at hcard; omega
          have hno222 : ¬(G.degree a = 2 ∧ G.degree b = 2 ∧ G.degree c = 2) := by
            rintro ⟨ha2, hb2, hc2⟩
            have hsub : ({a, b, c} : Finset V) ⊆ Finset.univ.filter (fun v => G.degree v = 2) := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hx with rfl | rfl | rfl <;> assumption
            have hcard3 : #({a, b, c} : Finset V) = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
            have hcard := Finset.card_le_card hsub; rw [hcard3] at hcard; change 3 ≤ degCount G 2 at hcard; omega
          omega
        rw [heus]
        simp only [chemUnicyclicMaxBound]; norm_num
        rcases hmemS a (by simp) with ha2 | ha3 <;> rcases hmemS b (by simp) with hb2 | hb3 <;>
          rcases hmemS c (by simp) with hc2 | hc3 <;> try omega
        · rw [ha2, hb2, hc3]; norm_num
          simp only [eusWeight_2_3, eusWeight_3_1, eusWeight_2_2]
          ring_nf; exact le_rfl
        · rw [ha2, hb3, hc2]; norm_num
          simp only [eusWeight_3_2, eusWeight_2_3, eusWeight_3_1, eusWeight_2_2]
          ring_nf; exact le_rfl
        · rw [ha3, hb2, hc2]; norm_num
          simp only [eusWeight_3_2, eusWeight_3_1, eusWeight_2_2]
          ring_nf; exact le_rfl
    · -- n = 5
      rw [hn5] at hn_mod hmaster ⊢
      have h4_le : degCount G 4 ≤ 1 := by omega
      rcases Nat.lt_or_eq_of_le h4_le with h40 | h41
      · have h23 : degCount G 2 + 2 * degCount G 3 = 5 := by omega
        have hlin : 5 / 2 * delta3 ≤ delta2 * (degCount G 2 : ℝ) + delta3 * (degCount G 3 : ℝ) := by
          have h1 : (5 : ℝ) ≤ (degCount G 2 : ℝ) + 2 * (degCount G 3 : ℝ) := by exact_mod_cast h23.ge
          nlinarith
        simp only [chemUnicyclicMaxBound]; norm_num
        simp only [delta2, delta3, chemSlope] at hmaster hlin ⊢
        linarith
      · have h23 : degCount G 2 = 2 ∧ degCount G 3 = 0 := by omega
        have hS3 : #{v : V | 2 ≤ G.degree v} = 3 := by
          rw [card_nonleaves_eq_sum_degCount G hchem, h23.1, h23.2, h41]
        obtain ⟨a, b, c, hab, hac, hbc, hS_eq, heus⟩ := eus_of_card_nonleaves_eq_three G huni hn hS3
        have hmemS : ∀ v ∈ ({a, b, c} : Finset V), G.degree v = 2 ∨ G.degree v = 4 := by
          intro v hv
          rw [hS_eq] at hv
          have h0 := (Finset.mem_filter.mp hv).2
          have h1 := hchem v
          by_contra hnot
          have hv3 : G.degree v = 3 := by omega
          have : 0 < degCount G 3 := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv3⟩⟩
          omega
        have hsum_deg : G.degree a + G.degree b + G.degree c = 8 := by
          have ha := hmemS a (by simp); have hb := hmemS b (by simp); have hc := hmemS c (by simp)
          have hno44 : ¬(G.degree a = 4 ∧ G.degree b = 4) ∧ ¬(G.degree a = 4 ∧ G.degree c = 4) ∧
              ¬(G.degree b = 4 ∧ G.degree c = 4) := by
            refine ⟨?_, ?_, ?_⟩
            · rintro ⟨ha4, hb4⟩
              have hcard : 1 < (Finset.univ.filter (fun v : V => G.degree v = 4)).card :=
                Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha4⟩,
                  b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb4⟩, hab⟩
              change 1 < degCount G 4 at hcard; omega
            · rintro ⟨ha4, hc4⟩
              have hcard : 1 < (Finset.univ.filter (fun v : V => G.degree v = 4)).card :=
                Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha4⟩,
                  c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc4⟩, hac⟩
              change 1 < degCount G 4 at hcard; omega
            · rintro ⟨hb4, hc4⟩
              have hcard : 1 < (Finset.univ.filter (fun v : V => G.degree v = 4)).card :=
                Finset.one_lt_card.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb4⟩,
                  c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc4⟩, hbc⟩
              change 1 < degCount G 4 at hcard; omega
          have hno222 : ¬(G.degree a = 2 ∧ G.degree b = 2 ∧ G.degree c = 2) := by
            rintro ⟨ha2, hb2, hc2⟩
            have hsub : ({a, b, c} : Finset V) ⊆ Finset.univ.filter (fun v => G.degree v = 2) := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hx with rfl | rfl | rfl <;> assumption
            have hcard3 : #({a, b, c} : Finset V) = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
            have hcard := Finset.card_le_card hsub; rw [hcard3] at hcard; change 3 ≤ degCount G 2 at hcard; omega
          omega
        rw [heus]
        simp only [chemUnicyclicMaxBound]; norm_num
        rcases hmemS a (by simp) with ha2 | ha4 <;> rcases hmemS b (by simp) with hb2 | hb4 <;>
          rcases hmemS c (by simp) with hc2 | hc4 <;> try omega
        · rw [ha2, hb2, hc4]; norm_num
          simp only [eusWeight_2_4, eusWeight_4_1, eusWeight_2_2]
          ring_nf; exact le_rfl
        · rw [ha2, hb4, hc2]; norm_num
          simp only [eusWeight_4_2, eusWeight_2_4, eusWeight_4_1, eusWeight_2_2]
          ring_nf; exact le_rfl
        · rw [ha4, hb2, hc2]; norm_num
          simp only [eusWeight_4_2, eusWeight_4_1, eusWeight_2_2]
          ring_nf; exact le_rfl
    · -- n = 6
      rw [hn6] at hn_mod hmaster ⊢
      have h4_le : degCount G 4 ≤ 1 := by omega
      rcases Nat.lt_or_eq_of_le h4_le with h40 | h41
      · have h23 : degCount G 2 + 2 * degCount G 3 = 6 := by omega
        have hlin : 3 * delta3 ≤ delta2 * (degCount G 2 : ℝ) + delta3 * (degCount G 3 : ℝ) := by
          have h1 : (6 : ℝ) ≤ (degCount G 2 : ℝ) + 2 * (degCount G 3 : ℝ) := by exact_mod_cast h23.ge
          have hx : (0 : ℝ) ≤ degCount G 2 := by positivity
          nlinarith only [hd3, hd32, h1, hx]
        rw [chemUnicyclicMaxBound_6]
        simp only [delta2, delta3, chemSlope] at hmaster hlin ⊢
        linarith
      · have h23 : (degCount G 2 = 3 ∧ degCount G 3 = 0) ∨ (degCount G 2 = 1 ∧ degCount G 3 = 1) := by omega
        rcases h23 with ⟨h2, h3c⟩ | ⟨h2, h3c⟩
        · rw [h2, h3c] at hmaster
          rw [chemUnicyclicMaxBound_6]
          simp only [delta2, delta3, chemSlope] at hmaster ⊢
          linarith
        · have hS3 : #{v : V | 2 ≤ G.degree v} = 3 := by
            rw [card_nonleaves_eq_sum_degCount G hchem, h2, h3c, h41]
          obtain ⟨a, b, c, hab, hac, hbc, hS_eq, heus⟩ := eus_of_card_nonleaves_eq_three G huni hn hS3
          have hmemS : ∀ v ∈ ({a, b, c} : Finset V),
              G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4 := by
            intro v hv
            rw [hS_eq] at hv
            have h0 := (Finset.mem_filter.mp hv).2
            have h1 := hchem v
            omega
          have hdistinct : G.degree a ≠ G.degree b ∧ G.degree a ≠ G.degree c ∧ G.degree b ≠ G.degree c := by
            have hd_uniq : ∀ d ∈ ({2, 3, 4} : Finset ℕ), degCount G d = 1 →
                ∀ x y : V, G.degree x = d → G.degree y = d → x = y := by
              intro d _ hc1 x y hx hy
              by_contra hne
              have hcard : 1 < (Finset.univ.filter (fun v : V => G.degree v = d)).card :=
                Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
                  y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, hne⟩
              change 1 < degCount G d at hcard; omega
            refine ⟨?_, ?_, ?_⟩
            · intro heq
              rcases hmemS a (by simp) with h | h | h
              · exact hab (hd_uniq 2 (by simp) h2 a b h (heq.symm.trans h))
              · exact hab (hd_uniq 3 (by simp) h3c a b h (heq.symm.trans h))
              · exact hab (hd_uniq 4 (by simp) h41 a b h (heq.symm.trans h))
            · intro heq
              rcases hmemS a (by simp) with h | h | h
              · exact hac (hd_uniq 2 (by simp) h2 a c h (heq.symm.trans h))
              · exact hac (hd_uniq 3 (by simp) h3c a c h (heq.symm.trans h))
              · exact hac (hd_uniq 4 (by simp) h41 a c h (heq.symm.trans h))
            · intro heq
              rcases hmemS b (by simp) with h | h | h
              · exact hbc (hd_uniq 2 (by simp) h2 b c h (heq.symm.trans h))
              · exact hbc (hd_uniq 3 (by simp) h3c b c h (heq.symm.trans h))
              · exact hbc (hd_uniq 4 (by simp) h41 b c h (heq.symm.trans h))
          rw [heus, chemUnicyclicMaxBound_6]
          exact (eus_core3_234_eq (hmemS a (by simp)) (hmemS b (by simp))
            (hmemS c (by simp)) hdistinct).le

/-! ### 3.3 Equality Characterization for Chemical Unicyclic Maximization -/

/-- Exact necessary and sufficient characterization of maximal chemical unicyclic graphs (`n ≥ 7`, `n ≠ 8`). -/
theorem eus_eq_chemUnicyclicMaxBound_iff_of_seven_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (huni : IsUnicyclic G) (hchem : IsChemical G)
    (hn7 : 7 ≤ Fintype.card V) (hn8 : Fintype.card V ≠ 8) :
    eus G = chemUnicyclicMaxBound (Fintype.card V) ↔
      (∀ e ∈ G.edgeFinset, ∃ v ∈ e, G.degree v = 4) ∧
      ((Fintype.card V % 3 = 0 ∧ degCount G 2 = 0 ∧ degCount G 3 = 0) ∨
       (Fintype.card V % 3 = 1 ∧ degCount G 2 = 1 ∧ degCount G 3 = 0) ∨
       (Fintype.card V % 3 = 2 ∧ degCount G 2 = 0 ∧ degCount G 3 = 1)) := by
  have hn : 3 ≤ Fintype.card V := by omega
  have hmaster := eus_le_sum_wPot G huni hchem hn
  have hiff := eus_eq_sum_wPot_iff G huni hchem hn
  obtain ⟨_, _, hn_mod, _⟩ := sum_degree_wPot_eq G huni hchem hn
  have hd2 := delta2_pos
  have hd3 := delta3_pos
  have hd23 := delta2_lt_two_delta3
  have hd32 := delta3_lt_two_delta2
  have hmod_cases : Fintype.card V % 3 = 0 ∨ Fintype.card V % 3 = 1 ∨ Fintype.card V % 3 = 2 := by omega
  constructor
  · intro heq
    rcases hmod_cases with hm0 | hm1 | hm2
    · rw [chemUnicyclicMaxBound_mod0 hn7 hm0] at heq
      have h20 : degCount G 2 = 0 := by
        by_contra hne
        have hge1 : (1 : ℝ) ≤ degCount G 2 := by exact_mod_cast Nat.pos_of_ne_zero hne
        have h30 : (0 : ℝ) ≤ degCount G 3 := by positivity
        nlinarith
      have h30 : degCount G 3 = 0 := by
        by_contra hne
        have hge1 : (1 : ℝ) ≤ degCount G 3 := by exact_mod_cast Nat.pos_of_ne_zero hne
        have h2nn : (0 : ℝ) ≤ degCount G 2 := by positivity
        nlinarith
      have heq_pot : eus G = chemSlope * (Fintype.card V) - delta2 * (degCount G 2) - delta3 * (degCount G 3) := by
        rw [heq, h20, h30]; simp
      exact ⟨hiff.mp heq_pot, Or.inl ⟨hm0, h20, h30⟩⟩
    · rw [chemUnicyclicMaxBound_mod1 hn7 hm1] at heq
      have h2ge1 : 1 ≤ degCount G 2 := by
        by_contra hlt
        have h20 : degCount G 2 = 0 := by omega
        have h3ge2 : 2 ≤ degCount G 3 := by omega
        have h3R : (2 : ℝ) ≤ degCount G 3 := by exact_mod_cast h3ge2
        rw [h20] at hmaster
        nlinarith
      have h21 : degCount G 2 = 1 := by
        by_contra hne
        have h2ge2 : 2 ≤ degCount G 2 := by omega
        have h2R : (2 : ℝ) ≤ degCount G 2 := by exact_mod_cast h2ge2
        have h3nn : (0 : ℝ) ≤ degCount G 3 := by positivity
        nlinarith
      have h30 : degCount G 3 = 0 := by
        by_contra hne
        have h3ge1 : (1 : ℝ) ≤ degCount G 3 := by exact_mod_cast Nat.pos_of_ne_zero hne
        have h2R : (1 : ℝ) ≤ degCount G 2 := by exact_mod_cast h2ge1
        nlinarith
      have heq_pot : eus G = chemSlope * (Fintype.card V) - delta2 * (degCount G 2) - delta3 * (degCount G 3) := by
        rw [heq, h21, h30]; simp
      exact ⟨hiff.mp heq_pot, Or.inr (Or.inl ⟨hm1, h21, h30⟩)⟩
    · have hn11 : 11 ≤ Fintype.card V := by omega
      rw [chemUnicyclicMaxBound_mod2 hn11 hm2] at heq
      have h3ge1 : 1 ≤ degCount G 3 := by
        by_contra hlt
        have h30 : degCount G 3 = 0 := by omega
        have h2ge2 : 2 ≤ degCount G 2 := by omega
        have h2R : (2 : ℝ) ≤ degCount G 2 := by exact_mod_cast h2ge2
        rw [h30] at hmaster
        nlinarith
      have h31 : degCount G 3 = 1 := by
        by_contra hne
        have h3ge2 : 2 ≤ degCount G 3 := by omega
        have h3R : (2 : ℝ) ≤ degCount G 3 := by exact_mod_cast h3ge2
        have h2nn : (0 : ℝ) ≤ degCount G 2 := by positivity
        nlinarith
      have h20 : degCount G 2 = 0 := by
        by_contra hne
        have h2ge1 : (1 : ℝ) ≤ degCount G 2 := by exact_mod_cast Nat.pos_of_ne_zero hne
        have h3R : (1 : ℝ) ≤ degCount G 3 := by exact_mod_cast h3ge1
        nlinarith
      have heq_pot : eus G = chemSlope * (Fintype.card V) - delta2 * (degCount G 2) - delta3 * (degCount G 3) := by
        rw [heq, h20, h31]; simp
      exact ⟨hiff.mp heq_pot, Or.inr (Or.inr ⟨hm2, h20, h31⟩)⟩
  · rintro ⟨hedge4, (⟨hm0, h20, h30⟩ | ⟨hm1, h21, h30⟩ | ⟨hm2, h20, h31⟩)⟩
    · rw [chemUnicyclicMaxBound_mod0 hn7 hm0, hiff.mpr hedge4, h20, h30]; simp
    · rw [chemUnicyclicMaxBound_mod1 hn7 hm1, hiff.mpr hedge4, h21, h30]; simp
    · have hn11 : 11 ≤ Fintype.card V := by omega
      rw [chemUnicyclicMaxBound_mod2 hn11 hm2, hiff.mpr hedge4, h20, h31]; simp

/-! ### 3.4 Sharp Extremal Constructions for Every `n ≥ 3` -/

/-- Attach `m` pendant leaves to a core graph `C` on `V` via `parent : Fin m → V`. -/
def attachLeaves {V : Type*} {m : ℕ} (C : SimpleGraph V) (parent : Fin m → V) :
    SimpleGraph (V ⊕ Fin m) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => C.Adj u v
    | Sum.inl u, Sum.inr j => parent j = u
    | Sum.inr j, Sum.inl u => parent j = u
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (u | j) (v | k) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | j) h
    · exact C.loopless.irrefl u h
    · exact h⟩

instance attachLeavesDecidable {V : Type*} {m : ℕ} (C : SimpleGraph V) [DecidableRel C.Adj]
    [DecidableEq V] (parent : Fin m → V) : DecidableRel (attachLeaves C parent).Adj
  | Sum.inl _, Sum.inl _ => inferInstanceAs (Decidable (C.Adj _ _))
  | Sum.inl u, Sum.inr j => inferInstanceAs (Decidable (parent j = u))
  | Sum.inr j, Sum.inl u => inferInstanceAs (Decidable (parent j = u))
  | Sum.inr _, Sum.inr _ => inferInstanceAs (Decidable False)

lemma attachLeaves_connected {V : Type*} {m : ℕ} {C : SimpleGraph V} (hC : C.Connected)
    (parent : Fin m → V) : (attachLeaves C parent).Connected := by
  have : Nonempty (V ⊕ Fin m) := ⟨Sum.inl hC.nonempty.some⟩
  refine ⟨?_⟩
  have h_inl : ∀ u v : V, (attachLeaves C parent).Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v
    obtain ⟨p⟩ := hC u v
    exact ⟨p.map ⟨Sum.inl, fun h => h⟩⟩
  intro x y
  rcases x with u | i <;> rcases y with v | j
  · exact h_inl u v
  · exact (h_inl u (parent j)).trans (Adj.reachable (show (attachLeaves C parent).Adj (Sum.inl (parent j)) (Sum.inr j) from rfl))
  · exact (Adj.reachable (show (attachLeaves C parent).Adj (Sum.inr i) (Sum.inl (parent i)) from rfl)).trans
      (h_inl (parent i) v)
  · exact (Adj.reachable (show (attachLeaves C parent).Adj (Sum.inr i) (Sum.inl (parent i)) from rfl)).trans
      ((h_inl (parent i) (parent j)).trans
        (Adj.reachable (show (attachLeaves C parent).Adj (Sum.inl (parent j)) (Sum.inr j) from rfl)))

lemma attachLeaves_neighborFinset_inl {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (C : SimpleGraph V) [DecidableRel C.Adj] (parent : Fin m → V) (u : V) :
    (attachLeaves C parent).neighborFinset (Sum.inl u) =
      (C.neighborFinset u).image Sum.inl ∪
        (Finset.univ.filter (fun j : Fin m => parent j = u)).image Sum.inr := by
  ext x
  simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rcases x with v | j
  · constructor
    · intro h; left; exact ⟨v, h, rfl⟩
    · rintro (⟨v', hv', h⟩ | ⟨j', _, h⟩)
      · cases h; exact hv'
      · cases h
  · constructor
    · intro h; right; exact ⟨j, h, rfl⟩
    · rintro (⟨v', _, h⟩ | ⟨j', hj', h⟩)
      · cases h
      · cases h; exact hj'

lemma attachLeaves_degree_inl {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (C : SimpleGraph V) [DecidableRel C.Adj] (parent : Fin m → V) (u : V) :
    (attachLeaves C parent).degree (Sum.inl u) =
      C.degree u + #{j : Fin m | parent j = u} := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, attachLeaves_neighborFinset_inl,
    Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      SimpleGraph.card_neighborFinset_eq_degree]
  · rw [Finset.disjoint_left]
    rintro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, h⟩ := hx2
    cases h

lemma attachLeaves_degree_inr {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (C : SimpleGraph V) [DecidableRel C.Adj] (parent : Fin m → V) (j : Fin m) :
    (attachLeaves C parent).degree (Sum.inr j) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (attachLeaves C parent).neighborFinset (Sum.inr j) = {Sum.inl (parent j)} := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_singleton]
    rcases x with u | k
    · exact ⟨fun h => by simp [attachLeaves] at h; rw [h], fun h => by cases h; rfl⟩
    · exact ⟨fun h => by simp [attachLeaves] at h, fun h => by cases h⟩
  rw [heq, Finset.card_singleton]

lemma attachLeaves_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (C : SimpleGraph V) [DecidableRel C.Adj] (parent : Fin m → V) :
    #(attachLeaves C parent).edgeFinset = #C.edgeFinset + m := by
  have h1 := (attachLeaves C parent).sum_degrees_eq_twice_card_edges
  have h2 := C.sum_degrees_eq_twice_card_edges
  have hsum : (∑ x : V ⊕ Fin m, (attachLeaves C parent).degree x) =
      (∑ u : V, (C.degree u + #{j : Fin m | parent j = u})) +
      (∑ j : Fin m, 1) := by
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => attachLeaves_degree_inl C parent u
    · refine Finset.sum_congr rfl fun j _ => attachLeaves_degree_inr C parent j
  have hfib : (∑ u : V, #{j : Fin m | parent j = u}) = m := by
    have h := Finset.card_eq_sum_card_fiberwise (f := parent) (s := (Finset.univ : Finset (Fin m)))
      (t := Finset.univ) (fun _ _ => by simp)
    simpa [Finset.card_univ] using h.symm
  rw [Finset.sum_add_distrib, h2, hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum
  omega

lemma attachLeaves_eus {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (C : SimpleGraph V) [DecidableRel C.Adj] (parent : Fin m → V) :
    let deg : V → ℕ := fun u => C.degree u + #{j : Fin m | parent j = u}
    eus (attachLeaves C parent) =
      (∑ e ∈ C.edgeFinset, Sym2.lift ⟨fun u v => eusWeight (deg u) (deg v),
        fun _ _ => eusWeight_comm _ _⟩ e) +
      ∑ j : Fin m, eusWeight (deg (parent j)) 1 := by
  intro deg
  let Ecore : Finset (Sym2 (V ⊕ Fin m)) := C.edgeFinset.image (Sym2.map Sum.inl)
  let Eleaf : Finset (Sym2 (V ⊕ Fin m)) :=
    (Finset.univ : Finset (Fin m)).image (fun j => s(Sum.inl (parent j), Sum.inr j))
  have hdisj : Disjoint Ecore Eleaf := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Ecore, Eleaf, Finset.mem_image, Finset.mem_univ, true_and] at he1 he2
    obtain ⟨e0, _, rfl⟩ := he1
    obtain ⟨j, hj⟩ := he2
    rcases e0 with ⟨u, v⟩
    simp only [Sym2.map_mk, Sym2.eq_iff] at hj
    rcases hj with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have hunion : Ecore ∪ Eleaf = (attachLeaves C parent).edgeFinset := by
    ext e
    simp only [Ecore, Eleaf, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      mem_edgeFinset]
    rcases e with ⟨x, y⟩
    rcases x with u | i <;> rcases y with v | j
    · constructor
      · rintro (⟨e0, he0, heq⟩ | ⟨k, hk⟩)
        · rcases e0 with ⟨u', v'⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2
          · exact he0
          · exact he0.symm
        · simp only [Sym2.eq_iff] at hk
          rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      · intro hadj
        left; exact ⟨s(u, v), hadj, by simp⟩
    · constructor
      · rintro (⟨e0, _, heq⟩ | ⟨k, hk⟩)
        · rcases e0 with ⟨u', v'⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
        · simp only [Sym2.eq_iff] at hk
          rcases hk with ⟨h1, h2⟩ | ⟨h1, _⟩
          · cases h1; cases h2; rfl
          · cases h1
      · intro hadj
        right; exact ⟨j, by simp [show parent j = u from hadj]⟩
    · constructor
      · rintro (⟨e0, _, heq⟩ | ⟨k, hk⟩)
        · rcases e0 with ⟨u', v'⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
        · simp only [Sym2.eq_iff] at hk
          rcases hk with ⟨h1, _⟩ | ⟨h1, h2⟩
          · cases h1
          · cases h1; cases h2; rfl
      · intro hadj
        right; exact ⟨i, by simp [show parent i = v from hadj, Sym2.eq_swap]⟩
    · constructor
      · rintro (⟨e0, _, heq⟩ | ⟨k, hk⟩)
        · rcases e0 with ⟨u', v'⟩
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · simp only [Sym2.eq_iff] at hk
          rcases hk with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      · intro hadj; cases hadj
  have hsum_core : ∑ e ∈ Ecore, edgeWeight (attachLeaves C parent) e =
      ∑ e ∈ C.edgeFinset, Sym2.lift ⟨fun u v => eusWeight (deg u) (deg v),
        fun _ _ => eusWeight_comm _ _⟩ e := by
    unfold Ecore
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rcases e with ⟨u, v⟩
      simp only [Sym2.map_mk, edgeWeight_mk, Sym2.lift_mk,
        attachLeaves_degree_inl C parent u, attachLeaves_degree_inl C parent v, deg]
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Sum.inl_injective h
  have hsum_leaf : ∑ e ∈ Eleaf, edgeWeight (attachLeaves C parent) e =
      ∑ j : Fin m, eusWeight (deg (parent j)) 1 := by
    unfold Eleaf
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [edgeWeight_mk, attachLeaves_degree_inl C parent (parent j),
        attachLeaves_degree_inr C parent j, deg]
    · intro j₁ _ j₂ _ h
      simp only [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inr.inj h2
      · cases h1
  unfold eus
  rw [← hunion, Finset.sum_union hdisj, hsum_core, hsum_leaf]

/-- Transport a graph along an equivalence `α ≃ β`. -/
def isoComap {α β : Type*} (e : α ≃ β) (H : SimpleGraph β) : H.comap e ≃g H where
  toEquiv := e
  map_rel_iff' := Iff.rfl

private lemma isUnicyclic_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (hG : IsUnicyclic G) : IsUnicyclic H := by
  refine ⟨φ.connected_iff.mp hG.1, ?_⟩
  have hcardV : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  have hcardE : #G.edgeFinset = #H.edgeFinset := by
    refine Finset.card_bij (fun e _ => Sym2.map φ e) ?_ ?_ ?_
    · intro e he; rw [mem_edgeFinset] at he ⊢; rcases e with ⟨u, v⟩; exact φ.map_rel_iff.mpr he
    · intro e₁ _ e₂ _ h; exact Sym2.map.injective φ.injective h
    · intro e he; rw [mem_edgeFinset] at he; rcases e with ⟨u', v'⟩
      exact ⟨s(φ.symm u', φ.symm v'), mem_edgeFinset.mpr (φ.symm.map_rel_iff.mpr he), by simp⟩
  have hE := hG.2
  omega

private lemma isChemical_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (hG : IsChemical G) : IsChemical H := by
  intro w
  rw [← φ.symm.degree_eq w]
  exact hG (φ.symm w)

private lemma degree_congr_arg {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (h : x = y) : G.degree x = G.degree y := by
  subst h; rfl

private lemma cycleGraph_adj_eq_pred_or_succ {k : ℕ} (hk : 3 ≤ k) {u w : Fin k}
    (h : (cycleGraph k).Adj u w) :
    w = ⟨(u.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩ ∨
      w = ⟨(u.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  have hu := u.2; have hw := w.2
  rw [cycleGraph_adj'] at h
  rcases h with h | h
  · left; simp only [Fin.ext_iff]
    by_cases hle : w ≤ u
    · have hsub := Fin.coe_sub_iff_le.mpr hle
      have h1 : (w.1 : ℕ) ≤ u.1 := Fin.le_def.mp hle
      rw [hsub] at h
      have hu1 : 1 ≤ u.1 := by omega
      have hadd : u.1 + k - 1 = (u.1 - 1) + k := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hlt : u < w := lt_of_not_ge hle
      have hsub := Fin.coe_sub_iff_lt.mpr hlt
      have h1 : u.1 < w.1 := Fin.lt_def.mp hlt
      rw [hsub] at h
      have hu0 : u.1 = 0 := by omega
      rw [hu0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  · right; simp only [Fin.ext_iff]
    by_cases hle : u ≤ w
    · have hsub := Fin.coe_sub_iff_le.mpr hle
      have h1 : u.1 ≤ w.1 := Fin.le_def.mp hle
      rw [hsub] at h
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hlt : w < u := lt_of_not_ge hle
      have hsub := Fin.coe_sub_iff_lt.mpr hlt
      have h1 : w.1 < u.1 := Fin.lt_def.mp hlt
      rw [hsub] at h
      have hu_eq : u.1 + 1 = k := by omega
      rw [hu_eq, Nat.mod_self]
      omega

private lemma cycleGraph_degree_eq_two {k : ℕ} (hk : 3 ≤ k) (v : Fin k) :
    (cycleGraph k).degree v = 2 := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  subst hm
  exact SimpleGraph.cycleGraph_degree_three_le

private lemma cycleGraph_card_edgeFinset {k : ℕ} (hk : 3 ≤ k) :
    #(cycleGraph k).edgeFinset = k := by
  have hsum := (cycleGraph k).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin k, (cycleGraph k).degree v = 2 := fun v => cycleGraph_degree_eq_two hk v
  have hs : ∑ v : Fin k, (cycleGraph k).degree v = 2 * k := by
    rw [Finset.sum_congr rfl fun v _ => hdeg v, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  omega

private lemma cycleGraph_connected' {k : ℕ} (hk : 3 ≤ k) : (cycleGraph k).Connected := by
  have hk' : k = (k - 1) + 1 := by omega
  have hc := SimpleGraph.cycleGraph_connected (n := k - 1)
  rw [← hk'] at hc
  exact hc

private lemma card_filter_div2_eq_two {k m : ℕ} (hm : m = 2 * k) (u : Fin (k + c)) (hu : u.1 < k) :
    #{j : Fin m | (⟨j.1 / 2, by omega⟩ : Fin (k + c)) = u} = 2 := by
  have heq : Finset.univ.filter (fun j : Fin m => (⟨j.1 / 2, by omega⟩ : Fin (k + c)) = u) =
      {⟨2 * u.1, by omega⟩, ⟨2 * u.1 + 1, by omega⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [heq, Finset.card_pair]
  simp [Fin.ext_iff]

private lemma card_filter_div2_eq_zero {k c m : ℕ} (hm : m = 2 * k) (u : Fin (k + c)) (hu : k ≤ u.1) :
    #{j : Fin m | (⟨j.1 / 2, by omega⟩ : Fin (k + c)) = u} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  simp only [Fin.ext_iff]
  omega

/-- **Sharpness of Open Problem 3 (`arXiv:2507.17246v1`, Section 3)**:
For EVERY `n ≥ 3`, there exists a connected chemical unicyclic graph on `Fin n`
attaining `chemUnicyclicMaxBound n`. -/
theorem exists_chemUnicyclic_eq_maxBound (n : ℕ) (hn : 3 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsUnicyclic G ∧ IsChemical G ∧ eus G = chemUnicyclicMaxBound n := by
  classical
  -- Helper to transport any concrete extremal graph of cardinality `n` onto `Fin n`
  let liftAny : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → IsUnicyclic G → IsChemical G →
      eus G = chemUnicyclicMaxBound n →
      ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj),
        IsUnicyclic G' ∧ IsChemical G' ∧ eus G' = chemUnicyclicMaxBound n := by
    intro V _ _ G _ hcard huniG hchemG heusG
    let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    let G' : SimpleGraph (Fin n) := G.comap e
    let φ : G' ≃g G := isoComap e G
    exact ⟨G', inferInstance, isUnicyclic_of_iso φ.symm huniG,
      isChemical_of_iso φ.symm hchemG, (Iso.eus_eq φ).trans heusG⟩
  -- Helper to package an `attachLeaves C parent` graph onto `Fin n`
  let lift : ∀ {c m : ℕ} (hcm : c + m = n) (C : SimpleGraph (Fin c)) [DecidableRel C.Adj]
      (parent : Fin m → Fin c),
      IsUnicyclic C → (∀ v, (attachLeaves C parent).degree v ≤ 4) →
      eus (attachLeaves C parent) = chemUnicyclicMaxBound n →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        IsUnicyclic G ∧ IsChemical G ∧ eus G = chemUnicyclicMaxBound n := by
    intro c m hcm C _ parent hC hdeg heus
    exact liftAny (attachLeaves C parent) (by simp [hcm])
      ⟨attachLeaves_connected hC.1 parent, by
        rw [attachLeaves_card_edgeFinset, hC.2, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]⟩
      hdeg heus
  by_cases hn7 : 7 ≤ n
  · by_cases h8 : n = 8
    · subst h8
      let C := cycleGraph 3
      let parent : Fin 5 → Fin 3 := fun j => if j.1 < 2 then 0 else if j.1 < 4 then 1 else 2
      have hC : IsUnicyclic C :=
        ⟨cycleGraph_connected' (by omega), by rw [cycleGraph_card_edgeFinset (by omega), Fintype.card_fin]⟩
      refine lift (by omega : 3 + 5 = 8) C parent hC ?_ ?_
      · rintro (u | j)
        · rw [attachLeaves_degree_inl]; fin_cases u <;> decide
        · rw [attachLeaves_degree_inr]; omega
      · rw [attachLeaves_eus]
        have hd0 : C.degree 0 + #{j : Fin 5 | parent j = 0} = 4 := by decide
        have hd1 : C.degree 1 + #{j : Fin 5 | parent j = 1} = 4 := by decide
        have hd2 : C.degree 2 + #{j : Fin 5 | parent j = 2} = 3 := by decide
        have hleaf : ∑ j : Fin 5, eusWeight (C.degree (parent j) + #{i : Fin 5 | parent i = parent j}) 1 =
            4 * Real.sqrt 21 + Real.sqrt 13 := by
          rw [Fin.sum_univ_five]
          have hl0 : C.degree (parent 0) + #{i : Fin 5 | parent i = parent 0} = 4 := by decide
          have hl1 : C.degree (parent 1) + #{i : Fin 5 | parent i = parent 1} = 4 := by decide
          have hl2 : C.degree (parent 2) + #{i : Fin 5 | parent i = parent 2} = 4 := by decide
          have hl3 : C.degree (parent 3) + #{i : Fin 5 | parent i = parent 3} = 4 := by decide
          have hl4 : C.degree (parent 4) + #{i : Fin 5 | parent i = parent 4} = 3 := by decide
          rw [hl0, hl1, hl2, hl3, hl4, eusWeight_4_1, eusWeight_3_1]; ring
        have hE : C.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by decide
        rw [hleaf, hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [Sym2.lift_mk, hd0, hd1, hd2, eusWeight_4_4, eusWeight_4_3, chemUnicyclicMaxBound]
        norm_num; ring
    · have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with hm0 | hm1 | hm2
      · -- n = 3 * k, k >= 3
        let k := n / 3
        have hk3 : 3 ≤ k := by omega
        have hkn : k + 2 * k = n := by omega
        let C := cycleGraph k
        let parent : Fin (2 * k) → Fin k := fun j => ⟨j.1 / 2, by omega⟩
        have hC : IsUnicyclic C :=
          ⟨cycleGraph_connected' hk3, by rw [cycleGraph_card_edgeFinset hk3, Fintype.card_fin]⟩
        have hdegC : ∀ u : Fin k, C.degree u = 2 := fun u => cycleGraph_degree_eq_two hk3 u
        have hcnt : ∀ u : Fin k, #{j : Fin (2 * k) | parent j = u} = 2 :=
          fun u => card_filter_div2_eq_two (c := 0) (k := k) (m := 2 * k) rfl u u.2
        refine lift hkn C parent hC ?_ ?_
        · rintro (u | j)
          · rw [attachLeaves_degree_inl, hdegC u, hcnt u]
          · rw [attachLeaves_degree_inr]; omega
        · rw [attachLeaves_eus]
          have hd_all : ∀ u : Fin k, C.degree u + #{j : Fin (2 * k) | parent j = u} = 4 :=
            fun u => by rw [hdegC u, hcnt u]
          have hs1 : (∑ e ∈ C.edgeFinset, Sym2.lift ⟨fun u v => eusWeight (C.degree u + #{j | parent j = u})
              (C.degree v + #{j | parent j = v}), fun _ _ => eusWeight_comm _ _⟩ e) =
              (k : ℝ) * (4 * Real.sqrt 3) := by
            have hc : ∀ e ∈ C.edgeFinset, Sym2.lift ⟨fun u v => eusWeight (C.degree u + #{j | parent j = u})
                (C.degree v + #{j | parent j = v}), fun _ _ => eusWeight_comm _ _⟩ e = 4 * Real.sqrt 3 := by
              intro e _
              rcases e with ⟨u, v⟩
              simp [hd_all u, hd_all v, eusWeight_4_4]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, cycleGraph_card_edgeFinset hk3, nsmul_eq_mul]
          have hs2 : (∑ j : Fin (2 * k), eusWeight (C.degree (parent j) + #{i | parent i = parent j}) 1) =
              ((2 * k : ℕ) : ℝ) * Real.sqrt 21 := by
            have hc : ∀ j ∈ (Finset.univ : Finset (Fin (2 * k))),
                eusWeight (C.degree (parent j) + #{i | parent i = parent j}) 1 = Real.sqrt 21 := by
              intro j _; rw [hd_all (parent j), eusWeight_4_1]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hs1, hs2, chemUnicyclicMaxBound_mod0 hn7 hm0]
          unfold chemSlope
          have hnr : (n : ℝ) = 3 * (k : ℝ) := by exact_mod_cast (by omega : n = 3 * k)
          rw [hnr]; push_cast; ring
      · -- n = 3 * k + 1, k >= 2
        let k := n / 3
        have hk2 : 2 ≤ k := by omega
        have hkn : (k + 1) + 2 * k = n := by omega
        let C := cycleGraph (k + 1)
        let parent : Fin (2 * k) → Fin (k + 1) := fun j => ⟨j.1 / 2, by omega⟩
        have hC : IsUnicyclic C :=
          ⟨cycleGraph_connected' (by omega), by rw [cycleGraph_card_edgeFinset (by omega), Fintype.card_fin]⟩
        have hdegC : ∀ u : Fin (k + 1), C.degree u = 2 :=
          fun u => cycleGraph_degree_eq_two (by omega) u
        have hcnt_lt : ∀ u : Fin (k + 1), u.1 < k → #{j : Fin (2 * k) | parent j = u} = 2 :=
          fun u hu => card_filter_div2_eq_two (c := 1) rfl u hu
        have hcnt_ge : ∀ u : Fin (k + 1), k ≤ u.1 → #{j : Fin (2 * k) | parent j = u} = 0 :=
          fun u hu => card_filter_div2_eq_zero (c := 1) rfl u hu
        have hd_lt : ∀ u : Fin (k + 1), u.1 < k → C.degree u + #{j : Fin (2 * k) | parent j = u} = 4 :=
          fun u hu => by rw [hdegC u, hcnt_lt u hu]
        have hd_k : C.degree ⟨k, by omega⟩ + #{j : Fin (2 * k) | parent j = ⟨k, by omega⟩} = 2 := by
          rw [hdegC _, hcnt_ge _ le_rfl]
        refine lift hkn C parent hC ?_ ?_
        · rintro (u | j)
          · rw [attachLeaves_degree_inl]
            by_cases hu : u.1 < k
            · rw [hd_lt u hu]
            · rw [hdegC u, hcnt_ge u (by omega)]; omega
          · rw [attachLeaves_degree_inr]; omega
        · rw [attachLeaves_eus]
          let kv : Fin (k + 1) := ⟨k, by omega⟩
          have hkv0 : kv ≠ ⟨0, by omega⟩ := by simp [kv, Fin.ext_iff]; omega
          have hkv1 : kv ≠ ⟨k - 1, by omega⟩ := by simp [kv, Fin.ext_iff]; omega
          have hne_01 : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨k - 1, by omega⟩ := by
            simp [Fin.ext_iff]; omega
          have hpair_ne : s(kv, (⟨0, by omega⟩ : Fin (k + 1))) ≠ s(kv, ⟨k - 1, by omega⟩) := by
            intro h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hne_01 h2
            · exact hkv1 h1
          have hadj0 : C.Adj kv ⟨0, by omega⟩ := by
            rw [cycleGraph_adj']
            right
            have : (⟨0, by omega⟩ : Fin (k + 1)) < kv := by simp [kv, Fin.lt_def]; omega
            rw [Fin.coe_sub_iff_lt.mpr this]
            simp [kv]
          have hadj1 : C.Adj kv ⟨k - 1, by omega⟩ := by
            rw [cycleGraph_adj']
            left
            have : (⟨k - 1, by omega⟩ : Fin (k + 1)) ≤ kv := by simp [kv, Fin.le_def]
            rw [Fin.coe_sub_iff_le.mpr this]
            simp [kv]; omega
          let Ek := C.edgeFinset.filter (fun e => kv ∈ e)
          let Eo := C.edgeFinset.filter (fun e => kv ∉ e)
          have hdisjK : Disjoint Ek Eo := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
          have hunionK : Ek ∪ Eo = C.edgeFinset := by
            ext e; simp only [Ek, Eo, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => h.elim And.left And.left,
              fun h => by_cases (fun hv => Or.inl ⟨h, hv⟩) (fun hv => Or.inr ⟨h, hv⟩)⟩
          have hEk_eq : Ek = {s(kv, ⟨0, by omega⟩), s(kv, ⟨k - 1, by omega⟩)} := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro e he
              obtain ⟨heC, hkv⟩ := Finset.mem_filter.mp he
              rcases e with ⟨u, v⟩
              have hadj : C.Adj u v := C.mem_edgeFinset.mp heC
              simp only [Sym2.mem_iff] at hkv
              have hnbr_k : ∀ w : Fin (k + 1), C.Adj kv w → w = ⟨0, by omega⟩ ∨ w = ⟨k - 1, by omega⟩ := by
                intro w hw
                rcases cycleGraph_adj_eq_pred_or_succ (by omega : 3 ≤ k + 1) hw with rfl | rfl
                · right; ext; simp only [kv]
                  rw [show k + (k + 1) - 1 = (k - 1) + (k + 1) by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · left; ext; simp [kv, Nat.mod_self]
              rcases hkv with rfl | rfl
              · rcases hnbr_k v hadj with rfl | rfl <;> simp
              · rcases hnbr_k u hadj.symm with rfl | rfl <;> simp [Sym2.eq_swap]
            · rw [Finset.card_pair hpair_ne]
              have h1 : s(kv, ⟨0, by omega⟩) ∈ Ek := Finset.mem_filter.mpr ⟨C.mem_edgeFinset.mpr hadj0, by simp⟩
              have h2 : s(kv, ⟨k - 1, by omega⟩) ∈ Ek := Finset.mem_filter.mpr ⟨C.mem_edgeFinset.mpr hadj1, by simp⟩
              rw [← Finset.card_pair hpair_ne]
              exact Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩)
          have hEk_card : #Ek = 2 := by
            rw [hEk_eq, Finset.card_pair hpair_ne]
          have hEo_card : #Eo = k - 1 := by
            have := Finset.card_union_of_disjoint hdisjK
            rw [hunionK, cycleGraph_card_edgeFinset (by omega), hEk_card] at this
            omega
          have hsum_Ek : ∑ e ∈ Ek, Sym2.lift ⟨fun u v => eusWeight (C.degree u + #{j | parent j = u})
              (C.degree v + #{j | parent j = v}), fun _ _ => eusWeight_comm _ _⟩ e = 2 * Real.sqrt 28 := by
            rw [hEk_eq, Finset.sum_pair hpair_ne]
            have hd_kv : C.degree kv + #{j : Fin (2 * k) | parent j = kv} = 2 := hd_k
            have hd_0 := hd_lt ⟨0, by omega⟩ (by simp; omega)
            have hd_km1 := hd_lt ⟨k - 1, by omega⟩ (by simp; omega)
            simp only [Sym2.lift_mk, hd_kv, hd_0, hd_km1, eusWeight_2_4]
            ring
          have hsum_Eo : ∑ e ∈ Eo, Sym2.lift ⟨fun u v => eusWeight (C.degree u + #{j | parent j = u})
              (C.degree v + #{j | parent j = v}), fun _ _ => eusWeight_comm _ _⟩ e =
              ((k - 1 : ℕ) : ℝ) * (4 * Real.sqrt 3) := by
            have hc : ∀ e ∈ Eo, Sym2.lift ⟨fun u v => eusWeight (C.degree u + #{j | parent j = u})
                (C.degree v + #{j | parent j = v}), fun _ _ => eusWeight_comm _ _⟩ e = 4 * Real.sqrt 3 := by
              intro e he
              have hnk := (Finset.mem_filter.mp he).2
              rcases e with ⟨u, v⟩
              have hu : u.1 < k := by
                have hne : u ≠ kv := fun h => hnk (h ▸ Sym2.mem_mk_left u v)
                have := u.2; have : u.1 ≠ k := fun h => hne (Fin.ext h); omega
              have hv : v.1 < k := by
                have hne : v ≠ kv := fun h => hnk (h ▸ Sym2.mem_mk_right u v)
                have := v.2; have : v.1 ≠ k := fun h => hne (Fin.ext h); omega
              simp only [Sym2.lift_mk, hd_lt u hu, hd_lt v hv, eusWeight_4_4]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, hEo_card, nsmul_eq_mul]
          have hsum_leaf : ∑ j : Fin (2 * k), eusWeight (C.degree (parent j) + #{i | parent i = parent j}) 1 =
              ((2 * k : ℕ) : ℝ) * Real.sqrt 21 := by
            have hc : ∀ j ∈ (Finset.univ : Finset (Fin (2 * k))),
                eusWeight (C.degree (parent j) + #{i | parent i = parent j}) 1 = Real.sqrt 21 := by
              intro j _
              have hj : (parent j).1 < k := by simp [parent]; omega
              rw [hd_lt _ hj, eusWeight_4_1]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← hunionK, Finset.sum_union hdisjK, hsum_Ek, hsum_Eo, hsum_leaf]
          simp only [chemUnicyclicMaxBound, if_neg (by omega : n ≠ 3), if_neg (by omega : n ≠ 4),
            if_neg (by omega : n ≠ 5), if_neg (by omega : n ≠ 6), if_neg (by omega : n ≠ 8),
            if_neg (by omega : n % 3 ≠ 0), if_pos hm1]
          ring
      · -- n = 3 * k + 2, k >= 3
        let k := n / 3
        have hk3 : 3 ≤ k := by omega
        have : NeZero k := ⟨by omega⟩
        let C0 : SimpleGraph (Fin k ⊕ Fin 1) := attachLeaves (cycleGraph k) (fun _ : Fin 1 => (0 : Fin k))
        let parent : Fin (2 * k + 1) → Fin k ⊕ Fin 1 := fun j =>
          if hj : j.1 < 2 * (k - 1) then Sum.inl ⟨j.1 / 2 + 1, by omega⟩ else Sum.inr 0
        let G0 := attachLeaves C0 parent
        have hC0_uni : IsUnicyclic C0 :=
          ⟨attachLeaves_connected (cycleGraph_connected' hk3) _,
           by rw [attachLeaves_card_edgeFinset, cycleGraph_card_edgeFinset hk3, Fintype.card_sum,
               Fintype.card_fin, Fintype.card_fin]⟩
        have hdeg_cy : ∀ u : Fin k, (cycleGraph k).degree u = 2 :=
          fun u => cycleGraph_degree_eq_two hk3 u
        have hdegC0_0 : C0.degree (Sum.inl 0) = 3 := by
          rw [attachLeaves_degree_inl, hdeg_cy 0]
          have : #{_x : Fin 1 | (0 : Fin k) = 0} = 1 := by simp
          omega
        have hdegC0_pos : ∀ u : Fin k, u ≠ 0 → C0.degree (Sum.inl u) = 2 := by
          intro u hu
          rw [attachLeaves_degree_inl, hdeg_cy u]
          have : #{_x : Fin 1 | (0 : Fin k) = u} = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro _ _; exact hu.symm
          omega
        have hdegC0_k : C0.degree (Sum.inr 0) = 1 := attachLeaves_degree_inr _ _ 0
        have hcnt_0 : #{j : Fin (2 * k + 1) | parent j = Sum.inl 0} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _
          by_cases hj : j.1 < 2 * (k - 1)
          · simp [parent, hj, Fin.ext_iff]
          · simp [parent, hj]
        have hcnt_pos : ∀ u : Fin k, u ≠ 0 → #{j : Fin (2 * k + 1) | parent j = Sum.inl u} = 2 := by
          intro u hu
          have hu0 : 0 < u.1 := Nat.pos_of_ne_zero fun h => hu (Fin.ext h)
          have heq : Finset.univ.filter (fun j : Fin (2 * k + 1) => parent j = Sum.inl u) =
              {⟨2 * (u.1 - 1), by omega⟩, ⟨2 * (u.1 - 1) + 1, by omega⟩} := by
            ext j
            have hjlt := j.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            by_cases hj : j.1 < 2 * (k - 1)
            · simp only [parent, dif_pos hj, Sum.inl.injEq, Fin.ext_iff]
              omega
            · simp only [parent, dif_neg hj, reduceCtorEq, false_iff, not_or]
              constructor <;> intro h <;> have h' := congrArg Fin.val h <;> simp at h' <;> omega
          rw [heq, Finset.card_pair (by simp [Fin.ext_iff])]
        have hcnt_k : #{j : Fin (2 * k + 1) | parent j = Sum.inr 0} = 3 := by
          have heq : Finset.univ.filter (fun j : Fin (2 * k + 1) => parent j = Sum.inr 0) =
              {⟨2 * (k - 1), by omega⟩, ⟨2 * (k - 1) + 1, by omega⟩, ⟨2 * (k - 1) + 2, by omega⟩} := by
            ext j
            have hjlt := j.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            by_cases hj : j.1 < 2 * (k - 1)
            · simp only [parent, dif_pos hj, reduceCtorEq, false_iff, not_or]
              refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have h' := congrArg Fin.val h <;> simp at h' <;> omega
            · simp only [parent, dif_neg hj, true_iff, Fin.ext_iff]
              omega
          rw [heq, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
            Finset.card_pair (by simp [Fin.ext_iff])]
        have hd_0 : C0.degree (Sum.inl 0) + #{j : Fin (2 * k + 1) | parent j = Sum.inl 0} = 3 := by
          rw [hdegC0_0, hcnt_0]
        have hd_pos : ∀ x : Fin k ⊕ Fin 1, x ≠ Sum.inl 0 →
            C0.degree x + #{j : Fin (2 * k + 1) | parent j = x} = 4 := by
          rintro (u | j) hx
          · have hu : u ≠ 0 := fun h => hx (congrArg Sum.inl h)
            rw [hdegC0_pos u hu, hcnt_pos u hu]
          · have hj0 : j = 0 := Fin.ext (by omega)
            subst hj0
            rw [hdegC0_k, hcnt_k]
        refine liftAny G0 (by simp; omega)
          ⟨attachLeaves_connected hC0_uni.1 parent, by
            rw [attachLeaves_card_edgeFinset, hC0_uni.2]; simp⟩
          ?_ ?_
        · rintro ((u | j) | j)
          · rw [attachLeaves_degree_inl]
            by_cases hu : u = 0
            · subst hu; rw [hd_0]; omega
            · rw [hd_pos (Sum.inl u) (by simp [hu])]
          · rw [attachLeaves_degree_inl, hd_pos (Sum.inr j) (by simp)]
          · rw [attachLeaves_degree_inr]; omega
        · rw [attachLeaves_eus]
          let Ecore : Finset (Sym2 (Fin k ⊕ Fin 1)) :=
            (cycleGraph k).edgeFinset.image (Sym2.map Sum.inl)
          let eTip : Sym2 (Fin k ⊕ Fin 1) := s(Sum.inl 0, Sum.inr 0)
          have heTip_not : eTip ∉ Ecore := by
            simp only [Ecore, eTip, Finset.mem_image]
            rintro ⟨e0, _, h⟩
            rcases e0 with ⟨a, b⟩
            simp only [Sym2.map_mk, Sym2.eq_iff] at h
            rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
            · cases h2
            · cases h1
          have hC0_E : C0.edgeFinset = insert eTip Ecore := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro e he
              rw [C0.mem_edgeFinset] at he
              rcases e with ⟨a | i, b | j⟩
              · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s(a, b), (cycleGraph k).mem_edgeFinset.mpr he, rfl⟩)
              · change (0 : Fin k) = a at he
                have ha : a = 0 := he.symm
                have hj : j = 0 := Fin.ext (by omega)
                subst ha; subst hj; exact Finset.mem_insert_self _ _
              · change (0 : Fin k) = b at he
                have hb : b = 0 := he.symm
                have hi : i = 0 := Fin.ext (by omega)
                subst hb; subst hi; simp [eTip, Sym2.eq_swap]
              · exact False.elim he
            · rw [Finset.card_insert_of_notMem heTip_not,
                Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
                cycleGraph_card_edgeFinset hk3, hC0_uni.2, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
          have hcore_sum : ∑ e ∈ Ecore, Sym2.lift ⟨fun u v => eusWeight (C0.degree u + #{j | parent j = u})
              (C0.degree v + #{j | parent j = v}), fun _ _ => eusWeight_comm _ _⟩ e =
              2 * Real.sqrt 37 + ((k - 2 : ℕ) : ℝ) * (4 * Real.sqrt 3) := by
            unfold Ecore
            rw [Finset.sum_image (fun _ _ _ _ h => Sym2.map.injective Sum.inl_injective h)]
            let E0 := (cycleGraph k).edgeFinset.filter (fun e => (0 : Fin k) ∈ e)
            let Eo := (cycleGraph k).edgeFinset.filter (fun e => (0 : Fin k) ∉ e)
            have hdisjK : Disjoint E0 Eo := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
            have hunionK : E0 ∪ Eo = (cycleGraph k).edgeFinset := by
              ext e; simp only [E0, Eo, Finset.mem_union, Finset.mem_filter]
              exact ⟨fun h => h.elim And.left And.left,
                fun h => by_cases (fun hv => Or.inl ⟨h, hv⟩) (fun hv => Or.inr ⟨h, hv⟩)⟩
            have h0_adj : ∀ w : Fin k, (cycleGraph k).Adj 0 w →
                w = ⟨1, by omega⟩ ∨ w = ⟨k - 1, by omega⟩ := by
              intro w hw
              rcases cycleGraph_adj_eq_pred_or_succ hk3 hw with rfl | rfl
              · right; ext; simp only [Fin.val_zero, Nat.zero_add]; rw [Nat.mod_eq_of_lt (by omega)]
              · left; ext; simp only [Fin.val_zero, Nat.zero_add]; rw [Nat.mod_eq_of_lt (by omega)]
            have hadj01 : (cycleGraph k).Adj 0 ⟨1, by omega⟩ := by
              rw [cycleGraph_adj']; right
              rw [Fin.coe_sub_iff_le.mpr (by simp)]
              simp
            have hadj0k : (cycleGraph k).Adj 0 ⟨k - 1, by omega⟩ := by
              rw [cycleGraph_adj']; left
              have : (0 : Fin k) < ⟨k - 1, by omega⟩ := by simp [Fin.lt_def]; omega
              rw [Fin.coe_sub_iff_lt.mpr this]
              simp; omega
            have hpair_ne : s((0 : Fin k), ⟨1, by omega⟩) ≠ s((0 : Fin k), ⟨k - 1, by omega⟩) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · have := congrArg Fin.val h2; simp at this; omega
              · have := congrArg Fin.val h1; simp at this; omega
            have hE0_eq : E0 = {s((0 : Fin k), ⟨1, by omega⟩), s((0 : Fin k), ⟨k - 1, by omega⟩)} := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro e he
                obtain ⟨heC, h0⟩ := Finset.mem_filter.mp he
                rcases e with ⟨u, v⟩
                have hadj := (cycleGraph k).mem_edgeFinset.mp heC
                simp only [Sym2.mem_iff] at h0
                rcases h0 with rfl | rfl
                · rcases h0_adj v hadj with rfl | rfl <;> simp
                · rcases h0_adj u hadj.symm with rfl | rfl <;> simp [Sym2.eq_swap]
              · rw [Finset.card_pair hpair_ne, ← Finset.card_pair hpair_ne]
                exact Finset.card_le_card (Finset.insert_subset_iff.mpr
                  ⟨Finset.mem_filter.mpr ⟨(cycleGraph k).mem_edgeFinset.mpr hadj01, by simp⟩,
                   Finset.singleton_subset_iff.mpr
                    (Finset.mem_filter.mpr ⟨(cycleGraph k).mem_edgeFinset.mpr hadj0k, by simp⟩)⟩)
            have hE0_card : #E0 = 2 := by rw [hE0_eq, Finset.card_pair hpair_ne]
            have hEo_card : #Eo = k - 2 := by
              have := Finset.card_union_of_disjoint hdisjK
              rw [hunionK, cycleGraph_card_edgeFinset hk3, hE0_card] at this
              omega
            rw [← hunionK, Finset.sum_union hdisjK]
            have hsE0 : ∑ e ∈ E0, Sym2.lift ⟨fun u v => eusWeight (C0.degree u + #{j | parent j = u})
                (C0.degree v + #{j | parent j = v}), fun _ _ => eusWeight_comm _ _⟩ (Sym2.map Sum.inl e) =
                2 * Real.sqrt 37 := by
              rw [hE0_eq, Finset.sum_pair hpair_ne]
              have h1ne : (Sum.inl ⟨1, by omega⟩ : Fin k ⊕ Fin 1) ≠ Sum.inl 0 := by
                intro h; have h' := congrArg Fin.val (Sum.inl.inj h); simp at h'
              have hk1ne : (Sum.inl ⟨k - 1, by omega⟩ : Fin k ⊕ Fin 1) ≠ Sum.inl 0 := by
                intro h; have h' := congrArg Fin.val (Sum.inl.inj h); simp at h'; omega
              simp only [Sym2.map_mk, Sym2.lift_mk, hd_0, hd_pos _ h1ne, hd_pos _ hk1ne, eusWeight_3_4]
              ring
            have hsEo : ∑ e ∈ Eo, Sym2.lift ⟨fun u v => eusWeight (C0.degree u + #{j | parent j = u})
                (C0.degree v + #{j | parent j = v}), fun _ _ => eusWeight_comm _ _⟩ (Sym2.map Sum.inl e) =
                ((k - 2 : ℕ) : ℝ) * (4 * Real.sqrt 3) := by
              have hc : ∀ e ∈ Eo, Sym2.lift ⟨fun u v => eusWeight (C0.degree u + #{j | parent j = u})
                  (C0.degree v + #{j | parent j = v}), fun _ _ => eusWeight_comm _ _⟩ (Sym2.map Sum.inl e) =
                  4 * Real.sqrt 3 := by
                intro e he
                have hnv0 := (Finset.mem_filter.mp he).2
                rcases e with ⟨u, v⟩
                have hu : (Sum.inl u : Fin k ⊕ Fin 1) ≠ Sum.inl 0 := fun h => hnv0 (Sum.inl.inj h ▸ Sym2.mem_mk_left u v)
                have hv : (Sum.inl v : Fin k ⊕ Fin 1) ≠ Sum.inl 0 := fun h => hnv0 (Sum.inl.inj h ▸ Sym2.mem_mk_right u v)
                simp only [Sym2.map_mk, Sym2.lift_mk, hd_pos _ hu, hd_pos _ hv, eusWeight_4_4]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, hEo_card, nsmul_eq_mul]
            rw [hsE0, hsEo]
          have htip_val : Sym2.lift ⟨fun u v => eusWeight (C0.degree u + #{j | parent j = u})
              (C0.degree v + #{j | parent j = v}), fun _ _ => eusWeight_comm _ _⟩ eTip = Real.sqrt 37 := by
            simp only [eTip, Sym2.lift_mk, hd_0, hd_pos (Sum.inr 0) (by simp), eusWeight_3_4]
          have hsum_leaf : ∑ j : Fin (2 * k + 1), eusWeight (C0.degree (parent j) + #{i | parent i = parent j}) 1 =
              ((2 * k + 1 : ℕ) : ℝ) * Real.sqrt 21 := by
            have hc : ∀ j ∈ (Finset.univ : Finset (Fin (2 * k + 1))),
                eusWeight (C0.degree (parent j) + #{i | parent i = parent j}) 1 = Real.sqrt 21 := by
              intro j _
              have hne : parent j ≠ Sum.inl 0 := by
                dsimp [parent]
                split_ifs
                · simp [Fin.ext_iff]
                · simp
              rw [hd_pos (parent j) hne, eusWeight_4_1]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hC0_E, Finset.sum_insert heTip_not, htip_val, hcore_sum, hsum_leaf]
          simp only [chemUnicyclicMaxBound, if_neg (by omega : n ≠ 3), if_neg (by omega : n ≠ 4),
            if_neg (by omega : n ≠ 5), if_neg (by omega : n ≠ 6), if_neg (by omega : n ≠ 8),
            if_neg (by omega : n % 3 ≠ 0), if_neg (by omega : n % 3 ≠ 1)]
          ring
  · -- Small cases n ∈ {3, 4, 5, 6}: uniform C_3 + (n - 3) leaves!
    have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · refine ⟨cycleGraph 3, inferInstance,
        ⟨cycleGraph_connected' (by omega), by rw [cycleGraph_card_edgeFinset (by omega), Fintype.card_fin]⟩,
        fun v => by fin_cases v <;> decide, ?_⟩
      unfold eus chemUnicyclicMaxBound
      have hE : (cycleGraph 3).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by decide
      have hd : ∀ v : Fin 3, (cycleGraph 3).degree v = 2 := fun v => by fin_cases v <;> decide
      rw [hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [edgeWeight_mk, hd, eusWeight_2_2]
      norm_num; ring
    · let C := cycleGraph 3
      let parent : Fin 1 → Fin 3 := fun _ => 0
      have hC : IsUnicyclic C :=
        ⟨cycleGraph_connected' (by omega), by rw [cycleGraph_card_edgeFinset (by omega), Fintype.card_fin]⟩
      refine lift (by omega : 3 + 1 = 4) C parent hC ?_ ?_
      · rintro (u | j); · rw [attachLeaves_degree_inl]; fin_cases u <;> decide
        · rw [attachLeaves_degree_inr]; omega
      · rw [attachLeaves_eus]
        have hd0 : C.degree 0 + #{j : Fin 1 | parent j = 0} = 3 := by decide
        have hd1 : C.degree 1 + #{j : Fin 1 | parent j = 1} = 2 := by decide
        have hd2 : C.degree 2 + #{j : Fin 1 | parent j = 2} = 2 := by decide
        have hleaf : ∑ j : Fin 1, eusWeight (C.degree (parent j) + #{i : Fin 1 | parent i = parent j}) 1 =
            Real.sqrt 13 := by
          rw [Fin.sum_univ_one]
          have hl0 : C.degree (parent 0) + #{i : Fin 1 | parent i = parent 0} = 3 := by decide
          rw [hl0]; exact eusWeight_3_1
        have hE : C.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by decide
        rw [hleaf, hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [Sym2.lift_mk, hd0, hd1, hd2, eusWeight_3_2, eusWeight_2_2, chemUnicyclicMaxBound]
        norm_num; ring
    · let C := cycleGraph 3
      let parent : Fin 2 → Fin 3 := fun _ => 0
      have hC : IsUnicyclic C :=
        ⟨cycleGraph_connected' (by omega), by rw [cycleGraph_card_edgeFinset (by omega), Fintype.card_fin]⟩
      refine lift (by omega : 3 + 2 = 5) C parent hC ?_ ?_
      · rintro (u | j); · rw [attachLeaves_degree_inl]; fin_cases u <;> decide
        · rw [attachLeaves_degree_inr]; omega
      · rw [attachLeaves_eus]
        have hd0 : C.degree 0 + #{j : Fin 2 | parent j = 0} = 4 := by decide
        have hd1 : C.degree 1 + #{j : Fin 2 | parent j = 1} = 2 := by decide
        have hd2 : C.degree 2 + #{j : Fin 2 | parent j = 2} = 2 := by decide
        have hleaf : ∑ j : Fin 2, eusWeight (C.degree (parent j) + #{i : Fin 2 | parent i = parent j}) 1 =
            2 * Real.sqrt 21 := by
          rw [Fin.sum_univ_two]
          have hl0 : C.degree (parent 0) + #{i : Fin 2 | parent i = parent 0} = 4 := by decide
          rw [hl0, eusWeight_4_1]; ring
        have hE : C.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by decide
        rw [hleaf, hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [Sym2.lift_mk, hd0, hd1, hd2, eusWeight_4_2, eusWeight_2_2, chemUnicyclicMaxBound]
        norm_num; ring
    · let C := cycleGraph 3
      let parent : Fin 3 → Fin 3 := fun j => if j.1 < 2 then 0 else 1
      have hC : IsUnicyclic C :=
        ⟨cycleGraph_connected' (by omega), by rw [cycleGraph_card_edgeFinset (by omega), Fintype.card_fin]⟩
      refine lift (by omega : 3 + 3 = 6) C parent hC ?_ ?_
      · rintro (u | j); · rw [attachLeaves_degree_inl]; fin_cases u <;> decide
        · rw [attachLeaves_degree_inr]; omega
      · rw [attachLeaves_eus]
        have hd0 : C.degree 0 + #{j : Fin 3 | parent j = 0} = 4 := by decide
        have hd1 : C.degree 1 + #{j : Fin 3 | parent j = 1} = 3 := by decide
        have hd2 : C.degree 2 + #{j : Fin 3 | parent j = 2} = 2 := by decide
        have hleaf : ∑ j : Fin 3, eusWeight (C.degree (parent j) + #{i : Fin 3 | parent i = parent j}) 1 =
            2 * Real.sqrt 21 + Real.sqrt 13 := by
          rw [Fin.sum_univ_three]
          have hl0 : C.degree (parent 0) + #{i : Fin 3 | parent i = parent 0} = 4 := by decide
          have hl1 : C.degree (parent 1) + #{i : Fin 3 | parent i = parent 1} = 4 := by decide
          have hl2 : C.degree (parent 2) + #{i : Fin 3 | parent i = parent 2} = 3 := by decide
          rw [hl0, hl1, hl2, eusWeight_4_1, eusWeight_3_1]; ring
        have hE : C.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by decide
        rw [hleaf, hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [Sym2.lift_mk, hd0, hd1, hd2, eusWeight_4_3, eusWeight_4_2, eusWeight_3_2,
          chemUnicyclicMaxBound]
        norm_num; ring

/-! ## 4. Minimum `EUS` by Order and Girth (`arXiv:2507.17246v1`, Theorems 2.3 & 2.5) -/

/-- Exact minimum `EUS` index among connected graphs of order `n ≥ 3` and girth `g` (`3 ≤ g ≤ n`). -/
def minGirthBound (n g : ℕ) : ℝ :=
  if g = n then 2 * Real.sqrt 3 * (n : ℝ)
  else if g = n - 1 then 2 * Real.sqrt 3 * ((n - 3 : ℕ) : ℝ) + 2 * Real.sqrt 19 + Real.sqrt 13
  else 3 * Real.sqrt 19 + 2 * ((n - 4 : ℕ) : ℝ) * Real.sqrt 3 + Real.sqrt 7

lemma minGirthBound_eq_of_eq (n : ℕ) : minGirthBound n n = 2 * Real.sqrt 3 * (n : ℝ) := by
  simp [minGirthBound]

lemma minGirthBound_eq_of_pred {n : ℕ} (hn : 4 ≤ n) :
    minGirthBound n (n - 1) =
      2 * Real.sqrt 3 * ((n - 3 : ℕ) : ℝ) + 2 * Real.sqrt 19 + Real.sqrt 13 := by
  unfold minGirthBound
  rw [if_neg (by omega : n - 1 ≠ n), if_pos rfl]

lemma minGirthBound_eq_of_le_sub_two {n g : ℕ} (hg : g ≤ n - 2) (hn : 4 ≤ n) :
    minGirthBound n g =
      3 * Real.sqrt 19 + 2 * ((n - 4 : ℕ) : ℝ) * Real.sqrt 3 + Real.sqrt 7 := by
  simp only [minGirthBound, if_neg (by omega : g ≠ n), if_neg (by omega : g ≠ n - 1)]

instance pathGraphDecidable (n : ℕ) : DecidableRel (pathGraph n).Adj := fun u v =>
  decidable_of_iff (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) pathGraph_adj.symm

instance edgeDecidable {V : Type*} [DecidableEq V] (u v : V) :
    DecidableRel (SimpleGraph.edge u v).Adj := fun a b =>
  decidable_of_iff ((a = u ∧ b = v ∨ a = v ∧ b = u) ∧ u ≠ v)
    (by
      rw [SimpleGraph.edge_adj]
      constructor <;> rintro ⟨h, hne⟩ <;> refine ⟨h, ?_⟩
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm])

lemma pathGraph_card_edgeFinset {n : ℕ} (hn : 1 ≤ n) :
    #(pathGraph n).edgeFinset = n - 1 := by
  let f : Fin (n - 1) → Sym2 (Fin n) := fun i => s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)
  have hbij : #(Finset.univ : Finset (Fin (n - 1))) = #(pathGraph n).edgeFinset := by
    refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_
    · intro i _; dsimp only [f]; rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj]; left; rfl
    · intro i₁ _ i₂ _ h
      simp only [f, Sym2.eq_iff, Fin.ext_iff] at h
      omega
    · intro e he
      rcases e with ⟨u, v⟩
      have hu := u.2
      have hv := v.2
      rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj] at he
      rcases he with huv | hvu
      · refine ⟨⟨u.1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [f, Sym2.eq_iff, Fin.ext_iff]; left; exact ⟨trivial, huv⟩
      · refine ⟨⟨v.1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [f, Sym2.eq_iff, Fin.ext_iff]; right; exact ⟨trivial, hvu⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

lemma pathGraph_isAcyclic (n : ℕ) : (pathGraph n).IsAcyclic := by
  cases n with
  | zero => exact IsAcyclic.of_card_le_two (by simp)
  | succ m =>
    refine (isTree_iff_connected_and_card.mpr ⟨pathGraph_connected m, ?_⟩).isAcyclic
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← edgeFinset_card, pathGraph_card_edgeFinset (by omega)]
    omega

lemma pathGraph_walk_dist_le {n : ℕ} {u v : Fin n} (p : (pathGraph n).Walk u v) :
    v.1 ≤ u.1 + p.length ∧ u.1 ≤ v.1 + p.length := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | @cons _ w _ huw _ ih =>
    rw [pathGraph_adj] at huw
    rw [Walk.length_cons]
    rcases ih with ⟨h1, h2⟩
    rcases huw with h | h <;> omega

/-- Extremal graph `C_{n, g}` on `Fin n` (`3 ≤ g ≤ n`), obtained by adding the chord `(0, g - 1)`
to `pathGraph n`: equals `C_n` for `g = n`, `C_{n, n - 1}` for `g = n - 1`, and a `g`-cycle with
a pendant path `P_{n - g + 1}` attached at vertex `g - 1` for `g ≤ n - 2`. -/
def lollipopCycle (n g : ℕ) : SimpleGraph (Fin n) :=
  if _h : 3 ≤ g ∧ g ≤ n then
    pathGraph n ⊔ SimpleGraph.edge ⟨0, by omega⟩ ⟨g - 1, by omega⟩
  else ⊥

instance lollipopCycleDecidable (n g : ℕ) : DecidableRel (lollipopCycle n g).Adj := fun u v => by
  unfold lollipopCycle
  split_ifs
  · exact inferInstance
  · exact inferInstance

lemma lollipopCycle_eq_sup {n g : ℕ} (hg : 3 ≤ g) (hgn : g ≤ n) :
    lollipopCycle n g = pathGraph n ⊔ SimpleGraph.edge ⟨0, by omega⟩ ⟨g - 1, by omega⟩ :=
  dif_pos ⟨hg, hgn⟩

lemma lollipopCycle_adj_iff {n g : ℕ} (hg : 3 ≤ g) (hgn : g ≤ n) {u v : Fin n} :
    (lollipopCycle n g).Adj u v ↔
      (pathGraph n).Adj u v ∨ s(u, v) = s((⟨0, by omega⟩ : Fin n), ⟨g - 1, by omega⟩) := by
  rw [lollipopCycle_eq_sup hg hgn, sup_adj, SimpleGraph.edge_adj]
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨g - 1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl h
    · right; rw [Sym2.eq_iff]; exact h
  · rintro (h | h)
    · exact Or.inl h
    · right
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩

lemma lollipopCycle_connected {n g : ℕ} (hg : 3 ≤ g) (hgn : g ≤ n) :
    (lollipopCycle n g).Connected := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [lollipopCycle_eq_sup hg hgn]
  have hc : (pathGraph n).Connected := by rw [hm]; exact pathGraph_connected m
  exact hc.mono le_sup_left

lemma lollipopCycle_isUnicyclic {n g : ℕ} (hg : 3 ≤ g) (hgn : g ≤ n) :
    IsUnicyclic (lollipopCycle n g) := by
  refine ⟨lollipopCycle_connected hg hgn, ?_⟩
  have hset : (lollipopCycle n g).edgeFinset =
      (pathGraph n ⊔ SimpleGraph.edge ⟨0, by omega⟩ ⟨g - 1, by omega⟩).edgeFinset := by
    ext e; rcases e with ⟨u, v⟩
    simp only [mem_edgeFinset, mem_edgeSet]
    rw [lollipopCycle_eq_sup hg hgn]
  have hn : ¬(pathGraph n).Adj ⟨0, by omega⟩ ⟨g - 1, by omega⟩ := by
    rw [pathGraph_adj]; simp; omega
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨g - 1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  rw [hset, SimpleGraph.card_edgeFinset_sup_edge (pathGraph n) hn hne, pathGraph_card_edgeFinset (by omega),
    Fintype.card_fin]
  omega

private lemma lollipopCycle_girth_le (n m : ℕ) (hm : m + 3 ≤ n) :
    (lollipopCycle n (m + 3)).girth ≤ m + 3 := by
  let fHom : cycleGraph (m + 3) →g lollipopCycle n (m + 3) :=
    { toFun := Fin.castLE hm
      map_rel' := by
        intro u v huv
        rw [lollipopCycle_adj_iff (by omega) hm]
        rcases cycleGraph_adj_eq_pred_or_succ (by omega : 3 ≤ m + 3) huv with rfl | rfl
        · by_cases hu0 : u.1 = 0
          · right
            have hmod : (u.1 + (m + 3) - 1) % (m + 3) = m + 2 := by
              rw [hu0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            rw [Sym2.eq_iff]; left
            exact ⟨Fin.ext (by simp [hu0]), Fin.ext (by
              change (u.1 + (m + 3) - 1) % (m + 3) = m + 3 - 1
              rw [hmod]; omega)⟩
          · left
            rw [pathGraph_adj]; right
            have hu := u.2
            have hadd : u.1 + (m + 3) - 1 = (u.1 - 1) + (m + 3) := by omega
            have hmod : (u.1 + (m + 3) - 1) % (m + 3) = u.1 - 1 := by
              rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            change (u.1 + (m + 3) - 1) % (m + 3) + 1 = u.1
            rw [hmod]; omega
        · by_cases huend : u.1 = m + 2
          · right
            have hmod : (u.1 + 1) % (m + 3) = 0 := by
              rw [huend, show m + 2 + 1 = m + 3 by omega, Nat.mod_self]
            rw [Sym2.eq_iff]; right
            exact ⟨Fin.ext (by simp [huend]), Fin.ext (by simp [hmod])⟩
          · left
            rw [pathGraph_adj]; left
            have hu := u.2
            have hmod : (u.1 + 1) % (m + 3) = u.1 + 1 := Nat.mod_eq_of_lt (by omega)
            change u.1 + 1 = (u.1 + 1) % (m + 3)
            rw [hmod] }
  have hinj : Function.Injective fHom := Fin.castLE_injective hm
  have hc := (cycleGraph.isCycle_cycle (n := m)).map hinj (f := fHom)
  have hlen := SimpleGraph.girth_le_length hc
  simpa [Walk.length_map, cycleGraph.length_cycle] using hlen

private lemma isCycle_transfer {V : Type*} {G H : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hw : w.IsCycle) (hp : ∀ e ∈ w.edges, e ∈ H.edgeSet) :
    (w.transfer H hp).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_transfer, Walk.support_transfer]
  refine ⟨hw.edges_nodup, fun hnil => hw.ne_nil ?_, hw.support_nodup⟩
  have hlen : w.length = 0 := by simpa [Walk.length_transfer] using congrArg Walk.length hnil
  cases w with
  | nil => rfl
  | cons _ _ => simp at hlen

private lemma pathGraph_walk_of_lollipop_not_mem {n g : ℕ} (hg : 3 ≤ g) (hgn : g ≤ n)
    {x y : Fin n} (p : (lollipopCycle n g).Walk x y)
    (hne : s((⟨0, by omega⟩ : Fin n), ⟨g - 1, by omega⟩) ∉ p.edges) :
    ∃ q : (pathGraph n).Walk x y, q.length = p.length := by
  have hp : ∀ e ∈ p.edges, e ∈ (pathGraph n).edgeSet := by
    intro e he
    rcases e with ⟨a, b⟩
    have hadj : (lollipopCycle n g).Adj a b := p.adj_of_mem_edges he
    rw [lollipopCycle_adj_iff hg hgn] at hadj
    rcases hadj with h | h
    · exact (pathGraph n).mem_edgeSet.mpr h
    · exfalso; apply hne; rw [← h]; exact he
  exact ⟨p.transfer (pathGraph n) hp, Walk.length_transfer _ _⟩

lemma lollipopCycle_girth {n g : ℕ} (hg : 3 ≤ g) (hgn : g ≤ n) :
    (lollipopCycle n g).girth = g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
    exact lollipopCycle_girth_le n m hgn
  · have hno : ¬(lollipopCycle n g).IsAcyclic := (lollipopCycle_isUnicyclic hg hgn).not_isAcyclic
    obtain ⟨a, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hno
    rw [hlen]
    let u₀ : Fin n := ⟨0, by omega⟩
    let v₀ : Fin n := ⟨g - 1, by omega⟩
    let e₀ : Sym2 (Fin n) := s(u₀, v₀)
    have he₀ : e₀ ∈ w.edges := by
      by_contra hnot
      obtain ⟨hp⟩ : ∃ hp : ∀ e ∈ w.edges, e ∈ (pathGraph n).edgeSet, True := by
        refine ⟨fun e he => ?_, trivial⟩
        rcases e with ⟨x, y⟩
        have hadj := w.adj_of_mem_edges he
        rw [lollipopCycle_adj_iff hg hgn] at hadj
        rcases hadj with h | h
        · exact (pathGraph n).mem_edgeSet.mpr h
        · exfalso; apply hnot; change s(u₀, v₀) ∈ w.edges; rw [← h]; exact he
      exact pathGraph_isAcyclic n (w.transfer (pathGraph n) hp) (isCycle_transfer hw hp)
    have hu₀ : u₀ ∈ w.support := w.fst_mem_support_of_mem_edges he₀
    let w' := w.rotate u₀ hu₀
    have hw' : w'.IsCycle := hw.rotate hu₀
    have he₀' : e₀ ∈ w'.edges := (w.rotate_edges u₀ hu₀).mem_iff.mpr he₀
    have hlen' : w'.length = w.length := w.length_rotate u₀ hu₀
    cases hcons : w' with
    | nil => exact absurd hcons hw'.ne_nil
    | @cons _ x _ hadj p =>
      rw [hcons] at hw' he₀' hlen'
      have hp_path : p.IsPath := by simpa using hw'.isPath_tail
      have hlen_pos : 1 ≤ w'.length := by rw [hcons]; simp
      have hdist : g - 1 ≤ w.length - 1 := by
        by_cases hxv : x = v₀
        · subst hxv
          have he_not : e₀ ∉ p.edges := by
            have hnd := hw'.edges_nodup
            simp only [Walk.edges_cons, List.nodup_cons] at hnd
            exact hnd.1
          obtain ⟨q, hqlen⟩ := pathGraph_walk_of_lollipop_not_mem hg hgn p he_not
          have hd := (pathGraph_walk_dist_le q).2
          have hv0 : v₀.1 = g - 1 := rfl
          have hu0 : u₀.1 = 0 := rfl
          rw [hv0, hu0, hqlen] at hd
          rw [← hlen', Walk.length_cons]
          omega
        · have hxne : u₀ ≠ x := hadj.ne
          have he_p : e₀ ∈ p.edges := by
            simp only [Walk.edges_cons, List.mem_cons] at he₀'
            rcases he₀' with h | h
            · exfalso
              rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hxv h2.symm
              · exact hxne h1
            · exact h
          have hep_rev : e₀ ∈ p.reverse.edges := by
            rw [Walk.edges_reverse, List.mem_reverse]
            exact he_p
          have hp_rev_path : p.reverse.IsPath := hp_path.reverse
          cases hp_rev : p.reverse with
          | nil =>
            rw [hp_rev, Walk.edges_nil] at hep_rev
            cases hep_rev
          | @cons _ z _ hadj' q =>
            rw [hp_rev] at hp_rev_path hep_rev
            have hu₀_not : u₀ ∉ q.support := (Walk.cons_isPath_iff hadj' q).mp hp_rev_path |>.2
            have he_q : e₀ ∉ q.edges := fun hmem => hu₀_not (q.fst_mem_support_of_mem_edges hmem)
            have hz : z = v₀ := by
              simp only [Walk.edges_cons, List.mem_cons] at hep_rev
              rcases hep_rev with h | h
              · rw [Sym2.eq_iff] at h
                rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact h2.symm
                · exfalso; exact hadj'.ne h1
              · exact absurd h he_q
            subst hz
            let q' : (lollipopCycle n g).Walk v₀ u₀ := q.concat hadj.symm
            have he_q' : e₀ ∉ q'.edges := by
              intro hmem
              dsimp only [q'] at hmem
              rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
              rcases hmem with h | h
              · exact he_q h
              · rw [Sym2.eq_iff] at h
                rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hxne h1
                · exact hxv h2.symm
            obtain ⟨qP, hqPlen⟩ := pathGraph_walk_of_lollipop_not_mem hg hgn q' he_q'
            have hd := (pathGraph_walk_dist_le qP).2
            have hv0 : v₀.1 = g - 1 := rfl
            have hu0 : u₀.1 = 0 := rfl
            have hq_len : q'.length = p.length := by
              calc q'.length = q.length + 1 := Walk.length_concat q hadj.symm
                _ = p.reverse.length := by rw [hp_rev, Walk.length_cons]
                _ = p.length := p.length_reverse
            rw [hv0, hu0, hqPlen, hq_len] at hd
            rw [← hlen', Walk.length_cons]
            omega
      omega

lemma lollipopCycle_neighborFinset_zero {n g : ℕ} (hg : 3 ≤ g) (hgn : g ≤ n) :
    (lollipopCycle n g).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩, ⟨g - 1, by omega⟩} := by
  ext w
  rw [mem_neighborFinset, lollipopCycle_adj_iff hg hgn, pathGraph_adj, Sym2.eq_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  have hw := w.2
  constructor
  · rintro ((h | h) | (⟨_, h2⟩ | ⟨_, h2⟩))
    · left; omega
    · exfalso; omega
    · right; exact h2
    · exfalso; omega
  · rintro (h | h)
    · left; left; omega
    · right; left; exact ⟨trivial, h⟩

lemma lollipopCycle_neighborFinset_cycle_mid {n g : ℕ} (hg : 3 ≤ g) (hgn : g ≤ n)
    {i : Fin n} (hi0 : 0 < i.1) (hig : i.1 + 1 < g) :
    (lollipopCycle n g).neighborFinset i = {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
  ext w
  rw [mem_neighborFinset, lollipopCycle_adj_iff hg hgn, pathGraph_adj, Sym2.eq_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  have hw := w.2
  constructor
  · rintro ((h | h) | (⟨h1, _⟩ | ⟨_, h2⟩))
    · right; omega
    · left; omega
    · exfalso; omega
    · exfalso; omega
  · rintro (h | h)
    · left; right; omega
    · left; left; omega

lemma lollipopCycle_neighborFinset_hub_eq {n : ℕ} (hn : 3 ≤ n) :
    (lollipopCycle n n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩, ⟨0, by omega⟩} := by
  ext w
  rw [mem_neighborFinset, lollipopCycle_adj_iff hn le_rfl, pathGraph_adj, Sym2.eq_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  have hw := w.2
  constructor
  · rintro ((h | h) | (⟨h1, _⟩ | ⟨_, h2⟩))
    · exfalso; omega
    · left; omega
    · exfalso; omega
    · right; exact h2
  · rintro (h | h)
    · left; right; omega
    · right; right; exact ⟨trivial, h⟩

lemma lollipopCycle_neighborFinset_hub_lt {n g : ℕ} (hg : 3 ≤ g) (hgn : g < n) :
    (lollipopCycle n g).neighborFinset ⟨g - 1, by omega⟩ =
      {⟨0, by omega⟩, ⟨g - 2, by omega⟩, ⟨g, by omega⟩} := by
  ext w
  rw [mem_neighborFinset, lollipopCycle_adj_iff hg (le_of_lt hgn), pathGraph_adj, Sym2.eq_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  have hw := w.2
  constructor
  · rintro ((h | h) | (⟨h1, _⟩ | ⟨_, h2⟩))
    · right; right; omega
    · right; left; omega
    · exfalso; omega
    · left; exact h2
  · rintro (h | h | h)
    · right; right; exact ⟨trivial, h⟩
    · left; right; omega
    · left; left; omega

lemma lollipopCycle_neighborFinset_tail_mid {n g : ℕ} (hg : 3 ≤ g) (hgn : g < n)
    {i : Fin n} (hig : g ≤ i.1) (hin : i.1 + 1 < n) :
    (lollipopCycle n g).neighborFinset i = {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
  ext w
  rw [mem_neighborFinset, lollipopCycle_adj_iff hg (le_of_lt hgn), pathGraph_adj, Sym2.eq_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  have hw := w.2
  constructor
  · rintro ((h | h) | (⟨h1, _⟩ | ⟨_, h2⟩))
    · right; omega
    · left; omega
    · exfalso; omega
    · exfalso; omega
  · rintro (h | h)
    · left; right; omega
    · left; left; omega

lemma lollipopCycle_neighborFinset_tip {n g : ℕ} (hg : 3 ≤ g) (hgn : g < n) :
    (lollipopCycle n g).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
  ext w
  rw [mem_neighborFinset, lollipopCycle_adj_iff hg (le_of_lt hgn), pathGraph_adj, Sym2.eq_iff]
  simp only [Finset.mem_singleton, Fin.ext_iff]
  have hw := w.2
  constructor
  · rintro ((h | h) | (⟨h1, _⟩ | ⟨_, h2⟩))
    · exfalso; omega
    · omega
    · exfalso; omega
    · exfalso; omega
  · intro h; left; right; omega

lemma lollipopCycle_degree {n g : ℕ} (hg : 3 ≤ g) (hgn : g ≤ n) (i : Fin n) :
    (lollipopCycle n g).degree i =
      if g = n then 2
      else if i.1 = g - 1 then 3
      else if i.1 = n - 1 then 1
      else 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hgn_eq : g = n
  · subst hgn_eq
    rw [if_pos rfl]
    by_cases hi0 : i.1 = 0
    · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi']
      rw [lollipopCycle_neighborFinset_zero hg le_rfl, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    · by_cases hiend : i.1 = g - 1
      · have hi' : i = ⟨g - 1, by omega⟩ := Fin.ext hiend; rw [hi']
        rw [lollipopCycle_neighborFinset_hub_eq hg, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
      · have hi2 := i.2
        rw [lollipopCycle_neighborFinset_cycle_mid hg le_rfl (by omega) (by omega),
          Finset.card_pair (by simp [Fin.ext_iff])]
  · have hglt : g < n := lt_of_le_of_ne hgn hgn_eq
    rw [if_neg hgn_eq]
    by_cases hihub : i.1 = g - 1
    · rw [if_pos hihub]
      have hi' : i = ⟨g - 1, by omega⟩ := Fin.ext hihub; rw [hi']
      rw [lollipopCycle_neighborFinset_hub_lt hg hglt,
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    · rw [if_neg hihub]
      by_cases hitip : i.1 = n - 1
      · rw [if_pos hitip]
        have hi' : i = ⟨n - 1, by omega⟩ := Fin.ext hitip; rw [hi']
        rw [lollipopCycle_neighborFinset_tip hg hglt, Finset.card_singleton]
      · rw [if_neg hitip]
        have hi2 := i.2
        by_cases hi0 : i.1 = 0
        · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi']
          rw [lollipopCycle_neighborFinset_zero hg hgn, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
        · by_cases hig : i.1 + 1 < g
          · rw [lollipopCycle_neighborFinset_cycle_mid hg hgn (by omega) hig,
              Finset.card_pair (by simp [Fin.ext_iff])]
          · rw [lollipopCycle_neighborFinset_tail_mid hg hglt (by omega) (by omega),
              Finset.card_pair (by simp [Fin.ext_iff])]

lemma lollipopCycle_degree_eq_one_iff {n g : ℕ} (hg : 3 ≤ g) (hgn : g < n) (i : Fin n) :
    (lollipopCycle n g).degree i = 1 ↔ i.1 = n - 1 := by
  rw [lollipopCycle_degree hg hgn.le i, if_neg (by omega)]
  by_cases h1 : i.1 = g - 1 <;> by_cases h2 : i.1 = n - 1 <;> simp [h1, h2] <;> omega

/-- Exact `EUS` value of `lollipopCycle n g` across all three girth regimes (`g = n`, `g = n - 1`, `g ≤ n - 2`). -/
lemma lollipopCycle_eus {n g : ℕ} (hg : 3 ≤ g) (hgn : g ≤ n) :
    eus (lollipopCycle n g) = minGirthBound n g := by
  have huni := lollipopCycle_isUnicyclic hg hgn
  have hcardE : #(lollipopCycle n g).edgeFinset = n := by
    rw [huni.2, Fintype.card_fin]
  by_cases hgn_eq : g = n
  · subst hgn_eq
    rw [minGirthBound_eq_of_eq]
    unfold eus
    have hterm : ∀ e ∈ (lollipopCycle g g).edgeFinset, edgeWeight (lollipopCycle g g) e = 2 * Real.sqrt 3 := by
      intro e _; rcases e with ⟨u, v⟩
      rw [edgeWeight_mk, lollipopCycle_degree hg le_rfl u, lollipopCycle_degree hg le_rfl v,
        if_pos rfl, if_pos rfl, eusWeight_2_2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcardE, nsmul_eq_mul]
    ring
  · have hglt : g < n := lt_of_le_of_ne hgn hgn_eq
    have hdeg_pt : ∀ v : Fin n,
        v.1 ≠ g - 1 → v.1 ≠ n - 1 → (lollipopCycle n g).degree v = 2 := by
      intro v h1 h2
      rw [lollipopCycle_degree hg hgn v, if_neg hgn_eq, if_neg h1, if_neg h2]
    have hdeg_hub : (lollipopCycle n g).degree ⟨g - 1, by omega⟩ = 3 := by
      rw [lollipopCycle_degree hg hgn _, if_neg hgn_eq, if_pos rfl]
    have hdeg_tip : (lollipopCycle n g).degree ⟨n - 1, by omega⟩ = 1 := by
      rw [lollipopCycle_degree hg hgn _, if_neg hgn_eq, if_neg (by simp; omega), if_pos rfl]
    by_cases hpred : g = n - 1
    · subst hpred
      rw [minGirthBound_eq_of_pred (by omega : 4 ≤ n)]
      let e1 : Sym2 (Fin n) := s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
      let e2 : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨n - 2, by omega⟩)
      let e3 : Sym2 (Fin n) := s(⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩)
      have he1 : e1 ∈ (lollipopCycle n (n - 1)).edgeFinset := by
        rw [mem_edgeFinset, mem_edgeSet, lollipopCycle_adj_iff hg hgn, pathGraph_adj]
        left; left; simp; omega
      have he2 : e2 ∈ (lollipopCycle n (n - 1)).edgeFinset := by
        rw [mem_edgeFinset, mem_edgeSet, lollipopCycle_adj_iff hg hgn]
        right; rw [Sym2.eq_iff]; left; exact ⟨Fin.ext rfl, Fin.ext (by simp; omega)⟩
      have he3 : e3 ∈ (lollipopCycle n (n - 1)).edgeFinset := by
        rw [mem_edgeFinset, mem_edgeSet, lollipopCycle_adj_iff hg hgn, pathGraph_adj]
        left; left; simp; omega
      have hne12 : e2 ≠ e1 := by intro h; rw [Sym2.eq_iff] at h; simp [Fin.ext_iff] at h; omega
      have hne13 : e3 ≠ e1 := by intro h; rw [Sym2.eq_iff] at h; simp [Fin.ext_iff] at h; omega
      have hne23 : e3 ≠ e2 := by intro h; rw [Sym2.eq_iff] at h; simp [Fin.ext_iff] at h; omega
      let E0 := (((lollipopCycle n (n - 1)).edgeFinset.erase e1).erase e2).erase e3
      have hE0_card : #E0 = n - 3 := by
        have hm2 : e2 ∈ (lollipopCycle n (n - 1)).edgeFinset.erase e1 :=
          Finset.mem_erase.mpr ⟨hne12, he2⟩
        have hm3 : e3 ∈ ((lollipopCycle n (n - 1)).edgeFinset.erase e1).erase e2 :=
          Finset.mem_erase.mpr ⟨hne23, Finset.mem_erase.mpr ⟨hne13, he3⟩⟩
        rw [Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem he1, hcardE]
        omega
      have hrest : ∀ e ∈ E0, edgeWeight (lollipopCycle n (n - 1)) e = 2 * Real.sqrt 3 := by
        intro e he
        have h3 := Finset.mem_erase.mp he
        have h2 := Finset.mem_erase.mp h3.2
        have h1 := Finset.mem_erase.mp h2.2
        rcases e with ⟨u, v⟩
        have hadj := (lollipopCycle n (n - 1)).mem_edgeFinset.mp h1.2
        have hu_tip : u.1 ≠ n - 1 := by
          intro hu
          have hu' : u = ⟨n - 1, by omega⟩ := Fin.ext hu
          rw [hu'] at hadj
          have hmem : v ∈ (lollipopCycle n (n - 1)).neighborFinset ⟨n - 1, by omega⟩ :=
            (mem_neighborFinset _ _ _).mpr hadj
          rw [lollipopCycle_neighborFinset_tip hg hglt, Finset.mem_singleton] at hmem
          apply h1.1; dsimp only [e1]; rw [hu', hmem, Sym2.eq_swap]
        have hv_tip : v.1 ≠ n - 1 := by
          intro hv
          have hv' : v = ⟨n - 1, by omega⟩ := Fin.ext hv
          rw [hv'] at hadj
          have hmem : u ∈ (lollipopCycle n (n - 1)).neighborFinset ⟨n - 1, by omega⟩ :=
            (mem_neighborFinset _ _ _).mpr hadj.symm
          rw [lollipopCycle_neighborFinset_tip hg hglt, Finset.mem_singleton] at hmem
          apply h1.1; dsimp only [e1]; rw [hv', hmem]
        have hu_hub : u.1 ≠ (n - 1) - 1 := by
          intro hu
          have hu' : u = ⟨(n - 1) - 1, by omega⟩ := Fin.ext hu
          rw [hu'] at hadj
          have hmem : v ∈ (lollipopCycle n (n - 1)).neighborFinset ⟨(n - 1) - 1, by omega⟩ :=
            (mem_neighborFinset _ _ _).mpr hadj
          rw [lollipopCycle_neighborFinset_hub_lt hg hglt, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · apply h2.1; dsimp only [e2]; rw [hu', Sym2.eq_iff]
            right; exact ⟨Fin.ext (by simp; omega), Fin.ext rfl⟩
          · apply h3.1; dsimp only [e3]; rw [hu', Sym2.eq_iff]
            right; exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
          · exact hv_tip (by simp)
        have hv_hub : v.1 ≠ (n - 1) - 1 := by
          intro hv
          have hv' : v = ⟨(n - 1) - 1, by omega⟩ := Fin.ext hv
          rw [hv'] at hadj
          have hmem : u ∈ (lollipopCycle n (n - 1)).neighborFinset ⟨(n - 1) - 1, by omega⟩ :=
            (mem_neighborFinset _ _ _).mpr hadj.symm
          rw [lollipopCycle_neighborFinset_hub_lt hg hglt, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · apply h2.1; dsimp only [e2]; rw [hv', Sym2.eq_iff]
            left; exact ⟨Fin.ext rfl, Fin.ext (by simp; omega)⟩
          · apply h3.1; dsimp only [e3]; rw [hv', Sym2.eq_iff]
            left; exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
          · exact hu_tip (by simp)
        simp only [edgeWeight_mk, hdeg_pt u hu_hub hu_tip, hdeg_pt v hv_hub hv_tip, eusWeight_2_2]
      have hm2 : e2 ∈ (lollipopCycle n (n - 1)).edgeFinset.erase e1 :=
        Finset.mem_erase.mpr ⟨hne12, he2⟩
      have hm3 : e3 ∈ ((lollipopCycle n (n - 1)).edgeFinset.erase e1).erase e2 :=
        Finset.mem_erase.mpr ⟨hne23, Finset.mem_erase.mpr ⟨hne13, he3⟩⟩
      unfold eus
      rw [← Finset.sum_erase_add _ _ he1, ← Finset.sum_erase_add _ _ hm2,
        ← Finset.sum_erase_add _ _ hm3]
      change (∑ e ∈ E0, edgeWeight (lollipopCycle n (n - 1)) e) +
          edgeWeight (lollipopCycle n (n - 1)) e3 + edgeWeight (lollipopCycle n (n - 1)) e2 +
          edgeWeight (lollipopCycle n (n - 1)) e1 = _
      rw [Finset.sum_congr rfl hrest, Finset.sum_const, hE0_card, nsmul_eq_mul]
      have hw1 : edgeWeight (lollipopCycle n (n - 1)) e1 = Real.sqrt 13 := by
        simp only [e1, edgeWeight_mk]
        have ha : (lollipopCycle n (n - 1)).degree ⟨n - 2, by omega⟩ = 3 := by
          rw [show (⟨n - 2, by omega⟩ : Fin n) = ⟨(n - 1) - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
          exact hdeg_hub
        have hb : (lollipopCycle n (n - 1)).degree ⟨n - 1, by omega⟩ = 1 := hdeg_tip
        rw [ha, hb, eusWeight_3_1]
      have hw2 : edgeWeight (lollipopCycle n (n - 1)) e2 = Real.sqrt 19 := by
        simp only [e2, edgeWeight_mk]
        have ha : (lollipopCycle n (n - 1)).degree ⟨0, by omega⟩ = 2 := hdeg_pt _ (by simp; omega) (by simp; omega)
        have hb : (lollipopCycle n (n - 1)).degree ⟨n - 2, by omega⟩ = 3 := by
          rw [show (⟨n - 2, by omega⟩ : Fin n) = ⟨(n - 1) - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
          exact hdeg_hub
        rw [ha, hb, eusWeight_2_3]
      have hw3 : edgeWeight (lollipopCycle n (n - 1)) e3 = Real.sqrt 19 := by
        simp only [e3, edgeWeight_mk]
        have ha : (lollipopCycle n (n - 1)).degree ⟨n - 3, by omega⟩ = 2 := hdeg_pt _ (by simp; omega) (by simp; omega)
        have hb : (lollipopCycle n (n - 1)).degree ⟨n - 2, by omega⟩ = 3 := by
          rw [show (⟨n - 2, by omega⟩ : Fin n) = ⟨(n - 1) - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
          exact hdeg_hub
        rw [ha, hb, eusWeight_2_3]
      rw [hw1, hw2, hw3]; ring
    · have hg2 : g ≤ n - 2 := by omega
      rw [minGirthBound_eq_of_le_sub_two hg2 (by omega : 4 ≤ n)]
      let e1 : Sym2 (Fin n) := s(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
      let e2 : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨g - 1, by omega⟩)
      let e3 : Sym2 (Fin n) := s(⟨g - 2, by omega⟩, ⟨g - 1, by omega⟩)
      let e4 : Sym2 (Fin n) := s(⟨g - 1, by omega⟩, ⟨g, by omega⟩)
      have he1 : e1 ∈ (lollipopCycle n g).edgeFinset := by
        rw [mem_edgeFinset, mem_edgeSet, lollipopCycle_adj_iff hg hgn, pathGraph_adj]; left; left; simp; omega
      have he2 : e2 ∈ (lollipopCycle n g).edgeFinset := by
        rw [mem_edgeFinset, mem_edgeSet, lollipopCycle_adj_iff hg hgn]; right; rfl
      have he3 : e3 ∈ (lollipopCycle n g).edgeFinset := by
        rw [mem_edgeFinset, mem_edgeSet, lollipopCycle_adj_iff hg hgn, pathGraph_adj]; left; left; simp; omega
      have he4 : e4 ∈ (lollipopCycle n g).edgeFinset := by
        rw [mem_edgeFinset, mem_edgeSet, lollipopCycle_adj_iff hg hgn, pathGraph_adj]; left; left; simp; omega
      have hne12 : e2 ≠ e1 := by intro h; rw [Sym2.eq_iff] at h; simp [Fin.ext_iff] at h; omega
      have hne13 : e3 ≠ e1 := by intro h; rw [Sym2.eq_iff] at h; simp [Fin.ext_iff] at h; omega
      have hne14 : e4 ≠ e1 := by intro h; rw [Sym2.eq_iff] at h; simp [Fin.ext_iff] at h; omega
      have hne23 : e3 ≠ e2 := by intro h; rw [Sym2.eq_iff] at h; simp [Fin.ext_iff] at h; omega
      have hne24 : e4 ≠ e2 := by intro h; rw [Sym2.eq_iff] at h; simp [Fin.ext_iff] at h; omega
      have hne34 : e4 ≠ e3 := by intro h; rw [Sym2.eq_iff] at h; simp [Fin.ext_iff] at h; omega
      let E0 := ((((lollipopCycle n g).edgeFinset.erase e1).erase e2).erase e3).erase e4
      have hm2 : e2 ∈ (lollipopCycle n g).edgeFinset.erase e1 := Finset.mem_erase.mpr ⟨hne12, he2⟩
      have hm3 : e3 ∈ ((lollipopCycle n g).edgeFinset.erase e1).erase e2 :=
        Finset.mem_erase.mpr ⟨hne23, Finset.mem_erase.mpr ⟨hne13, he3⟩⟩
      have hm4 : e4 ∈ (((lollipopCycle n g).edgeFinset.erase e1).erase e2).erase e3 :=
        Finset.mem_erase.mpr ⟨hne34, Finset.mem_erase.mpr ⟨hne24, Finset.mem_erase.mpr ⟨hne14, he4⟩⟩⟩
      have hE0_card : #E0 = n - 4 := by
        rw [Finset.card_erase_of_mem hm4, Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2,
          Finset.card_erase_of_mem he1, hcardE]
        omega
      have hrest : ∀ e ∈ E0, edgeWeight (lollipopCycle n g) e = 2 * Real.sqrt 3 := by
        intro e he
        have h4 := Finset.mem_erase.mp he
        have h3 := Finset.mem_erase.mp h4.2
        have h2 := Finset.mem_erase.mp h3.2
        have h1 := Finset.mem_erase.mp h2.2
        rcases e with ⟨u, v⟩
        have hadj := (lollipopCycle n g).mem_edgeFinset.mp h1.2
        have hu_tip : u.1 ≠ n - 1 := by
          intro hu
          have hu' : u = ⟨n - 1, by omega⟩ := Fin.ext hu
          rw [hu'] at hadj
          have hmem : v ∈ (lollipopCycle n g).neighborFinset ⟨n - 1, by omega⟩ :=
            (mem_neighborFinset _ _ _).mpr hadj
          rw [lollipopCycle_neighborFinset_tip hg hglt, Finset.mem_singleton] at hmem
          apply h1.1; dsimp only [e1]; rw [hu', hmem, Sym2.eq_swap]
        have hv_tip : v.1 ≠ n - 1 := by
          intro hv
          have hv' : v = ⟨n - 1, by omega⟩ := Fin.ext hv
          rw [hv'] at hadj
          have hmem : u ∈ (lollipopCycle n g).neighborFinset ⟨n - 1, by omega⟩ :=
            (mem_neighborFinset _ _ _).mpr hadj.symm
          rw [lollipopCycle_neighborFinset_tip hg hglt, Finset.mem_singleton] at hmem
          apply h1.1; dsimp only [e1]; rw [hv', hmem]
        have hu_hub : u.1 ≠ g - 1 := by
          intro hu
          have hu' : u = ⟨g - 1, by omega⟩ := Fin.ext hu
          rw [hu'] at hadj
          have hmem : v ∈ (lollipopCycle n g).neighborFinset ⟨g - 1, by omega⟩ :=
            (mem_neighborFinset _ _ _).mpr hadj
          rw [lollipopCycle_neighborFinset_hub_lt hg hglt, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · apply h2.1; dsimp only [e2]; rw [hu', Sym2.eq_swap]
          · apply h3.1; dsimp only [e3]; rw [hu', Sym2.eq_swap]
          · apply h4.1; dsimp only [e4]; rw [hu']
        have hv_hub : v.1 ≠ g - 1 := by
          intro hv
          have hv' : v = ⟨g - 1, by omega⟩ := Fin.ext hv
          rw [hv'] at hadj
          have hmem : u ∈ (lollipopCycle n g).neighborFinset ⟨g - 1, by omega⟩ :=
            (mem_neighborFinset _ _ _).mpr hadj.symm
          rw [lollipopCycle_neighborFinset_hub_lt hg hglt, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · apply h2.1; dsimp only [e2]; rw [hv']
          · apply h3.1; dsimp only [e3]; rw [hv']
          · apply h4.1; dsimp only [e4]; rw [hv', Sym2.eq_swap]
        simp only [edgeWeight_mk, hdeg_pt u hu_hub hu_tip, hdeg_pt v hv_hub hv_tip, eusWeight_2_2]
      unfold eus
      rw [← Finset.sum_erase_add _ _ he1, ← Finset.sum_erase_add _ _ hm2,
        ← Finset.sum_erase_add _ _ hm3, ← Finset.sum_erase_add _ _ hm4]
      change (∑ e ∈ E0, edgeWeight (lollipopCycle n g) e) +
          edgeWeight (lollipopCycle n g) e4 + edgeWeight (lollipopCycle n g) e3 +
          edgeWeight (lollipopCycle n g) e2 + edgeWeight (lollipopCycle n g) e1 = _
      rw [Finset.sum_congr rfl hrest, Finset.sum_const, hE0_card, nsmul_eq_mul]
      have hw1 : edgeWeight (lollipopCycle n g) e1 = Real.sqrt 7 := by
        simp only [e1, edgeWeight_mk, hdeg_pt ⟨n - 2, by omega⟩ (by simp; omega) (by simp; omega),
          hdeg_tip, eusWeight_2_1]
      have hw2 : edgeWeight (lollipopCycle n g) e2 = Real.sqrt 19 := by
        simp only [e2, edgeWeight_mk, hdeg_pt ⟨0, by omega⟩ (by simp; omega) (by simp; omega),
          hdeg_hub, eusWeight_2_3]
      have hw3 : edgeWeight (lollipopCycle n g) e3 = Real.sqrt 19 := by
        simp only [e3, edgeWeight_mk, hdeg_pt ⟨g - 2, by omega⟩ (by simp; omega) (by simp; omega),
          hdeg_hub, eusWeight_2_3]
      have hw4 : edgeWeight (lollipopCycle n g) e4 = Real.sqrt 19 := by
        simp only [e4, edgeWeight_mk, hdeg_hub,
          hdeg_pt ⟨g, by omega⟩ (by simp; omega) (by simp; omega), eusWeight_3_2]
      rw [hw1, hw2, hw3, hw4]; ring

/-! ### 4.2 Structural Cycle Helpers & Graph Isomorphisms to `C_{n, g}` -/

private def isoOfEquivOfAdjOfCardEq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : V ≃ W) (hmap : ∀ u v, G.Adj u v → H.Adj (e u) (e v))
    (hcard : #G.edgeFinset = #H.edgeFinset) : G ≃g H where
  toEquiv := e
  map_rel_iff' := by
    have himg : G.edgeFinset.image (Sym2.map e) = H.edgeFinset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp hx
        rcases e0 with ⟨u, v⟩
        exact H.mem_edgeFinset.mpr (hmap u v (G.mem_edgeFinset.mp he0))
      · rw [Finset.card_image_of_injective _ (Sym2.map.injective e.injective), hcard]
    intro u v
    refine ⟨fun hadj => ?_, hmap u v⟩
    have hmem : s(e u, e v) ∈ G.edgeFinset.image (Sym2.map e) := by
      rw [himg]; exact H.mem_edgeFinset.mpr hadj
    obtain ⟨e0, he0, heq⟩ := Finset.mem_image.mp hmem
    rcases e0 with ⟨u', v'⟩
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← e.injective h1, ← e.injective h2]; exact G.mem_edgeFinset.mp he0
    · rw [← e.injective h1, ← e.injective h2]; exact (G.mem_edgeFinset.mp he0).symm


private def cycleGraph_rot {m : ℕ} (hm : 3 ≤ m) (c : Fin m) :
    cycleGraph m ≃g cycleGraph m :=
  letI : NeZero m := ⟨by omega⟩
  { toEquiv := Equiv.addRight c
    map_rel_iff' := by
      intro a b
      rw [cycleGraph_adj', cycleGraph_adj']
      simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub] }

private def lollipopCycle_eq_iso_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    lollipopCycle n n ≃g cycleGraph n := by
  refine isoOfEquivOfAdjOfCardEq (Equiv.refl (Fin n)) ?_ ?_
  · intro u v huv
    rw [lollipopCycle_adj_iff hn le_rfl] at huv
    rcases huv with h | h
    · exact pathGraph_le_cycleGraph h
    · have hadj0 : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
        rw [cycleGraph_adj']
        left
        have : NeZero n := ⟨by omega⟩
        have hlt : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by
          simp [Fin.lt_def]; omega
        rw [Fin.coe_sub_iff_lt.mpr hlt]
        simp; omega
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj0
      · exact hadj0.symm
  · rw [(lollipopCycle_isUnicyclic hn le_rfl).2, Fintype.card_fin, cycleGraph_card_edgeFinset hn]

private lemma unicyclic_girth_le_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (huni : IsUnicyclic G) :
    3 ≤ G.girth ∧ G.girth ≤ Fintype.card V := by
  have hno := huni.not_isAcyclic
  obtain ⟨a, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hno
  refine ⟨SimpleGraph.three_le_girth hno, ?_⟩
  rw [hlen]
  have h3 := hw.three_le_length
  let f : Fin w.length → V := fun i => w.getVert i.1
  have hinj : Function.Injective f := by
    intro i j hij
    ext
    exact hw.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij
  simpa using Fintype.card_le_of_injective f hinj

private lemma iso_lollipopCycle_of_girth_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (huni : IsUnicyclic G) (hn : 3 ≤ Fintype.card V)
    (hg : G.girth = Fintype.card V) :
    Nonempty (G ≃g lollipopCycle (Fintype.card V) (Fintype.card V)) := by
  let n := Fintype.card V
  have hno := huni.not_isAcyclic
  obtain ⟨a, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hno
  have hwlen : w.length = n := by rw [← hlen, hg]
  let f : Fin n → V := fun i => w.getVert i.1
  have hinj : Function.Injective f := by
    intro i j hij
    ext
    exact hw.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij
  let e : Fin n ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [n]⟩)
  refine ⟨(isoOfEquivOfAdjOfCardEq e ?_ ?_).symm⟩
  · intro i j hij
    rw [lollipopCycle_adj_iff hn le_rfl, pathGraph_adj, Sym2.eq_iff] at hij
    rcases hij with (h | h) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have h1 : w.getVert j.1 = w.getVert (i.1 + 1) := by rw [h]
      simp only [e, Equiv.coe_ofBijective, f]
      rw [h1]
      exact w.adj_getVert_succ (by omega)
    · have h1 : w.getVert i.1 = w.getVert (j.1 + 1) := by rw [h]
      simp only [e, Equiv.coe_ofBijective, f]
      rw [h1]
      exact (w.adj_getVert_succ (by omega)).symm
    · simp only [e, Equiv.coe_ofBijective, f]
      have hadj := w.adj_getVert_succ (i := n - 1) (by omega)
      have h0 : w.getVert 0 = w.getVert ((n - 1) + 1) := by
        rw [show (n - 1) + 1 = w.length by omega, Walk.getVert_zero, Walk.getVert_length]
      rw [h0]
      exact hadj.symm
    · simp only [e, Equiv.coe_ofBijective, f]
      have hadj := w.adj_getVert_succ (i := n - 1) (by omega)
      have h0 : w.getVert 0 = w.getVert ((n - 1) + 1) := by
        rw [show (n - 1) + 1 = w.length by omega, Walk.getVert_zero, Walk.getVert_length]
      rw [h0]
      exact hadj
  · rw [(lollipopCycle_isUnicyclic hn le_rfl).2, Fintype.card_fin, huni.2]

private lemma unicyclic_all_degree_eq_two_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (huni : IsUnicyclic G)
    (h2 : ∀ v : V, 2 ≤ G.degree v) (v : V) : G.degree v = 2 := by
  by_contra hne
  have hgt : 2 < G.degree v := by have := h2 v; omega
  have hlt : ∑ x : V, 2 < ∑ x : V, G.degree x :=
    Finset.sum_lt_sum (fun x _ => h2 x) ⟨v, Finset.mem_univ _, hgt⟩
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    G.sum_degrees_eq_twice_card_edges, huni.2] at hlt
  omega

private lemma unicyclic_girth_eq_card_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (huni : IsUnicyclic G)
    (h2 : ∀ v : V, 2 ≤ G.degree v) : G.girth = Fintype.card V := by
  have hno := huni.not_isAcyclic
  obtain ⟨a, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hno
  have hdeg : ∀ v : V, G.degree v = 2 := unicyclic_all_degree_eq_two_of_two_le huni h2
  have h3 := hw.three_le_length
  have hclosed : ∀ {x y : V}, x ∈ w.support → G.Adj x y → y ∈ w.support := by
    intro x y hx hadj
    obtain ⟨i, hx_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    have hi_lt : ∃ k < w.length, w.getVert k = x := by
      by_cases hil : i = w.length
      · refine ⟨0, by omega, ?_⟩
        rw [Walk.getVert_zero, ← hx_eq, hil, Walk.getVert_length]
      · exact ⟨i, by omega, hx_eq⟩
    obtain ⟨k, hk_lt, hxk⟩ := hi_lt
    subst hxk
    let prev : V := if k = 0 then w.getVert (w.length - 1) else w.getVert (k - 1)
    let next : V := w.getVert (k + 1)
    have hprev_mem : prev ∈ w.support := by
      dsimp [prev]; split_ifs <;> exact Walk.getVert_mem_support _ _
    have hnext_mem : next ∈ w.support := Walk.getVert_mem_support _ _
    have hadj_prev : G.Adj (w.getVert k) prev := by
      dsimp [prev]
      split_ifs with hk0
      · subst hk0
        have hp := w.adj_getVert_succ (i := w.length - 1) (by omega)
        have hlen_eq : w.getVert 0 = w.getVert ((w.length - 1) + 1) := by
          rw [show (w.length - 1) + 1 = w.length by omega, Walk.getVert_zero, Walk.getVert_length]
        rw [hlen_eq]
        exact hp.symm
      · have hp := w.adj_getVert_succ (i := k - 1) (by omega)
        rw [show (k - 1) + 1 = k by omega] at hp
        exact hp.symm
    have hadj_next : G.Adj (w.getVert k) next := w.adj_getVert_succ hk_lt
    have hne_pn : prev ≠ next := by
      dsimp [prev, next]
      split_ifs with hk0
      · subst hk0
        intro heq
        exact hw.snd_ne_penultimate heq.symm
      · exact hw.getVert_sub_one_ne_getVert_add_one (by omega)
    have hsub : ({prev, next} : Finset V) ⊆ G.neighborFinset (w.getVert k) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [G.mem_neighborFinset]
      rcases hz with rfl | rfl <;> assumption
    have hnbr_eq : G.neighborFinset (w.getVert k) = {prev, next} := by
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [G.card_neighborFinset_eq_degree, hdeg _, Finset.card_pair hne_pn]
    have hymem : y ∈ ({prev, next} : Finset V) := by
      rw [← hnbr_eq, G.mem_neighborFinset]; exact hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
    rcases hymem with rfl | rfl <;> assumption
  have hwalk : ∀ {u v : V} (q : G.Walk u v), u ∈ w.support → v ∈ w.support := by
    intro u v q hu
    induction q with
    | nil => exact hu
    | cons h q' ih => exact ih (hclosed hu h)
  have hall : ∀ y : V, y ∈ w.support := by
    intro y
    obtain ⟨q⟩ := huni.1 a y
    exact hwalk q w.start_mem_support
  have hcov : Finset.univ ⊆ (Finset.univ : Finset (Fin w.length)).image (fun i => w.getVert i.1) := by
    intro y _
    obtain ⟨i, hy, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hall y)
    by_cases hil : i = w.length
    · refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [Walk.getVert_zero, ← hy, hil, Walk.getVert_length]
    · exact Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, hy⟩
  have hcard_le : Fintype.card V ≤ w.length := by
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ ≤ ((Finset.univ : Finset (Fin w.length)).image (fun i => w.getVert i.1)).card :=
        Finset.card_le_card hcov
      _ ≤ (Finset.univ : Finset (Fin w.length)).card := Finset.card_image_le
      _ = w.length := by simp
  have hle := (unicyclic_girth_le_card huni).2
  omega

private lemma unicyclic_exists_degree_one_of_girth_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (huni : IsUnicyclic G)
    (hn : 3 ≤ Fintype.card V) (hg : G.girth < Fintype.card V) :
    ∃ u : V, G.degree u = 1 := by
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_contra hnone
  push Not at hnone
  have h2 : ∀ v : V, 2 ≤ G.degree v := fun v => by
    have := connected_degree_pos_of_nontrivial huni.1 v
    have := hnone v
    omega
  have heq := unicyclic_girth_eq_card_of_two_le huni h2
  omega

private lemma iso_lollipopCycle_of_base_tail {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (huni : IsUnicyclic G)
    {n g : ℕ} (hn_card : Fintype.card V = n) (hg : 3 ≤ g) (hgn : g ≤ n - 1)
    {u v : V} (hadj : G.Adj u v)
    (φ : (G.induce ({u}ᶜ : Set V)) ≃g lollipopCycle (n - 1) g)
    (hφ : φ ⟨v, hadj.ne.symm⟩ = ⟨n - 2, by omega⟩) :
    Nonempty (G ≃g lollipopCycle n g) := by
  let H := G.induce ({u}ᶜ : Set V)
  let toFun : Fin n → V := fun i => if hi : i.1 < n - 1 then (φ.symm ⟨i.1, hi⟩).1 else u
  let invFun : V → Fin n := fun x =>
    if hx : x = u then ⟨n - 1, by omega⟩ else ⟨(φ ⟨x, hx⟩).1, by omega⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro i
    dsimp only [toFun, invFun]
    by_cases hi : i.1 < n - 1
    · rw [dif_pos hi]
      have hne : (φ.symm ⟨i.1, hi⟩).1 ≠ u := (φ.symm ⟨i.1, hi⟩).2
      rw [dif_neg hne]
      apply Fin.ext
      have hsub : (⟨(φ.symm ⟨i.1, hi⟩).1, hne⟩ : ({u}ᶜ : Set V)) = φ.symm ⟨i.1, hi⟩ :=
        Subtype.ext rfl
      change (φ ⟨(φ.symm ⟨i.1, hi⟩).1, hne⟩).1 = i.1
      rw [hsub, φ.apply_symm_apply]
    · rw [dif_neg hi, dif_pos rfl]
      ext; dsimp; have := i.2; omega
  have hright : Function.RightInverse invFun toFun := by
    intro x
    dsimp only [toFun, invFun]
    by_cases hx : x = u
    · rw [dif_pos hx, dif_neg (by simp)]; exact hx.symm
    · rw [dif_neg hx, dif_pos ((φ ⟨x, hx⟩).2)]
      have h1 : (⟨(φ ⟨x, hx⟩).1, (φ ⟨x, hx⟩).2⟩ : Fin (n - 1)) = φ ⟨x, hx⟩ := Fin.ext rfl
      rw [h1, φ.symm_apply_apply]
  let e : Fin n ≃ V := ⟨toFun, invFun, hleft, hright⟩
  refine ⟨(isoOfEquivOfAdjOfCardEq e ?_ ?_).symm⟩
  · intro i j hij
    have h4 : 4 ≤ n := by omega
    rw [lollipopCycle_adj_iff hg (by omega)] at hij
    rcases hij with hp | hch
    · rw [pathGraph_adj] at hp
      rcases hp with h | h
      · by_cases hj : j.1 < n - 1
        · have hi : i.1 < n - 1 := by omega
          have hadjH : (lollipopCycle (n - 1) g).Adj ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
            rw [lollipopCycle_adj_iff hg hgn, pathGraph_adj]; left; left; simp [h]
          have hadjH' : H.Adj (φ.symm ⟨i.1, hi⟩) (φ.symm ⟨j.1, hj⟩) :=
            φ.symm.map_rel_iff.mpr hadjH
          change G.Adj (toFun i) (toFun j)
          dsimp only [toFun]
          rw [dif_pos hi, dif_pos hj]
          exact hadjH'
        · have hj' : j.1 = n - 1 := by have := j.2; omega
          have hi' : i.1 = n - 2 := by omega
          have hi_lt : i.1 < n - 1 := by omega
          have hfin : (⟨i.1, hi_lt⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ := Fin.ext hi'
          have hvi : (φ.symm ⟨i.1, hi_lt⟩).1 = v := by
            rw [hfin, ← hφ, φ.symm_apply_apply]
          change G.Adj (toFun i) (toFun j)
          dsimp only [toFun]
          rw [dif_pos hi_lt, dif_neg hj, hvi]
          exact hadj.symm
      · by_cases hi : i.1 < n - 1
        · have hj : j.1 < n - 1 := by omega
          have hadjH : (lollipopCycle (n - 1) g).Adj ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
            rw [lollipopCycle_adj_iff hg hgn, pathGraph_adj]; left; right; simp [h]
          have hadjH' : H.Adj (φ.symm ⟨i.1, hi⟩) (φ.symm ⟨j.1, hj⟩) :=
            φ.symm.map_rel_iff.mpr hadjH
          change G.Adj (toFun i) (toFun j)
          dsimp only [toFun]
          rw [dif_pos hi, dif_pos hj]
          exact hadjH'
        · have hi' : i.1 = n - 1 := by have := i.2; omega
          have hj' : j.1 = n - 2 := by omega
          have hj_lt : j.1 < n - 1 := by omega
          have hfin : (⟨j.1, hj_lt⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ := Fin.ext hj'
          have hvj : (φ.symm ⟨j.1, hj_lt⟩).1 = v := by
            rw [hfin, ← hφ, φ.symm_apply_apply]
          change G.Adj (toFun i) (toFun j)
          dsimp only [toFun]
          rw [dif_neg hi, dif_pos hj_lt, hvj]
          exact hadj
    · rw [Sym2.eq_iff] at hch
      rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hi : (0 : ℕ) < n - 1 := by omega
        have hj : g - 1 < n - 1 := by omega
        have hadjH : (lollipopCycle (n - 1) g).Adj ⟨0, hi⟩ ⟨g - 1, hj⟩ := by
          rw [lollipopCycle_adj_iff hg hgn]; right; rfl
        have hadjH' : H.Adj (φ.symm ⟨0, hi⟩) (φ.symm ⟨g - 1, hj⟩) :=
          φ.symm.map_rel_iff.mpr hadjH
        change G.Adj (toFun ⟨0, by omega⟩) (toFun ⟨g - 1, by omega⟩)
        dsimp only [toFun]
        rw [dif_pos hi, dif_pos hj]
        exact hadjH'
      · have hi : g - 1 < n - 1 := by omega
        have hj : (0 : ℕ) < n - 1 := by omega
        have hadjH : (lollipopCycle (n - 1) g).Adj ⟨g - 1, hi⟩ ⟨0, hj⟩ := by
          rw [lollipopCycle_adj_iff hg hgn]; right; rw [Sym2.eq_swap]
        have hadjH' : H.Adj (φ.symm ⟨g - 1, hi⟩) (φ.symm ⟨0, hj⟩) :=
          φ.symm.map_rel_iff.mpr hadjH
        change G.Adj (toFun ⟨g - 1, by omega⟩) (toFun ⟨0, by omega⟩)
        dsimp only [toFun]
        rw [dif_pos hi, dif_pos hj]
        exact hadjH'
  · rw [(lollipopCycle_isUnicyclic hg (by omega)).2, Fintype.card_fin, huni.2, hn_card]

/-! ### 4.3 Inductive Leaf-Peeling Proof of Theorems 2.3 & 2.5 + Errata -/

/-- Auxiliary leaf potential `w_leaf`: `7/100` for degree-1 vertices adjacent to degree 3,
`9/25` for degree-1 vertices adjacent to degree `≥ 4`, and `0` otherwise. -/
def leafWeight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℝ :=
  if G.degree x = 1 then
    if ∃ y : V, G.Adj x y ∧ G.degree y = 3 then 7 / 100
    else if ∃ y : V, G.Adj x y ∧ 4 ≤ G.degree y then 9 / 25
    else 0
  else 0

def leafPot {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ x : V, leafWeight G x

lemma leafWeight_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    0 ≤ leafWeight G x := by
  unfold leafWeight
  split_ifs <;> norm_num

lemma leafPot_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ leafPot G :=
  Finset.sum_nonneg fun x _ => leafWeight_nonneg G x

lemma leafWeight_eq_of_degree_one_adj {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} (hx : G.degree x = 1) (hxy : G.Adj x y) :
    leafWeight G x =
      if G.degree y = 3 then 7 / 100 else if 4 ≤ G.degree y then 9 / 25 else 0 := by
  obtain ⟨z, _, huniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hx
  have hxy' : ∀ w, G.Adj x w ↔ w = y := fun w =>
    ⟨fun hw => (huniq w hw).trans (huniq y hxy).symm, fun hw => hw ▸ hxy⟩
  unfold leafWeight
  rw [if_pos hx]
  have h3 : (∃ w, G.Adj x w ∧ G.degree w = 3) ↔ G.degree y = 3 :=
    ⟨fun ⟨w, hw, hd⟩ => by rwa [← (hxy' w).mp hw], fun hd => ⟨y, hxy, hd⟩⟩
  have h4 : (∃ w, G.Adj x w ∧ 4 ≤ G.degree w) ↔ 4 ≤ G.degree y :=
    ⟨fun ⟨w, hw, hd⟩ => by rwa [← (hxy' w).mp hw], fun hd => ⟨y, hxy, hd⟩⟩
  by_cases hy3 : G.degree y = 3
  · rw [if_pos (h3.mpr hy3), if_pos hy3]
  · rw [if_neg (mt h3.mp hy3), if_neg hy3]
    by_cases hy4 : 4 ≤ G.degree y
    · rw [if_pos (h4.mpr hy4), if_pos hy4]
    · rw [if_neg (mt h4.mp hy4), if_neg hy4]

lemma Iso.leafPot_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) : leafPot G = leafPot H := by
  unfold leafPot
  refine Fintype.sum_equiv φ.toEquiv _ _ fun x => ?_
  change leafWeight G x = leafWeight H (φ x)
  unfold leafWeight
  rw [φ.degree_eq x]
  have h3 : (∃ y : V, G.Adj x y ∧ G.degree y = 3) ↔ ∃ y' : W, H.Adj (φ x) y' ∧ H.degree y' = 3 := by
    constructor
    · rintro ⟨y, hxy, hy⟩; exact ⟨φ y, φ.map_rel_iff.mpr hxy, (φ.degree_eq y).trans hy⟩
    · rintro ⟨y', hxy', hy'⟩
      refine ⟨φ.symm y', φ.map_rel_iff.mp (by simpa using hxy'), ?_⟩
      rw [← φ.degree_eq (φ.symm y'), φ.apply_symm_apply]
      exact hy'
  have h4 : (∃ y : V, G.Adj x y ∧ 4 ≤ G.degree y) ↔ ∃ y' : W, H.Adj (φ x) y' ∧ 4 ≤ H.degree y' := by
    constructor
    · rintro ⟨y, hxy, hy⟩; exact ⟨φ y, φ.map_rel_iff.mpr hxy, (φ.degree_eq y) ▸ hy⟩
    · rintro ⟨y', hxy', hy'⟩
      refine ⟨φ.symm y', φ.map_rel_iff.mp (by simpa using hxy'), ?_⟩
      rw [← φ.degree_eq (φ.symm y'), φ.apply_symm_apply]
      exact hy'
  by_cases hx : G.degree x = 1
  · rw [if_pos hx, if_pos hx]
    by_cases ha3 : ∃ y : V, G.Adj x y ∧ G.degree y = 3
    · rw [if_pos ha3, if_pos (h3.mp ha3)]
    · rw [if_neg ha3, if_neg (mt h3.mpr ha3)]
      by_cases ha4 : ∃ y : V, G.Adj x y ∧ 4 ≤ G.degree y
      · rw [if_pos ha4, if_pos (h4.mp ha4)]
      · rw [if_neg ha4, if_neg (mt h4.mpr ha4)]
  · rw [if_neg hx, if_neg hx]

private lemma leafPot_lollipopCycle_pred {n : ℕ} (hn : 4 ≤ n) :
    leafPot (lollipopCycle n (n - 1)) = 7 / 100 := by
  unfold leafPot
  let tip : Fin n := ⟨n - 1, by omega⟩
  rw [Finset.sum_eq_single_of_mem tip (Finset.mem_univ _)]
  · have hdeg_tip : (lollipopCycle n (n - 1)).degree tip = 1 := by
      rw [lollipopCycle_degree_eq_one_iff (by omega) (by omega)]
    have hadj_tip : (lollipopCycle n (n - 1)).Adj tip ⟨n - 2, by omega⟩ := by
      rw [lollipopCycle_adj_iff (by omega) (by omega), pathGraph_adj]
      left; right; simp [tip]; omega
    have hdeg_hub : (lollipopCycle n (n - 1)).degree ⟨n - 2, by omega⟩ = 3 := by
      rw [lollipopCycle_degree (by omega) (by omega), if_neg (by omega), if_pos (by simp; omega)]
    rw [leafWeight_eq_of_degree_one_adj _ hdeg_tip hadj_tip, hdeg_hub]
    norm_num
  · intro x _ hxne
    have hx1 : (lollipopCycle n (n - 1)).degree x ≠ 1 := by
      rw [ne_eq, lollipopCycle_degree_eq_one_iff (by omega) (by omega) x]
      intro h; apply hxne; exact Fin.ext h
    simp [leafWeight, hx1]

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    Fintype.card ({u}ᶜ : Set V) = Fintype.card V - 1 := by
  have h : Fintype.card ({u}ᶜ : Set V) = Fintype.card {x : V // ¬x = u} := rfl
  rw [h, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private lemma induce_compl_singleton_isUnicyclic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (huni : IsUnicyclic G) (_hn : 4 ≤ Fintype.card V)
    {u : V} (hu : G.degree u = 1) :
    IsUnicyclic (G.induce ({u}ᶜ : Set V)) := by
  refine ⟨huni.1.induce_compl_singleton_of_degree_eq_one hu, ?_⟩
  rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet, huni.2, hu,
    card_compl_singleton]

private lemma induce_compl_singleton_girth_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (huni : IsUnicyclic G) (hn : 4 ≤ Fintype.card V)
    {u : V} (hu : G.degree u = 1) :
    (G.induce ({u}ᶜ : Set V)).girth = G.girth := by
  let H := G.induce ({u}ᶜ : Set V)
  have hH_uni := induce_compl_singleton_isUnicyclic huni hn hu
  have hH_no := hH_uni.not_isAcyclic
  have hcont : H ⊑ G := ⟨SimpleGraph.Copy.induce G ({u}ᶜ : Set V)⟩
  have hge : G.girth ≤ H.girth := hcont.girth_le hH_no
  have hno := huni.not_isAcyclic
  obtain ⟨a, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hno
  have h3 := hw.three_le_length
  have hu_not : u ∉ w.support := by
    intro hu_mem
    obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu_mem
    have hi_lt : ∃ k < w.length, w.getVert k = u := by
      by_cases hil : i = w.length
      · exact ⟨0, by omega, by rw [Walk.getVert_zero, ← hi_eq, hil, Walk.getVert_length]⟩
      · exact ⟨i, by omega, hi_eq⟩
    obtain ⟨k, hk_lt, hku⟩ := hi_lt
    let prev : V := if k = 0 then w.getVert (w.length - 1) else w.getVert (k - 1)
    let next : V := w.getVert (k + 1)
    have hadj_prev : G.Adj (w.getVert k) prev := by
      dsimp [prev]
      split_ifs with hk0
      · subst hk0
        have hp := w.adj_getVert_succ (i := w.length - 1) (by omega)
        have hlen_eq : w.getVert 0 = w.getVert ((w.length - 1) + 1) := by
          rw [show (w.length - 1) + 1 = w.length by omega, Walk.getVert_zero, Walk.getVert_length]
        rw [hlen_eq]; exact hp.symm
      · have hp := w.adj_getVert_succ (i := k - 1) (by omega)
        rw [show (k - 1) + 1 = k by omega] at hp; exact hp.symm
    have hadj_next : G.Adj (w.getVert k) next := w.adj_getVert_succ hk_lt
    have hne_pn : prev ≠ next := by
      dsimp [prev, next]
      split_ifs with hk0
      · subst hk0; intro heq; exact hw.snd_ne_penultimate heq.symm
      · exact hw.getVert_sub_one_ne_getVert_add_one (by omega)
    rw [hku] at hadj_prev hadj_next
    have h2 : 2 ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree, ← Finset.card_pair hne_pn]
      exact Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨(G.mem_neighborFinset u prev).mpr hadj_prev,
         Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset u next).mpr hadj_next)⟩)
    omega
  have hw_sub : ∀ x ∈ w.support, x ∈ ({u}ᶜ : Set V) := fun x hx hxu =>
    hu_not (Set.mem_singleton_iff.mp hxu ▸ hx)
  let wH := w.induce ({u}ᶜ : Set V) hw_sub
  have hwH_cyc : wH.IsCycle := by
    have h := hw
    rw [← Walk.map_induce w hw_sub] at h
    exact h.of_map
  have hle : H.girth ≤ G.girth := by
    have h1 := SimpleGraph.girth_le_length hwH_cyc
    have hlen_eq : wH.length = w.length := by
      have h := congrArg Walk.length (Walk.map_induce w hw_sub)
      rwa [Walk.length_map] at h
    rw [hlen_eq, ← hlen] at h1
    exact h1
  exact le_antisymm hle hge

private lemma induce_compl_singleton_neighborFinset_image {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (x : ({u}ᶜ : Set V)) :
    ((G.induce ({u}ᶜ : Set V)).neighborFinset x).image Subtype.val =
      (G.neighborFinset x.1).erase u := by
  ext w
  simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase, Subtype.exists]
  constructor
  · rintro ⟨y, hy, hadj, rfl⟩
    exact ⟨Set.mem_compl_singleton_iff.mp hy, hadj⟩
  · rintro ⟨hwu, hadj⟩
    exact ⟨w, Set.mem_compl_singleton_iff.mpr hwu, hadj, rfl⟩

private lemma induce_compl_singleton_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hu : G.degree u = 1) (huv : G.Adj u v) (x : ({u}ᶜ : Set V)) :
    (G.induce ({u}ᶜ : Set V)).degree x =
      if x.1 = v then G.degree v - 1 else G.degree x.1 := by
  let H := G.induce ({u}ᶜ : Set V)
  have himg := induce_compl_singleton_neighborFinset_image G u x
  have hcard : H.degree x = #((G.neighborFinset x.1).erase u) := by
    rw [← H.card_neighborFinset_eq_degree, ← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  obtain ⟨w0, _, huniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hu
  have hvu : ∀ z, G.Adj z u ↔ z = v := fun z =>
    ⟨fun h => (huniq z h.symm).trans (huniq v huv).symm, fun hz => hz ▸ huv.symm⟩
  rw [hcard]
  by_cases hxv : x.1 = v
  · rw [if_pos hxv, hxv]
    have humem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    rw [Finset.card_erase_of_mem humem, G.card_neighborFinset_eq_degree]
  · rw [if_neg hxv]
    have hunot : u ∉ G.neighborFinset x.1 := by
      rw [G.mem_neighborFinset]
      intro hadj
      exact hxv ((hvu x.1).mp hadj)
    rw [Finset.erase_eq_of_notMem hunot, G.card_neighborFinset_eq_degree]

private lemma eus_peel_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hu : G.degree u = 1) (huv : G.Adj u v) :
    let H := G.induce ({u}ᶜ : Set V)
    let v' : ({u}ᶜ : Set V) := ⟨v, huv.ne.symm⟩
    eus G - eus H =
      eusWeight (H.degree v' + 1) 1 +
      ∑ w ∈ H.neighborFinset v',
        (eusWeight (H.degree v' + 1) (H.degree w) - eusWeight (H.degree v') (H.degree w)) := by
  intro H v'
  have hdeg_v : G.degree v = H.degree v' + 1 := by
    have hvpos := degree_pos_of_adj huv.symm
    have hdv : H.degree v' = G.degree v - 1 := by
      have h := induce_compl_singleton_degree hu huv v'
      rw [if_pos rfl] at h
      exact h
    omega
  have hdeg_ne : ∀ x : ({u}ᶜ : Set V), x ≠ v' → G.degree x.1 = H.degree x := by
    intro x hne
    have hxne : x.1 ≠ v := fun h => hne (Subtype.ext h)
    have hdx := induce_compl_singleton_degree hu huv x
    rw [if_neg hxne] at hdx
    exact hdx.symm
  obtain ⟨w0, _, huniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hu
  let e₀ : Sym2 V := s(u, v)
  have he₀ : e₀ ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
  have hG_part : G.edgeFinset = insert e₀ (H.edgeFinset.image (Sym2.map Subtype.val)) := by
    ext e
    simp only [Finset.mem_insert, Finset.mem_image, G.mem_edgeFinset, H.mem_edgeFinset]
    rcases e with ⟨a, b⟩
    constructor
    · intro hadj
      by_cases hau : a = u
      · left; rw [hau] at hadj ⊢
        have hbv : b = v := (huniq b hadj).trans (huniq v huv).symm
        change s(u, b) = s(u, v)
        rw [hbv]
      · by_cases hbu : b = u
        · left; rw [hbu] at hadj ⊢
          have hav : a = v := (huniq a hadj.symm).trans (huniq v huv).symm
          change s(a, u) = s(u, v)
          rw [hav, Sym2.eq_swap]
        · right
          refine ⟨s(⟨a, hau⟩, ⟨b, hbu⟩), hadj, rfl⟩
    · rintro (heq | ⟨eH, heH, heq⟩)
      · rw [heq]; exact huv
      · rcases eH with ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact heH
        · exact heH.symm
  have he₀_not : e₀ ∉ H.edgeFinset.image (Sym2.map Subtype.val) := by
    intro h
    obtain ⟨eH, _, heq⟩ := Finset.mem_image.mp h
    rcases eH with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    dsimp only [e₀] at heq
    simp only [Sym2.map_mk] at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ha (by simp [h1])
    · exact hb (by simp [h2])
  let E_v : Finset (Sym2 ({u}ᶜ : Set V)) := (H.neighborFinset v').image (fun w => s(v', w))
  let E_r : Finset (Sym2 ({u}ᶜ : Set V)) := H.edgeFinset.filter (v' ∉ ·)
  have hdisjH : Disjoint E_v E_r := by
    rw [Finset.disjoint_left]
    intro e hev her
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hev
    exact (Finset.mem_filter.mp her).2 (Sym2.mem_mk_left _ _)
  have hunionH : E_v ∪ E_r = H.edgeFinset := by
    ext e
    simp only [E_v, E_r, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      H.mem_edgeFinset, H.mem_neighborFinset]
    rcases e with ⟨a, b⟩
    constructor
    · rintro (⟨w, hw, heq⟩ | ⟨hadj, _⟩)
      · rw [← heq]; exact hw
      · exact hadj
    · intro hadj
      by_cases ha : a = v'
      · left; exact ⟨b, ha ▸ hadj, by rw [ha]⟩
      · by_cases hb : b = v'
        · left; exact ⟨a, hb ▸ hadj.symm, by rw [hb, Sym2.eq_swap]⟩
        · right; refine ⟨hadj, fun hmem => ?_⟩
          rw [Sym2.mem_iff] at hmem
          rcases hmem with rfl | rfl <;> contradiction
  have he₀_w : edgeWeight G e₀ = eusWeight (H.degree v' + 1) 1 := by
    simp [e₀, edgeWeight_mk, hu, hdeg_v, eusWeight_comm]
  have hG_sum : eus G = eusWeight (H.degree v' + 1) 1 +
      ∑ e ∈ H.edgeFinset, edgeWeight G (Sym2.map Subtype.val e) := by
    unfold eus
    rw [hG_part, Finset.sum_insert he₀_not, he₀_w,
      Finset.sum_image (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h)]
  have hsum_Er : ∑ e ∈ E_r, edgeWeight G (Sym2.map Subtype.val e) = ∑ e ∈ E_r, edgeWeight H e := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hn : v' ∉ e := (Finset.mem_filter.mp he).2
    rcases e with ⟨a, b⟩
    have ha : a ≠ v' := fun h => hn (h ▸ Sym2.mem_mk_left a b)
    have hb : b ≠ v' := fun h => hn (h ▸ Sym2.mem_mk_right a b)
    simp only [Sym2.map_mk, edgeWeight_mk, hdeg_ne a ha, hdeg_ne b hb]
  have hEv_inj : Set.InjOn (fun w : ({u}ᶜ : Set V) => s(v', w)) ↑(H.neighborFinset v') := by
    intro w₁ hw₁ w₂ hw₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 ((H.mem_neighborFinset v' w₂).mp hw₂).ne
  have hsum_Ev_G : ∑ e ∈ E_v, edgeWeight G (Sym2.map Subtype.val e) =
      ∑ w ∈ H.neighborFinset v', eusWeight (H.degree v' + 1) (H.degree w) := by
    unfold E_v
    rw [Finset.sum_image (fun w₁ hw₁ w₂ hw₂ h => hEv_inj hw₁ hw₂ h)]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hne : w ≠ v' := ((H.mem_neighborFinset v' w).mp hw).ne.symm
    simp only [Sym2.map_mk, edgeWeight_mk, ← hdeg_ne w hne]
    dsimp only [v']
    rw [hdeg_v]
  have hsum_Ev_H : ∑ e ∈ E_v, edgeWeight H e =
      ∑ w ∈ H.neighborFinset v', eusWeight (H.degree v') (H.degree w) := by
    unfold E_v
    rw [Finset.sum_image (fun w₁ hw₁ w₂ hw₂ h => hEv_inj hw₁ hw₂ h)]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [edgeWeight_mk]
  have hH_sum : eus H = ∑ e ∈ E_v, edgeWeight H e + ∑ e ∈ E_r, edgeWeight H e := by
    unfold eus; rw [← hunionH, Finset.sum_union hdisjH]
  rw [hG_sum, ← hunionH, Finset.sum_union hdisjH, hsum_Ev_G, hsum_Er, hH_sum, hsum_Ev_H]
  rw [Finset.sum_sub_distrib]
  ring

private lemma eus_sub_leafPot_peel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hu : G.degree u = 1) (huv : G.Adj u v) :
    let H := G.induce ({u}ᶜ : Set V)
    let v' : ({u}ᶜ : Set V) := ⟨v, huv.ne.symm⟩
    (eus G - leafPot G) - (eus H - leafPot H) =
      eusWeight (H.degree v' + 1) 1 - leafWeight G u + leafWeight H v' +
      ∑ w ∈ H.neighborFinset v',
        ((eusWeight (H.degree v' + 1) (H.degree w) - eusWeight (H.degree v') (H.degree w)) +
         (leafWeight H w - leafWeight G w.1)) := by
  intro H v'
  have hdeg_v : G.degree v = H.degree v' + 1 := by
    have hvpos := degree_pos_of_adj huv.symm
    have hdv : H.degree v' = G.degree v - 1 := by
      have h := induce_compl_singleton_degree hu huv v'
      rw [if_pos rfl] at h
      exact h
    omega
  have hdeg_ne : ∀ x : ({u}ᶜ : Set V), x ≠ v' → G.degree x.1 = H.degree x := by
    intro x hne
    have hxne : x.1 ≠ v := fun h => hne (Subtype.ext h)
    have hdx := induce_compl_singleton_degree hu huv x
    rw [if_neg hxne] at hdx
    exact hdx.symm
  have hleafG_v : leafWeight G v = 0 := by
    by_cases hv1 : G.degree v = 1
    · rw [leafWeight_eq_of_degree_one_adj G hv1 huv.symm, hu]; norm_num
    · unfold leafWeight; rw [if_neg hv1]
  have hleaf_eq : ∀ y : ({u}ᶜ : Set V), y ≠ v' → y ∉ H.neighborFinset v' →
      leafWeight H y = leafWeight G y.1 := by
    intro y hy_ne hy_nbr
    have hdy := hdeg_ne y hy_ne
    by_cases hy1 : H.degree y = 1
    · obtain ⟨w, hw, _⟩ := H.degree_eq_one_iff_existsUnique_adj.mp hy1
      have hw_ne : w ≠ v' := by
        intro hwv; apply hy_nbr; rw [H.mem_neighborFinset, ← hwv]; exact hw.symm
      have hdw := hdeg_ne w hw_ne
      have hwG : G.Adj y.1 w.1 := hw
      rw [leafWeight_eq_of_degree_one_adj H hy1 hw,
        leafWeight_eq_of_degree_one_adj G (hdy.trans hy1) hwG, hdw]
    · unfold leafWeight
      rw [if_neg hy1, if_neg (hdy.symm ▸ hy1)]
  have hpot_split : leafPot G = leafWeight G u + ∑ y : ({u}ᶜ : Set V), leafWeight G y.1 := by
    unfold leafPot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    congr 1
    refine (Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_).symm
    · intro y _; exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro x hx
      obtain ⟨hxu, _⟩ := Finset.mem_erase.mp hx
      exact ⟨⟨x, hxu⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hpot_diff : leafPot H - leafPot G =
      -leafWeight G u + leafWeight H v' +
      ∑ w ∈ H.neighborFinset v', (leafWeight H w - leafWeight G w.1) := by
    rw [hpot_split, leafPot]
    have hsub_sum : ∑ x : ({u}ᶜ : Set V), leafWeight H x - ∑ y : ({u}ᶜ : Set V), leafWeight G y.1 =
        ∑ x : ({u}ᶜ : Set V), (leafWeight H x - leafWeight G x.1) := by
      rw [← Finset.sum_sub_distrib]
    rw [show (∑ x : ({u}ᶜ : Set V), leafWeight H x) - (leafWeight G u + ∑ y : ({u}ᶜ : Set V), leafWeight G y.1) =
        -leafWeight G u + (∑ x : ({u}ᶜ : Set V), leafWeight H x - ∑ y : ({u}ᶜ : Set V), leafWeight G y.1) by ring]
    rw [hsub_sum]
    have hsplit_v : ∑ y : ({u}ᶜ : Set V), (leafWeight H y - leafWeight G y.1) =
        (leafWeight H v' - leafWeight G v'.1) +
        ∑ y ∈ Finset.univ.erase v', (leafWeight H y - leafWeight G y.1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v')]
    have hsub_nbr : H.neighborFinset v' ⊆ Finset.univ.erase v' := by
      intro w hw
      rw [Finset.mem_erase]
      exact ⟨((H.mem_neighborFinset v' w).mp hw).ne.symm, Finset.mem_univ _⟩
    have hzero : ∑ y ∈ Finset.univ.erase v', (leafWeight H y - leafWeight G y.1) =
        ∑ w ∈ H.neighborFinset v', (leafWeight H w - leafWeight G w.1) := by
      refine (Finset.sum_subset hsub_nbr ?_).symm
      intro y hy_er hy_nbr
      rw [hleaf_eq y (Finset.mem_erase.mp hy_er).1 hy_nbr, sub_self]
    rw [hsplit_v, hzero]
    change -leafWeight G u + ((leafWeight H v' - leafWeight G v) + _) = _
    rw [hleafG_v]
    ring
  have heus_diff := eus_peel_leaf hu huv
  dsimp only at heus_diff
  rw [Finset.sum_add_distrib]
  linarith

private lemma eusWeight_two_sub_one_gt_half {d : ℕ} (hd : 2 ≤ d) :
    (1 / 2 : ℝ) < eusWeight 2 d - eusWeight 1 d := by
  let a : ℝ := eusWeight 2 d
  let b : ℝ := eusWeight 1 d
  let D : ℝ := d
  have hD : (2 : ℝ) ≤ D := by
    change (2 : ℝ) ≤ (d : ℝ)
    exact_mod_cast hd
  have ha0 : 0 ≤ a := eusWeight_nonneg 2 d
  have hb0 : 0 ≤ b := eusWeight_nonneg 1 d
  have ha2 : a ^ 2 = D ^ 2 + 2 * D + 4 := by
    dsimp [a, eusWeight, D]; rw [Real.sq_sqrt (by positivity)]; ring
  have hb2 : b ^ 2 = D ^ 2 + D + 1 := by
    dsimp [b, eusWeight, D]; rw [Real.sq_sqrt (by positivity)]; ring
  have ha_lt : a < D + 3 / 2 := by
    have hsq : a ^ 2 < (D + 3 / 2) ^ 2 := by nlinarith
    nlinarith
  have hb_lt : b < D + 1 := by
    have hsq : b ^ 2 < (D + 1) ^ 2 := by nlinarith
    nlinarith
  have hdiff : (a - b) * (a + b) = D + 3 := by nlinarith
  have hsum_pos : 0 < a + b := by
    have ha_pos : 0 < a := eusWeight_pos_of_pos (by omega) (by omega)
    linarith
  have hbound : a + b < 2 * D + 5 / 2 := by linarith
  nlinarith

private lemma eusWeight_succ_gt {a b : ℕ} (hb : 1 ≤ b) :
    eusWeight a b < eusWeight (a + 1) b := by
  unfold eusWeight
  apply Real.sqrt_lt_sqrt (by positivity)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  push_cast
  nlinarith

private lemma peel_nbr_term_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hu : G.degree u = 1) (huv : G.Adj u v)
    (hH_uni : IsUnicyclic (G.induce ({u}ᶜ : Set V)))
    (hH_card : 3 ≤ Fintype.card ({u}ᶜ : Set V))
    (hdv : 2 ≤ (G.induce ({u}ᶜ : Set V)).degree ⟨v, huv.ne.symm⟩)
    {w : ({u}ᶜ : Set V)} (hw : w ∈ (G.induce ({u}ᶜ : Set V)).neighborFinset ⟨v, huv.ne.symm⟩) :
    let H := G.induce ({u}ᶜ : Set V)
    let v' : ({u}ᶜ : Set V) := ⟨v, huv.ne.symm⟩
    0 < (eusWeight (H.degree v' + 1) (H.degree w) - eusWeight (H.degree v') (H.degree w)) +
      (leafWeight H w - leafWeight G w.1) := by
  intro H v'
  change 2 ≤ H.degree v' at hdv
  have hNontriv : Nontrivial ({u}ᶜ : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hw_pos : 1 ≤ H.degree w := connected_degree_pos_of_nontrivial hH_uni.1 w
  have hadj_vw : H.Adj v' w := (H.mem_neighborFinset v' w).mp hw
  have hne_wv : w ≠ v' := hadj_vw.ne.symm
  have hdeg_v : G.degree v = H.degree v' + 1 := by
    have hvpos := degree_pos_of_adj huv.symm
    have hdv' : H.degree v' = G.degree v - 1 := by
      have h := induce_compl_singleton_degree hu huv v'
      rw [if_pos rfl] at h
      exact h
    omega
  have hdeg_w : G.degree w.1 = H.degree w := by
    have hdw' := induce_compl_singleton_degree hu huv w
    rw [if_neg (fun h => hne_wv (Subtype.ext h))] at hdw'
    exact hdw'.symm
  by_cases hw2 : 2 ≤ H.degree w
  · have hlwH : leafWeight H w = 0 := by unfold leafWeight; rw [if_neg (by omega)]
    have hlwG : leafWeight G w.1 = 0 := by unfold leafWeight; rw [if_neg (by omega)]
    rw [hlwH, hlwG, sub_self, add_zero, sub_pos]
    exact eusWeight_succ_gt hw_pos
  · have hw1 : H.degree w = 1 := by omega
    have hw1G : G.degree w.1 = 1 := by omega
    have hadj_wvG : G.Adj w.1 v := hadj_vw.symm
    rw [hw1]
    rw [leafWeight_eq_of_degree_one_adj H hw1 hadj_vw.symm,
      leafWeight_eq_of_degree_one_adj G hw1G hadj_wvG, hdeg_v]
    have h7 := sqrt7_bounds
    have h13 := sqrt13_bounds
    have h21 := sqrt21_bounds
    by_cases hdv2 : H.degree v' = 2
    · rw [hdv2, eusWeight_3_1, eusWeight_2_1]
      norm_num; linarith
    · by_cases hdv3 : H.degree v' = 3
      · rw [hdv3, eusWeight_4_1, eusWeight_3_1]
        norm_num; linarith
      · have hdv4 : 4 ≤ H.degree v' := by omega
        rw [if_neg hdv3, if_pos hdv4,
          if_neg (by omega : H.degree v' + 1 ≠ 3), if_pos (by omega : 4 ≤ H.degree v' + 1),
          sub_self, add_zero, sub_pos]
        exact eusWeight_succ_gt (by omega)

private lemma peel_step_ge_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (huni : IsUnicyclic G) (hn : 4 ≤ Fintype.card V)
    {u v : V} (hu : G.degree u = 1) (huv : G.Adj u v)
    (hdv : 2 ≤ (G.induce ({u}ᶜ : Set V)).degree ⟨v, huv.ne.symm⟩) :
    let H := G.induce ({u}ᶜ : Set V)
    Real.sqrt 13 - 7 / 100 ≤ (eus G - leafPot G) - (eus H - leafPot H) ∧
    2 * Real.sqrt 3 < (eus G - leafPot G) - (eus H - leafPot H) := by
  intro H
  let v' : ({u}ᶜ : Set V) := ⟨v, huv.ne.symm⟩
  change 2 ≤ H.degree v' at hdv
  have hH_uni := induce_compl_singleton_isUnicyclic huni hn hu
  have hH_card : 3 ≤ Fintype.card ({u}ᶜ : Set V) := by
    rw [card_compl_singleton]; omega
  have hdiff := eus_sub_leafPot_peel hu huv
  dsimp only at hdiff
  have hdeg_v : G.degree v = H.degree v' + 1 := by
    have hvpos := degree_pos_of_adj huv.symm
    have hdv' : H.degree v' = G.degree v - 1 := by
      have h := induce_compl_singleton_degree hu huv v'
      rw [if_pos rfl] at h
      exact h
    omega
  have hlwH : leafWeight H v' = 0 := by unfold leafWeight; rw [if_neg (by omega)]
  have hsum_nonneg : 0 ≤ ∑ w ∈ H.neighborFinset v',
      ((eusWeight (H.degree v' + 1) (H.degree w) - eusWeight (H.degree v') (H.degree w)) +
       (leafWeight H w - leafWeight G w.1)) :=
    Finset.sum_nonneg fun w hw =>
      (peel_nbr_term_pos hu huv hH_uni hH_card hdv hw).le
  have hmain : Real.sqrt 13 - 7 / 100 ≤ eusWeight (H.degree v' + 1) 1 - leafWeight G u := by
    rw [leafWeight_eq_of_degree_one_adj G hu huv, hdeg_v]
    have h13 := sqrt13_bounds
    have h21 := sqrt21_bounds
    by_cases hdv2 : H.degree v' = 2
    · rw [hdv2, eusWeight_3_1]; norm_num
    · have hdv3 : 3 ≤ H.degree v' := by omega
      have hmono : eusWeight 4 1 ≤ eusWeight (H.degree v' + 1) 1 :=
        eusWeight_mono (by omega) le_rfl
      rw [eusWeight_4_1] at hmono
      rw [if_neg (by omega), if_pos (by omega)]
      linarith
  have h3 := sqrt3_bounds
  have h13 := sqrt13_bounds
  rw [hdiff, hlwH, add_zero]
  exact ⟨by linarith, by linarith⟩

private lemma peel_step_of_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (huni : IsUnicyclic G) (hn : 4 ≤ Fintype.card V)
    {u v : V} (hu : G.degree u = 1) (huv : G.Adj u v)
    (hdv : (G.induce ({u}ᶜ : Set V)).degree ⟨v, huv.ne.symm⟩ = 1) :
    let H := G.induce ({u}ᶜ : Set V)
    2 * Real.sqrt 3 ≤ (eus G - leafPot G) - (eus H - leafPot H) ∧
    ((eus G - leafPot G) - (eus H - leafPot H) = 2 * Real.sqrt 3 →
      leafPot G = leafPot H) := by
  intro H
  let v' : ({u}ᶜ : Set V) := ⟨v, huv.ne.symm⟩
  change H.degree v' = 1 at hdv
  have hH_uni := induce_compl_singleton_isUnicyclic huni hn hu
  have hH_card : 3 ≤ Fintype.card ({u}ᶜ : Set V) := by
    rw [card_compl_singleton]; omega
  obtain ⟨z', hv'z', huniq⟩ := H.degree_eq_one_iff_existsUnique_adj.mp hdv
  have hnbr_eq : H.neighborFinset v' = {z'} := by
    ext w
    rw [H.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun hw => (huniq w hw).trans (huniq z' hv'z').symm, fun hw => hw ▸ hv'z'⟩
  have hNontriv : Nontrivial ({u}ᶜ : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hz'_pos : 1 ≤ H.degree z' := connected_degree_pos_of_nontrivial hH_uni.1 z'
  have hz'2 : 2 ≤ H.degree z' := by
    by_contra hlt
    have hz'1 : H.degree z' = 1 := by omega
    exact connected_not_adj_both_degree_one hH_uni.1 hH_card hv'z' hdv hz'1
  have hdeg_v : G.degree v = 2 := by
    have hvpos := degree_pos_of_adj huv.symm
    have hdv' : H.degree v' = G.degree v - 1 := by
      have h := induce_compl_singleton_degree hu huv v'
      rw [if_pos rfl] at h
      exact h
    omega
  have hdeg_z' : G.degree z'.1 = H.degree z' := by
    have hne : z'.1 ≠ v := fun h => hv'z'.ne.symm (Subtype.ext h)
    have hdz' := induce_compl_singleton_degree hu huv z'
    rw [if_neg hne] at hdz'
    exact hdz'.symm
  have hlwG_u : leafWeight G u = 0 := by
    rw [leafWeight_eq_of_degree_one_adj G hu huv, hdeg_v]; norm_num
  have hlwH_z' : leafWeight H z' = 0 := by unfold leafWeight; rw [if_neg (by omega)]
  have hlwG_z' : leafWeight G z'.1 = 0 := by unfold leafWeight; rw [if_neg (by omega)]
  have hdiff := eus_sub_leafPot_peel hu huv
  dsimp only at hdiff
  change (eus G - leafPot G) - (eus H - leafPot H) =
      eusWeight (H.degree v' + 1) 1 - leafWeight G u + leafWeight H v' +
      ∑ w ∈ H.neighborFinset v',
        ((eusWeight (H.degree v' + 1) (H.degree w) - eusWeight (H.degree v') (H.degree w)) +
         (leafWeight H w - leafWeight G w.1)) at hdiff
  rw [hnbr_eq, Finset.sum_singleton, hdv, hlwG_u, hlwH_z', hlwG_z', sub_zero, sub_zero, add_zero,
    leafWeight_eq_of_degree_one_adj H hdv hv'z'] at hdiff
  have h3 := sqrt3_bounds
  have h7 := sqrt7_bounds
  have h13 := sqrt13_bounds
  have h19 := sqrt19_bounds
  by_cases hz2 : H.degree z' = 2
  · have hval : (eus G - leafPot G) - (eus H - leafPot H) = 2 * Real.sqrt 3 := by
      rw [hdiff, hz2]
      norm_num
      rw [eusWeight_2_1, eusWeight_2_2, eusWeight_1_2]
      ring
    have hpot : leafPot G = leafPot H := by
      have hlwH_v' : leafWeight H v' = 0 := by
        rw [leafWeight_eq_of_degree_one_adj H hdv hv'z', hz2]; norm_num
      have hlwG_v : leafWeight G v = 0 := by unfold leafWeight; rw [if_neg (by omega)]
      have hdeg_ne : ∀ y : ({u}ᶜ : Set V), y ≠ v' → G.degree y.1 = H.degree y := by
        intro y hne
        have hdy := induce_compl_singleton_degree hu huv y
        rw [if_neg (fun h => hne (Subtype.ext h))] at hdy
        exact hdy.symm
      have hleaf_eq : ∀ y : ({u}ᶜ : Set V), leafWeight H y = leafWeight G y.1 := by
        intro y
        by_cases hy : y = v'
        · subst hy; exact hlwH_v'.trans hlwG_v.symm
        · have hdy := hdeg_ne y hy
          by_cases hy1 : H.degree y = 1
          · obtain ⟨w, hw, _⟩ := H.degree_eq_one_iff_existsUnique_adj.mp hy1
            have hw_ne : w ≠ v' := by
              intro hwv; subst hwv
              have hyz : y = z' := (huniq y hw.symm).trans (huniq z' hv'z').symm
              subst hyz; omega
            have hwG : G.Adj y.1 w.1 := hw
            rw [leafWeight_eq_of_degree_one_adj H hy1 hw,
              leafWeight_eq_of_degree_one_adj G (hdy.trans hy1) hwG, hdeg_ne w hw_ne]
          · unfold leafWeight; rw [if_neg hy1, if_neg (hdy.symm ▸ hy1)]
      have hpot_split : leafPot G = leafWeight G u + ∑ y : ({u}ᶜ : Set V), leafWeight G y.1 := by
        unfold leafPot
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        congr 1
        refine (Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ ?_).symm
        · intro y _; exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro x hx
          obtain ⟨hxu, _⟩ := Finset.mem_erase.mp hx
          exact ⟨⟨x, hxu⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hpot_split, hlwG_u, zero_add, leafPot]
      exact (Finset.sum_congr rfl fun y _ => hleaf_eq y).symm
    exact ⟨hval.symm.le, fun _ => hpot⟩
  · have hstrict : 2 * Real.sqrt 3 < (eus G - leafPot G) - (eus H - leafPot H) := by
      rw [hdiff]
      by_cases hz3 : H.degree z' = 3
      · rw [hz3]
        norm_num
        rw [eusWeight_2_1, eusWeight_2_3, eusWeight_1_3]
        linarith
      · have hz4 : 4 ≤ H.degree z' := by omega
        have hhalf := eusWeight_two_sub_one_gt_half (by omega : 2 ≤ H.degree z')
        rw [if_neg (by omega), if_pos hz4, eusWeight_2_1]
        linarith
    exact ⟨hstrict.le, fun heq => absurd heq hstrict.ne'⟩

private def rotCycleToEnd (m : ℕ) [NeZero m] (hm : 3 ≤ m) (x : Fin m) :
    { ψ : lollipopCycle m m ≃g lollipopCycle m m // ψ x = ⟨m - 1, by omega⟩ } := by
  let isoC := lollipopCycle_eq_iso_cycleGraph hm
  let endV : Fin m := ⟨m - 1, by omega⟩
  let rot : cycleGraph m ≃g cycleGraph m := cycleGraph_rot hm (endV - isoC x)
  refine ⟨isoC.trans (rot.trans isoC.symm), ?_⟩
  change isoC.symm ((Equiv.addRight (endV - isoC x)) (isoC x)) = endV
  rw [Equiv.coe_addRight]
  dsimp only
  rw [add_comm, sub_add_cancel]
  rfl

private theorem unicyclic_minGirthBound_core :
    ∀ (n : ℕ), 3 ≤ n → ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → IsUnicyclic G →
      let g := G.girth
      3 ≤ g ∧ g ≤ n ∧
      (g = n → eus G = minGirthBound n n ∧ leafPot G = 0 ∧ Nonempty (G ≃g lollipopCycle n n)) ∧
      (g = n - 1 → 4 ≤ n → eus G = minGirthBound n (n - 1) ∧ Nonempty (G ≃g lollipopCycle n (n - 1))) ∧
      (g ≤ n - 2 → minGirthBound n g + leafPot G ≤ eus G) ∧
      (eus G = minGirthBound n g ↔ Nonempty (G ≃g lollipopCycle n g)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn V _ _ G _ hcard huni
    subst n
    obtain ⟨hg3, hgn⟩ := unicyclic_girth_le_card huni
    have hiff_iso : Nonempty (G ≃g lollipopCycle (Fintype.card V) G.girth) →
        eus G = minGirthBound (Fintype.card V) G.girth := by
      rintro ⟨φ⟩
      rw [Iso.eus_eq φ, lollipopCycle_eus hg3 hgn]
    by_cases hgn_eq : G.girth = Fintype.card V
    · obtain ⟨φ⟩ := iso_lollipopCycle_of_girth_eq huni hn hgn_eq
      have hdeg2 : ∀ v : V, G.degree v = 2 := by
        intro v
        rw [← φ.degree_eq v, lollipopCycle_degree hn le_rfl, if_pos rfl]
      have hleaf0 : leafPot G = 0 := by
        unfold leafPot
        exact Finset.sum_eq_zero fun v _ => by unfold leafWeight; rw [if_neg (by rw [hdeg2 v]; omega)]
      have heus_eq : eus G = minGirthBound (Fintype.card V) (Fintype.card V) := by
        rw [Iso.eus_eq φ, lollipopCycle_eus hn le_rfl]
      refine ⟨hg3, hgn, ?_, ?_, ?_, ?_⟩
      · intro _; exact ⟨heus_eq, hleaf0, ⟨φ⟩⟩
      · intro hpred _; omega
      · intro h2; omega
      · rw [hgn_eq]
        exact ⟨fun _ => ⟨φ⟩, fun ⟨ψ⟩ => by rw [Iso.eus_eq ψ, lollipopCycle_eus hn le_rfl]⟩
    · have hglt : G.girth < Fintype.card V := lt_of_le_of_ne hgn hgn_eq
      have hn4 : 4 ≤ Fintype.card V := by omega
      obtain ⟨u, hu⟩ := unicyclic_exists_degree_one_of_girth_lt huni hn hglt
      obtain ⟨v, huv, _⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hu
      let H := G.induce ({u}ᶜ : Set V)
      let v' : ({u}ᶜ : Set V) := ⟨v, huv.ne.symm⟩
      have hH_card : Fintype.card ({u}ᶜ : Set V) = Fintype.card V - 1 := card_compl_singleton u
      have hH_uni := induce_compl_singleton_isUnicyclic huni hn4 hu
      have hH_girth := induce_compl_singleton_girth_eq huni hn4 hu
      have hH_ih := ih (Fintype.card V - 1) (by omega) (by omega) H hH_card hH_uni
      rw [hH_girth] at hH_ih
      obtain ⟨_, _, hH_eq, hH_pred, hH_le2, hH_iff⟩ := hH_ih
      by_cases hpred : G.girth = Fintype.card V - 1
      · obtain ⟨heusH, _, ⟨φ0⟩⟩ := hH_eq hpred
        obtain ⟨ψrot, hψrot⟩ := @rotCycleToEnd (Fintype.card V - 1) ⟨by omega⟩ (by omega) (φ0 v')
        have hφv : (φ0.trans ψrot) v' = ⟨(Fintype.card V) - 2, by omega⟩ := by
          rw [RelIso.trans_apply]
          have hv := congrArg Fin.val hψrot
          dsimp only at hv
          exact Fin.ext (hv.trans (by dsimp; omega))
        obtain ⟨φG⟩ := iso_lollipopCycle_of_base_tail huni rfl
          (by omega : 3 ≤ Fintype.card V - 1) (by omega) huv (φ0.trans ψrot) hφv
        have heusG : eus G = minGirthBound (Fintype.card V) (Fintype.card V - 1) := by
          have := hiff_iso (by rw [hpred]; exact ⟨φG⟩)
          rwa [hpred] at this
        refine ⟨hg3, hgn, ?_, ?_, ?_, ?_⟩
        · intro heq; omega
        · intro _ _
          have hφ_ne : Nonempty (G ≃g lollipopCycle (Fintype.card V) (Fintype.card V - 1)) :=
            ⟨φG⟩
          exact ⟨heusG, hφ_ne⟩
        · intro h2; omega
        · rw [hpred]
          exact ⟨fun _ => ⟨φG⟩,
            fun ⟨ψ⟩ => by rw [Iso.eus_eq ψ, lollipopCycle_eus (by omega) (by omega)]⟩
      · have hg2 : G.girth ≤ Fintype.card V - 2 := by omega
        by_cases hg2_eq : G.girth = Fintype.card V - 2
        · have hn5 : 5 ≤ Fintype.card V := by omega
          have hH_pred_res := hH_pred (by omega) (by omega)
          have heusH : eus H = minGirthBound (Fintype.card V - 1) (Fintype.card V - 2) := by
            have h := hH_pred_res.1
            rwa [show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega] at h
          have hφH_ne : Nonempty (H ≃g lollipopCycle (Fintype.card V - 1) (Fintype.card V - 2)) := by
            have h := hH_pred_res.2
            rwa [show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega] at h
          obtain ⟨φH⟩ := hφH_ne
          have hpotH : leafPot H = 7 / 100 := by
            rw [Iso.leafPot_eq φH, show Fintype.card V - 2 = (Fintype.card V - 1) - 1 by omega,
              leafPot_lollipopCycle_pred (by omega)]
          by_cases hdv1 : H.degree v' = 1
          · have hdeg_φ : (lollipopCycle (Fintype.card V - 1) (Fintype.card V - 2)).degree (φH v') = 1 := by
              rw [φH.degree_eq v']; exact hdv1
            rw [lollipopCycle_degree_eq_one_iff (by omega) (by omega) (φH v')] at hdeg_φ
            have hφv : φH v' = ⟨Fintype.card V - 2, by omega⟩ := by
              ext; dsimp; rw [hdeg_φ]; omega
            obtain ⟨φG⟩ := iso_lollipopCycle_of_base_tail huni rfl
              (by omega : 3 ≤ Fintype.card V - 2) (by omega) huv φH hφv
            have heusG : eus G = minGirthBound (Fintype.card V) (Fintype.card V - 2) := by
              have := hiff_iso (by rw [hg2_eq]; exact ⟨φG⟩)
              rwa [hg2_eq] at this
            have hpotG : leafPot G = 0 := by
              have hiso_eq : leafPot G = leafPot (lollipopCycle (Fintype.card V) (Fintype.card V - 2)) :=
                Iso.leafPot_eq φG
              rw [hiso_eq]
              unfold leafPot
              refine Finset.sum_eq_zero fun x _ => ?_
              by_cases hx1 : (lollipopCycle (Fintype.card V) (Fintype.card V - 2)).degree x = 1
              · have hxtip : x = ⟨Fintype.card V - 1, by omega⟩ := by
                  rw [lollipopCycle_degree_eq_one_iff (by omega) (by omega) x] at hx1
                  exact Fin.ext hx1
                rw [hxtip] at hx1 ⊢
                have hadj_x : (lollipopCycle (Fintype.card V) (Fintype.card V - 2)).Adj
                    ⟨Fintype.card V - 1, by omega⟩ ⟨Fintype.card V - 2, by omega⟩ := by
                  rw [lollipopCycle_adj_iff (by omega) (by omega), pathGraph_adj]
                  left; right; simp; omega
                have hdeg_nbr : (lollipopCycle (Fintype.card V) (Fintype.card V - 2)).degree
                    ⟨Fintype.card V - 2, by omega⟩ = 2 := by
                  rw [lollipopCycle_degree (by omega) (by omega), if_neg (by omega),
                    if_neg (by simp; omega), if_neg (by simp; omega)]
                rw [leafWeight_eq_of_degree_one_adj _ hx1 hadj_x, hdeg_nbr]
                norm_num
              · unfold leafWeight; rw [if_neg hx1]
            refine ⟨hg3, hgn, ?_, ?_, ?_, ?_⟩
            · intro h; omega
            · intro h; omega
            · intro _; rw [hg2_eq, heusG, hpotG, add_zero]
            · rw [hg2_eq]
              exact ⟨fun _ => ⟨φG⟩,
                fun ⟨ψ⟩ => by rw [Iso.eus_eq ψ, lollipopCycle_eus (by omega) (by omega)]⟩
          · have hNontriv : Nontrivial ({u}ᶜ : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
            have hdv_pos : 1 ≤ H.degree v' := connected_degree_pos_of_nontrivial hH_uni.1 v'
            have hdv2 : 2 ≤ H.degree v' := by omega
            have hstep := (peel_step_ge_two_le huni hn4 hu huv hdv2).1
            have h7 := sqrt7_bounds
            have h13 := sqrt13_bounds
            have h19 := sqrt19_bounds
            have hgap : minGirthBound (Fintype.card V) (Fintype.card V - 2) < eus G - leafPot G := by
              rw [minGirthBound_eq_of_le_sub_two (by omega : Fintype.card V - 2 ≤ Fintype.card V - 2) hn4]
              rw [show Fintype.card V - 2 = (Fintype.card V - 1) - 1 by omega,
                minGirthBound_eq_of_pred (by omega : 4 ≤ Fintype.card V - 1)] at heusH
              have hcast : (((Fintype.card V - 1 : ℕ) - 3 : ℕ) : ℝ) = ((Fintype.card V - 4 : ℕ) : ℝ) := by
                congr 1
              rw [hcast] at heusH
              have hmul : 2 * Real.sqrt 3 * ((Fintype.card V - 4 : ℕ) : ℝ) =
                  2 * ((Fintype.card V - 4 : ℕ) : ℝ) * Real.sqrt 3 := by ring
              linarith
            have hnn := leafPot_nonneg G
            have hstrict : minGirthBound (Fintype.card V) G.girth < eus G := by
              rw [hg2_eq]; linarith
            refine ⟨hg3, hgn, ?_, ?_, ?_, ?_⟩
            · intro h; omega
            · intro h; omega
            · intro _; rw [hg2_eq]; linarith
            · exact ⟨fun heq => absurd heq hstrict.ne', hiff_iso⟩
        · have hg3_le : G.girth ≤ Fintype.card V - 3 := by omega
          have hn6 : 6 ≤ Fintype.card V := by omega
          have hH_le_sub2 : G.girth ≤ (Fintype.card V - 1) - 2 := by omega
          have hH_pot_le := hH_le2 hH_le_sub2
          have hbound_step : minGirthBound (Fintype.card V) G.girth =
              minGirthBound (Fintype.card V - 1) G.girth + 2 * Real.sqrt 3 := by
            rw [minGirthBound_eq_of_le_sub_two hg2 hn4,
              minGirthBound_eq_of_le_sub_two hH_le_sub2 (by omega)]
            have hcast : ((Fintype.card V - 4 : ℕ) : ℝ) =
                (((Fintype.card V - 1 : ℕ) - 4 : ℕ) : ℝ) + 1 := by
              have hsub : Fintype.card V - 4 = (Fintype.card V - 1 - 4) + 1 := by omega
              rw [hsub, Nat.cast_add, Nat.cast_one]
            rw [hcast]; ring
          have hpeel_ge : 2 * Real.sqrt 3 ≤ (eus G - leafPot G) - (eus H - leafPot H) := by
            by_cases hdv1 : H.degree v' = 1
            · exact (peel_step_of_deg_one huni hn4 hu huv hdv1).1
            · have hNontriv : Nontrivial ({u}ᶜ : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
              have hdv_pos : 1 ≤ H.degree v' := connected_degree_pos_of_nontrivial hH_uni.1 v'
              have hdv2 : 2 ≤ (G.induce ({u}ᶜ : Set V)).degree ⟨v, huv.ne.symm⟩ := by
                change 2 ≤ H.degree v'; omega
              exact (peel_step_ge_two_le huni hn4 hu huv hdv2).2.le
          have hmain : minGirthBound (Fintype.card V) G.girth + leafPot G ≤ eus G := by
            linarith
          refine ⟨hg3, hgn, ?_, ?_, ?_, ?_⟩
          · intro h; omega
          · intro h; omega
          · intro _; exact hmain
          · refine ⟨fun heq => ?_, hiff_iso⟩
            have hpotG0 : leafPot G = 0 := by
              have := leafPot_nonneg G
              linarith
            have hpeel_eq : (eus G - leafPot G) - (eus H - leafPot H) = 2 * Real.sqrt 3 := by
              linarith
            have heusH_pot : eus H - leafPot H = minGirthBound (Fintype.card V - 1) G.girth := by
              linarith
            have hdv1 : H.degree v' = 1 := by
              by_contra hne
              have hNontriv : Nontrivial ({u}ᶜ : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
              have hdv_pos : 1 ≤ H.degree v' := connected_degree_pos_of_nontrivial hH_uni.1 v'
              have hdv2 : 2 ≤ (G.induce ({u}ᶜ : Set V)).degree ⟨v, huv.ne.symm⟩ := by
                change 2 ≤ H.degree v'; omega
              have hlt := (peel_step_ge_two_le huni hn4 hu huv hdv2).2
              linarith
            have hpot_eq := (peel_step_of_deg_one huni hn4 hu huv hdv1).2 hpeel_eq
            have heusH_eq : eus H = minGirthBound (Fintype.card V - 1) G.girth := by
              linarith
            obtain ⟨φH⟩ := hH_iff.mp heusH_eq
            have hdeg_φ : (lollipopCycle (Fintype.card V - 1) G.girth).degree (φH v') = 1 := by
              rw [φH.degree_eq v']; exact hdv1
            rw [lollipopCycle_degree_eq_one_iff hg3 (by omega) (φH v')] at hdeg_φ
            have hφv : φH v' = ⟨Fintype.card V - 2, by omega⟩ := by
              ext; dsimp; rw [hdeg_φ]; omega
            exact iso_lollipopCycle_of_base_tail huni rfl hg3 (by omega) huv φH hφv

/-- **Theorem 2.3 of Das & Bera (`arXiv:2507.17246v1`)**:
For every connected unicyclic graph `G` of order `n ≥ 3` with girth `g`,
`eus G ≥ minGirthBound n g`, with equality if and only if `G ≃g lollipopCycle n g`. -/
theorem eus_ge_minGirthBound_of_unicyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (huni : IsUnicyclic G) (hn : 3 ≤ Fintype.card V) :
    minGirthBound (Fintype.card V) G.girth ≤ eus G ∧
      (eus G = minGirthBound (Fintype.card V) G.girth ↔
        Nonempty (G ≃g lollipopCycle (Fintype.card V) G.girth)) := by
  obtain ⟨_, _, h1, h2, h3, hiff⟩ := unicyclic_minGirthBound_core (Fintype.card V) hn G rfl huni
  refine ⟨?_, hiff⟩
  by_cases hgn : G.girth = Fintype.card V
  · rw [(h1 hgn).1, hgn]
  · by_cases hpred : G.girth = Fintype.card V - 1
    · have hn4 : 4 ≤ Fintype.card V := by
        have := (unicyclic_girth_le_card huni).1; omega
      rw [(h2 hpred hn4).1, hpred]
    · have hg2 : G.girth ≤ Fintype.card V - 2 := by
        have := (unicyclic_girth_le_card huni).2; omega
      have hle := h3 hg2
      have hnn := leafPot_nonneg G
      linarith

private lemma exists_unicyclic_le_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hno : ¬G.IsAcyclic) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ IsUnicyclic H ∧ H.girth = G.girth := by
  classical
  obtain ⟨a, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hno
  cases hcons : w with
  | nil => exact absurd hcons hw.ne_nil
  | @cons _ b _ hadj_ab p =>
    rw [hcons] at hw hlen
    have hp : p.IsPath := by simpa using hw.isPath_tail
    let P : SimpleGraph V := p.toSubgraph.spanningCoe
    have hPG : P ≤ G := p.toSubgraph.spanningCoe_le
    have hP_acyc : P.IsAcyclic := by
      intro x q hq
      have hq_verts : ∀ z ∈ q.support, z ∈ p.toSubgraph.verts := by
        have hall : ∀ {u v : V} (r : P.Walk u v), ¬r.Nil → ∀ z ∈ r.support, z ∈ p.toSubgraph.verts := by
          intro u v r hr z hz
          induction r with
          | nil => exact absurd Walk.Nil.nil hr
          | @cons u0 v0 w0 h0 r0 ih0 =>
            simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz0
            · exact p.toSubgraph.edge_vert h0
            · cases hr0 : r0 with
              | nil =>
                subst hr0
                simp only [Walk.support_nil, List.mem_singleton] at hz0
                rw [hz0]
                exact p.toSubgraph.edge_vert h0.symm
              | cons _ _ =>
                exact ih0 (by rw [hr0]; exact Walk.not_nil_cons) hz0
        exact hall q hq.not_nil
      let qSub : (p.toSubgraph.coe).Walk ⟨x, hq_verts x q.start_mem_support⟩
          ⟨x, hq_verts x q.start_mem_support⟩ :=
        q.induce p.toSubgraph.verts hq_verts
      have hqSub_cyc : qSub.IsCycle := by
        have h := hq
        rw [← Walk.map_induce q hq_verts] at h
        exact h.of_map
      let φIso := hp.pathGraphIsoToSubgraph.symm
      exact pathGraph_isAcyclic (p.length + 1) (qSub.map φIso.toHom) (hqSub_cyc.map φIso.injective)
    obtain ⟨T, hPT, hTG, hT⟩ := hconn.exists_isTree_le_of_le_of_isAcyclic hPG hP_acyc
    have hp_edges : ∀ e ∈ p.edges, e ∈ T.edgeSet := by
      intro e he
      apply edgeSet_mono hPT
      rcases e with ⟨u, v⟩
      exact P.mem_edgeSet.mpr (p.adj_toSubgraph_iff_mem_edges.mpr he)
    let pT : T.Walk b a := p.transfer T hp_edges
    have hpT_path : pT.IsPath := by
      rw [Walk.isPath_def, Walk.support_transfer]
      exact hp.support_nodup
    have he_not_p : s(a, b) ∉ p.edges := ((Walk.cons_isCycle_iff p hadj_ab).mp hw).2
    have hT_not : ¬T.Adj a b := by
      intro hadj_T
      have hcyc : (Walk.cons hadj_T pT).IsCycle := by
        rw [Walk.cons_isCycle_iff, Walk.edges_transfer]
        exact ⟨hpT_path, he_not_p⟩
      exact hT.isAcyclic _ hcyc
    let H : SimpleGraph V := T ⊔ SimpleGraph.edge a b
    have hHG : H ≤ G := by
      intro u v huv
      rcases huv with h | h
      · exact hTG h
      · rw [SimpleGraph.edge_adj] at h
        rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj_ab
        · exact hadj_ab.symm
    have hH_conn : H.Connected := hT.connected.mono le_sup_left
    have hH_card : #H.edgeFinset = Fintype.card V := by
      have h1 := SimpleGraph.card_edgeFinset_sup_edge T hT_not hadj_ab.ne
      have h2 : #(T ⊔ SimpleGraph.edge a b).edgeFinset = #H.edgeFinset := by
        simp only [edgeFinset_card]
        exact Fintype.card_congr (Equiv.refl _)
      have h3 := hT.card_edgeFinset
      omega
    have hH_uni : IsUnicyclic H := ⟨hH_conn, by convert hH_card⟩
    have hw_H : ∀ e ∈ (Walk.cons hadj_ab p).edges, e ∈ H.edgeSet := by
      intro e he
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact H.mem_edgeSet.mpr (Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hadj_ab.ne⟩))
      · exact edgeSet_mono le_sup_left (hp_edges e he)
    let wH : H.Walk a a := (Walk.cons hadj_ab p).transfer H hw_H
    have hwH_cyc : wH.IsCycle := isCycle_transfer hw hw_H
    have hle : H.girth ≤ G.girth := by
      have h1 := SimpleGraph.girth_le_length hwH_cyc
      rw [Walk.length_transfer] at h1
      omega
    have hge : G.girth ≤ H.girth := SimpleGraph.girth_anti hHG hH_uni.not_isAcyclic
    exact ⟨H, inferInstance, hHG, hH_uni, le_antisymm hle hge⟩

/-- **Theorem 2.5 of Das & Bera (`arXiv:2507.17246v1`, with explicit `G.Connected` hypothesis)**:
For every connected non-acyclic graph `G` of order `n ≥ 3` with girth `g`,
`eus G ≥ minGirthBound n g`, with equality if and only if `G ≃g lollipopCycle n g`. -/
theorem eus_ge_minGirthBound_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hno : ¬G.IsAcyclic) (hn : 3 ≤ Fintype.card V) :
    minGirthBound (Fintype.card V) G.girth ≤ eus G ∧
      (eus G = minGirthBound (Fintype.card V) G.girth ↔
        Nonempty (G ≃g lollipopCycle (Fintype.card V) G.girth)) := by
  obtain ⟨H, _, hHG, hH_uni, hH_girth⟩ := exists_unicyclic_le_of_connected G hconn hno
  obtain ⟨hH_le, hH_iff⟩ := eus_ge_minGirthBound_of_unicyclic H hH_uni hn
  have hle_eus : eus H ≤ eus G := eus_le_of_le hHG
  rw [hH_girth] at hH_le hH_iff
  refine ⟨hH_le.trans hle_eus, ?_⟩
  constructor
  · intro heq
    have hH_eq_G_eus : eus H = eus G := le_antisymm hle_eus (by linarith)
    have hH_eq_bound : eus H = minGirthBound (Fintype.card V) G.girth := by linarith
    have hHG_eq : H = G := (eus_eq_iff_eq_of_le hHG).mp hH_eq_G_eus
    obtain ⟨φH⟩ := hH_iff.mp hH_eq_bound
    let φEq : G ≃g H :=
      { toEquiv := Equiv.refl V
        map_rel_iff' := by intro u v; simp [hHG_eq] }
    exact ⟨φEq.trans φH⟩
  · rintro ⟨φ⟩
    have hg3 : 3 ≤ G.girth := SimpleGraph.three_le_girth hno
    have hgn : G.girth ≤ Fintype.card V := by
      rw [← hH_girth]; exact (unicyclic_girth_le_card hH_uni).2
    rw [Iso.eus_eq φ, lollipopCycle_eus hg3 hgn]

/-! ### 4.4 Verified Specification Audit Witnesses (`arXiv:2507.17246v1`, Theorems 2.5 & 2.9) -/

private def exampleC3K1K1 : SimpleGraph (Fin 5) where
  Adj u v := u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

private instance exampleC3K1K1Decidable : DecidableRel exampleC3K1K1.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **Theorem 2.5 Erratum Witness**: `arXiv:2507.17246v1` omits "connected" in the statement of
Theorem 2.5; however, `C_3 ⊔ K_1 ⊔ K_1` on `Fin 5` has girth `3` and strictly smaller `EUS` than `C_{5,3}`. -/
theorem theorem_2_5_requires_connected :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj),
      ¬G.Connected ∧ ¬G.IsAcyclic ∧ G.girth = 3 ∧ eus G < minGirthBound 5 3 := by
  let G := exampleC3K1K1
  have hnot_conn : ¬G.Connected := by
    intro hc
    obtain ⟨w⟩ := hc 0 3
    have hadj := w.adj_penultimate (Walk.not_nil_of_ne (by decide : (0 : Fin 5) ≠ 3))
    exact absurd hadj.2.1 (by decide)
  let w : G.Walk 0 0 :=
    Walk.cons (v := (1 : Fin 5)) (by decide)
      (Walk.cons (v := (2 : Fin 5)) (by decide)
        (Walk.cons (v := (0 : Fin 5)) (by decide) Walk.nil))
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨by decide, by decide, by decide⟩
  have hno : ¬G.IsAcyclic := fun h => h _ hw_cyc
  have hgirth : G.girth = 3 := by
    refine le_antisymm ?_ (SimpleGraph.three_le_girth hno)
    simpa [w] using SimpleGraph.girth_le_length hw_cyc
  have heus : eus G = 6 * Real.sqrt 3 := by
    have hE : G.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by decide
    have hd0 : G.degree 0 = 2 := by decide
    have hd1 : G.degree 1 = 2 := by decide
    have hd2 : G.degree 2 = 2 := by decide
    unfold eus
    rw [hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [edgeWeight_mk, hd0, hd1, hd2, eusWeight_2_2]
    ring
  refine ⟨G, inferInstance, hnot_conn, hno, hgirth, ?_⟩
  rw [heus, minGirthBound_eq_of_le_sub_two (by omega) (by omega)]
  have h3 := sqrt3_bounds
  have h7 := sqrt7_bounds
  have h19 := sqrt19_bounds
  norm_num
  linarith

/-- **Theorem 2.9 Erratum Witness (Part 1)**: Attaching `p = n - 2` pendant vertices to one vertex
of `K_{n - p} = K_2` yields `n - 1` pendant vertices (not `n - 2`). -/
theorem theorem_2_9_attach_n_sub_two_pendant_count (n : ℕ) (hn : 3 ≤ n) :
    let K := attachLeaves (⊤ : SimpleGraph (Fin 2)) (fun _ : Fin (n - 2) => (0 : Fin 2))
    #{v : Fin 2 ⊕ Fin (n - 2) | K.degree v = 1} = n - 1 := by
  intro K
  have hdeg0 : K.degree (Sum.inl 0) = n - 1 := by
    rw [attachLeaves_degree_inl]
    have h0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
    have hcnt : #{j : Fin (n - 2) | (0 : Fin 2) = 0} = n - 2 := by simp
    rw [h0, hcnt]; omega
  have hdeg1 : K.degree (Sum.inl 1) = 1 := by
    rw [attachLeaves_degree_inl]
    have h1 : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
    have hcnt : #{j : Fin (n - 2) | (0 : Fin 2) = 1} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro _ _; decide
    rw [h1, hcnt]
  have hdegr : ∀ j : Fin (n - 2), K.degree (Sum.inr j) = 1 := fun j =>
    attachLeaves_degree_inr _ _ j
  have heq : Finset.univ.filter (fun v : Fin 2 ⊕ Fin (n - 2) => K.degree v = 1) =
      ({Sum.inl 1} : Finset (Fin 2 ⊕ Fin (n - 2))) ∪
        (Finset.univ : Finset (Fin (n - 2))).image Sum.inr := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image]
    rcases v with u | j
    · fin_cases u
      · change K.degree (Sum.inl 0) = 1 ↔ _
        rw [hdeg0]; simp; omega
      · change K.degree (Sum.inl 1) = 1 ↔ _
        rw [hdeg1]; simp
    · rw [hdegr j]; simp
  have hdisj : Disjoint ({Sum.inl 1} : Finset (Fin 2 ⊕ Fin (n - 2)))
      ((Finset.univ : Finset (Fin (n - 2))).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_singleton] at hx1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx2
    rw [hx1] at hj; cases hj
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Theorem 2.9 Erratum Witness (Part 2)**: At `n = 4, p = 2`, Theorem 2.9's bound equals
`3 * √13`, whereas every graph of order 4 with 2 pendant vertices has `EUS ≤ 6√3 < 3 * √13`. -/
theorem theorem_2_9_counterexample_n4_p2 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hp : #{v : Fin 4 | G.degree v = 1} = 2) :
    eus G < 3 * Real.sqrt 13 := by
  have hdeg_le2 : ∀ v : Fin 4, G.degree v ≤ 2 := by
    intro v
    by_contra hlt
    have hv3 : G.degree v = 3 := by have := G.degree_lt_card_verts v; simp at this; omega
    have hv_nbr : G.neighborFinset v = Finset.univ.erase v := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw; exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          G.card_neighborFinset_eq_degree, hv3]
    have hpend : ∀ x : Fin 4, G.degree x = 1 → ∀ y : Fin 4, G.Adj x y → y = v := by
      intro x hx y hy
      obtain ⟨w0, _, huniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hx
      have hxv : x ≠ v := by intro h; rw [h] at hx; omega
      have haxv : G.Adj x v := by
        have hmem : x ∈ G.neighborFinset v := by rw [hv_nbr]; exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩
        exact ((G.mem_neighborFinset v x).mp hmem).symm
      exact (huniq y hy).trans (huniq v haxv).symm
    let S := Finset.univ.filter (fun x : Fin 4 => G.degree x ≠ 1)
    have hS2 : #S = 2 := by
      have hdisj : Disjoint (Finset.univ.filter (fun x : Fin 4 => G.degree x = 1)) S :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : Finset.univ.filter (fun x : Fin 4 => G.degree x = 1) ∪ S = Finset.univ := by
        ext x; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hp] at hcard; omega
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    obtain ⟨w, hwS, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < #S) v
    have hw_ne1 : G.degree w ≠ 1 := (Finset.mem_filter.mp hwS).2
    have hvw : G.Adj v w := by
      have hmem : w ∈ G.neighborFinset v := by rw [hv_nbr]; exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ _⟩
      exact (G.mem_neighborFinset v w).mp hmem
    have hw_pos : 1 ≤ G.degree w := degree_pos_of_adj hvw.symm
    have hw_ge2 : 2 ≤ G.degree w := by omega
    obtain ⟨z, hz_mem, hzv⟩ := Finset.exists_mem_ne
      (by rw [G.card_neighborFinset_eq_degree]; exact hw_ge2 : 1 < #(G.neighborFinset w)) v
    have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hz_mem
    have hz_ne1 : G.degree z ≠ 1 := fun hz1 => hwv (hpend z hz1 w hwz.symm)
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ne1⟩
    have hzw : z ≠ w := hwz.ne.symm
    have h3 : 3 ≤ #S := by
      have hsub : ({v, w, z} : Finset (Fin 4)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hpair : #({v, w, z} : Finset (Fin 4)) = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · exact hzw.symm
        · simp [hwv.symm, hzv.symm]
      calc 3 = #({v, w, z} : Finset (Fin 4)) := hpair.symm
        _ ≤ #S := Finset.card_le_card hsub
    omega
  have hsum_deg : ∑ v : Fin 4, G.degree v ≤ 6 := by
    let P := Finset.univ.filter (fun v : Fin 4 => G.degree v = 1)
    let Q := Finset.univ.filter (fun v : Fin 4 => G.degree v ≠ 1)
    have hdisj : Disjoint P Q := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : P ∪ Q = Finset.univ := by
      ext x; simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hQ : #Q = 2 := by
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hp] at hcard; omega
    have hs1 : ∑ v ∈ P, G.degree v = 2 := by
      have hc : ∀ v ∈ P, G.degree v = 1 := fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hp]; norm_num
    have hs2 : ∑ v ∈ Q, G.degree v ≤ 4 := by
      calc ∑ v ∈ Q, G.degree v ≤ ∑ _v ∈ Q, 2 := Finset.sum_le_sum fun v _ => hdeg_le2 v
        _ = #Q * 2 := by simp
        _ = 4 := by rw [hQ]
    calc ∑ v : Fin 4, G.degree v = ∑ v ∈ P, G.degree v + ∑ v ∈ Q, G.degree v := by
          rw [← Finset.sum_union hdisj, hunion]
      _ ≤ 6 := by omega
  have hcardE : #G.edgeFinset ≤ 3 := by
    have := G.sum_degrees_eq_twice_card_edges
    omega
  have heus_le : eus G ≤ 6 * Real.sqrt 3 := by
    unfold eus
    have hterm : ∀ e ∈ G.edgeFinset, edgeWeight G e ≤ 2 * Real.sqrt 3 := by
      intro e _
      rcases e with ⟨u, v⟩
      rw [edgeWeight_mk, ← eusWeight_2_2]
      exact eusWeight_mono (hdeg_le2 u) (hdeg_le2 v)
    calc ∑ e ∈ G.edgeFinset, edgeWeight G e
        ≤ ∑ _e ∈ G.edgeFinset, (2 * Real.sqrt 3) := Finset.sum_le_sum hterm
      _ = (#G.edgeFinset : ℝ) * (2 * Real.sqrt 3) := by simp
      _ ≤ 3 * (2 * Real.sqrt 3) := by
          have h3R : (#G.edgeFinset : ℝ) ≤ 3 := by exact_mod_cast hcardE
          have hpos : (0 : ℝ) ≤ 2 * Real.sqrt 3 := by positivity
          nlinarith
      _ = 6 * Real.sqrt 3 := by ring
  have h3 := sqrt3_bounds
  have h13 := sqrt13_bounds
  linarith

end EulerSombor
