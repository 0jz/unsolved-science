import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Sombor index of unicyclic and bicyclic graphs: the maximal graphs

Source: K. C. Das, "Open problems on Sombor index of unicyclic and bicyclic graphs",
Appl. Math. Comput. 473 (2024) 128647, Problems 1 and 2 (from Cruz and Rada, 2021), answered there by
Theorems 4 and 5, and earlier by Theorem 2.1 of Réti, Došlić and Ali, Contrib. Math. 3 (2021) 11-18.
This file is a formal proof of both answers for every order.  The proof deletes leaves; it does not
follow the published proofs.
-/

namespace SomborCyclic

open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V]

/-- The weight `√(a² + b²)` of an edge whose ends have degrees `a` and `b`. -/
def wt (a b : ℕ) : ℝ := √((a : ℝ) ^ 2 + (b : ℝ) ^ 2)

lemma wt_comm (a b : ℕ) : wt a b = wt b a := by rw [wt, wt, add_comm]

/-- The Sombor index `SO(G) = ∑_{uv ∈ E(G)} √(d(u)² + d(v)²)`. -/
def sombor (G : SimpleGraph V) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => wt (G.degree u) (G.degree v), fun _ _ => wt_comm _ _⟩ e

/-- Sum over ordered adjacent pairs. -/
def pairSum (G : SimpleGraph V) (F : V → V → ℝ) : ℝ := ∑ x, ∑ y, if G.Adj x y then F x y else 0

lemma pairSum_eq (G : SimpleGraph V) (F : V → V → ℝ) (hF : ∀ x y, F x y = F y x) :
    pairSum G F = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e := by
  have h1 : pairSum G F = ∑ d : G.Dart, Sym2.lift ⟨F, hF⟩ d.edge := by
    rw [pairSum, ← Fintype.sum_prod_type (f := fun p : V × V => if G.Adj p.1 p.2 then F p.1 p.2 else 0),
      ← sum_filter]
    refine sum_bij' (fun p hp => (⟨p, (mem_filter.mp hp).2⟩ : G.Dart)) (fun d _ => d.toProd)
      ?_ ?_ ?_ ?_ ?_
    · intros; exact mem_univ _
    · intro d _; exact mem_filter.mpr ⟨mem_univ _, d.adj⟩
    · intros; rfl
    · intros; rfl
    · rintro ⟨x, y⟩ _; rfl
  rw [h1, ← sum_fiberwise_of_maps_to (t := G.edgeFinset) (g := fun d : G.Dart => d.edge)
    (fun d _ => by rw [mem_edgeFinset]; exact d.edge_mem), mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [sum_congr rfl fun d hd => by rw [(mem_filter.mp hd).2], sum_const,
    G.dart_edge_fiber_card e (mem_edgeFinset.mp he), nsmul_eq_mul]
  norm_num

/-- Degree as a sum; agrees with `SimpleGraph.degree`. -/
def deg (G : SimpleGraph V) (x : V) : ℕ := ∑ y, if G.Adj x y then 1 else 0

lemma degree_eq (G : SimpleGraph V) (x : V) [Fintype (G.neighborSet x)] : G.degree x = deg G x := by
  rw [deg, ← card_filter, ← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp

lemma two_sombor (G : SimpleGraph V) :
    2 * sombor G = pairSum G fun x y => wt (deg G x) (deg G y) := by
  rw [pairSum_eq G _ fun _ _ => wt_comm _ _, sombor]
  simp only [degree_eq]

lemma sum_deg (G : SimpleGraph V) [Fintype G.edgeSet] : ∑ x, deg G x = 2 * #G.edgeFinset := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [degree_eq] at h
  convert h

/-! ## Elementary inequalities for `wt` -/

lemma wt_nonneg (a b : ℕ) : 0 ≤ wt a b := Real.sqrt_nonneg _

lemma wt_sq (a b : ℕ) : wt a b ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := Real.sq_sqrt (by positivity)

lemma left_le_wt (a b : ℕ) : (a : ℝ) ≤ wt a b := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (b : ℝ)])

lemma wt_succ_le (a b : ℕ) : wt (a + 1) b ≤ wt a b + 1 := by
  refine Real.sqrt_le_iff.mpr ⟨by linarith [wt_nonneg a b], ?_⟩
  push_cast
  nlinarith [wt_sq a b, left_le_wt a b]

lemma wt_mono_left {a a' : ℕ} (h : a ≤ a') (b : ℕ) : wt a b ≤ wt a' b := by
  have : (a : ℝ) ≤ a' := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  exact Real.sqrt_le_sqrt (by nlinarith)

lemma wt_add_le (a b : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] :
    wt (a + if P then 1 else 0) (b + if Q then 1 else 0) ≤
      wt a b + (if P then 1 else 0) + (if Q then 1 else 0) := by
  have h1 := wt_succ_le a b
  have h2 := wt_succ_le b a
  have h3 := wt_succ_le a (b + 1)
  rw [wt_comm b a, wt_comm (b + 1) a] at h2
  split_ifs <;> simp <;> linarith

/-! ## Removing a leaf -/

section leaf
variable (G : SimpleGraph V) (l : V)

/-- `G` without the vertex `l`. -/
abbrev del : SimpleGraph (({l}ᶜ : Set V) : Type) := G.induce ({l}ᶜ : Set V)

lemma sum_split {M : Type} [AddCommMonoid M] (g : V → M) :
    ∑ x, g x = g l + ∑ x : (({l}ᶜ : Set V) : Type), g x := by
  rw [← add_sum_erase univ g (mem_univ l)]
  congr 1
  exact sum_subtype _ (fun x => by simp) g

lemma card_del : Fintype.card (({l}ᶜ : Set V) : Type) + 1 = Fintype.card V := by
  have h := sum_split l (fun _ : V => 1)
  simp only [sum_const, smul_eq_mul, mul_one, card_univ] at h
  omega

lemma deg_del (x : (({l}ᶜ : Set V) : Type)) :
    deg G x = deg (del G l) x + if G.Adj x l then 1 else 0 := by
  rw [deg, deg, sum_split l, add_comm]
  congr 1

variable {G l}

lemma adj_leaf {u : V} (hl : deg G l = 1) (hu : G.Adj l u) (x : V) : G.Adj x l ↔ x = u := by
  rw [G.adj_comm]
  have hc : #{y | G.Adj l y} = 1 := by rw [card_filter]; exact hl
  obtain ⟨w, hw⟩ := card_eq_one.mp hc
  have key : ∀ y, G.Adj l y ↔ y = w := fun y => by
    rw [← mem_singleton, ← hw, mem_filter]
    simp
  rw [key, (key u).mp hu]

lemma edges_del {u : V} (hl : deg G l = 1) (hu : G.Adj l u) :
    (del G l).edgeFinset.card + 1 = G.edgeFinset.card := by
  have h1 := sum_deg G
  have h2 := sum_deg (del G l)
  rw [sum_split l, hl, sum_congr rfl fun x _ => deg_del G l x, sum_add_distrib, h2] at h1
  have h3 : ∑ x : (({l}ᶜ : Set V) : Type), (if G.Adj x l then 1 else 0) = 1 := by
    have := sum_split l fun x => if G.Adj x l then 1 else 0
    simp only [SimpleGraph.irrefl, ite_false, zero_add] at this
    rw [← this]
    simp only [adj_leaf hl hu]
    simp
  omega

/-- Removing a leaf at a vertex of degree `a` lowers the Sombor index by at most
`√(a² + 1) + a - 1`. -/
lemma sombor_del {u : V} (hl : deg G l = 1) (hu : G.Adj l u) :
    sombor G ≤ sombor (del G l) + wt (deg G u) 1 + (deg G u - 1) := by
  have hul : u ≠ l := hu.ne'
  let u' : (({l}ᶜ : Set V) : Type) := ⟨u, by simpa using hul⟩
  have hdu : deg G u = deg (del G l) u' + 1 := by
    rw [deg_del G l u', ite_eq_left ((adj_leaf hl hu _).mpr rfl)]
  have hS : pairSum G (fun x y => wt (deg G x) (deg G y)) =
      2 * wt (deg G u) 1 +
        pairSum (del G l) fun x y => wt (deg G x) (deg G y) := by
    rw [pairSum, sum_split l]
    have r1 : ∑ y, (if G.Adj l y then wt (deg G l) (deg G y) else 0) = wt (deg G u) 1 := by
      have : ∀ y, G.Adj l y ↔ y = u := fun y => by rw [G.adj_comm, adj_leaf hl hu]
      simp only [this, sum_ite_eq', mem_univ, ite_true, hl, wt_comm 1]
    have r2 : ∀ x : (({l}ᶜ : Set V) : Type),
        ∑ y, (if G.Adj x y then wt (deg G x) (deg G y) else 0) =
          (if x = u' then wt (deg G u) 1 else 0) +
            ∑ y : (({l}ᶜ : Set V) : Type),
              if (del G l).Adj x y then wt (deg G x) (deg G y) else 0 := by
      intro x
      rw [sum_split l]
      congr 1
      · by_cases hx : x = u'
        · subst hx
          rw [ite_eq_left rfl, ite_eq_left ((adj_leaf hl hu _).mpr rfl), hl]
        · rw [ite_eq_right hx, ite_eq_right]
          rw [adj_leaf hl hu]
          exact fun h => hx (Subtype.ext h)
    rw [r1, sum_congr rfl fun x _ => r2 x, sum_add_distrib, sum_ite_eq']
    simp only [mem_univ, ite_true, pairSum]
    ring
  have hle : (pairSum (del G l) fun x y => wt (deg G x) (deg G y)) ≤
      (pairSum (del G l) fun x y => wt (deg (del G l) x) (deg (del G l) y)) +
        2 * deg (del G l) u' := by
    have b : ∀ x y : (({l}ᶜ : Set V) : Type),
        (if (del G l).Adj x y then wt (deg G x) (deg G y) else 0) ≤
          (if (del G l).Adj x y then wt (deg (del G l) x) (deg (del G l) y) else 0) +
            ((if x = u' then (if (del G l).Adj u' y then 1 else 0) else 0) +
              (if y = u' then (if (del G l).Adj u' x then 1 else 0) else (0 : ℝ))) := by
      intro x y
      have ex : ∀ z : (({l}ᶜ : Set V) : Type), G.Adj z l ↔ z = u' := fun z => by
        rw [adj_leaf hl hu]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      by_cases h : (del G l).Adj x y
      · have hb := wt_add_le (deg (del G l) x) (deg (del G l) y) (x = u') (y = u')
        have dx := deg_del G l x
        have dy := deg_del G l y
        simp only [ex] at dx dy
        rw [ite_eq_left h, ite_eq_left h, dx, dy]
        refine hb.trans (le_of_eq ?_)
        have hx : (if x = u' then (if (del G l).Adj u' y then 1 else 0) else (0 : ℝ)) =
            if x = u' then 1 else 0 := by
          by_cases hxu : x = u'
          · rw [ite_eq_left hxu, ite_eq_left hxu, ← hxu, ite_eq_left h]
          · rw [ite_eq_right hxu, ite_eq_right hxu]
        have hy : (if y = u' then (if (del G l).Adj u' x then 1 else 0) else (0 : ℝ)) =
            if y = u' then 1 else 0 := by
          by_cases hyu : y = u'
          · rw [ite_eq_left hyu, ite_eq_left hyu, ← hyu, ite_eq_left h.symm]
          · rw [ite_eq_right hyu, ite_eq_right hyu]
        rw [hx, hy, add_assoc]
      · rw [ite_eq_right h, ite_eq_right h]
        positivity
    refine (sum_le_sum fun x _ => sum_le_sum fun y _ => b x y).trans (le_of_eq ?_)
    simp only [sum_add_distrib]
    have d1 : ∑ x : (({l}ᶜ : Set V) : Type), ∑ y : (({l}ᶜ : Set V) : Type),
        (if x = u' then (if (del G l).Adj u' y then 1 else 0) else (0 : ℝ)) =
          deg (del G l) u' := by
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
      rw [deg]
      push_cast
      rfl
    have d2 : ∑ x : (({l}ᶜ : Set V) : Type), ∑ y : (({l}ᶜ : Set V) : Type),
        (if y = u' then (if (del G l).Adj u' x then 1 else 0) else (0 : ℝ)) =
          deg (del G l) u' := by
      simp only [sum_ite_eq', mem_univ, ite_true]
      rw [deg]
      push_cast
      rfl
    rw [d1, d2, pairSum]
    ring_nf
  have h1 := two_sombor G
  have h2 := two_sombor (del G l)
  rw [hS] at h1
  rw [← h2] at hle
  have hc : (deg G u : ℝ) = deg (del G l) u' + 1 := by rw [hdu]; push_cast; ring
  linarith

end leaf

/-! ## The two bounds, as printed -/

/-- The bound of Theorem 4 (Problem 1). -/
def U1 (p : ℕ) : ℝ :=
  ((p : ℝ) - 3) * √((p : ℝ) ^ 2 - 2 * p + 2) + 2 * √((p : ℝ) ^ 2 - 2 * p + 5) + 2 * √2

/-- The bound of Theorem 5 (Problem 2). -/
def U2 (p : ℕ) : ℝ :=
  ((p : ℝ) - 4) * √((p : ℝ) ^ 2 - 2 * p + 2) + 2 * √((p : ℝ) ^ 2 - 2 * p + 5) +
    √((p : ℝ) ^ 2 - 2 * p + 10) + 2 * √13

lemma wt22 : wt 2 2 = 2 * √2 := by
  have h : ((2 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2 = 2 ^ 2 * 2 := by norm_num
  rw [wt, h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

lemma wt32 : wt 3 2 = √13 := by rw [wt]; norm_num

lemma U1_eq (k : ℕ) : U1 (k + 1) = (k - 2) * wt k 1 + 2 * wt k 2 + wt 2 2 := by
  rw [U1, wt22, wt, wt]
  push_cast
  ring_nf

lemma U2_eq (k : ℕ) : U2 (k + 1) = (k - 3) * wt k 1 + 2 * wt k 2 + wt k 3 + 2 * wt 3 2 := by
  rw [U2, wt32, wt, wt, wt]
  push_cast
  ring_nf

/-! ## Numerical facts -/

lemma wt_one_le (k : ℕ) (hk : 1 ≤ k) : 2 * k * (wt k 1 - k) ≤ 1 := by
  have h0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := wt_sq k 1
  have h2 := left_le_wt k 1
  push_cast at h1
  nlinarith

lemma wt_le_add (a b : ℕ) : wt a b ≤ a + b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b)]⟩

lemma wt_half_step {k b : ℕ} (h : b ≤ k) : wt k b + 1 / 2 ≤ wt (k + 1) b := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := wt_sq k b
  have h2 := wt_le_add k b
  have h3 : (b : ℝ) ≤ k := by exact_mod_cast h
  push_cast
  nlinarith

/-- The induction step of the numerical bound for unicyclic graphs. -/
lemma U1_step {k : ℕ} (hk : 2 ≤ k) : U1 (k + 1) + (wt k 1 + (k - 1)) < U1 (k + 2) := by
  have e : U1 (k + 2) = ((k + 1 : ℕ) - 2) * wt (k + 1) 1 + 2 * wt (k + 1) 2 + wt 2 2 := U1_eq (k + 1)
  rw [e, U1_eq]
  have h0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := wt_one_le k (by omega)
  have h2 := left_le_wt (k + 1) 1
  have h3 := wt_half_step hk
  push_cast at h2 ⊢
  have h4 : ((k : ℝ) - 1) * (wt k 1 + 1 - wt (k + 1) 1) ≤ 1 / 2 := by
    have : wt k 1 + 1 - wt (k + 1) 1 ≤ wt k 1 - k := by linarith
    have h5 := left_le_wt k 1
    nlinarith
  nlinarith

/-- The induction step of the numerical bound for bicyclic graphs. -/
lemma U2_step {k : ℕ} (hk : 3 ≤ k) : U2 (k + 1) + (wt k 1 + (k - 1)) < U2 (k + 2) := by
  have e : U2 (k + 2) = ((k + 1 : ℕ) - 3) * wt (k + 1) 1 + 2 * wt (k + 1) 2 + wt (k + 1) 3 +
    2 * wt 3 2 := U2_eq (k + 1)
  rw [e, U2_eq]
  have h0 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := wt_one_le k (by omega)
  have h2 := left_le_wt (k + 1) 1
  have h3 := wt_half_step (show 2 ≤ k by omega)
  have h3' := wt_half_step hk
  push_cast at h2 ⊢
  have h4 : ((k : ℝ) - 2) * (wt k 1 + 1 - wt (k + 1) 1) < 1 / 2 := by
    have : wt k 1 + 1 - wt (k + 1) 1 ≤ wt k 1 - k := by linarith
    have h5 : (k : ℝ) < wt k 1 := Real.lt_sqrt_of_sq_lt (by push_cast; linarith)
    nlinarith
  nlinarith

/-! ## Graphs without leaves -/

lemma wt_le_of_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : wt a b ≤ a + b - 1.17 := by
  have h1 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- If all degrees are at least two, with `s = ∑ (d - 2)`, then
`SO(G) ≤ 4n + 4s + s² - 1.17 m`. -/
lemma sombor_no_leaf (G : SimpleGraph V) (h2 : ∀ x, 2 ≤ deg G x) (s : ℕ)
    (hs : 2 * G.edgeFinset.card = 2 * Fintype.card V + s) :
    sombor G ≤ 4 * Fintype.card V + 4 * s + s ^ 2 - 1.17 * G.edgeFinset.card := by
  have hsum := sum_deg G
  obtain ⟨e, he⟩ : ∃ e : V → ℕ, ∀ x, deg G x = e x + 2 :=
    ⟨fun x => deg G x - 2, fun x => (Nat.sub_add_cancel (h2 x)).symm⟩
  have hes : ∑ x, e x = s := by
    have : ∑ x, deg G x = ∑ x, e x + 2 * Fintype.card V := by
      rw [sum_congr rfl fun x _ => he x, sum_add_distrib]
      simp [mul_comm]
    omega
  have hsq : ∑ x, (deg G x) ^ 2 ≤ 4 * Fintype.card V + 4 * s + s ^ 2 := by
    have h1 : ∀ x ∈ (univ : Finset V), (deg G x) ^ 2 ≤ 4 + (4 + s) * e x := by
      intro x _
      have hx : e x ≤ s := by
        rw [← hes]
        exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
      rw [he x]
      nlinarith
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, hes]
    simp only [sum_const, card_univ, smul_eq_mul]
    ring
  have hp : (pairSum G fun x y => wt (deg G x) (deg G y)) ≤
      pairSum G fun x y => ((deg G x : ℝ) + deg G y - 1.17) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases h : G.Adj x y
    · rw [ite_eq_left h, ite_eq_left h]
      exact wt_le_of_two_le (h2 x) (h2 y)
    · rw [ite_eq_right h, ite_eq_right h]
  have hdeg : ∀ x, (∑ y, if G.Adj x y then (1 : ℝ) else 0) = deg G x := by
    intro x
    rw [deg]
    push_cast
    rfl
  have hq : (pairSum G fun x y => ((deg G x : ℝ) + deg G y - 1.17)) =
      2 * ∑ x, (deg G x : ℝ) ^ 2 - 1.17 * ∑ x, (deg G x : ℝ) := by
    have a1 : ∑ x, ∑ y, (if G.Adj x y then (deg G x : ℝ) else 0) = ∑ x, (deg G x : ℝ) ^ 2 := by
      refine sum_congr rfl fun x _ => ?_
      have : ∀ y, (if G.Adj x y then (deg G x : ℝ) else 0) =
          deg G x * (if G.Adj x y then (1 : ℝ) else 0) := fun y => by split_ifs <;> simp
      rw [sum_congr rfl fun y _ => this y, ← mul_sum, hdeg, sq]
    have a2 : ∑ x, ∑ y, (if G.Adj x y then (deg G y : ℝ) else 0) = ∑ x, (deg G x : ℝ) ^ 2 := by
      rw [sum_comm, ← a1]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [G.adj_comm]
    have a3 : ∑ x, ∑ y, (if G.Adj x y then (1.17 : ℝ) else 0) = 1.17 * ∑ x, (deg G x : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have : ∀ y, (if G.Adj x y then (1.17 : ℝ) else 0) =
          1.17 * (if G.Adj x y then (1 : ℝ) else 0) := fun y => by split_ifs <;> simp
      rw [sum_congr rfl fun y _ => this y, ← mul_sum, hdeg]
    have : ∀ x y, (if G.Adj x y then ((deg G x : ℝ) + deg G y - 1.17) else 0) =
        (if G.Adj x y then (deg G x : ℝ) else 0) + (if G.Adj x y then (deg G y : ℝ) else 0) -
          (if G.Adj x y then (1.17 : ℝ) else 0) := fun x y => by split_ifs <;> simp
    simp only [pairSum, this, sum_sub_distrib, sum_add_distrib]
    rw [a1, a2, a3]
    ring
  have hsq' : ∑ x, (deg G x : ℝ) ^ 2 ≤ 4 * Fintype.card V + 4 * s + (s : ℝ) ^ 2 := by
    exact_mod_cast hsq
  have hsum' : ∑ x, (deg G x : ℝ) = 2 * G.edgeFinset.card := by exact_mod_cast hsum
  have h := two_sombor G
  rw [hq, hsum'] at hp
  linarith

/-! ## Graphs with a universal vertex -/

section universal
variable {G : SimpleGraph V} {u : V}

lemma deg_univ (hu : ∀ w, w ≠ u → G.Adj u w) : deg G u + 1 = Fintype.card V := by
  have h : deg G u = ∑ x : (({u}ᶜ : Set V) : Type), 1 := by
    rw [deg, sum_split u]
    simp only [SimpleGraph.irrefl, ite_false, zero_add]
    exact sum_congr rfl fun x _ => ite_eq_left (hu x x.2)
  rw [h]
  simp only [sum_const, smul_eq_mul, mul_one, card_univ]
  exact card_del u

lemma deg_other (hu : ∀ w, w ≠ u → G.Adj u w) (x : (({u}ᶜ : Set V) : Type)) :
    deg G x = deg (del G u) x + 1 := by
  rw [deg_del G u x, ite_eq_left (hu x x.2).symm]

lemma edges_univ (hu : ∀ w, w ≠ u → G.Adj u w) :
    G.edgeFinset.card + 1 = (del G u).edgeFinset.card + Fintype.card V := by
  have h1 := sum_deg G
  have h2 := sum_deg (del G u)
  have h3 := deg_univ hu
  have h4 := card_del u
  rw [sum_split u, sum_congr rfl fun x _ => deg_other hu x, sum_add_distrib, h2] at h1
  simp only [sum_const, smul_eq_mul, mul_one, card_univ] at h1
  omega

/-- The Sombor index of a graph with a universal vertex, in terms of the remaining edges. -/
lemma sombor_univ (hu : ∀ w, w ≠ u → G.Adj u w) :
    sombor G = ∑ x, wt (deg G u) (deg (del G u) x + 1) +
      ∑ e ∈ (del G u).edgeFinset, Sym2.lift ⟨fun x y => wt (deg (del G u) x + 1)
        (deg (del G u) y + 1), fun _ _ => wt_comm _ _⟩ e := by
  have h := two_sombor G
  have hp : (pairSum G fun x y => wt (deg G x) (deg G y)) =
      2 * ∑ x, wt (deg G u) (deg (del G u) x + 1) +
        pairSum (del G u) fun x y => wt (deg (del G u) x + 1) (deg (del G u) y + 1) := by
    rw [pairSum, sum_split u]
    have r1 : ∑ y, (if G.Adj u y then wt (deg G u) (deg G y) else 0) =
        ∑ x, wt (deg G u) (deg (del G u) x + 1) := by
      rw [sum_split u]
      simp only [SimpleGraph.irrefl, ite_false, zero_add]
      exact sum_congr rfl fun x _ => by rw [ite_eq_left (hu x x.2), deg_other hu]
    have r2 : ∀ x : (({u}ᶜ : Set V) : Type),
        ∑ y, (if G.Adj x y then wt (deg G x) (deg G y) else 0) =
          wt (deg G u) (deg (del G u) x + 1) +
            ∑ y : (({u}ᶜ : Set V) : Type), if (del G u).Adj x y then
              wt (deg (del G u) x + 1) (deg (del G u) y + 1) else 0 := by
      intro x
      rw [sum_split u, ite_eq_left (hu x x.2).symm, deg_other hu, wt_comm]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      rw [deg_other hu]
      rfl
    rw [r1, sum_congr rfl fun x _ => r2 x, sum_add_distrib]
    simp only [pairSum]
    ring
  rw [hp, pairSum_eq _ _ fun _ _ => wt_comm _ _] at h
  refine mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_
  rw [mul_add]
  exact h

lemma deg_of_edges (H : SimpleGraph V) [Fintype H.edgeSet] {S : Finset (Sym2 V)}
    (hS : H.edgeFinset = S) (w : V) : deg H w = ∑ e ∈ S, if w ∈ e then 1 else 0 := by
  rw [← card_filter, ← hS, ← degree_eq, ← card_incidenceFinset_eq_degree]
  congr 1
  ext e
  rw [mem_incidenceFinset, mem_filter, mem_edgeFinset]
  exact Iff.rfl

end universal

/-! ## Classification of the graphs with a universal vertex -/

/-- `G` is a star with center `u` together with one edge `ab` between leaves. -/
def IsExt1 (G : SimpleGraph V) : Prop :=
  ∃ u a b : V, u ≠ a ∧ u ≠ b ∧ a ≠ b ∧
    ∀ v w, G.Adj v w ↔ v ≠ w ∧ (v = u ∨ w = u ∨ (v = a ∧ w = b) ∨ (v = b ∧ w = a))

/-- `G` is a star with center `u` together with two edges `py`, `pt` between leaves. -/
def IsExt2 (G : SimpleGraph V) : Prop :=
  ∃ u p y t : V, u ≠ p ∧ u ≠ y ∧ u ≠ t ∧ p ≠ y ∧ p ≠ t ∧ y ≠ t ∧
    ∀ v w, G.Adj v w ↔ v ≠ w ∧ (v = u ∨ w = u ∨ (v = p ∧ (w = y ∨ w = t)) ∨
      (w = p ∧ (v = y ∨ v = t)))

section classify
variable {G : SimpleGraph V} {u : V}

lemma sum_ite_one {W : Type} [Fintype W] [DecidableEq W] (a : W) (c : ℝ) : (∑ x : W, if x = a then c else 0) = c := by
  simp

lemma mem_edges {H : SimpleGraph V} {S : Finset (Sym2 V)} (hS : H.edgeFinset = S) (v w : V) :
    H.Adj v w ↔ s(v, w) ∈ S := by
  rw [← hS, mem_edgeFinset, mem_edgeSet]

lemma ne_of_edge {H : SimpleGraph V} {S : Finset (Sym2 V)} (hS : H.edgeFinset = S) {v w : V}
    (h : s(v, w) ∈ S) : v ≠ w := ((mem_edges hS v w).mpr h).ne

omit [Fintype V] in
/-- Adjacency in a graph with a universal vertex. -/
lemma adj_univ (hu : ∀ w, w ≠ u → G.Adj u w) (v w : V) :
    G.Adj v w ↔ v ≠ w ∧ (v = u ∨ w = u ∨ ∃ (hv : v ∈ ({u}ᶜ : Set V)) (hw : w ∈ ({u}ᶜ : Set V)),
      (del G u).Adj ⟨v, hv⟩ ⟨w, hw⟩) := by
  constructor
  · intro h
    refine ⟨h.ne, ?_⟩
    by_cases hv : v = u
    · exact .inl hv
    by_cases hw : w = u
    · exact .inr (.inl hw)
    · exact .inr (.inr ⟨hv, hw, h⟩)
  · rintro ⟨hne, rfl | rfl | ⟨_, _, h⟩⟩
    · exact hu _ hne.symm
    · exact (hu _ hne).symm
    · exact h

/-- One extra edge: value of the Sombor index. -/
lemma value1 (hu : ∀ w, w ≠ u → G.Adj u w) {a b : (({u}ᶜ : Set V) : Type)}
    (hE : (del G u).edgeFinset = {s(a, b)}) : sombor G = U1 (Fintype.card V) := by
  have hab : a ≠ b := ne_of_edge hE (mem_singleton_self _)
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 := ⟨deg G u, (deg_univ hu).symm⟩
  have hd : deg G u = k := by have := deg_univ hu; omega
  have hc : Fintype.card (({u}ᶜ : Set V) : Type) = k := by have := card_del u; omega
  have hdeg : ∀ w, deg (del G u) w = if w = a ∨ w = b then 1 else 0 := fun w => by
    rw [deg_of_edges _ hE, sum_singleton]
    by_cases h1 : w = a ∨ w = b <;> simp [h1]
  have hsum : ∀ w, wt k (deg (del G u) w + 1) = wt k 1 +
      ((if w = a then wt k 2 - wt k 1 else 0) + (if w = b then wt k 2 - wt k 1 else 0)) := by
    intro w
    rw [hdeg]
    by_cases h1 : w = a
    · have h2 : w ≠ b := h1 ▸ hab
      simp [h1, hab]
    · by_cases h2 : w = b
      · simp [h2, hab.symm]
      · simp [h1, h2]
  rw [sombor_univ hu, hE, sum_singleton, hd, hk, U1_eq]
  simp only [Sym2.lift_mk]
  rw [sum_congr rfl fun w _ => hsum w, sum_add_distrib, sum_add_distrib, sum_ite_one, sum_ite_one,
    sum_const, card_univ, hc, nsmul_eq_mul, hdeg, hdeg]
  simp
  ring

/-- Two extra edges with a common end: value of the Sombor index. -/
lemma value2 (hu : ∀ w, w ≠ u → G.Adj u w) {p y t : (({u}ᶜ : Set V) : Type)} (hyt : y ≠ t)
    (hE : (del G u).edgeFinset = {s(p, y), s(p, t)}) : sombor G = U2 (Fintype.card V) := by
  have hpy : p ≠ y := ne_of_edge hE (by simp)
  have hpt : p ≠ t := ne_of_edge hE (by simp)
  have hne : s(p, y) ≠ s(p, t) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hyt h
    · exact hpt h
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 := ⟨deg G u, (deg_univ hu).symm⟩
  have hd : deg G u = k := by have := deg_univ hu; omega
  have hc : Fintype.card (({u}ᶜ : Set V) : Type) = k := by have := card_del u; omega
  have hdeg : ∀ w, deg (del G u) w =
      (if w = p ∨ w = y then 1 else 0) + (if w = p ∨ w = t then 1 else 0) := fun w => by
    rw [deg_of_edges _ hE, sum_pair hne]
    by_cases h1 : w = p ∨ w = y <;> by_cases h2 : w = p ∨ w = t <;> simp [h1, h2]
  have hsum : ∀ w, wt k (deg (del G u) w + 1) = wt k 1 +
      ((if w = p then wt k 3 - wt k 1 else 0) + ((if w = y then wt k 2 - wt k 1 else 0) +
        (if w = t then wt k 2 - wt k 1 else 0))) := by
    intro w
    rw [hdeg]
    by_cases h1 : w = p
    · simp [h1, hpy, hpt]
    · by_cases h2 : w = y
      · simp [h2, hpy.symm, hyt]
      · by_cases h3 : w = t
        · simp [h3, hpt.symm, hyt.symm]
        · simp [h1, h2, h3]
  rw [sombor_univ hu, hE, sum_pair hne, hd, hk, U2_eq]
  simp only [Sym2.lift_mk]
  rw [sum_congr rfl fun w _ => hsum w, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_ite_one, sum_ite_one, sum_ite_one, sum_const, card_univ, hc, nsmul_eq_mul, hdeg, hdeg, hdeg]
  simp [hpy.symm, hpt.symm, hyt, hyt.symm]
  ring

/-- Two disjoint extra edges: the Sombor index is smaller. -/
lemma value2_disjoint (hu : ∀ w, w ≠ u → G.Adj u w) {a b c d : (({u}ᶜ : Set V) : Type)}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hE : (del G u).edgeFinset = {s(a, b), s(c, d)}) : sombor G < U2 (Fintype.card V) := by
  have hab : a ≠ b := ne_of_edge hE (by simp)
  have hcd : c ≠ d := ne_of_edge hE (by simp)
  have hne : s(a, b) ≠ s(c, d) := fun h => by
    simp only [Sym2.eq_iff, hac, had, false_and, or_self] at h
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 := ⟨deg G u, (deg_univ hu).symm⟩
  have hd' : deg G u = k := by have := deg_univ hu; omega
  have hc' : Fintype.card (({u}ᶜ : Set V) : Type) = k := by have := card_del u; omega
  have hdeg : ∀ w, deg (del G u) w =
      (if w = a ∨ w = b then 1 else 0) + (if w = c ∨ w = d then 1 else 0) := fun w => by
    rw [deg_of_edges _ hE, sum_pair hne]
    by_cases h1 : w = a ∨ w = b <;> by_cases h2 : w = c ∨ w = d <;> simp [h1, h2]
  have hsum : ∀ w, wt k (deg (del G u) w + 1) = wt k 1 +
      ((if w = a then wt k 2 - wt k 1 else 0) + ((if w = b then wt k 2 - wt k 1 else 0) +
        ((if w = c then wt k 2 - wt k 1 else 0) + (if w = d then wt k 2 - wt k 1 else 0)))) := by
    intro w
    rw [hdeg]
    by_cases h1 : w = a
    · simp [h1, hab, hac, had]
    · by_cases h2 : w = b
      · simp [h2, hab.symm, hbc, hbd]
      · by_cases h3 : w = c
        · simp [h3, hac.symm, hbc.symm, hcd]
        · by_cases h4 : w = d
          · simp [h4, had.symm, hbd.symm, hcd.symm]
          · simp [h1, h2, h3, h4]
  have hval : sombor G = k * wt k 1 + 4 * (wt k 2 - wt k 1) + 2 * wt 2 2 := by
    rw [sombor_univ hu, hE, sum_pair hne, hd']
    simp only [Sym2.lift_mk]
    rw [sum_congr rfl fun w _ => hsum w, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, sum_ite_one, sum_ite_one, sum_ite_one, sum_ite_one, sum_const, card_univ,
      hc', nsmul_eq_mul, hdeg, hdeg, hdeg, hdeg]
    simp [hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm]
    ring
  rw [hval, hk, U2_eq]
  have h1 : wt k 2 ≤ wt k 1 + 1 := by
    rw [wt_comm k 2, wt_comm k 1]
    exact wt_succ_le 1 k
  have h2 : wt k 2 ≤ wt k 3 := by
    rw [wt_comm k 2, wt_comm k 3]
    exact wt_mono_left (by norm_num) k
  have h3 : wt 2 2 ≤ 2.83 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h4 : 3.6 ≤ wt 3 2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

/-- A graph with a universal vertex and one further edge. -/
lemma universal1 (hu : ∀ w, w ≠ u → G.Adj u w) (h : (del G u).edgeFinset.card = 1) :
    sombor G = U1 (Fintype.card V) ∧ IsExt1 G := by
  obtain ⟨e, he⟩ := card_eq_one.mp h
  induction e using Sym2.ind with
  | _ a b =>
    refine ⟨value1 hu he, u, a, b, fun h => a.2 h.symm, fun h => b.2 h.symm,
      fun h => ne_of_edge he (mem_singleton_self _) (Subtype.ext h), fun v w => ?_⟩
    rw [adj_univ hu]
    refine and_congr_right fun _ => or_congr_right (or_congr_right ?_)
    constructor
    · rintro ⟨hv, hw, h⟩
      rw [mem_edges he, mem_singleton, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · exact .inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨a.2, b.2, (mem_edges he _ _).mpr (mem_singleton_self _)⟩
      · exact ⟨b.2, a.2, ((mem_edges he _ _).mpr (mem_singleton_self _)).symm⟩

/-- Structure from two extra edges with a common end. -/
lemma ext2_of_edges (hu : ∀ w, w ≠ u → G.Adj u w) {p y t : (({u}ᶜ : Set V) : Type)} (hyt : y ≠ t)
    (hE : (del G u).edgeFinset = {s(p, y), s(p, t)}) : IsExt2 G := by
  have hpy : p ≠ y := ne_of_edge hE (by simp)
  have hpt : p ≠ t := ne_of_edge hE (by simp)
  refine ⟨u, p, y, t, fun h => p.2 h.symm, fun h => y.2 h.symm, fun h => t.2 h.symm,
    fun h => hpy (Subtype.ext h), fun h => hpt (Subtype.ext h), fun h => hyt (Subtype.ext h),
    fun v w => ?_⟩
  rw [adj_univ hu]
  refine and_congr_right fun _ => or_congr_right (or_congr_right ?_)
  constructor
  · rintro ⟨hv, hw, h⟩
    rw [mem_edges hE, mem_insert, mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at h
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨congrArg Subtype.val h1, .inl (congrArg Subtype.val h2)⟩
    · exact .inr ⟨congrArg Subtype.val h2, .inl (congrArg Subtype.val h1)⟩
    · exact .inl ⟨congrArg Subtype.val h1, .inr (congrArg Subtype.val h2)⟩
    · exact .inr ⟨congrArg Subtype.val h2, .inr (congrArg Subtype.val h1)⟩
  · have e1 : (del G u).Adj p y := (mem_edges hE _ _).mpr (by simp)
    have e2 : (del G u).Adj p t := (mem_edges hE _ _).mpr (by simp)
    rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact ⟨p.2, y.2, e1⟩
    · exact ⟨p.2, t.2, e2⟩
    · exact ⟨y.2, p.2, e1.symm⟩
    · exact ⟨t.2, p.2, e2.symm⟩

/-- A graph with a universal vertex and two further edges. -/
lemma universal2 (hu : ∀ w, w ≠ u → G.Adj u w) (h : (del G u).edgeFinset.card = 2) :
    sombor G ≤ U2 (Fintype.card V) ∧ (sombor G = U2 (Fintype.card V) → IsExt2 G) := by
  obtain ⟨e, f, hef, he⟩ := card_eq_two.mp h
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      have share : ∀ {p y t : (({u}ᶜ : Set V) : Type)}, s(p, y) ≠ s(p, t) →
          (del G u).edgeFinset = {s(p, y), s(p, t)} →
          sombor G ≤ U2 (Fintype.card V) ∧ (sombor G = U2 (Fintype.card V) → IsExt2 G) := by
        intro p y t hne hE
        have hyt : y ≠ t := fun h => hne (by rw [h])
        exact ⟨(value2 hu hyt hE).le, fun _ => ext2_of_edges hu hyt hE⟩
      by_cases hac : a = c
      · subst hac
        exact share hef he
      by_cases had : a = d
      · subst had
        rw [Sym2.eq_swap (a := c)] at hef he
        exact share hef he
      by_cases hbc : b = c
      · subst hbc
        rw [Sym2.eq_swap (a := a)] at hef he
        exact share hef he
      by_cases hbd : b = d
      · subst hbd
        rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := c)] at hef he
        exact share hef he
      · have hlt := value2_disjoint hu hac had hbc hbd he
        exact ⟨hlt.le, fun h => absurd h hlt.ne⟩

/-- In the extremal unicyclic graph exactly one edge avoids the center. -/
lemma ext1_data (h : IsExt1 G) : ∃ u, (∀ w, w ≠ u → G.Adj u w) ∧
    ∃ a b, (del G u).edgeFinset = {s(a, b)} := by
  obtain ⟨u, a, b, hua, hub, hab, hG⟩ := h
  have hu : ∀ w, w ≠ u → G.Adj u w := fun w hw => (hG u w).mpr ⟨hw.symm, .inl rfl⟩
  refine ⟨u, hu, ⟨a, hua.symm⟩, ⟨b, hub.symm⟩, ?_⟩
  ext e
  induction e using Sym2.ind with
  | _ v w =>
    rw [mem_edgeFinset, mem_edgeSet, mem_singleton, Sym2.eq_iff]
    have hv : v.1 ≠ u := v.2
    have hw : w.1 ≠ u := w.2
    have key : (del G u).Adj v w ↔ G.Adj v.1 w.1 := Iff.rfl
    rw [key, hG]
    simp only [hv, hw, false_or, Subtype.ext_iff]
    constructor
    · exact fun h => h.2
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨fun h => hab (h1.symm.trans (h.trans h2)), .inl ⟨h1, h2⟩⟩
      · exact ⟨fun h => hab (h2.symm.trans (h.symm.trans h1)), .inr ⟨h1, h2⟩⟩

/-- The value at the extremal unicyclic graph. -/
lemma sombor_of_ext1 (h : IsExt1 G) : sombor G = U1 (Fintype.card V) := by
  obtain ⟨u, hu, a, b, hE⟩ := ext1_data h
  exact value1 hu hE

/-- In the extremal bicyclic graph exactly two edges avoid the center, and they share an end. -/
lemma ext2_data (h : IsExt2 G) : ∃ u, (∀ w, w ≠ u → G.Adj u w) ∧
    ∃ p y t, y ≠ t ∧ (del G u).edgeFinset = {s(p, y), s(p, t)} := by
  obtain ⟨u, p, y, t, hup, huy, hut, hpy, hpt, hyt, hG⟩ := h
  have hu : ∀ w, w ≠ u → G.Adj u w := fun w hw => (hG u w).mpr ⟨hw.symm, .inl rfl⟩
  refine ⟨u, hu, ⟨p, hup.symm⟩, ⟨y, huy.symm⟩, ⟨t, hut.symm⟩,
    fun h => hyt (congrArg Subtype.val h), ?_⟩
  ext e
  induction e using Sym2.ind with
  | _ v w =>
    rw [mem_edgeFinset, mem_edgeSet, mem_insert, mem_singleton, Sym2.eq_iff, Sym2.eq_iff]
    have hv : v.1 ≠ u := v.2
    have hw : w.1 ≠ u := w.2
    have key : (del G u).Adj v w ↔ G.Adj v.1 w.1 := Iff.rfl
    rw [key, hG]
    simp only [hv, hw, false_or, Subtype.ext_iff]
    constructor
    · rintro ⟨_, ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩⟩
      · exact .inl (.inl ⟨h1, h2⟩)
      · exact .inr (.inl ⟨h1, h2⟩)
      · exact .inl (.inr ⟨h2, h1⟩)
      · exact .inr (.inr ⟨h2, h1⟩)
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
      · exact ⟨fun h => hpy (h1.symm.trans (h.trans h2)), .inl ⟨h1, .inl h2⟩⟩
      · exact ⟨fun h => hpy (h2.symm.trans (h.symm.trans h1)), .inr ⟨h2, .inl h1⟩⟩
      · exact ⟨fun h => hpt (h1.symm.trans (h.trans h2)), .inl ⟨h1, .inr h2⟩⟩
      · exact ⟨fun h => hpt (h2.symm.trans (h.symm.trans h1)), .inr ⟨h2, .inr h1⟩⟩

/-- The value at the extremal bicyclic graph. -/
lemma sombor_of_ext2 (h : IsExt2 G) : sombor G = U2 (Fintype.card V) := by
  obtain ⟨u, hu, p, y, t, hyt, hE⟩ := ext2_data h
  exact value2 hu hyt hE

omit [Fintype V] in
lemma connected_univ (hu : ∀ w, w ≠ u → G.Adj u w) : G.Connected := by
  have key : ∀ w, G.Reachable w u := fun w => by
    by_cases h : w = u
    · rw [h]
    · exact (hu w h).symm.reachable
  have : Nonempty V := ⟨u⟩
  exact ⟨fun v w => (key v).trans (key w).symm⟩

lemma ext1_unicyclic (h : IsExt1 G) : G.Connected ∧ G.edgeFinset.card = Fintype.card V := by
  obtain ⟨u, hu, a, b, hE⟩ := ext1_data h
  have h1 := edges_univ hu
  have h2 : (del G u).edgeFinset.card = 1 := by rw [hE, card_singleton]
  exact ⟨connected_univ hu, by omega⟩

lemma ext2_bicyclic (h : IsExt2 G) : G.Connected ∧ G.edgeFinset.card = Fintype.card V + 1 := by
  obtain ⟨u, hu, p, y, t, hyt, hE⟩ := ext2_data h
  have h1 := edges_univ hu
  have hpt : p ≠ t := ne_of_edge hE (by simp)
  have hne : s(p, y) ≠ s(p, t) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hyt h
    · exact hpt h
  have h2 : (del G u).edgeFinset.card = 2 := by rw [hE, card_pair hne]
  exact ⟨connected_univ hu, by omega⟩

end classify

/-! ## The induction -/

lemma two_le_of_no_universal (G : SimpleGraph V) (h : ∀ u, ∃ w, w ≠ u ∧ ¬ G.Adj u w) (u : V) :
    deg G u + 2 ≤ Fintype.card V := by
  obtain ⟨w, hwu, hw⟩ := h u
  have hc : deg G u = #{y | G.Adj u y} := by rw [deg, card_filter]
  have hsub : ({y | G.Adj u y} : Finset V) ⊆ (univ.erase u).erase w := by
    intro y hy
    rw [mem_filter] at hy
    rw [mem_erase, mem_erase]
    exact ⟨fun e => hw (e ▸ hy.2), hy.2.ne', mem_univ _⟩
  have h1 := card_le_card hsub
  have h2 : #((univ.erase u).erase w) + 2 = Fintype.card V := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hwu, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ]
    have : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨w, u, hwu⟩
    omega
  omega

lemma deg_pos (G : SimpleGraph V) (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (x : V) :
    1 ≤ deg G x := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  rw [← degree_eq]
  exact hG.preconnected.degree_pos_of_nontrivial x

/-- If there is no universal vertex, then `2m ≤ n(n-2)`. -/
lemma edges_le_of_no_universal (G : SimpleGraph V) (h : ∀ u, ∃ w, w ≠ u ∧ ¬ G.Adj u w) :
    2 * G.edgeFinset.card + 2 * Fintype.card V ≤ Fintype.card V * Fintype.card V := by
  rw [← sum_deg G]
  have : ∑ x, (deg G x + 2) ≤ ∑ _x : V, Fintype.card V :=
    sum_le_sum fun x _ => two_le_of_no_universal G h x
  rw [sum_add_distrib] at this
  simp only [sum_const, card_univ, smul_eq_mul] at this
  linarith

/-- Deleting a leaf at a vertex that is not universal. -/
lemma leaf_step (G : SimpleGraph V) (hG : G.Connected) (hnu : ∀ u, ∃ w, w ≠ u ∧ ¬ G.Adj u w)
    {l : V} (hl : deg G l = 1) : (del G l).Connected ∧
      Fintype.card (({l}ᶜ : Set V) : Type) + 1 = Fintype.card V ∧
      (del G l).edgeFinset.card + 1 = G.edgeFinset.card ∧
      ∀ k, Fintype.card V = k + 2 → sombor G ≤ sombor (del G l) + (wt k 1 + (k - 1)) := by
  obtain ⟨u, hu⟩ : ∃ u, G.Adj l u := by
    by_contra hne
    push Not at hne
    have : deg G l = 0 := by
      rw [deg]
      exact sum_eq_zero fun y _ => ite_eq_right (hne y)
    omega
  refine ⟨hG.induce_compl_singleton_of_degree_eq_one (by rw [degree_eq]; exact hl), card_del l,
    edges_del hl hu, fun k hk => ?_⟩
  have h1 := sombor_del hl hu
  have h2 := two_le_of_no_universal G hnu u
  have h3 : deg G u ≤ k := by omega
  have h4 : (deg G u : ℝ) ≤ k := by exact_mod_cast h3
  have h5 := wt_mono_left h3 1
  linarith

/-- Unicyclic graphs. -/
theorem unicyclic_aux (n : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    Fintype.card V = n → G.edgeFinset.card = n → sombor G ≤ U1 n ∧ (sombor G = U1 n → IsExt1 G) := by
  induction n with
  | zero =>
    intro V _ G hG hV _
    have := hG.nonempty
    exact absurd hV Fintype.card_ne_zero
  | succ m ih =>
    intro V _ G hG hV hE
    by_cases hun : ∃ u, ∀ w, w ≠ u → G.Adj u w
    · obtain ⟨u, hu⟩ := hun
      have h1 := edges_univ hu
      obtain ⟨hval, hext⟩ := universal1 hu (by omega)
      rw [hV] at hval
      exact ⟨hval.le, fun _ => hext⟩
    · push Not at hun
      have hle := edges_le_of_no_universal G hun
      rw [hE, hV] at hle
      have hm : 3 ≤ m := by
        by_contra hlt
        have : m ≤ 2 := by omega
        interval_cases m <;> omega
      suffices h : sombor G < U1 (m + 1) from ⟨h.le, fun e => absurd e h.ne⟩
      by_cases hleaf : ∃ l, deg G l = 1
      · obtain ⟨l, hl⟩ := hleaf
        obtain ⟨hc, hcard, hedge, hstep⟩ := leaf_step G hG hun hl
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hedge2 : (del G l).edgeFinset.card = k + 1 := by omega
        have h1 := (ih _ (del G l) hc (by omega) (by convert hedge2)).1
        have h2 := hstep k hV
        have h3 := U1_step (show 2 ≤ k by omega)
        show sombor G < U1 (k + 2)
        linarith
      · push Not at hleaf
        have h2 : ∀ x, 2 ≤ deg G x := fun x => by
          have := deg_pos G hG (by omega) x
          have := hleaf x
          omega
        have hb := sombor_no_leaf G h2 0 (by omega)
        rw [hE, hV] at hb
        rw [U1_eq]
        have g1 := left_le_wt m 1
        have g2 := left_le_wt m 2
        have g3 : 2.82 ≤ wt 2 2 := Real.le_sqrt_of_sq_le (by norm_num)
        have g4 : (3 : ℝ) ≤ m := by exact_mod_cast hm
        push_cast at hb
        nlinarith

/-- Bicyclic graphs. -/
theorem bicyclic_aux (n : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    Fintype.card V = n → G.edgeFinset.card = n + 1 →
    sombor G ≤ U2 n ∧ (sombor G = U2 n → IsExt2 G) := by
  induction n with
  | zero =>
    intro V _ G hG hV _
    have := hG.nonempty
    exact absurd hV Fintype.card_ne_zero
  | succ m ih =>
    intro V _ G hG hV hE
    by_cases hun : ∃ u, ∀ w, w ≠ u → G.Adj u w
    · obtain ⟨u, hu⟩ := hun
      have h1 := edges_univ hu
      have := universal2 hu (by omega)
      rwa [hV] at this
    · push Not at hun
      have hle := edges_le_of_no_universal G hun
      rw [hE, hV] at hle
      have hm : 4 ≤ m := by
        by_contra hlt
        have : m ≤ 3 := by omega
        interval_cases m <;> omega
      suffices h : sombor G < U2 (m + 1) from ⟨h.le, fun e => absurd e h.ne⟩
      by_cases hleaf : ∃ l, deg G l = 1
      · obtain ⟨l, hl⟩ := hleaf
        obtain ⟨hc, hcard, hedge, hstep⟩ := leaf_step G hG hun hl
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hedge2 : (del G l).edgeFinset.card = k + 1 + 1 := by omega
        have h1 := (ih _ (del G l) hc (by omega) (by convert hedge2)).1
        have h2 := hstep k hV
        have h3 := U2_step (show 3 ≤ k by omega)
        show sombor G < U2 (k + 2)
        linarith
      · push Not at hleaf
        have h2 : ∀ x, 2 ≤ deg G x := fun x => by
          have := deg_pos G hG (by omega) x
          have := hleaf x
          omega
        have hb := sombor_no_leaf G h2 2 (by omega)
        rw [hE, hV] at hb
        rw [U2_eq]
        have g5 : 3.605 ≤ wt 3 2 := Real.le_sqrt_of_sq_le (by norm_num)
        push_cast at hb
        rcases Nat.lt_or_ge m 5 with h | h
        · obtain rfl : m = 4 := by omega
          have g1 : 4.12 ≤ wt 4 1 := Real.le_sqrt_of_sq_le (by norm_num)
          have g2 : 4.47 ≤ wt 4 2 := Real.le_sqrt_of_sq_le (by norm_num)
          have g3 : 5 ≤ wt 4 3 := Real.le_sqrt_of_sq_le (by norm_num)
          push_cast at hb ⊢
          linarith
        · have g1 := left_le_wt m 1
          have g2 := left_le_wt m 2
          have g3 := left_le_wt m 3
          have g4 : (5 : ℝ) ≤ m := by exact_mod_cast h
          nlinarith

/-! ## The extremal graphs on `Fin p` -/

/-- `S'_p`: the star on `p` vertices with center `0`, plus the edge `12`. -/
def starPlusEdge (p : ℕ) : SimpleGraph (Fin p) where
  Adj i j := i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1))
  symm := ⟨fun i j h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

/-- `C'_{p,4}`: `K₄` minus the edge `23`, with `p - 4` pendant edges at the degree-three vertex
`0`. -/
def pendantK4e (p : ℕ) : SimpleGraph (Fin p) where
  Adj i j := i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨ (i.val = 1 ∧ (j.val = 2 ∨ j.val = 3)) ∨
    (j.val = 1 ∧ (i.val = 2 ∨ i.val = 3)))
  symm := ⟨fun i j h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

omit [Fintype V] in
lemma move_equiv {n : ℕ} (e : V ≃ Fin n) (x : V) (j : Fin n) :
    ∃ e' : V ≃ Fin n, e' x = j ∧ ∀ y, y ≠ x → e y ≠ j → e' y = e y :=
  ⟨e.trans (Equiv.swap (e x) j), by simp, fun y hy hj => by
    simp only [Equiv.trans_apply]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hy (e.injective h)) hj⟩

lemma iso1_iff (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) :
    Nonempty (G ≃g starPlusEdge (Fintype.card V)) ↔ IsExt1 G := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm ⟨0, by omega⟩, e.symm ⟨1, by omega⟩, e.symm ⟨2, by omega⟩, ?_, ?_, ?_,
      fun v w => ?_⟩
    · exact fun h => by simpa using e.symm.injective h
    · exact fun h => by simpa using e.symm.injective h
    · exact fun h => by simpa using e.symm.injective h
    · have key : ∀ (v : V) (i : Fin (Fintype.card V)), v = e.symm i ↔ (e v).val = i.val :=
        fun v i => by
          rw [← Fin.ext_iff]
          exact ⟨fun h => by rw [h]; exact e.apply_symm_apply i,
            fun h => by rw [← h]; exact (e.symm_apply_apply v).symm⟩
      have hinj : e v = e w ↔ v = w := e.injective.eq_iff
      rw [← e.map_adj_iff, key, key, key, key, key, key]
      simp only [starPlusEdge, ne_eq]
      exact and_congr (not_congr hinj) Iff.rfl
  · rintro ⟨u, a, b, hua, hub, hab, hG⟩
    obtain ⟨e1, h1, _⟩ := move_equiv (Fintype.equivFin V) u ⟨0, by omega⟩
    obtain ⟨e2, h2, k2⟩ := move_equiv e1 a ⟨1, by omega⟩
    obtain ⟨e3, h3, k3⟩ := move_equiv e2 b ⟨2, by omega⟩
    have u2 : e2 u = ⟨0, by omega⟩ := by rw [k2 u hua (by rw [h1]; simp), h1]
    have u3 : e3 u = ⟨0, by omega⟩ := by rw [k3 u hub (by rw [u2]; simp), u2]
    have a3 : e3 a = ⟨1, by omega⟩ := by rw [k3 a hab (by rw [h2]; simp), h2]
    have key : ∀ (v x : V) (i : Fin (Fintype.card V)), e3 x = i → (v = x ↔ (e3 v).val = i.val) :=
      fun v x i hx => by
        rw [← Fin.ext_iff, ← hx]
        exact e3.injective.eq_iff.symm
    refine ⟨⟨e3, fun {v w} => ?_⟩⟩
    rw [hG, key v u _ u3, key w u _ u3, key v a _ a3, key w a _ a3, key v b _ h3, key w b _ h3]
    simp only [starPlusEdge, ne_eq, EmbeddingLike.apply_eq_iff_eq]

lemma iso2_iff (G : SimpleGraph V) (hn : 4 ≤ Fintype.card V) :
    Nonempty (G ≃g pendantK4e (Fintype.card V)) ↔ IsExt2 G := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm ⟨0, by omega⟩, e.symm ⟨1, by omega⟩, e.symm ⟨2, by omega⟩, e.symm ⟨3, by omega⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, fun v w => ?_⟩
    iterate 6 exact fun h => by simpa using e.symm.injective h
    · have key : ∀ (v : V) (i : Fin (Fintype.card V)), v = e.symm i ↔ (e v).val = i.val :=
        fun v i => by
          rw [← Fin.ext_iff]
          exact ⟨fun h => by rw [h]; exact e.apply_symm_apply i,
            fun h => by rw [← h]; exact (e.symm_apply_apply v).symm⟩
      have hinj : e v = e w ↔ v = w := e.injective.eq_iff
      rw [← e.map_adj_iff]
      simp only [key]
      simp only [pendantK4e, ne_eq]
      exact and_congr (not_congr hinj) Iff.rfl
  · rintro ⟨u, p, y, t, hup, huy, hut, hpy, hpt, hyt, hG⟩
    obtain ⟨e1, h1, _⟩ := move_equiv (Fintype.equivFin V) u ⟨0, by omega⟩
    obtain ⟨e2, h2, k2⟩ := move_equiv e1 p ⟨1, by omega⟩
    obtain ⟨e3, h3, k3⟩ := move_equiv e2 y ⟨2, by omega⟩
    obtain ⟨e4, h4, k4⟩ := move_equiv e3 t ⟨3, by omega⟩
    have u2 : e2 u = ⟨0, by omega⟩ := by rw [k2 u hup (by rw [h1]; simp), h1]
    have u3 : e3 u = ⟨0, by omega⟩ := by rw [k3 u huy (by rw [u2]; simp), u2]
    have u4 : e4 u = ⟨0, by omega⟩ := by rw [k4 u hut (by rw [u3]; simp), u3]
    have p3 : e3 p = ⟨1, by omega⟩ := by rw [k3 p hpy (by rw [h2]; simp), h2]
    have p4 : e4 p = ⟨1, by omega⟩ := by rw [k4 p hpt (by rw [p3]; simp), p3]
    have y4 : e4 y = ⟨2, by omega⟩ := by rw [k4 y hyt (by rw [h3]; simp), h3]
    have key : ∀ (v x : V) (i : Fin (Fintype.card V)), e4 x = i → (v = x ↔ (e4 v).val = i.val) :=
      fun v x i hx => by
        rw [← Fin.ext_iff, ← hx]
        exact e4.injective.eq_iff.symm
    refine ⟨⟨e4, fun {v w} => ?_⟩⟩
    rw [hG, key v u _ u4, key w u _ u4, key v p _ p4, key w p _ p4, key v y _ y4, key w y _ y4,
      key v t _ h4, key w t _ h4]
    simp only [pendantK4e, ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-! ## The theorems -/

/-- **Theorem 4 of Das (2024), which answers Problem 1.**  A unicyclic graph (connected, as many
edges as vertices) of order `p > 4` has `SO(G) ≤ U1 p`, with equality iff `G ≅ S'_p`. -/
theorem das_theorem_4 (G : SimpleGraph V) (hG : G.Connected)
    (hE : G.edgeFinset.card = Fintype.card V) (hp : 4 < Fintype.card V) :
    sombor G ≤ U1 (Fintype.card V) ∧
      (sombor G = U1 (Fintype.card V) ↔ Nonempty (G ≃g starPlusEdge (Fintype.card V))) := by
  obtain ⟨h1, h2⟩ := unicyclic_aux _ V G hG rfl hE
  rw [iso1_iff G (by omega)]
  exact ⟨h1, h2, sombor_of_ext1⟩

/-- **Theorem 5 of Das (2024), which answers Problem 2.**  A bicyclic graph (connected, one edge
more than vertices) of order `p > 4` has `SO(G) ≤ U2 p`, with equality iff `G ≅ C'_{p,4}`. -/
theorem das_theorem_5 (G : SimpleGraph V) (hG : G.Connected)
    (hE : G.edgeFinset.card = Fintype.card V + 1) (hp : 4 < Fintype.card V) :
    sombor G ≤ U2 (Fintype.card V) ∧
      (sombor G = U2 (Fintype.card V) ↔ Nonempty (G ≃g pendantK4e (Fintype.card V))) := by
  obtain ⟨h1, h2⟩ := bicyclic_aux _ V G hG rfl hE
  rw [iso2_iff G (by omega)]
  exact ⟨h1, h2, sombor_of_ext2⟩

/-! ## The bounds are attained, and the hypotheses are satisfiable -/

/-- On every vertex set of size `p ≥ 3` there is a unicyclic graph, isomorphic to `S'_p`, with
`SO = U1 p`. -/
theorem unicyclic_attained (V : Type) [Fintype V] (hp : 3 ≤ Fintype.card V) :
    ∃ G : SimpleGraph V, G.Connected ∧ G.edgeFinset.card = Fintype.card V ∧
      Nonempty (G ≃g starPlusEdge (Fintype.card V)) ∧ sombor G = U1 (Fintype.card V) := by
  have hiso : Nonempty ((starPlusEdge (Fintype.card V)).comap (Fintype.equivFin V) ≃g
      starPlusEdge (Fintype.card V)) := ⟨SimpleGraph.Iso.comap (Fintype.equivFin V) _⟩
  have hext := (iso1_iff _ hp).mp hiso
  exact ⟨_, (ext1_unicyclic hext).1, (ext1_unicyclic hext).2, hiso, sombor_of_ext1 hext⟩

/-- On every vertex set of size `p ≥ 4` there is a bicyclic graph, isomorphic to `C'_{p,4}`, with
`SO = U2 p`. -/
theorem bicyclic_attained (V : Type) [Fintype V] (hp : 4 ≤ Fintype.card V) :
    ∃ G : SimpleGraph V, G.Connected ∧ G.edgeFinset.card = Fintype.card V + 1 ∧
      Nonempty (G ≃g pendantK4e (Fintype.card V)) ∧ sombor G = U2 (Fintype.card V) := by
  have hiso : Nonempty ((pendantK4e (Fintype.card V)).comap (Fintype.equivFin V) ≃g
      pendantK4e (Fintype.card V)) := ⟨SimpleGraph.Iso.comap (Fintype.equivFin V) _⟩
  have hext := (iso2_iff _ hp).mp hiso
  exact ⟨_, (ext2_bicyclic hext).1, (ext2_bicyclic hext).2, hiso, sombor_of_ext2 hext⟩

end

end SomborCyclic
