import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# MATH-10212: Graceful Tree Conjecture — Structural & Cyclic Decomposition Reduction

This file formalizes the Graceful Tree Conjecture (Rosa 1967; Ringel–Kotzig conjecture)
and establishes a self-contained suite of structural and reduction theorems:

1. **Core Definitions & Symmetry (`IsGracefulLabeling`, `IsAlphaLabeling`, `IsGracefulLabeling.compl`)**:
   A graceful labeling of a simple graph `G` on `Fin n` is a bijection `f : Fin n ≃ Fin n`
   such that every weight `w ∈ {1, ..., n - 1}` is realized by a unique edge of `G`.
   We prove that edge weights are injective on `G.edgeSet` and preserved under the
   complementary labeling `v ↦ (n - 1) - f(v)`.
2. **All Stars `K_{1, m}` are Graceful (`starGraph_isGraceful`)**.
3. **All Paths `P_n` are Graceful (`pathGraph_isGraceful`)** via the alternating zig-zag
   bijection `0, n - 1, 1, n - 2, ...`.
4. **Rosa's Caterpillar Theorem (`caterpillarGraph_isAlphaLabeling`, `caterpillarGraph_isGraceful`)**:
   Every caterpillar tree (encoded canonically as a bipartite monotonic staircase over
   `dirs : List Bool`) admits a graceful `α`-labeling with explicit threshold `λ = a - 1`.
5. **Rosa's Cyclic Decomposition Theorem (`graceful_cyclic_decomp`)**:
   Every graceful labeling of a graph `G` on `m + 1` vertices induces a cyclic
   edge-decomposition of the complete graph `K_{2m + 1}` (on `ZMod (2 * m + 1)`) into
   `2m + 1` edge-disjoint isomorphic copies of `G` — formally proving that the Graceful
   Tree Conjecture implies Ringel's Conjecture.
-/

namespace MATH10212

open SimpleGraph

/-! ## 1. Graceful Labelings, α-Labelings, and Complementary Symmetry -/

/-- Induced edge weight `|f(u) - f(v)|` on unordered pairs `Sym2 (Fin n)`. -/
def edgeWeight {n : ℕ} (f : Fin n ≃ Fin n) (e : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨fun u v => Int.natAbs (((f u).val : ℤ) - ((f v).val : ℤ)),
    fun u v => by dsimp only; omega⟩ e

@[simp]
lemma edgeWeight_mk {n : ℕ} (f : Fin n ≃ Fin n) (u v : Fin n) :
    edgeWeight f s(u, v) = Int.natAbs (((f u).val : ℤ) - ((f v).val : ℤ)) :=
  rfl

lemma edgeWeight_bounds_of_mem {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin n ≃ Fin n)
    {e : Sym2 (Fin n)} (he : e ∈ G.edgeSet) :
    1 ≤ edgeWeight f e ∧ edgeWeight f e < n := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj he
    have hfuv : f u ≠ f v := fun h => huv (f.injective h)
    have hval : (f u).val ≠ (f v).val := fun h => hfuv (Fin.ext h)
    have hu := (f u).isLt
    have hv := (f v).isLt
    simp only [edgeWeight_mk]
    omega

/-- A graceful labeling of `G` on `Fin n` is a bijection `f : Fin n ≃ Fin n` such that
every weight `w ∈ {1, ..., n - 1}` is attained by a unique edge of `G`. -/
def IsGracefulLabeling {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n ≃ Fin n) : Prop :=
  ∀ w : ℕ, 1 ≤ w → w < n → ∃! e : Sym2 (Fin n), e ∈ G.edgeSet ∧ edgeWeight f e = w

/-- A graph `G` on `Fin n` is graceful if it admits a graceful labeling. -/
def IsGraceful {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n ≃ Fin n, IsGracefulLabeling G f

/-- An `α`-labeling (Rosa 1967) is a graceful labeling admitting a threshold `lam` such that
every edge connects a vertex with label `≤ lam` to a vertex with label `> lam`. -/
def IsAlphaLabeling {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n ≃ Fin n) (lam : ℕ) : Prop :=
  IsGracefulLabeling G f ∧
  ∀ u v : Fin n, G.Adj u v →
    ((f u).val ≤ lam ∧ lam < (f v).val) ∨ ((f v).val ≤ lam ∧ lam < (f u).val)

lemma IsAlphaLabeling.isGraceful {n : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n ≃ Fin n}
    {lam : ℕ} (h : IsAlphaLabeling G f lam) : IsGraceful G :=
  ⟨f, h.1⟩

/-- In a graceful labeling, distinct edges of `G` have distinct weights. -/
lemma IsGracefulLabeling.edgeWeight_injOn {n : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n ≃ Fin n}
    (hf : IsGracefulLabeling G f) {e₁ e₂ : Sym2 (Fin n)}
    (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet)
    (hw : edgeWeight f e₁ = edgeWeight f e₂) : e₁ = e₂ := by
  have ⟨h1, h2⟩ := edgeWeight_bounds_of_mem f he₁
  obtain ⟨e, ⟨_, _⟩, huniq⟩ := hf (edgeWeight f e₁) h1 h2
  exact (huniq e₁ ⟨he₁, rfl⟩).trans (huniq e₂ ⟨he₂, hw.symm⟩).symm

/-- Complementary permutation `i ↦ (n - 1) - i` on `Fin n`. -/
def revPerm (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

lemma edgeWeight_revPerm {n : ℕ} (f : Fin n ≃ Fin n) (e : Sym2 (Fin n)) :
    edgeWeight (f.trans (revPerm n)) e = edgeWeight f e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hu := (f u).isLt
    have hv := (f v).isLt
    simp only [edgeWeight_mk, Equiv.trans_apply, revPerm, Equiv.coe_fn_mk]
    omega

/-- **Theorem 1 (Complementary Labeling Symmetry):**
If `f` is a graceful labeling of `G`, then `v ↦ (n - 1) - f(v)` is also graceful. -/
theorem IsGracefulLabeling.compl {n : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n ≃ Fin n}
    (hf : IsGracefulLabeling G f) : IsGracefulLabeling G (f.trans (revPerm n)) := by
  intro w hw1 hw2
  simpa only [edgeWeight_revPerm] using hf w hw1 hw2

/-! ## 2. All Stars `K_{1, m}` are Graceful -/

/-- The star graph `K_{1, m}` on `Fin (m + 1)` with hub `0`. -/
def starGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- **Theorem 2 (Stars are Graceful):**
Every star `K_{1, m}` is graceful via the identity labeling (and is an `α`-labeling with `λ = 0`). -/
theorem starGraph_isAlphaLabeling (m : ℕ) :
    IsAlphaLabeling (starGraph m) (Equiv.refl (Fin (m + 1))) 0 := by
  refine ⟨?_, ?_⟩
  · intro w hw1 hw2
    refine ⟨s(⟨0, by omega⟩, ⟨w, hw2⟩), ⟨?_, ?_⟩, ?_⟩
    · rw [SimpleGraph.mem_edgeSet]; left; exact ⟨rfl, by show w ≠ 0; omega⟩
    · simp only [edgeWeight_mk, Equiv.refl_apply]; omega
    · rintro e ⟨he, hwe⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        simp only [edgeWeight_mk, Equiv.refl_apply] at hwe
        rcases he with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
        · have hv : v = ⟨w, hw2⟩ := Fin.ext (by show v.val = w; omega)
          have hu : u = ⟨0, by omega⟩ := Fin.ext hu0
          rw [hu, hv]
        · have hu : u = ⟨w, hw2⟩ := Fin.ext (by show u.val = w; omega)
          have hv : v = ⟨0, by omega⟩ := Fin.ext hv0
          rw [hu, hv, Sym2.eq_swap]
  · intro u v huv
    rcases huv with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
    · left; simp only [Equiv.refl_apply]; omega
    · right; simp only [Equiv.refl_apply]; omega

theorem starGraph_isGraceful (m : ℕ) : IsGraceful (starGraph m) :=
  (starGraph_isAlphaLabeling m).isGraceful

/-! ## 3. All Paths `P_n` are Graceful -/

/-- The path graph `P_n` on `Fin n` with edges `{i, i + 1}`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Alternating zig-zag permutation `0, n - 1, 1, n - 2, ...` on `Fin n`. -/
def pathLabel (n : ℕ) : Fin n ≃ Fin n where
  toFun i :=
    if h : i.val % 2 = 0 then ⟨i.val / 2, by omega⟩
    else ⟨n - 1 - i.val / 2, by omega⟩
  invFun j :=
    if h : 2 * j.val < n then ⟨2 * j.val, by omega⟩
    else ⟨2 * (n - 1 - j.val) + 1, by omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h1 : i.val % 2 = 0
    · simp only [h1, ↓reduceDIte]; rw [dif_pos (by omega)]; dsimp only; omega
    · simp only [h1, ↓reduceDIte]; rw [dif_neg (by omega)]; dsimp only; omega
  right_inv j := by
    ext
    dsimp only
    by_cases h1 : 2 * j.val < n
    · simp only [h1, ↓reduceDIte]; rw [dif_pos (by omega)]; dsimp only; omega
    · simp only [h1, ↓reduceDIte]; rw [dif_neg (by omega)]; dsimp only; omega

lemma pathLabel_adj_weight {n : ℕ} {u v : Fin n} (huv : u.val + 1 = v.val) :
    edgeWeight (pathLabel n) s(u, v) = n - 1 - u.val := by
  have hv := v.isLt
  simp only [edgeWeight_mk, pathLabel, Equiv.coe_fn_mk]
  split_ifs <;> simp only [Fin.val_mk] at * <;> omega

/-- **Theorem 3 (Paths are Graceful):**
Every path `P_n` (`n ≥ 1`) admits a graceful labeling via the alternating zig-zag bijection. -/
theorem pathGraph_isGraceful (n : ℕ) : IsGraceful (pathGraph n) := by
  refine ⟨pathLabel n, ?_⟩
  intro w hw1 hw2
  refine ⟨s(⟨n - 1 - w, by omega⟩, ⟨n - w, by omega⟩), ⟨?_, ?_⟩, ?_⟩
  · rw [SimpleGraph.mem_edgeSet]; left; dsimp; omega
  · have h := pathLabel_adj_weight (u := (⟨n - 1 - w, by omega⟩ : Fin n))
      (v := (⟨n - w, by omega⟩ : Fin n)) (by dsimp; omega)
    rw [h]; dsimp only; omega
  · rintro e ⟨he, hwe⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with huv | hvu
      · have hwt : edgeWeight (pathLabel n) s(u, v) = n - 1 - u.val :=
          pathLabel_adj_weight huv
        have hu_eq : u = ⟨n - 1 - w, by omega⟩ := Fin.ext (by show u.val = n - 1 - w; omega)
        have hv_eq : v = ⟨n - w, by omega⟩ := Fin.ext (by show v.val = n - w; omega)
        exact congrArg₂ (fun a b => s(a, b)) hu_eq hv_eq
      · have hwt : edgeWeight (pathLabel n) s(v, u) = n - 1 - v.val :=
          pathLabel_adj_weight hvu
        rw [Sym2.eq_swap] at hwe
        have hv_eq : v = ⟨n - 1 - w, by omega⟩ := Fin.ext (by show v.val = n - 1 - w; omega)
        have hu_eq : u = ⟨n - w, by omega⟩ := Fin.ext (by show u.val = n - w; omega)
        rw [Sym2.eq_swap]
        exact congrArg₂ (fun a b => s(a, b)) hv_eq hu_eq

/-! ## 4. Rosa's Caterpillar Theorem (Every Caterpillar Admits an α-Labeling) -/

/-- Auxiliary count identity: every `Bool` in a list is either `false` or `true`. -/
lemma list_count_false_add_true (l : List Bool) :
    l.count false + l.count true = l.length := by
  induction l with
  | nil => simp
  | cons b tl ih =>
    cases b <;> simp [List.count_cons, ih] <;> omega

lemma list_count_take_le (l : List Bool) (b : Bool) (t : ℕ) :
    (l.take t).count b ≤ l.count b := by
  have h : l = l.take t ++ l.drop t := (List.take_append_drop t l).symm
  conv_rhs => rw [h]
  rw [List.count_append]
  omega

/-- Size of bipartition part `A` for the caterpillar encoded by `dirs : List Bool`. -/
def catPartA (dirs : List Bool) : ℕ := dirs.count false + 1

/-- Size of bipartition part `B` for the caterpillar encoded by `dirs : List Bool`. -/
def catPartB (dirs : List Bool) : ℕ := dirs.count true + 1

lemma catPartA_add_B (dirs : List Bool) :
    catPartA dirs + catPartB dirs = dirs.length + 2 := by
  have h := list_count_false_add_true dirs
  unfold catPartA catPartB
  omega

/-- `A`-coordinate of the `t`-th edge of the monotonic staircase (`0 ≤ t ≤ dirs.length`). -/
def stairX (dirs : List Bool) (t : ℕ) : ℕ := (dirs.take t).count false

/-- `B`-coordinate of the `t`-th edge of the monotonic staircase (`0 ≤ t ≤ dirs.length`). -/
def stairY (dirs : List Bool) (t : ℕ) : ℕ := (dirs.take t).count true

lemma stairX_add_stairY (dirs : List Bool) {t : ℕ} (ht : t ≤ dirs.length) :
    stairX dirs t + stairY dirs t = t := by
  unfold stairX stairY
  rw [list_count_false_add_true, List.length_take, Nat.min_eq_left ht]

lemma stairX_lt (dirs : List Bool) (t : ℕ) : stairX dirs t < catPartA dirs := by
  unfold stairX catPartA
  have := list_count_take_le dirs false t
  omega

lemma stairY_lt (dirs : List Bool) (t : ℕ) : stairY dirs t < catPartB dirs := by
  unfold stairY catPartB
  have := list_count_take_le dirs true t
  omega

/-- The caterpillar tree on `dirs.length + 2` vertices with bipartition `A = {0..a-1}`,
`B = {a..a+b-1}`, and monotonic staircase edges `{stairX dirs t, a + stairY dirs t}`
for `0 ≤ t ≤ dirs.length`. Every caterpillar tree arises in this way. -/
def caterpillarGraph (dirs : List Bool) : SimpleGraph (Fin (dirs.length + 2)) where
  Adj u v :=
    ∃ t : ℕ, t ≤ dirs.length ∧
      ((u.val = stairX dirs t ∧ v.val = catPartA dirs + stairY dirs t) ∨
       (v.val = stairX dirs t ∧ u.val = catPartA dirs + stairY dirs t))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨t, ht, h1 | h2⟩
    · exact ⟨t, ht, Or.inr h1⟩
    · exact ⟨t, ht, Or.inl h2⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨t, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have := stairX_lt dirs t; omega
    · have := stairX_lt dirs t; omega⟩

/-- Rosa's canonical involutive `α`-labeling of a caterpillar: reverses part `A`
(`x ↦ a - 1 - x`) and fixes part `B` (`a + y ↦ a + y`). -/
def caterpillarLabel (dirs : List Bool) :
    Fin (dirs.length + 2) ≃ Fin (dirs.length + 2) where
  toFun u :=
    if h : u.val < catPartA dirs then ⟨catPartA dirs - 1 - u.val, by
      have := catPartA_add_B dirs; unfold catPartB at this; omega⟩
    else u
  invFun u :=
    if h : u.val < catPartA dirs then ⟨catPartA dirs - 1 - u.val, by
      have := catPartA_add_B dirs; unfold catPartB at this; omega⟩
    else u
  left_inv u := by
    ext; dsimp only; split_ifs <;> simp only [Fin.val_mk] at * <;> omega
  right_inv u := by
    ext; dsimp only; split_ifs <;> simp only [Fin.val_mk] at * <;> omega

lemma caterpillarLabel_edge_weight (dirs : List Bool) {t : ℕ} (ht : t ≤ dirs.length)
    {u v : Fin (dirs.length + 2)}
    (hu : u.val = stairX dirs t) (hv : v.val = catPartA dirs + stairY dirs t) :
    edgeWeight (caterpillarLabel dirs) s(u, v) = t + 1 := by
  have hx := stairX_lt dirs t
  have hsum := stairX_add_stairY dirs ht
  simp only [edgeWeight_mk, caterpillarLabel, Equiv.coe_fn_mk]
  have h1 : u.val < catPartA dirs := by omega
  have h2 : ¬ (v.val < catPartA dirs) := by omega
  rw [dif_pos h1, dif_neg h2]
  dsimp only
  omega

/-- **Theorem 4 (Rosa 1967 — Caterpillar α-Labeling Theorem):**
Every caterpillar tree admits a graceful `α`-labeling with threshold `λ = catPartA dirs - 1`. -/
theorem caterpillarGraph_isAlphaLabeling (dirs : List Bool) :
    IsAlphaLabeling (caterpillarGraph dirs) (caterpillarLabel dirs) (catPartA dirs - 1) := by
  refine ⟨?_, ?_⟩
  · intro w hw1 hw2
    have ht : w - 1 ≤ dirs.length := by omega
    have hAB := catPartA_add_B dirs
    have hx := stairX_lt dirs (w - 1)
    have hy := stairY_lt dirs (w - 1)
    let u₀ : Fin (dirs.length + 2) := ⟨stairX dirs (w - 1), by unfold catPartB at hAB; omega⟩
    let v₀ : Fin (dirs.length + 2) := ⟨catPartA dirs + stairY dirs (w - 1), by omega⟩
    refine ⟨s(u₀, v₀), ⟨⟨w - 1, ht, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩, ?_⟩
    · have hwt := caterpillarLabel_edge_weight dirs ht (u := u₀) (v := v₀) rfl rfl
      omega
    · rintro e ⟨he, hwe⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases he with ⟨t, ht', ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
        · have hwt := caterpillarLabel_edge_weight dirs ht' hu hv
          have ht_eq : t = w - 1 := by omega
          subst ht_eq
          have hu_eq : u = u₀ := Fin.ext hu
          have hv_eq : v = v₀ := Fin.ext hv
          rw [hu_eq, hv_eq]
        · rw [Sym2.eq_swap] at hwe
          have hwt := caterpillarLabel_edge_weight dirs ht' hv hu
          have ht_eq : t = w - 1 := by omega
          subst ht_eq
          have hv_eq : v = u₀ := Fin.ext hv
          have hu_eq : u = v₀ := Fin.ext hu
          rw [hu_eq, hv_eq, Sym2.eq_swap]
  · intro u v huv
    rcases huv with ⟨t, _, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · have hx := stairX_lt dirs t
      have ha : 1 ≤ catPartA dirs := by unfold catPartA; omega
      left
      simp only [caterpillarLabel, Equiv.coe_fn_mk]
      rw [dif_pos (by omega), dif_neg (by omega)]
      dsimp only; omega
    · have hx := stairX_lt dirs t
      have ha : 1 ≤ catPartA dirs := by unfold catPartA; omega
      right
      simp only [caterpillarLabel, Equiv.coe_fn_mk]
      rw [dif_pos (by omega), dif_neg (by omega)]
      dsimp only; omega

theorem caterpillarGraph_isGraceful (dirs : List Bool) : IsGraceful (caterpillarGraph dirs) :=
  (caterpillarGraph_isAlphaLabeling dirs).isGraceful

/-! ## 5. Rosa's Cyclic Decomposition Theorem (`Graceful ⇒ Cyclic K_{2m+1} Decomposition`) -/

/-- Shifted vertex embedding `v ↦ s + f(v)` of `Fin (m + 1)` into `ZMod (2 * m + 1)`. -/
def shiftEmbed {m : ℕ} (f : Fin (m + 1) ≃ Fin (m + 1)) (s : ZMod (2 * m + 1))
    (v : Fin (m + 1)) : ZMod (2 * m + 1) :=
  s + ((f v).val : ZMod (2 * m + 1))

lemma shiftEmbed_injective {m : ℕ} (f : Fin (m + 1) ≃ Fin (m + 1)) (s : ZMod (2 * m + 1)) :
    Function.Injective (shiftEmbed f s) := by
  intro u v huv
  have hcast : ((f u).val : ZMod (2 * m + 1)) = ((f v).val : ZMod (2 * m + 1)) :=
    add_left_cancel huv
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by have := (f u).isLt; omega),
      ZMod.val_natCast_of_lt (by have := (f v).isLt; omega)] at hval
  exact f.injective (Fin.ext hval)

lemma zmod_natCast_eq_iff {m w₁ w₂ : ℕ} (hw₁ : w₁ ≤ m) (hw₂ : w₂ ≤ m) :
    (w₁ : ZMod (2 * m + 1)) = (w₂ : ZMod (2 * m + 1)) ↔ w₁ = w₂ := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact hv
  · intro h; rw [h]

lemma zmod_natCast_ne_neg {m w₁ w₂ : ℕ} (h1 : 1 ≤ w₁) (hw₁ : w₁ ≤ m)
    (h2 : 1 ≤ w₂) (hw₂ : w₂ ≤ m) :
    (w₁ : ZMod (2 * m + 1)) ≠ -((w₂ : ZMod (2 * m + 1))) := by
  intro h
  have hsum : ((w₁ + w₂ : ℕ) : ZMod (2 * m + 1)) = 0 := by
    push_cast
    rw [h, neg_add_cancel]
  have hv := congrArg ZMod.val hsum
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

lemma zmod_distinct_diff {m : ℕ} {x y : ZMod (2 * m + 1)} (hxy : x ≠ y) :
    ∃ w : ℕ, 1 ≤ w ∧ w ≤ m ∧
      (y - x = (w : ZMod (2 * m + 1)) ∨ x - y = (w : ZMod (2 * m + 1))) := by
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hd_pos : 0 < (y - x).val := Nat.pos_of_ne_zero (fun h => hne ((ZMod.val_eq_zero _).mp h))
  have hd_lt : (y - x).val < 2 * m + 1 := ZMod.val_lt (y - x)
  by_cases hle : (y - x).val ≤ m
  · refine ⟨(y - x).val, by omega, hle, Or.inl ?_⟩
    exact (ZMod.natCast_zmod_val (y - x)).symm
  · refine ⟨2 * m + 1 - (y - x).val, by omega, by omega, Or.inr ?_⟩
    have hadd : ((2 * m + 1 - (y - x).val : ℕ) : ZMod (2 * m + 1)) + (y - x) = 0 := by
      have : ((2 * m + 1 - (y - x).val : ℕ) : ZMod (2 * m + 1)) +
          (((y - x).val : ℕ) : ZMod (2 * m + 1)) =
          ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self] at this
      exact this
    have hxy_neg : x - y = -(y - x) := by ring
    rw [hxy_neg]
    exact (eq_neg_of_add_eq_zero_left hadd).symm

private lemma sym2_map_mk {α β : Type*} (g : α → β) (a b : α) :
    Sym2.map g s(a, b) = s(g a, g b) :=
  rfl

/-- **Theorem 5 (Rosa 1967 — Cyclic Decomposition Theorem):**
If `G` on `Fin (m + 1)` admits a graceful labeling `f`, then the `2m + 1` cyclic translates
`shiftEmbed f s` (`s ∈ ZMod (2 * m + 1)`) partition all edges of the complete graph
`K_{2m + 1}`: every non-diagonal pair `e : Sym2 (ZMod (2 * m + 1))` is realized by a
unique shift `s` and a unique edge `e₀ ∈ G.edgeSet`. -/
theorem graceful_cyclic_decomp {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    {f : Fin (m + 1) ≃ Fin (m + 1)} (hf : IsGracefulLabeling G f)
    (e : Sym2 (ZMod (2 * m + 1))) (he : ¬ e.IsDiag) :
    ∃! p : ZMod (2 * m + 1) × Sym2 (Fin (m + 1)),
      p.2 ∈ G.edgeSet ∧ Sym2.map (shiftEmbed f p.1) p.2 = e := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by rintro rfl; exact he (by simp)
    -- Extract the unique circular distance `w ∈ [1, m]` and oriented pair `(a, b)`
    obtain ⟨w, hw1, hwm, hdiff⟩ := zmod_distinct_diff hxy
    -- Obtain the unique edge `e₀ ∈ G.edgeSet` of weight `w`
    obtain ⟨e₀, ⟨he₀_mem, he₀_wt⟩, he₀_uniq⟩ := hf w hw1 (by omega)
    induction e₀ using Sym2.ind with
    | _ u₀ v₀ =>
      simp only [edgeWeight_mk] at he₀_wt
      -- Orient `(u₀, v₀)` as `(lo, hi)` with `(f hi).val = (f lo).val + w`
      have horient : ∃ lo hi : Fin (m + 1),
          s(lo, hi) = s(u₀, v₀) ∧ (f hi).val = (f lo).val + w := by
        by_cases hlt : (f u₀).val ≤ (f v₀).val
        · exact ⟨u₀, v₀, rfl, by omega⟩
        · exact ⟨v₀, u₀, Sym2.eq_swap, by omega⟩
      rcases horient with ⟨lo, hi, hsym, hfh⟩
      have hcast_diff :
          ((f hi).val : ZMod (2 * m + 1)) - ((f lo).val : ZMod (2 * m + 1)) =
          (w : ZMod (2 * m + 1)) := by
        rw [hfh, Nat.cast_add]; ring
      -- Choose shift `s₀` matching the orientation of `(x, y)`
      have hexist : ∃ s₀ : ZMod (2 * m + 1),
          Sym2.map (shiftEmbed f s₀) s(u₀, v₀) = s(x, y) := by
        rcases hdiff with hyx | hxy'
        · refine ⟨x - ((f lo).val : ZMod (2 * m + 1)), ?_⟩
          rw [← hsym, sym2_map_mk]
          have h1 : shiftEmbed f (x - ((f lo).val : ZMod (2 * m + 1))) lo = x := by
            unfold shiftEmbed; ring
          have h2 : shiftEmbed f (x - ((f lo).val : ZMod (2 * m + 1))) hi = y := by
            unfold shiftEmbed
            have : x - ((f lo).val : ZMod (2 * m + 1)) + ((f hi).val : ZMod (2 * m + 1)) =
                x + (((f hi).val : ZMod (2 * m + 1)) - ((f lo).val : ZMod (2 * m + 1))) := by ring
            rw [this, hcast_diff, ← hyx]; ring
          rw [h1, h2]
        · refine ⟨y - ((f lo).val : ZMod (2 * m + 1)), ?_⟩
          rw [← hsym, sym2_map_mk]
          have h1 : shiftEmbed f (y - ((f lo).val : ZMod (2 * m + 1))) lo = y := by
            unfold shiftEmbed; ring
          have h2 : shiftEmbed f (y - ((f lo).val : ZMod (2 * m + 1))) hi = x := by
            unfold shiftEmbed
            have : y - ((f lo).val : ZMod (2 * m + 1)) + ((f hi).val : ZMod (2 * m + 1)) =
                y + (((f hi).val : ZMod (2 * m + 1)) - ((f lo).val : ZMod (2 * m + 1))) := by ring
            rw [this, hcast_diff, ← hxy']; ring
          rw [h1, h2, Sym2.eq_swap]
      rcases hexist with ⟨s₀, hs₀⟩
      refine ⟨(s₀, s(u₀, v₀)), ⟨he₀_mem, hs₀⟩, ?_⟩
      -- Uniqueness: any `(s', e')` mapping to `s(x, y)` must equal `(s₀, s(u₀, v₀))`
      rintro ⟨s', e'⟩ ⟨he'_mem, hmap'⟩
      induction e' using Sym2.ind with
      | _ u' v' =>
        rw [sym2_map_mk] at hmap'
        have ⟨hw'_1, hw'_lt⟩ := edgeWeight_bounds_of_mem f he'_mem
        set w' := edgeWeight f s(u', v') with hw'_def
        have horient' : ∃ lo' hi' : Fin (m + 1),
            s(lo', hi') = s(u', v') ∧ (f hi').val = (f lo').val + w' := by
          simp only [edgeWeight_mk] at hw'_def
          by_cases hlt : (f u').val ≤ (f v').val
          · exact ⟨u', v', rfl, by omega⟩
          · exact ⟨v', u', Sym2.eq_swap, by omega⟩
        rcases horient' with ⟨lo', hi', hsym', hfh'⟩
        have hmap'' : s(shiftEmbed f s' lo', shiftEmbed f s' hi') = s(x, y) := by
          rw [← sym2_map_mk, hsym', sym2_map_mk]; exact hmap'
        have hdiff' : shiftEmbed f s' hi' - shiftEmbed f s' lo' = (w' : ZMod (2 * m + 1)) := by
          unfold shiftEmbed
          rw [hfh', Nat.cast_add]; ring
        -- Compare `(shiftEmbed f s' lo', shiftEmbed f s' hi')` with `(x, y)` or `(y, x)`
        rw [Sym2.eq_iff] at hmap''
        -- First show `w' = w`
        have hw'_eq_w : w' = w := by
          rcases hmap'' with ⟨hlo_x, hhi_y⟩ | ⟨hlo_y, hhi_x⟩
          · have hwyx : y - x = (w' : ZMod (2 * m + 1)) := by rw [← hhi_y, ← hlo_x]; exact hdiff'
            rcases hdiff with hyx | hxy'
            · exact (zmod_natCast_eq_iff (by omega) hwm).mp (hwyx.symm.trans hyx)
            · exfalso
              have : (w' : ZMod (2 * m + 1)) = -(w : ZMod (2 * m + 1)) := by
                rw [← hwyx, ← hxy']; ring
              exact zmod_natCast_ne_neg hw'_1 (by omega) hw1 hwm this
          · have hwxy : x - y = (w' : ZMod (2 * m + 1)) := by rw [← hhi_x, ← hlo_y]; exact hdiff'
            rcases hdiff with hyx | hxy'
            · exfalso
              have : (w' : ZMod (2 * m + 1)) = -(w : ZMod (2 * m + 1)) := by
                rw [← hwxy, ← hyx]; ring
              exact zmod_natCast_ne_neg hw'_1 (by omega) hw1 hwm this
            · exact (zmod_natCast_eq_iff (by omega) hwm).mp (hwxy.symm.trans hxy')
        -- Therefore `s(u', v') = s(u₀, v₀)` by gracefulness
        have he'_eq : s(u', v') = s(u₀, v₀) := he₀_uniq s(u', v') ⟨he'_mem, hw'_eq_w⟩
        -- Since `(lo', hi')` and `(lo, hi)` both orient the same edge with `f hi > f lo`, `lo' = lo`
        have hlo_eq : lo' = lo := by
          have hpair : s(lo', hi') = s(lo, hi) := hsym'.trans (he'_eq.trans hsym.symm)
          rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact h1
          · exfalso
            have hlt1 : (f lo').val < (f hi').val := by omega
            have hlt2 : (f lo).val < (f hi).val := by omega
            rw [h1, h2] at hlt1
            omega
        -- Finally show `s' = s₀` by comparing `Sym2.map (shiftEmbed f s₀) s(lo, hi) = s(x, y)`
        have hmap₀ : s(shiftEmbed f s₀ lo, shiftEmbed f s₀ hi) = s(x, y) := by
          rw [← sym2_map_mk, hsym]; exact hs₀
        have hdiff₀ : shiftEmbed f s₀ hi - shiftEmbed f s₀ lo = (w : ZMod (2 * m + 1)) := by
          unfold shiftEmbed
          rw [hfh, Nat.cast_add]; ring
        rw [Sym2.eq_iff] at hmap₀
        have hs'_eq : s' = s₀ := by
          rcases hmap'' with ⟨hlo'_x, hhi'_y⟩ | ⟨hlo'_y, hhi'_x⟩
          · rcases hmap₀ with ⟨hlo_x, _⟩ | ⟨hlo_y, hhi_x⟩
            · have hse : shiftEmbed f s' lo' = shiftEmbed f s₀ lo := hlo'_x.trans hlo_x.symm
              rw [hlo_eq] at hse
              exact add_right_cancel hse
            · exfalso
              have h1 : y - x = (w' : ZMod (2 * m + 1)) := by rw [← hhi'_y, ← hlo'_x]; exact hdiff'
              have h2 : x - y = (w : ZMod (2 * m + 1)) := by rw [← hhi_x, ← hlo_y]; exact hdiff₀
              have : (w' : ZMod (2 * m + 1)) = -(w : ZMod (2 * m + 1)) := by
                rw [← h1, ← h2]; ring
              exact zmod_natCast_ne_neg hw'_1 (by omega) hw1 hwm this
          · rcases hmap₀ with ⟨hlo_x, hhi_y⟩ | ⟨hlo_y, _⟩
            · exfalso
              have h1 : x - y = (w' : ZMod (2 * m + 1)) := by rw [← hhi'_x, ← hlo'_y]; exact hdiff'
              have h2 : y - x = (w : ZMod (2 * m + 1)) := by rw [← hhi_y, ← hlo_x]; exact hdiff₀
              have : (w' : ZMod (2 * m + 1)) = -(w : ZMod (2 * m + 1)) := by
                rw [← h1, ← h2]; ring
              exact zmod_natCast_ne_neg hw'_1 (by omega) hw1 hwm this
            · have hse : shiftEmbed f s' lo' = shiftEmbed f s₀ lo := hlo'_y.trans hlo_y.symm
              rw [hlo_eq] at hse
              exact add_right_cancel hse
        exact Prod.ext hs'_eq he'_eq

/-- **Corollary (Caterpillars Cyclically Decompose `K_{2m+1}`):**
Combining Theorem 4 and Theorem 5, every caterpillar on `m + 1` vertices (`dirs.length + 2`)
cyclically decomposes `K_{2(dirs.length + 1) + 1}`. -/
theorem caterpillar_cyclic_decomp (dirs : List Bool)
    (e : Sym2 (ZMod (2 * (dirs.length + 1) + 1))) (he : ¬ e.IsDiag) :
    ∃! p : ZMod (2 * (dirs.length + 1) + 1) × Sym2 (Fin (dirs.length + 1 + 1)),
      p.2 ∈ (caterpillarGraph dirs).edgeSet ∧
      Sym2.map (shiftEmbed (caterpillarLabel dirs) p.1) p.2 = e :=
  graceful_cyclic_decomp (caterpillarGraph_isAlphaLabeling dirs).1 e he

end MATH10212
