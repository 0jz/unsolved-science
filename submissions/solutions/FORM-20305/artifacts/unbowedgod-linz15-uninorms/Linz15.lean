import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# Problem 15 of the Linz2000 closing session: (conditionally) distributive uninorms

L. Stout, *Open problems from the Linz2000 closing session*, Fuzzy Sets and Systems 138 (2003) 83-84,
Problem 15 (Vicenik, recalled by Klement), as quoted in D. Ruiz-Aguilera's thesis (UIB 2007, pp. 25-26):
characterize all uninorms `U` (neutral element in `]0,1[`) that are (a) distributive, (b) conditionally
distributive, over a given (continuous) t-conorm `S`.

Here `S` is continuous and `U` is an arbitrary uninorm: no continuity and no class assumption on `U`.

* `equivalence`            : (b) ↔ (a) ↔ `U x (n·e) = n·x` for all `x` and `n ≥ 1`
* `no_nilpotent`           : such an `S` has no nilpotent summand
* `characterization`       : `S = max`, or `S` is an ordinal sum of strict t-conorms, `e` lies in a
                             summand and `U` acts from that summand by dilations
* `exists_strictOrdinalSum`: the needed case of the ordinal sum representation, proved here
* `exists_iff`             : exactly which pairs `(S, e)` admit a solution
* `exists_leftContinuous`  : when `S ≠ max`, the solution can be taken left-continuous
* `two_summands`           : a continuous `S` with two strict summands and left-continuous solutions
-/

set_option linter.unusedSectionVars false

open unitInterval Filter Topology

namespace Linz15

/-- Triangular conorm on `[0,1]`. -/
structure IsTConorm (S : I → I → I) : Prop where
  comm : ∀ x y, S x y = S y x
  assoc : ∀ x y z, S (S x y) z = S x (S y z)
  mono : ∀ x y z, y ≤ z → S x y ≤ S x z
  zero : ∀ x, S x 0 = x

/-- Uninorm on `[0,1]` whose neutral element `e` lies in the open interval. -/
structure IsUninorm (U : I → I → I) (e : I) : Prop where
  comm : ∀ x y, U x y = U y x
  assoc : ∀ x y z, U (U x y) z = U x (U y z)
  mono : ∀ x y z, y ≤ z → U x y ≤ U x z
  neutral : ∀ x, U x e = x
  pos : 0 < e
  lt_one : e < 1

/-- Problem 15 (a). -/
def Distrib (U S : I → I → I) : Prop :=
  ∀ x y z, U x (S y z) = S (U x y) (U x z)

/-- Problem 15 (b). -/
def CondDistrib (U S : I → I → I) : Prop :=
  ∀ x y z, S y z < 1 → U x (S y z) = S (U x y) (U x z)

/-- `mul S n x = S (… S (S 0 x) x …) x`, with `n` copies of `x`. -/
def mul (S : I → I → I) : ℕ → I → I
  | 0, _ => 0
  | n + 1, x => S (mul S n x) x

variable {S U : I → I → I} {e : I}

namespace IsTConorm

theorem zero_left (h : IsTConorm S) (x : I) : S 0 x = x := by rw [h.comm, h.zero]

theorem mono_left (h : IsTConorm S) {x y : I} (z : I) (hxy : x ≤ y) : S x z ≤ S y z := by
  rw [h.comm x, h.comm y]; exact h.mono _ _ _ hxy

theorem mono₂ (h : IsTConorm S) {x y z w : I} (h1 : x ≤ y) (h2 : z ≤ w) : S x z ≤ S y w :=
  (h.mono_left z h1).trans (h.mono _ _ _ h2)

theorem le_left (h : IsTConorm S) (x y : I) : x ≤ S x y := by
  conv_lhs => rw [← h.zero x]
  exact h.mono _ _ _ unitInterval.nonneg'

theorem le_right (h : IsTConorm S) (x y : I) : y ≤ S x y := by
  rw [h.comm]; exact h.le_left y x

theorem one (h : IsTConorm S) (x : I) : S x 1 = 1 :=
  le_antisymm unitInterval.le_one' (h.le_right x 1)

theorem mul_one (h : IsTConorm S) (x : I) : mul S 1 x = x := h.zero_left x

theorem mul_two (h : IsTConorm S) (x : I) : mul S 2 x = S x x := by
  show S (mul S 1 x) x = _; rw [h.mul_one]

theorem mul_add (h : IsTConorm S) (m n : ℕ) (x : I) :
    mul S (m + n) x = S (mul S m x) (mul S n x) := by
  induction n with
  | zero => exact (h.zero _).symm
  | succ n ih => show S (mul S (m + n) x) x = S _ (S _ _); rw [ih, h.assoc]

theorem mul_mul (h : IsTConorm S) (m n : ℕ) (x : I) :
    mul S (m * n) x = mul S m (mul S n x) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [Nat.succ_mul, h.mul_add, ih]; rfl

theorem mul_mono (h : IsTConorm S) (n : ℕ) {x y : I} (hxy : x ≤ y) : mul S n x ≤ mul S n y := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact h.mono₂ ih hxy

theorem mul_le (h : IsTConorm S) {m n : ℕ} (hmn : m ≤ n) (x : I) : mul S m x ≤ mul S n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [h.mul_add]; exact h.le_left _ _

theorem mul_idem (h : IsTConorm S) {x : I} (hx : S x x = x) {n : ℕ} (hn : 1 ≤ n) :
    mul S n x = x := by
  induction n, hn using Nat.le_induction with
  | base => exact h.mul_one x
  | succ n _ ih => show S (mul S n x) x = x; rw [ih, hx]

/-- An idempotent is absorbed by everything above it. -/
theorem absorb (h : IsTConorm S) (hc : Continuous fun p : I × I => S p.1 p.2) {i v : I}
    (hi : S i i = i) (hiv : i ≤ v) : S v i = v := by
  have hf : Continuous fun u => S i u := hc.comp (by fun_prop : Continuous fun u : I => (i, u))
  obtain ⟨u, hu⟩ : v ∈ Set.range fun u => S i u := mem_range_of_exists_le_of_exists_ge hf
    ⟨0, by rw [h.zero]; exact hiv⟩ ⟨1, by rw [h.one]; exact unitInterval.le_one'⟩
  have hu : S i u = v := hu
  rw [← hu, h.assoc, h.comm u i, ← h.assoc, hi]

/-- If every multiple of `y` stays below `z`, then `y` is absorbed by `z`. -/
theorem absorb_of_mul_le (h : IsTConorm S) (hc : Continuous fun p : I × I => S p.1 p.2)
    {y z : I} (hyz : ∀ m, mul S m y ≤ z) : S y z = z := by
  set i : I := ⨆ m, mul S m y with hi
  have hbdd : BddAbove (Set.range fun m => mul S m y) := ⟨z, by rintro _ ⟨m, rfl⟩; exact hyz m⟩
  have ht : Tendsto (fun m => mul S m y) atTop (𝓝 i) :=
    tendsto_atTop_ciSup (fun a b hab => h.mul_le hab y) hbdd
  have hle : ∀ m, mul S m y ≤ i := fun m => le_ciSup hbdd m
  have hii : S i i = i := by
    refine le_antisymm ?_ (h.le_left _ _)
    have h2 : Tendsto (fun m => S (mul S m y) (mul S m y)) atTop (𝓝 (S i i)) :=
      (hc.tendsto (i, i)).comp (ht.prodMk_nhds ht)
    refine le_of_tendsto' h2 fun m => ?_
    rw [← h.mul_add]; exact hle _
  have hiz : i ≤ z := ciSup_le hyz
  refine le_antisymm ?_ (h.le_right _ _)
  calc S y z ≤ S i z := h.mono_left _ (by simpa [h.mul_one] using hle 1)
    _ = S z i := h.comm _ _
    _ = z := h.absorb hc hii hiz

/-- Dyadic roots of `e`. -/
theorem exists_roots (h : IsTConorm S) (hc : Continuous fun p : I × I => S p.1 p.2) (e : I) :
    ∃ r : ℕ → I, r 0 = e ∧ ∀ k, S (r (k + 1)) (r (k + 1)) = r k := by
  have half : ∀ x : I, ∃ w, S w w = x := fun x => by
    have hf : Continuous fun u => S u u := hc.comp (by fun_prop : Continuous fun u : I => (u, u))
    exact mem_range_of_exists_le_of_exists_ge hf
      ⟨0, by rw [h.zero]; exact unitInterval.nonneg'⟩
      ⟨1, by rw [h.one]; exact unitInterval.le_one'⟩
  choose f hf using half
  exact ⟨fun k => f^[k] e, rfl, fun k => by
    show S (f^[k + 1] e) (f^[k + 1] e) = f^[k] e
    rw [Function.iterate_succ_apply']; exact hf _⟩

theorem roots_mul (h : IsTConorm S) {r : ℕ → I} (hr : ∀ k, S (r (k + 1)) (r (k + 1)) = r k)
    (k : ℕ) : mul S (2 ^ k) (r k) = r 0 := by
  induction k with
  | zero => exact h.mul_one _
  | succ k ih => rw [pow_succ, h.mul_mul, h.mul_two, hr, ih]

theorem roots_anti (h : IsTConorm S) {r : ℕ → I} (hr : ∀ k, S (r (k + 1)) (r (k + 1)) = r k) :
    Antitone r :=
  antitone_nat_of_succ_le fun k => by
    conv_rhs => rw [← hr k]
    exact h.le_left _ _

/-- The limit of a sequence of successive halves is an idempotent, so `S v (r k) → v` for every
`v` above some `r k`. -/
theorem roots_tendsto (h : IsTConorm S) (hc : Continuous fun p : I × I => S p.1 p.2)
    {r : ℕ → I} (hr : ∀ k, S (r (k + 1)) (r (k + 1)) = r k) {v : I} {k : ℕ} (hv : r k ≤ v) :
    Tendsto (fun k => S v (r k)) atTop (𝓝 v) := by
  set i : I := ⨅ k, r k with hi
  have hbdd : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨m, rfl⟩; exact unitInterval.nonneg'⟩
  have ht : Tendsto r atTop (𝓝 i) := tendsto_atTop_ciInf (h.roots_anti hr) hbdd
  have hii : S i i = i := by
    have h1 : Tendsto (fun k => r (k + 1)) atTop (𝓝 i) := ht.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => S (r (k + 1)) (r (k + 1))) atTop (𝓝 (S i i)) :=
      (hc.tendsto (i, i)).comp (h1.prodMk_nhds h1)
    simp only [hr] at h2
    exact tendsto_nhds_unique h2 ht
  have h3 : Tendsto (fun k => S v (r k)) atTop (𝓝 (S v i)) :=
    (hc.tendsto (v, i)).comp (tendsto_const_nhds.prodMk_nhds ht)
  rwa [h.absorb hc hii ((ciInf_le hbdd k).trans hv)] at h3

/-- Squeezing lemma. -/
theorem le_of_roots (h : IsTConorm S) (hc : Continuous fun p : I × I => S p.1 p.2)
    {r : ℕ → I} (hr : ∀ k, S (r (k + 1)) (r (k + 1)) = r k) {A B : I}
    (hA : r 0 ≤ A) (hB : ∀ k, B ≤ S A (r k)) : B ≤ A :=
  ge_of_tendsto' (h.roots_tendsto hc hr hA) hB

end IsTConorm

/-- The one-variable criterion: `U x (n·e) = n·x`. -/
def Criterion (U S : I → I → I) (e : I) : Prop :=
  ∀ x, ∀ n, 1 ≤ n → U x (mul S n e) = mul S n x

section criterion

theorem crit_mul (hU : IsUninorm U e) (hK : Criterion U S e) (x y : I) {n : ℕ}
    (hn : 1 ≤ n) : U x (mul S n y) = mul S n (U x y) := by
  rw [← hK y n hn, ← hU.assoc, hK _ n hn]

theorem crit_half (hU : IsUninorm U e) (hS : IsTConorm S) (hK : Criterion U S e) {r : ℕ → I}
    (hr : ∀ k, S (r (k + 1)) (r (k + 1)) = r k) (x : I) (k : ℕ) :
    S (U x (r (k + 1))) (U x (r (k + 1))) = U x (r k) := by
  rw [← hS.mul_two, ← crit_mul hU hK x _ (by norm_num), hS.mul_two, hr]

theorem crit_distrib_le (hU : IsUninorm U e) (hS : IsTConorm S)
    (hc : Continuous fun p : I × I => S p.1 p.2) (hK : Criterion U S e) {r : ℕ → I}
    (hr0 : r 0 = e) (hr : ∀ k, S (r (k + 1)) (r (k + 1)) = r k) (x : I) {y z : I} (hyz : y ≤ z) :
    U x (S y z) = S (U x y) (U x z) := by
  by_cases hA : ∃ m, z < mul S m y
  · -- `y` and `z` are Archimedean equivalent
    set w : I := U x y
    set v : I := U x z
    let hy : ℕ → I := fun k => U y (r k)
    let hw : ℕ → I := fun k => U w (r k)
    have hyh : ∀ k, S (hy (k + 1)) (hy (k + 1)) = hy k := crit_half hU hS hK hr y
    have hwh : ∀ k, S (hw (k + 1)) (hw (k + 1)) = hw k := crit_half hU hS hK hr w
    have hy0 : hy 0 = y := by show U y (r 0) = y; rw [hr0, hU.neutral]
    have hw0 : hw 0 = w := by show U w (r 0) = w; rw [hr0, hU.neutral]
    have hxy : ∀ k, U x (hy k) = hw k := fun k => (hU.assoc _ _ _).symm
    have hyk : ∀ k, mul S (2 ^ k) (hy k) = y := fun k => by rw [hS.roots_mul hyh, hy0]
    have hwk : ∀ k, mul S (2 ^ k) (hw k) = w := fun k => by rw [hS.roots_mul hwh, hw0]
    have hUm : ∀ k m, 1 ≤ m → U x (mul S m (hy k)) = mul S m (hw k) := fun k m hm => by
      rw [crit_mul hU hK x _ hm, hxy]
    -- the common bracket
    have key : ∀ k, ∃ m, 1 ≤ m ∧
        (mul S m (hw k) ≤ U x (S y z) ∧ U x (S y z) ≤ S (mul S m (hw k)) (hw k)) ∧
        (mul S m (hw k) ≤ S w v ∧ S w v ≤ S (mul S m (hw k)) (hw k)) := by
      intro k
      have hex : ∃ M, z < mul S M (hy k) := by
        obtain ⟨m, hm⟩ := hA
        exact ⟨m * 2 ^ k, by rw [hS.mul_mul, hyk]; exact hm⟩
      classical
      obtain ⟨M, hM, hmin⟩ : ∃ M, z < mul S M (hy k) ∧ ∀ n, n < M → mul S n (hy k) ≤ z :=
        ⟨Nat.find hex, Nat.find_spec hex, fun n hn => not_lt.mp (Nat.find_min hex hn)⟩
      have h2M : 2 ^ k < M := by
        by_contra hcon
        have := (hS.mul_le (not_lt.mp hcon) (hy k)).trans_eq (hyk k)
        exact absurd (hM.trans_le this) (not_lt.mpr hyz)
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
      have hnz : mul S n (hy k) ≤ z := hmin n (Nat.lt_succ_self n)
      have hzn : z ≤ mul S (n + 1) (hy k) := hM.le
      have hn1 : 1 ≤ n := by omega
      refine ⟨2 ^ k + n, by omega, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [← hUm k _ (by omega)]
        refine hU.mono _ _ _ ?_
        rw [hS.mul_add, hyk]; exact hS.mono _ _ _ hnz
      · show _ ≤ mul S (2 ^ k + n + 1) (hw k)
        rw [← hUm k _ (by omega)]
        refine hU.mono _ _ _ ?_
        rw [Nat.add_assoc, hS.mul_add, hyk]; exact hS.mono _ _ _ hzn
      · rw [hS.mul_add, hwk, ← hUm k n hn1]
        exact hS.mono _ _ _ (hU.mono _ _ _ hnz)
      · show _ ≤ mul S (2 ^ k + n + 1) (hw k)
        rw [Nat.add_assoc, hS.mul_add, hwk, ← hUm k (n + 1) (by omega)]
        exact hS.mono _ _ _ (hU.mono _ _ _ hzn)
    have lo : ∀ m k, 1 ≤ m → hw k ≤ mul S m (hw k) := fun m k hm => by
      simpa [hS.mul_one] using hS.mul_le hm (hw k)
    refine le_antisymm ?_ ?_
    · refine hS.le_of_roots hc hwh ?_ fun k => ?_
      · obtain ⟨m, hm, -, h1, -⟩ := key 0; exact (lo m 0 hm).trans h1
      · obtain ⟨m, hm, ⟨-, h2⟩, h1, -⟩ := key k
        exact h2.trans (hS.mono_left _ h1)
    · refine hS.le_of_roots hc hwh ?_ fun k => ?_
      · obtain ⟨m, hm, ⟨h1, -⟩, -⟩ := key 0; exact (lo m 0 hm).trans h1
      · obtain ⟨m, hm, ⟨h1, -⟩, -, h2⟩ := key k
        exact h2.trans (hS.mono_left _ h1)
  · -- every multiple of `y` is below `z`
    have hA' : ∀ m, mul S m y ≤ z := fun m => not_lt.mp fun h => hA ⟨m, h⟩
    rw [hS.absorb_of_mul_le hc hA', hS.absorb_of_mul_le hc]
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact unitInterval.nonneg'
    · rw [← crit_mul hU hK x y hm]; exact hU.mono _ _ _ (hA' m)

end criterion

/-- The criterion implies full distributivity. -/
theorem distrib_of_criterion (hU : IsUninorm U e) (hS : IsTConorm S)
    (hc : Continuous fun p : I × I => S p.1 p.2) (hK : Criterion U S e) : Distrib U S := by
  obtain ⟨r, hr0, hr⟩ := hS.exists_roots hc e
  intro x y z
  rcases le_total y z with h | h
  · exact crit_distrib_le hU hS hc hK hr0 hr x h
  · rw [hS.comm y z, hS.comm (U x y)]; exact crit_distrib_le hU hS hc hK hr0 hr x h

/-- Under conditional distributivity `U x` is additive on multiples that stay below `1`. -/
theorem cond_mul (hS : IsTConorm S) (hD : CondDistrib U S) (x y : I) {m : ℕ} (hm : 1 ≤ m)
    (hlt : mul S m y < 1) : U x (mul S m y) = mul S m (U x y) := by
  induction m, hm using Nat.le_induction with
  | base => rw [hS.mul_one, hS.mul_one]
  | succ m hm ih =>
    show U x (S (mul S m y) y) = S _ _
    rw [hD x _ _ hlt, ih ((hS.mul_le (Nat.le_succ m) y).trans_lt hlt)]

/-- Under conditional distributivity no multiple of `e` reaches `1`. -/
theorem mul_e_lt_one (hU : IsUninorm U e) (hS : IsTConorm S)
    (hc : Continuous fun p : I × I => S p.1 p.2) (hD : CondDistrib U S) (N : ℕ) :
    mul S N e < 1 := by
  by_contra hcon
  have hN : mul S N e = 1 := le_antisymm unitInterval.le_one' (not_lt.mp hcon)
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · exact absurd (hN : (0 : I) = 1) zero_ne_one
    · exact h
  obtain ⟨r, hr0, hr⟩ := hS.exists_roots hc e
  have hrk : ∀ k, mul S (2 ^ k) (r k) = e := fun k => by rw [hS.roots_mul hr, hr0]
  have h2 : ∀ x k, mul S (2 ^ k) (U x (r k)) = x := fun x k => by
    rw [← cond_mul hS hD x _ Nat.one_le_two_pow (by rw [hrk]; exact hU.lt_one), hrk, hU.neutral]
  -- choose `k` with `(2^k+4)·r k < 1`
  obtain ⟨j, hj⟩ : ∃ j, S e (r j) < 1 :=
    ((hS.roots_tendsto hc hr (k := 0) hr0.le).eventually (gt_mem_nhds hU.lt_one)).exists
  obtain ⟨k, hk⟩ : ∃ k, k = j + 2 := ⟨_, rfl⟩
  have h4 : mul S (2 ^ k + 4) (r k) < 1 := by
    have : mul S 4 (r k) = r j := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, hS.mul_mul, hS.mul_two, hS.mul_two, hk, hr, hr]
    rw [hS.mul_add, hrk, this]; exact hj
  have hex : ∃ M, mul S M (r k) = 1 := ⟨N * 2 ^ k, by rw [hS.mul_mul, hrk, hN]⟩
  classical
  obtain ⟨M, hM, hMN, hlt⟩ : ∃ M, mul S M (r k) = 1 ∧ M ≤ N * 2 ^ k ∧
      ∀ n, n < M → mul S n (r k) < 1 :=
    ⟨Nat.find hex, Nat.find_spec hex, Nat.find_min' hex (by rw [hS.mul_mul, hrk, hN]),
      fun n hn => lt_of_le_of_ne unitInterval.le_one' (Nat.find_min hex hn)⟩
  have hMlt : 2 ^ k + 4 < M := by
    by_contra hcon
    exact absurd (hM ▸ (hS.mul_le (not_lt.mp hcon) (r k))) (not_le.mpr h4)
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  obtain ⟨q, hq⟩ : ∃ q, q = U (r k) (r k) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = r (2 * N) := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = U p (r k) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = U p' (r k) := ⟨_, rfl⟩
  have hqk : mul S (2 ^ k) q = r k := hq ▸ h2 _ _
  have hp'm : mul S (2 ^ k) p' = p := hp' ▸ h2 _ _
  have htm : mul S (2 ^ k) t = p' := ht ▸ h2 _ _
  have hNp : mul S (N * N) p ≤ e := by
    rw [← hrk (2 * N), ← hp]
    refine hS.mul_le ?_ _
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  -- main computation
  have comp : ∀ n, M ≤ n + 2 → n < M → U p 1 = mul S (n * n) t := by
    intro n hn hnM
    have hn1 : 1 ≤ n := by omega
    have hnN : n ≤ N * 2 ^ k := hnM.le.trans hMN
    obtain ⟨a, ha⟩ : ∃ a, a = mul S n (r k) := ⟨_, rfl⟩
    have hmulU : ∀ x, U x a = mul S n (U x (r k)) := fun x =>
      ha ▸ cond_mul hS hD x _ hn1 (hlt n hnM)
    have haa : U a a = 1 := by
      have e1 : U a a = mul S (n * n) q := by
        rw [hmulU, hU.comm, hmulU, hS.mul_mul, hq]
      have e2 : M * 2 ^ k ≤ n * n := by
        obtain ⟨d, rfl⟩ : ∃ d, M = d + 4 := ⟨M - 4, by omega⟩
        have h1 : 2 ^ k ≤ d := by omega
        have h3 : d + 2 ≤ n := by omega
        calc (d + 4) * 2 ^ k ≤ (d + 4) * d := Nat.mul_le_mul le_rfl h1
          _ ≤ (d + 2) * (d + 2) := by nlinarith
          _ ≤ n * n := Nat.mul_le_mul h3 h3
      refine le_antisymm unitInterval.le_one' ?_
      calc (1 : I) = mul S M (r k) := hM.symm
        _ = mul S (M * 2 ^ k) q := by rw [hS.mul_mul, hqk]
        _ ≤ mul S (n * n) q := hS.mul_le e2 _
        _ = U a a := e1.symm
    have hnp : mul S n p' < 1 := by
      refine lt_of_le_of_lt ?_ hU.lt_one
      calc mul S n p' ≤ mul S (N * 2 ^ k) p' := hS.mul_le hnN _
        _ = mul S N p := by rw [hS.mul_mul, hp'm]
        _ ≤ mul S (N * N) p := hS.mul_le (Nat.le_mul_self N) _
        _ ≤ e := hNp
    calc U p 1 = U p (U a a) := by rw [haa]
      _ = U (U p a) a := (hU.assoc _ _ _).symm
      _ = U (mul S n p') a := by rw [hmulU p, ← hp']
      _ = U a (mul S n p') := hU.comm _ _
      _ = mul S n (U a p') := cond_mul hS hD a _ hn1 hnp
      _ = mul S n (U p' a) := by rw [hU.comm]
      _ = mul S (n * n) t := by rw [hmulU, hS.mul_mul, ht]
  obtain ⟨d, hd⟩ : ∃ d, M = d + 2 := ⟨M - 2, by omega⟩
  have c1 := comp d (by omega) (by omega)
  have c2 := comp (d + 1) (by omega) (by omega)
  obtain ⟨v, hv⟩ : ∃ v, v = mul S (d * d) t := ⟨_, rfl⟩
  have hvlt : v < 1 := by
    refine lt_of_le_of_lt ?_ hU.lt_one
    have hdN : d ≤ N * 2 ^ k := by omega
    calc v ≤ mul S ((N * 2 ^ k) * (N * 2 ^ k)) t := hv ▸ hS.mul_le (Nat.mul_le_mul hdN hdN) _
      _ = mul S (N * N) p := by
          rw [show (N * 2 ^ k) * (N * 2 ^ k) = N * N * (2 ^ k * 2 ^ k) by ring,
            hS.mul_mul, hS.mul_mul (2 ^ k), htm, hp'm]
      _ ≤ e := hNp
  have hvt : S v t = v := by
    refine le_antisymm ?_ (hS.le_left _ _)
    calc S v t = mul S (d * d + 1) t := by rw [hv]; rfl
      _ ≤ mul S ((d + 1) * (d + 1)) t := hS.mul_le (by nlinarith) _
      _ = v := by rw [← c2, c1, hv]
  have hvj : ∀ j, S v (mul S j t) = v := by
    intro j
    induction j with
    | zero => exact hS.zero v
    | succ j ih => show S v (S _ _) = v; rw [← hS.assoc, ih, hvt]
  have h1 : mul S (N * (2 ^ (2 * N) * (2 ^ k * 2 ^ k))) t = 1 := by
    rw [hS.mul_mul, hS.mul_mul, hS.mul_mul (2 ^ k), htm, hp'm, hp, hrk, hN]
  have h5 := hvj (N * (2 ^ (2 * N) * (2 ^ k * 2 ^ k)))
  rw [h1, hS.one] at h5
  exact absurd h5 hvlt.ne'

theorem criterion_of_cond (hU : IsUninorm U e) (hS : IsTConorm S)
    (hc : Continuous fun p : I × I => S p.1 p.2) (hD : CondDistrib U S) : Criterion U S e :=
  fun x n hn => by
    rw [cond_mul hS hD x e hn (mul_e_lt_one hU hS hc hD n), hU.neutral]

/-- **Problem 15 of the Linz2000 list, for every uninorm and every continuous t-conorm.** -/
theorem equivalence (hU : IsUninorm U e) (hS : IsTConorm S)
    (hc : Continuous fun p : I × I => S p.1 p.2) :
    (CondDistrib U S ↔ Distrib U S) ∧ (Distrib U S ↔ Criterion U S e) := by
  have h1 : Distrib U S → CondDistrib U S := fun h x y z _ => h x y z
  have h2 := criterion_of_cond hU hS hc
  have h3 := distrib_of_criterion hU hS hc
  exact ⟨⟨fun h => h3 (h2 h), h1⟩, ⟨fun h => h2 (h1 h), h3⟩⟩

/-! ### Structure forced on the t-conorm -/

/-- If `U` is conditionally distributive over `S`, then `S` has no nilpotent summand:
an element with an idempotent multiple is itself idempotent. -/
theorem no_nilpotent (hU : IsUninorm U e) (hS : IsTConorm S)
    (hc : Continuous fun p : I × I => S p.1 p.2) (hD : CondDistrib U S) {x : I} {n : ℕ}
    (hn : 1 ≤ n) (hx : S (mul S n x) (mul S n x) = mul S n x) : S x x = x := by
  have hK := criterion_of_cond hU hS hc hD
  obtain ⟨r, hr0, hr⟩ := hS.exists_roots hc e
  have hrk : mul S (2 ^ n) (r n) = e := by rw [hS.roots_mul hr, hr0]
  obtain ⟨h, hh⟩ : ∃ h, h = U x (r n) := ⟨_, rfl⟩
  have hhx : mul S (2 ^ n) h = x := by
    rw [hh, ← crit_mul hU hK x _ Nat.one_le_two_pow, hrk, hU.neutral]
  -- `n·x = (n+1)·x`
  have hstep : mul S (n + 1) x = mul S n x := by
    refine le_antisymm ?_ (hS.mul_le (Nat.le_succ n) x)
    calc mul S (n + 1) x ≤ mul S (n + n) x := hS.mul_le (by omega) x
      _ = mul S n x := by rw [hS.mul_add, hx]
  -- hence `n·h = (n+1)·h`
  have hcomm : ∀ m, 1 ≤ m → U (mul S m x) (r n) = mul S m h := fun m hm => by
    rw [hU.comm, crit_mul hU hK _ _ hm, hU.comm, hh]
  have hst : S (mul S n h) h = mul S n h := by
    show mul S (n + 1) h = _
    rw [← hcomm n hn, ← hcomm (n + 1) (by omega), hstep]
  have hall : ∀ m, mul S (n + m) h = mul S n h := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => show S (mul S (n + m) h) h = _; rw [ih, hst]
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ n = n + d :=
    Nat.exists_eq_add_of_le Nat.lt_two_pow_self.le
  have hxh : mul S n h = x := by rw [← hhx, hd, hall]
  rw [← hxh, ← hS.mul_add, hall]

/-- Under conditional distributivity, `e` is idempotent exactly when `S = max`. -/
theorem idem_iff_max (hU : IsUninorm U e) (hS : IsTConorm S)
    (hc : Continuous fun p : I × I => S p.1 p.2) (hD : CondDistrib U S) :
    S e e = e ↔ ∀ x y, S x y = max x y := by
  constructor
  · intro he
    have hid : ∀ x, S x x = x := fun x => by
      have := hD x e e (he.symm ▸ hU.lt_one)
      rw [he, hU.neutral] at this
      exact this.symm
    intro x y
    rcases le_total x y with h | h
    · rw [max_eq_right h, hS.comm, hS.absorb hc (hid x) h]
    · rw [max_eq_left h, hS.absorb hc (hid y) h]
  · intro h; rw [h, max_self]

/-! ### Explicit form on ordinal sums of strict t-conorms -/

/-- `S` is the ordinal sum of strict t-conorms on the intervals `(a i, b i)`; `g i` is the inverse
of an additive generator of the `i`-th summand (an increasing bijection `(0,∞) → (a i, b i)`). -/
structure StrictOrdinalSum {ι : Type} (S : I → I → I) (a b : ι → I) (g : ι → ℝ → I) : Prop where
  mem : ∀ i u, 0 < u → g i u ∈ Set.Ioo (a i) (b i)
  surj : ∀ i x, x ∈ Set.Ioo (a i) (b i) → ∃ u, 0 < u ∧ g i u = x
  strictMono : ∀ i u v, 0 < u → u < v → g i u < g i v
  disj : ∀ i j x, x ∈ Set.Ioo (a i) (b i) → x ∈ Set.Ioo (a j) (b j) → i = j
  add : ∀ i u v, 0 < u → 0 < v → S (g i u) (g i v) = g i (u + v)
  max : ∀ x y, (∀ i, x ∈ Set.Ioo (a i) (b i) → y ∉ Set.Ioo (a i) (b i)) → S x y = max x y

/-- `x` lies in no open summand. -/
def Fixed {ι : Type} (a b : ι → I) (x : I) : Prop := ∀ i, x ∉ Set.Ioo (a i) (b i)

/-- The explicit form: against the summand of `e = g i₀ c`, `U` acts by dilation. -/
def Explicit {ι : Type} (U : I → I → I) (a b : ι → I) (g : ι → ℝ → I) (i₀ : ι) (c : ℝ) : Prop :=
  (∀ i u v, 0 < u → 0 < v → U (g i u) (g i₀ v) = g i (u * v / c)) ∧
  (∀ x v, Fixed a b x → 0 < v → U x (g i₀ v) = x)

namespace StrictOrdinalSum

variable {ι : Type} {a b : ι → I} {g : ι → ℝ → I}

theorem inj (h : StrictOrdinalSum S a b g) {i : ι} {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : g i u = g i v) : u = v := by
  rcases lt_trichotomy u v with h1 | h1 | h1
  · exact absurd huv (h.strictMono i u v hu h1).ne
  · exact h1
  · exact absurd huv (h.strictMono i v u hv h1).ne'

theorem inj' (h : StrictOrdinalSum S a b g) {i j : ι} {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : g i u = g j v) : i = j ∧ u = v := by
  have hij : i = j := h.disj i j (g i u) (h.mem i u hu) (huv ▸ h.mem j v hv)
  subst hij
  exact ⟨rfl, h.inj hu hv huv⟩

theorem le_of_le (h : StrictOrdinalSum S a b g) {i : ι} {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    g i u ≤ g i v := by
  rcases huv.eq_or_lt with rfl | h1
  · exact le_rfl
  · exact (h.strictMono i u v hu h1).le

theorem fixed_or (h : StrictOrdinalSum S a b g) (x : I) :
    Fixed a b x ∨ ∃ i u, 0 < u ∧ g i u = x := by
  by_cases hx : Fixed a b x
  · exact Or.inl hx
  · obtain ⟨i, hi⟩ : ∃ i, x ∈ Set.Ioo (a i) (b i) := by
      by_contra hcon; exact hx fun i hi => hcon ⟨i, hi⟩
    obtain ⟨u, hu⟩ := h.surj i x hi
    exact Or.inr ⟨i, u, hu⟩

theorem not_fixed (h : StrictOrdinalSum S a b g) {i : ι} {u : ℝ} (hu : 0 < u) :
    ¬ Fixed a b (g i u) := fun hf => hf i (h.mem i u hu)

theorem idem (h : StrictOrdinalSum S a b g) {x : I} (hx : Fixed a b x) : S x x = x := by
  rw [h.max x x fun i hi => absurd hi (hx i), max_self]

theorem mul_g (h : StrictOrdinalSum S a b g) (hS : IsTConorm S) (i : ι) {u : ℝ} (hu : 0 < u)
    {n : ℕ} (hn : 1 ≤ n) : mul S n (g i u) = g i (n * u) := by
  induction n, hn using Nat.le_induction with
  | base => rw [hS.mul_one]; simp
  | succ n hn ih =>
    show S (mul S n (g i u)) (g i u) = _
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [ih, h.add i _ _ (by positivity) hu]
    congr 1; push_cast; ring

/-- **Explicit characterization** of all (conditionally) distributive uninorms over an ordinal sum
of strict t-conorms, when the neutral element lies in a summand. -/
theorem distrib_iff_explicit (h : StrictOrdinalSum S a b g) (hS : IsTConorm S)
    (hc : Continuous fun p : I × I => S p.1 p.2) {i₀ : ι} {c : ℝ} (hc0 : 0 < c)
    (hU : IsUninorm U (g i₀ c)) : Distrib U S ↔ Explicit U a b g i₀ c := by
  rw [(equivalence hU hS hc).2]
  constructor
  · intro hK
    -- roots of `e`
    have root : ∀ n : ℕ, 1 ≤ n → mul S n (g i₀ (c / n)) = g i₀ c := fun n hn => by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [h.mul_g hS i₀ (by positivity) hn]; congr 1; field_simp
    have hmul : ∀ x, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        U x (g i₀ (m / n * c)) = mul S m (U x (g i₀ (c / n))) ∧
          mul S n (U x (g i₀ (c / n))) = x := fun x m n hm hn => by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      refine ⟨?_, ?_⟩
      · rw [← crit_mul hU hK x _ hm, h.mul_g hS i₀ (by positivity) hm]
        congr 2; ring
      · rw [← crit_mul hU hK x _ hn, root n hn, hU.neutral]
    -- a positive rational is a quotient of positive naturals
    have rat : ∀ q : ℚ, 0 < q → ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ (q : ℝ) = m / n := fun q hq => by
      refine ⟨q.num.toNat, q.den, ?_, q.pos, ?_⟩
      · have := Rat.num_pos.mpr hq; omega
      · have h0 : 0 ≤ q.num := (Rat.num_pos.mpr hq).le
        have h1 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
          exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h0)
        rw [h1]; exact_mod_cast (Rat.num_div_den q).symm
    have dilq : ∀ i u, 0 < u → ∀ q : ℚ, 0 < q → U (g i u) (g i₀ (q * c)) = g i (q * u) := by
      intro i u hu q hq
      obtain ⟨m, n, hm, hn, hqe⟩ := rat q hq
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      obtain ⟨h1, h2⟩ := hmul (g i u) m n hm hn
      rw [hqe, h1]
      rcases h.fixed_or (U (g i u) (g i₀ (c / n))) with hf | ⟨j, w, hw, hj⟩
      · rw [hS.mul_idem (h.idem hf) hn] at h2
        rw [h2] at hf; exact absurd hf (h.not_fixed hu)
      · rw [← hj, h.mul_g hS j hw hn] at h2
        obtain ⟨rfl, hwu⟩ := h.inj' (by positivity) hu h2
        rw [← hj, h.mul_g hS j hw hm, ← hwu]
        congr 1; field_simp
    have fixq : ∀ x, Fixed a b x → ∀ q : ℚ, 0 < q → U x (g i₀ (q * c)) = x := by
      intro x hx q hq
      obtain ⟨m, n, hm, hn, hqe⟩ := rat q hq
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      obtain ⟨h1, h2⟩ := hmul x m n hm hn
      rw [hqe, h1]
      rcases h.fixed_or (U x (g i₀ (c / n))) with hf | ⟨j, w, hw, hj⟩
      · rw [hS.mul_idem (h.idem hf) hn] at h2
        rw [h2, hS.mul_idem (h.idem hx) hm]
      · rw [← hj, h.mul_g hS j hw hn] at h2
        rw [← h2] at hx; exact absurd hx (h.not_fixed (by positivity))
    have lower : ∀ x v, 0 < v → ∀ q : ℚ, 0 < q → (q : ℝ) < v / c →
        U x (g i₀ (q * c)) ≤ U x (g i₀ v) := fun x v _ q hq hqv =>
      hU.mono _ _ _ (h.le_of_le (mul_pos (by exact_mod_cast hq) hc0)
        ((lt_div_iff₀ hc0).mp hqv).le)
    have upper : ∀ x v, 0 < v → ∀ q : ℚ, v / c < (q : ℝ) →
        U x (g i₀ v) ≤ U x (g i₀ (q * c)) := fun x v hv q hqv =>
      hU.mono _ _ _ (h.le_of_le hv ((div_lt_iff₀ hc0).mp hqv).le)
    refine ⟨fun i u v hu hv => ?_, fun x v hx hv => ?_⟩
    · have hvc : 0 < v / c := div_pos hv hc0
      obtain ⟨q1, hq1, hq1'⟩ := exists_rat_btwn hvc
      obtain ⟨q2, hq2, -⟩ := exists_rat_btwn (lt_add_one (v / c))
      have hq1p : 0 < q1 := by exact_mod_cast hq1
      have hq2p : 0 < q2 := by exact_mod_cast hvc.trans hq2
      have lo := lower (g i u) v hv q1 hq1p hq1'
      have up := upper (g i u) v hv q2 hq2
      rw [dilq i u hu q1 hq1p] at lo
      rw [dilq i u hu q2 hq2p] at up
      have hq1r : (0 : ℝ) < q1 := hq1
      have hq2r : (0 : ℝ) < q2 := hvc.trans hq2
      have hzmem : U (g i u) (g i₀ v) ∈ Set.Ioo (a i) (b i) :=
        ⟨(h.mem i _ (mul_pos hq1r hu)).1.trans_le lo, up.trans_lt (h.mem i _ (mul_pos hq2r hu)).2⟩
      obtain ⟨s, hs, hsz⟩ := h.surj i _ hzmem
      rw [← hsz]
      congr 1
      rcases lt_trichotomy s (u * v / c) with hlt | heq | hgt
      · exfalso
        have : s / u < v / c := by
          rw [div_lt_iff₀ hu]
          calc s < u * v / c := hlt
            _ = v / c * u := by ring
        obtain ⟨q, hq, hq'⟩ := exists_rat_btwn this
        have hqr : (0 : ℝ) < q := (div_pos hs hu).trans hq
        have hqp : 0 < q := by exact_mod_cast hqr
        have := lower (g i u) v hv q hqp hq'
        rw [dilq i u hu q hqp, ← hsz] at this
        exact absurd this (not_le.mpr (h.strictMono i s _ hs ((div_lt_iff₀ hu).mp hq)))
      · exact heq
      · exfalso
        have : v / c < s / u := by
          rw [lt_div_iff₀ hu]
          calc v / c * u = u * v / c := by ring
            _ < s := hgt
        obtain ⟨q, hq, hq'⟩ := exists_rat_btwn this
        have hqr : (0 : ℝ) < q := hvc.trans hq
        have hqp : 0 < q := by exact_mod_cast hqr
        have := upper (g i u) v hv q hq
        rw [dilq i u hu q hqp, ← hsz] at this
        exact absurd this
          (not_le.mpr (h.strictMono i _ s (mul_pos hqr hu) ((lt_div_iff₀ hu).mp hq')))
    · have hvc : 0 < v / c := div_pos hv hc0
      obtain ⟨q1, hq1, hq1'⟩ := exists_rat_btwn hvc
      obtain ⟨q2, hq2, -⟩ := exists_rat_btwn (lt_add_one (v / c))
      have hq1p : 0 < q1 := by exact_mod_cast hq1
      have hq2p : 0 < q2 := by exact_mod_cast hvc.trans hq2
      have lo := lower x v hv q1 hq1p hq1'
      have up := upper x v hv q2 hq2
      rw [fixq x hx q1 hq1p] at lo
      rw [fixq x hx q2 hq2p] at up
      exact le_antisymm up lo
  · rintro ⟨h1, h2⟩ x n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [h.mul_g hS i₀ hc0 hn]
    rcases h.fixed_or x with hx | ⟨i, u, hu, rfl⟩
    · rw [h2 x _ hx (by positivity), hS.mul_idem (h.idem hx) hn]
    · rw [h1 i u _ hu (by positivity), h.mul_g hS i hu hn]
      congr 1; field_simp

end StrictOrdinalSum

/-! ### Every continuous t-conorm without nilpotent elements is such an ordinal sum -/

/-- No nilpotent elements: an element with an idempotent multiple is idempotent. -/
def NoNilpotent (S : I → I → I) : Prop :=
  ∀ x n, 1 ≤ n → S (mul S n x) (mul S n x) = mul S n x → S x x = x

theorem mul_lt_succ (hS : IsTConorm S) (hN : NoNilpotent S) {y : I} (hy : S y y ≠ y) (n : ℕ) :
    mul S n y < mul S (n + 1) y := by
  by_contra hcon
  have h0 : S (mul S n y) y = mul S n y :=
    le_antisymm (not_lt.mp hcon) (hS.le_left _ _)
  have hall : ∀ m, mul S (n + m) y = mul S n y := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => show S (mul S (n + m) y) y = _; rw [ih, h0]
  refine hy (hN y (n + 1) (by omega) ?_)
  rw [← hS.mul_add, show n + 1 + (n + 1) = n + (n + 2) by ring, hall, hall 1]

theorem mul_strictMono (hS : IsTConorm S) (hN : NoNilpotent S) {y : I} (hy : S y y ≠ y) :
    StrictMono fun n => mul S n y := strictMono_nat_of_lt_succ (mul_lt_succ hS hN hy)

section generator

variable {x : I} {r : ℕ → I}

theorem roots_mul' (hS : IsTConorm S) (hr : ∀ k, S (r (k + 1)) (r (k + 1)) = r k) (k j : ℕ) :
    mul S (2 ^ j) (r (k + j)) = r k := by
  induction j with
  | zero => exact hS.mul_one _
  | succ j ih =>
    rw [pow_succ, hS.mul_mul, hS.mul_two]
    show mul S (2 ^ j) (S (r (k + j + 1)) (r (k + j + 1))) = _
    rw [hr, ih]

theorem roots_common (hS : IsTConorm S) (hr : ∀ k, S (r (k + 1)) (r (k + 1)) = r k) (m k l : ℕ) :
    mul S m (r k) = mul S (m * 2 ^ l) (r (k + l)) := by
  rw [hS.mul_mul, roots_mul' hS hr]

theorem roots_le (hS : IsTConorm S) (hr : ∀ k, S (r (k + 1)) (r (k + 1)) = r k) {m k n l : ℕ}
    (h : m * 2 ^ l ≤ n * 2 ^ k) : mul S m (r k) ≤ mul S n (r l) := by
  rw [roots_common hS hr m k l, roots_common hS hr n l k, Nat.add_comm l k]
  exact hS.mul_le h _

theorem roots_not_idem (hS : IsTConorm S) (hr0 : r 0 = x)
    (hr : ∀ k, S (r (k + 1)) (r (k + 1)) = r k) (hx : S x x ≠ x) (k : ℕ) :
    S (r k) (r k) ≠ r k := by
  intro h
  have h1 := hS.roots_mul hr k
  rw [hS.mul_idem h Nat.one_le_two_pow, hr0] at h1
  exact hx (h1 ▸ h)

theorem lt_of_roots_lt (hS : IsTConorm S) (hr : ∀ k, S (r (k + 1)) (r (k + 1)) = r k)
    {m k n l : ℕ} (h : mul S m (r k) < mul S n (r l)) : m * 2 ^ l < n * 2 ^ k := by
  by_contra hcon
  exact absurd (roots_le hS hr (not_lt.mp hcon)) (not_le.mpr h)

/-- Inverse additive generator built from dyadic roots. -/
noncomputable def gen (S : I → I → I) (r : ℕ → I) (u : ℝ) : I :=
  sSup {z | ∃ m k : ℕ, (m : ℝ) ≤ u * 2 ^ k ∧ z = mul S m (r k)}

theorem gen_lo {u : ℝ} {m k : ℕ} (h : (m : ℝ) ≤ u * 2 ^ k) :
    mul S m (r k) ≤ gen S r u :=
  le_csSup ⟨1, fun _ _ => unitInterval.le_one'⟩ ⟨m, k, h, rfl⟩

theorem gen_hi (hS : IsTConorm S) (hr : ∀ k, S (r (k + 1)) (r (k + 1)) = r k) {u : ℝ}
    (hu : 0 ≤ u) {n k : ℕ} (h : u * 2 ^ k ≤ (n : ℝ)) : gen S r u ≤ mul S n (r k) := by
  refine csSup_le ⟨mul S 0 (r 0), 0, 0, by simpa using hu, rfl⟩ ?_
  rintro _ ⟨m, l, hm, rfl⟩
  refine roots_le hS hr ?_
  have : (m : ℝ) * 2 ^ k ≤ n * 2 ^ l := by
    calc (m : ℝ) * 2 ^ k ≤ u * 2 ^ l * 2 ^ k := by gcongr
      _ = u * 2 ^ k * 2 ^ l := by ring
      _ ≤ n * 2 ^ l := by gcongr
  exact_mod_cast this

/-- Two elements with the same dyadic brackets are equal. -/
theorem le_of_brackets (hS : IsTConorm S) (hc : Continuous fun p : I × I => S p.1 p.2)
    (hr : ∀ k, S (r (k + 1)) (r (k + 1)) = r k) {A B : I} {k₀ : ℕ} (hA : r k₀ ≤ A)
    (h : ∀ k, ∃ m, mul S m (r k) ≤ A ∧ B ≤ mul S (m + 2) (r k)) : B ≤ A := by
  refine ge_of_tendsto' (hS.roots_tendsto hc hr hA) fun k => ?_
  obtain ⟨m, h1, h2⟩ := h (k + 1)
  rw [hS.mul_add, hS.mul_two, hr] at h2
  exact h2.trans (hS.mono_left _ h1)

theorem exists_two_pow {u : ℝ} (hu : 0 < u) (C : ℝ) : ∃ k : ℕ, C ≤ u * 2 ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / u) (one_lt_two : (1 : ℝ) < 2)
  exact ⟨k, by rw [mul_comm]; exact ((div_lt_iff₀ hu).mp hk).le⟩

/-- Around a non-idempotent `x` there is an open interval on which `S` has an additive generator. -/
theorem exists_generator (hS : IsTConorm S) (hc : Continuous fun p : I × I => S p.1 p.2)
    (hN : NoNilpotent S) (hx : S x x ≠ x) : ∃ (g : ℝ → I) (L R : I),
      S L L = L ∧ S R R = R ∧ x ∈ Set.Ioo L R ∧
      (∀ u, 0 < u → g u ∈ Set.Ioo L R) ∧
      (∀ y, y ∈ Set.Ioo L R → ∃ u, 0 < u ∧ g u = y) ∧
      (∀ u v, 0 < u → u < v → g u < g v) ∧
      (∀ u v, 0 < u → 0 < v → S (g u) (g v) = g (u + v)) := by
  obtain ⟨r, hr0, hr⟩ := hS.exists_roots hc x
  have hni := roots_not_idem hS hr0 hr hx
  have hstrict : ∀ k, StrictMono fun n => mul S n (r k) := fun k => mul_strictMono hS hN (hni k)
  have lo : ∀ {u : ℝ} {m k : ℕ}, (m : ℝ) ≤ u * 2 ^ k → mul S m (r k) ≤ gen S r u :=
    fun h => gen_lo h
  have hi : ∀ {u : ℝ}, 0 ≤ u → ∀ {n k : ℕ}, u * 2 ^ k ≤ (n : ℝ) → gen S r u ≤ mul S n (r k) :=
    fun hu _ _ h => gen_hi hS hr hu h
  have one : ∀ k, mul S 1 (r k) = r k := fun k => hS.mul_one _
  have start : ∀ {u : ℝ}, 0 < u → ∃ k, r k ≤ gen S r u := fun hu => by
    obtain ⟨k, hk⟩ := exists_two_pow hu 1
    exact ⟨k, by rw [← one k]; exact lo (by simpa using hk)⟩
  have hbL : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨m, rfl⟩; exact unitInterval.nonneg'⟩
  have hbR : BddAbove (Set.range fun m => mul S m x) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact unitInterval.le_one'⟩
  have hrlt : ∀ k, r (k + 1) < r k := fun k => by
    have := hstrict (k + 1) (show 1 < 2 by norm_num)
    simp only [hS.mul_one, hS.mul_two, hr] at this
    exact this
  have hLlt : ∀ k, (⨅ k, r k) < r k := fun k => (ciInf_le hbL (k + 1)).trans_lt (hrlt k)
  have hltR : ∀ m, mul S m x < ⨆ m, mul S m x := fun m =>
    (hr0 ▸ hstrict 0 (Nat.lt_succ_self m)).trans_le (le_ciSup hbR (m + 1))
  refine ⟨gen S r, ⨅ k, r k, ⨆ m, mul S m x, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have ht : Tendsto r atTop (𝓝 (⨅ k, r k)) := tendsto_atTop_ciInf (hS.roots_anti hr) hbL
    have h1 : Tendsto (fun k => r (k + 1)) atTop (𝓝 (⨅ k, r k)) :=
      ht.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => S (r (k + 1)) (r (k + 1))) atTop
        (𝓝 (S (⨅ k, r k) (⨅ k, r k))) :=
      (hc.tendsto (⨅ k, r k, ⨅ k, r k)).comp (h1.prodMk_nhds h1)
    simp only [hr] at h2
    exact tendsto_nhds_unique h2 ht
  · refine le_antisymm ?_ (hS.le_left _ _)
    have ht : Tendsto (fun m => mul S m x) atTop (𝓝 (⨆ m, mul S m x)) :=
      tendsto_atTop_ciSup (fun a b hab => hS.mul_le hab x) hbR
    have h2 : Tendsto (fun m => S (mul S m x) (mul S m x)) atTop
        (𝓝 (S (⨆ m, mul S m x) (⨆ m, mul S m x))) :=
      (hc.tendsto (⨆ m, mul S m x, ⨆ m, mul S m x)).comp (ht.prodMk_nhds ht)
    refine le_of_tendsto' h2 fun m => ?_
    rw [← hS.mul_add]; exact le_ciSup hbR (m + m)
  · rw [← hr0]; exact hLlt 0
  · have := hltR 1; rwa [hS.mul_one] at this
  · intro u hu
    obtain ⟨k, hk⟩ := start hu
    obtain ⟨n, hn⟩ := exists_nat_ge u
    refine ⟨(hLlt k).trans_le hk, (hi hu.le (n := n) (k := 0) (by simpa using hn)).trans_lt ?_⟩
    rw [hr0]; exact hltR n
  · rintro y ⟨hLy, hyR⟩
    obtain ⟨k₀, hk₀⟩ := exists_lt_of_ciInf_lt hLy
    obtain ⟨N, hNy⟩ := exists_lt_of_lt_ciSup hyR
    have hNy' : y < mul S N (r 0) := hr0.symm ▸ hNy
    set T : Set ℝ := {t | ∃ m k : ℕ, mul S m (r k) ≤ y ∧ t = (m : ℝ) / 2 ^ k} with hT
    have hTN : ∀ t ∈ T, ∀ n l : ℕ, y < mul S n (r l) → t ≤ (n : ℝ) / 2 ^ l := by
      rintro _ ⟨m, k, hm, rfl⟩ n l hn
      have h1 := lt_of_roots_lt hS hr (hm.trans_lt hn)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast h1.le
    have hbT : BddAbove T := ⟨_, fun t ht => hTN t ht N 0 hNy'⟩
    have hmem : ∀ m k : ℕ, mul S m (r k) ≤ y → (m : ℝ) / 2 ^ k ≤ sSup T := fun m k hm =>
      le_csSup hbT ⟨m, k, hm, rfl⟩
    have hpos : 0 < sSup T := by
      refine lt_of_lt_of_le ?_ (hmem 1 k₀ (by rw [one]; exact hk₀.le))
      positivity
    refine ⟨sSup T, hpos, ?_⟩
    have key : ∀ k, ∃ m, (mul S m (r k) ≤ y ∧ y ≤ mul S (m + 2) (r k)) ∧
        (mul S m (r k) ≤ gen S r (sSup T) ∧ gen S r (sSup T) ≤ mul S (m + 2) (r k)) := by
      intro k
      have hex : ∃ M, y < mul S M (r k) := by
        refine ⟨N * 2 ^ k, ?_⟩
        have := roots_common hS hr N 0 k
        rw [Nat.zero_add] at this
        rw [← this]; exact hNy'
      classical
      obtain ⟨M, hM, hmin⟩ : ∃ M, y < mul S M (r k) ∧ ∀ n, n < M → mul S n (r k) ≤ y :=
        ⟨Nat.find hex, Nat.find_spec hex, fun n hn => not_lt.mp (Nat.find_min hex hn)⟩
      have hM0 : M ≠ 0 := by
        rintro rfl; exact absurd hM (not_lt.mpr unitInterval.nonneg')
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM0
      have hm : mul S m (r k) ≤ y := hmin m (Nat.lt_succ_self m)
      have hup : sSup T ≤ ((m + 1 : ℕ) : ℝ) / 2 ^ k :=
        csSup_le ⟨_, m, k, hm, rfl⟩ fun t ht => hTN t ht (m + 1) k hM
      refine ⟨m, ⟨hm, hM.le.trans (hS.mul_le (by omega) _)⟩, lo ?_,
        (hi hpos.le (n := m + 1) ?_).trans (hS.mul_le (by omega) _)⟩
      · exact (div_le_iff₀ (by positivity)).mp (hmem m k hm)
      · exact (le_div_iff₀ (by positivity)).mp hup
    obtain ⟨k₁, hk₁⟩ := start hpos
    refine le_antisymm ?_ ?_
    · exact le_of_brackets hS hc hr hk₀.le fun k => by
        obtain ⟨m, h1, h2⟩ := key k; exact ⟨m, h1.1, h2.2⟩
    · exact le_of_brackets hS hc hr hk₁ fun k => by
        obtain ⟨m, h1, h2⟩ := key k; exact ⟨m, h2.1, h1.2⟩
  · intro u v hu huv
    obtain ⟨k, hk⟩ := exists_two_pow (sub_pos.mpr huv) 2
    have h2 : (0 : ℝ) ≤ u * 2 ^ k := by positivity
    have h3 := Nat.ceil_lt_add_one h2
    calc gen S r u ≤ mul S ⌈u * 2 ^ k⌉₊ (r k) := hi hu.le (Nat.le_ceil _)
      _ < mul S (⌈u * 2 ^ k⌉₊ + 1) (r k) := hstrict k (Nat.lt_succ_self _)
      _ ≤ gen S r v := lo (by push_cast; nlinarith)
  · intro u v hu hv
    have key : ∀ k, ∃ m,
        (mul S m (r k) ≤ S (gen S r u) (gen S r v) ∧
          S (gen S r u) (gen S r v) ≤ mul S (m + 2) (r k)) ∧
        (mul S m (r k) ≤ gen S r (u + v) ∧ gen S r (u + v) ≤ mul S (m + 2) (r k)) := by
      intro k
      have hu0 : (0 : ℝ) ≤ u * 2 ^ k := by positivity
      have hv0 : (0 : ℝ) ≤ v * 2 ^ k := by positivity
      have u1 := Nat.floor_le hu0
      have u2 := (Nat.lt_floor_add_one (u * 2 ^ k)).le
      have v1 := Nat.floor_le hv0
      have v2 := (Nat.lt_floor_add_one (v * 2 ^ k)).le
      set m := ⌊u * 2 ^ k⌋₊
      set n := ⌊v * 2 ^ k⌋₊
      refine ⟨m + n, ⟨?_, ?_⟩, lo ?_, hi (by positivity) ?_⟩
      · rw [hS.mul_add]; exact hS.mono₂ (lo u1) (lo v1)
      · rw [show m + n + 2 = (m + 1) + (n + 1) by ring, hS.mul_add]
        exact hS.mono₂ (hi hu.le (by push_cast; exact u2)) (hi hv.le (by push_cast; exact v2))
      · push_cast; linarith
      · push_cast; linarith
    obtain ⟨k₁, hk₁⟩ := start hu
    obtain ⟨k₂, hk₂⟩ := start (add_pos hu hv)
    refine le_antisymm ?_ ?_
    · exact le_of_brackets hS hc hr hk₂ fun k => by
        obtain ⟨m, h1, h2⟩ := key k; exact ⟨m, h2.1, h1.2⟩
    · exact le_of_brackets hS hc hr (hk₁.trans (hS.le_left _ _)) fun k => by
        obtain ⟨m, h1, h2⟩ := key k; exact ⟨m, h1.1, h2.2⟩

end generator

/-- The gaps of the set of idempotents of `S`. -/
def Gap (S : I → I → I) : Type :=
  {p : I × I // p.1 < p.2 ∧ S p.1 p.1 = p.1 ∧ S p.2 p.2 = p.2 ∧
    ∀ y, y ∈ Set.Ioo p.1 p.2 → S y y ≠ y}

/-- Representation (Mostert–Shields, Ling) in the case without nilpotent elements. -/
theorem exists_strictOrdinalSum (hS : IsTConorm S) (hc : Continuous fun p : I × I => S p.1 p.2)
    (hN : NoNilpotent S) : ∃ g : Gap S → ℝ → I,
      StrictOrdinalSum S (fun i => i.1.1) (fun i => i.1.2) g := by
  -- one generator per gap
  have hgap : ∀ i : Gap S, ∃ g : ℝ → I,
      (∀ u, 0 < u → g u ∈ Set.Ioo i.1.1 i.1.2) ∧
      (∀ y, y ∈ Set.Ioo i.1.1 i.1.2 → ∃ u, 0 < u ∧ g u = y) ∧
      (∀ u v, 0 < u → u < v → g u < g v) ∧
      (∀ u v, 0 < u → 0 < v → S (g u) (g v) = g (u + v)) := by
    rintro ⟨⟨p, q⟩, hpq, hp, hq, hni⟩
    obtain ⟨x, hx⟩ := exists_between hpq
    obtain ⟨g, L, R, hL, hR, hxLR, h1, h2, h3, h4⟩ := exists_generator hS hc hN (hni x hx)
    have noidem : ∀ y, y ∈ Set.Ioo L R → S y y ≠ y := fun y hy h => by
      obtain ⟨u, hu, rfl⟩ := h2 y hy
      rw [h4 u u hu hu] at h
      exact absurd h (h3 u (u + u) hu (by linarith)).ne'
    have eL : L = p := le_antisymm
      (not_lt.mp fun h => hni L ⟨h, hxLR.1.trans hx.2⟩ hL)
      (not_lt.mp fun h => noidem p ⟨h, hx.1.trans hxLR.2⟩ hp)
    have eR : R = q := le_antisymm
      (not_lt.mp fun h => noidem q ⟨hxLR.1.trans hx.2, h⟩ hq)
      (not_lt.mp fun h => hni R ⟨hx.1.trans hxLR.2, h⟩ hR)
    subst eL eR
    exact ⟨g, h1, h2, h3, h4⟩
  choose g h1 h2 h3 h4 using hgap
  have hmax : ∀ x y, x ≤ y → (∀ i : Gap S, x ∈ Set.Ioo i.1.1 i.1.2 → y ∉ Set.Ioo i.1.1 i.1.2) →
      S x y = y := by
    intro x y hxy hne
    by_cases hx : S x x = x
    · rw [hS.comm]; exact hS.absorb hc hx hxy
    · obtain ⟨g', L, R, hL, hR, hxLR, k1, k2, k3, k4⟩ := exists_generator hS hc hN hx
      have noidem : ∀ z, z ∈ Set.Ioo L R → S z z ≠ z := fun z hz h => by
        obtain ⟨u, hu, rfl⟩ := k2 z hz
        rw [k4 u u hu hu] at h
        exact absurd h (k3 u (u + u) hu (by linarith)).ne'
      have hy := hne ⟨(L, R), hxLR.1.trans hxLR.2, hL, hR, noidem⟩ hxLR
      have hRy : R ≤ y := not_lt.mp fun h => hy ⟨hxLR.1.trans_le hxy, h⟩
      refine le_antisymm ?_ (hS.le_right _ _)
      calc S x y ≤ S R y := hS.mono_left _ hxLR.2.le
        _ = S y R := hS.comm _ _
        _ = y := hS.absorb hc hR hRy
  refine ⟨g, h1, h2, h3, ?_, h4, ?_⟩
  · rintro ⟨⟨p, q⟩, hpq, hp, hq, hni⟩ ⟨⟨p', q'⟩, hpq', hp', hq', hni'⟩ x ⟨hx1, hx2⟩ ⟨hx3, hx4⟩
    have e1 : p = p' := le_antisymm
      (not_lt.mp fun h => hni' p ⟨h, hx1.trans hx4⟩ hp)
      (not_lt.mp fun h => hni p' ⟨h, hx3.trans hx2⟩ hp')
    have e2 : q = q' := le_antisymm
      (not_lt.mp fun h => hni q' ⟨hx1.trans hx4, h⟩ hq')
      (not_lt.mp fun h => hni' q ⟨hx3.trans hx2, h⟩ hq)
    subst e1 e2; rfl
  · intro x y hne
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]; exact hmax x y hxy hne
    · rw [max_eq_left hxy, hS.comm]
      exact hmax y x hxy fun i hy hx => hne i hx hy

/-! ### Existence of solutions -/

section existence

variable {ι : Type} {a b : ι → I} {g : ι → ℝ → I}

open Classical in
/-- Dilation by `lam`: multiplies generator values by `lam`, fixes the idempotents. -/
noncomputable def dil (g : ι → ℝ → I) (lam : ℝ) (x : I) : I :=
  if h : ∃ p : ι × ℝ, 0 < p.2 ∧ g p.1 p.2 = x then g h.choose.1 (lam * h.choose.2) else x

open Classical in
/-- The least idempotent above `x`. -/
noncomputable def up (a b : ι → I) (x : I) : I :=
  if h : ∃ i, x ∈ Set.Ioo (a i) (b i) then b h.choose else x

namespace StrictOrdinalSum

variable (h : StrictOrdinalSum S a b g)
include h

theorem dil_g (lam : ℝ) {i : ι} {u : ℝ} (hu : 0 < u) : dil g lam (g i u) = g i (lam * u) := by
  have hex : ∃ p : ι × ℝ, 0 < p.2 ∧ g p.1 p.2 = g i u := ⟨(i, u), hu, rfl⟩
  unfold dil
  rw [dite_eq_left hex]
  obtain ⟨e1, e2⟩ := h.inj' hex.choose_spec.1 hu hex.choose_spec.2
  rw [e1, e2]

theorem dil_fixed (lam : ℝ) {x : I} (hx : Fixed a b x) : dil g lam x = x := by
  unfold dil
  rw [dite_eq_right]
  rintro ⟨p, hp, rfl⟩
  exact h.not_fixed hp hx

theorem up_mem {i : ι} {x : I} (hx : x ∈ Set.Ioo (a i) (b i)) : up a b x = b i := by
  have hex : ∃ i, x ∈ Set.Ioo (a i) (b i) := ⟨i, hx⟩
  unfold up
  rw [dite_eq_left hex, h.disj _ _ x hex.choose_spec hx]

omit h in
theorem up_fixed {x : I} (hx : Fixed a b x) : up a b x = x := by
  unfold up
  rw [dite_eq_right]
  rintro ⟨i, hi⟩
  exact hx i hi

theorem lt (i : ι) : a i < b i := (h.mem i 1 one_pos).1.trans (h.mem i 1 one_pos).2

theorem fixed_right (i : ι) : Fixed a b (b i) := by
  intro j hj
  obtain ⟨z, hz1, hz2⟩ := exists_between (max_lt (h.lt i) hj.1)
  have hij := h.disj i j z ⟨(le_max_left _ _).trans_lt hz1, hz2⟩
    ⟨(le_max_right _ _).trans_lt hz1, hz2.trans hj.2⟩
  subst hij
  exact lt_irrefl _ hj.2

theorem fixed_left (i : ι) : Fixed a b (a i) := by
  intro j hj
  obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min (h.lt i) hj.2)
  have hij := h.disj i j z ⟨hz1, hz2.trans_le (min_le_left _ _)⟩
    ⟨hj.1.trans hz1, hz2.trans_le (min_le_right _ _)⟩
  subst hij
  exact lt_irrefl _ hj.1

theorem fixed_up (x : I) : Fixed a b (up a b x) := by
  rcases h.fixed_or x with hx | ⟨i, u, hu, rfl⟩
  · rw [up_fixed hx]; exact hx
  · rw [h.up_mem (h.mem i u hu)]; exact h.fixed_right i

theorem up_le {x p : I} (hxp : x ≤ p) (hp : Fixed a b p) : up a b x ≤ p := by
  rcases h.fixed_or x with hx | ⟨i, u, hu, rfl⟩
  · rwa [up_fixed hx]
  · rw [h.up_mem (h.mem i u hu)]
    exact not_lt.mp fun hlt => hp i ⟨(h.mem i u hu).1.trans_le hxp, hlt⟩

theorem le_up (x : I) : x ≤ up a b x := by
  rcases h.fixed_or x with hx | ⟨i, u, hu, rfl⟩
  · rw [up_fixed hx]
  · rw [h.up_mem (h.mem i u hu)]; exact (h.mem i u hu).2.le

theorem dil_le_up {lam : ℝ} (hl : 0 < lam) (x : I) : dil g lam x ≤ up a b x := by
  rcases h.fixed_or x with hx | ⟨i, u, hu, rfl⟩
  · rw [up_fixed hx, h.dil_fixed lam hx]
  · rw [h.up_mem (h.mem i u hu), h.dil_g lam hu]; exact (h.mem i _ (mul_pos hl hu)).2.le

theorem fixed_le_dil {lam : ℝ} (hl : 0 < lam) {p y : I} (hpy : p ≤ y) (hp : Fixed a b p) :
    p ≤ dil g lam y := by
  rcases h.fixed_or y with hy | ⟨i, u, hu, rfl⟩
  · rwa [h.dil_fixed lam hy]
  · rw [h.dil_g lam hu]
    have : p ≤ a i := not_lt.mp fun hlt => hp i ⟨hlt, hpy.trans_lt (h.mem i u hu).2⟩
    exact this.trans (h.mem i _ (mul_pos hl hu)).1.le

theorem dil_mono {lam : ℝ} (hl : 0 < lam) {x y : I} (hxy : x ≤ y) :
    dil g lam x ≤ dil g lam y := by
  rcases h.fixed_or x with hx | ⟨i, u, hu, rfl⟩
  · rw [h.dil_fixed lam hx]; exact h.fixed_le_dil hl hxy hx
  · by_cases hy : y ∈ Set.Ioo (a i) (b i)
    · obtain ⟨v, hv, rfl⟩ := h.surj i y hy
      have huv : u ≤ v := not_lt.mp fun hlt => absurd (h.strictMono i v u hv hlt) (not_lt.mpr hxy)
      rw [h.dil_g lam hu, h.dil_g lam hv]
      exact h.le_of_le (mul_pos hl hu) (by gcongr)
    · have hby : b i ≤ y := not_lt.mp fun hlt => hy ⟨(h.mem i u hu).1.trans_le hxy, hlt⟩
      refine (h.dil_le_up hl _).trans ?_
      rw [h.up_mem (h.mem i u hu)]
      exact h.fixed_le_dil hl hby (h.fixed_right i)

theorem up_mono {x y : I} (hxy : x ≤ y) : up a b x ≤ up a b y :=
  h.up_le (hxy.trans (h.le_up y)) (h.fixed_up y)

theorem dil_dil (lam : ℝ) {mu : ℝ} (hm : 0 < mu) (x : I) :
    dil g lam (dil g mu x) = dil g (lam * mu) x := by
  rcases h.fixed_or x with hx | ⟨i, u, hu, rfl⟩
  · rw [h.dil_fixed mu hx, h.dil_fixed lam hx, h.dil_fixed _ hx]
  · rw [h.dil_g mu hu, h.dil_g lam (mul_pos hm hu), h.dil_g _ hu, mul_assoc]

theorem dil_one (x : I) : dil g 1 x = x := by
  rcases h.fixed_or x with hx | ⟨i, u, hu, rfl⟩
  · exact h.dil_fixed 1 hx
  · rw [h.dil_g 1 hu, one_mul]

theorem up_dil {lam : ℝ} (hl : 0 < lam) (x : I) : up a b (dil g lam x) = up a b x := by
  rcases h.fixed_or x with hx | ⟨i, u, hu, rfl⟩
  · rw [h.dil_fixed lam hx]
  · rw [h.dil_g lam hu, h.up_mem (h.mem i _ (mul_pos hl hu)), h.up_mem (h.mem i u hu)]

theorem dil_up (lam : ℝ) (x : I) : dil g lam (up a b x) = up a b x :=
  h.dil_fixed lam (h.fixed_up x)

theorem dil_le_dil {lam mu : ℝ} (hl : 0 < lam) (hlm : lam ≤ mu) (x : I) :
    dil g lam x ≤ dil g mu x := by
  rcases h.fixed_or x with hx | ⟨i, u, hu, rfl⟩
  · rw [h.dil_fixed lam hx, h.dil_fixed mu hx]
  · rw [h.dil_g lam hu, h.dil_g mu hu]
    exact h.le_of_le (mul_pos hl hu) (by gcongr)

theorem fixed_zero : Fixed a b 0 := fun _ hi => absurd hi.1 (not_lt.mpr unitInterval.nonneg')

theorem fixed_one : Fixed a b 1 := fun _ hi => absurd hi.2 (not_lt.mpr unitInterval.le_one')

end StrictOrdinalSum

open Classical in
/-- Values of the solution when both arguments are at least `b i₀`. -/
noncomputable def hh (a b : ι → I) (i₀ : ι) (x y : I) : I :=
  if x = b i₀ then up a b y else if y = b i₀ then up a b x else 1

open Classical in
/-- A left-continuous uninorm with neutral element `g i₀ c` that is distributive over `S`. -/
noncomputable def sol (a b : ι → I) (g : ι → ℝ → I) (i₀ : ι) (c : ℝ) (x y : I) : I :=
  if h : ∃ v, 0 < v ∧ g i₀ v = y then dil g (h.choose / c) x
  else if h : ∃ v, 0 < v ∧ g i₀ v = x then dil g (h.choose / c) y
  else if x ≤ a i₀ then (if y ≤ a i₀ then 0 else up a b x)
  else (if y ≤ a i₀ then up a b y else hh a b i₀ x y)

namespace StrictOrdinalSum

variable (h : StrictOrdinalSum S a b g) {i₀ : ι} {c : ℝ} (hc0 : 0 < c)
include h

theorem cls (i₀ : ι) (y : I) : (∃ v, 0 < v ∧ g i₀ v = y) ∨ y ≤ a i₀ ∨ b i₀ ≤ y := by
  by_cases h1 : y ≤ a i₀
  · exact Or.inr (Or.inl h1)
  · by_cases h2 : b i₀ ≤ y
    · exact Or.inr (Or.inr h2)
    · exact Or.inl (h.surj i₀ y ⟨not_le.mp h1, not_le.mp h2⟩)

theorem notM_L {y : I} (hy : y ≤ a i₀) : ¬ ∃ v, 0 < v ∧ g i₀ v = y := by
  rintro ⟨v, hv, rfl⟩; exact absurd (h.mem i₀ v hv).1 (not_lt.mpr hy)

theorem notM_H {y : I} (hy : b i₀ ≤ y) : ¬ ∃ v, 0 < v ∧ g i₀ v = y := by
  rintro ⟨v, hv, rfl⟩; exact absurd (h.mem i₀ v hv).2 (not_lt.mpr hy)

theorem notL_H {y : I} (hy : b i₀ ≤ y) : ¬ y ≤ a i₀ :=
  not_le.mpr ((h.lt i₀).trans_le hy)

theorem sol_right (x : I) {v : ℝ} (hv : 0 < v) :
    sol a b g i₀ c x (g i₀ v) = dil g (v / c) x := by
  have hex : ∃ w, 0 < w ∧ g i₀ w = g i₀ v := ⟨v, hv, rfl⟩
  unfold sol
  rw [dite_eq_left hex, h.inj hex.choose_spec.1 hv hex.choose_spec.2]

theorem sol_LL {x y : I} (hx : x ≤ a i₀) (hy : y ≤ a i₀) : sol a b g i₀ c x y = 0 := by
  unfold sol; rw [dite_eq_right (h.notM_L hy), dite_eq_right (h.notM_L hx), ite_eq_left hx, ite_eq_left hy]

theorem sol_LH {x y : I} (hx : x ≤ a i₀) (hy : b i₀ ≤ y) : sol a b g i₀ c x y = up a b x := by
  unfold sol
  rw [dite_eq_right (h.notM_H hy), dite_eq_right (h.notM_L hx), ite_eq_left hx, ite_eq_right (h.notL_H hy)]

theorem sol_HL {x y : I} (hx : b i₀ ≤ x) (hy : y ≤ a i₀) : sol a b g i₀ c x y = up a b y := by
  unfold sol
  rw [dite_eq_right (h.notM_L hy), dite_eq_right (h.notM_H hx), ite_eq_right (h.notL_H hx), ite_eq_left hy]

theorem sol_HH {x y : I} (hx : b i₀ ≤ x) (hy : b i₀ ≤ y) :
    sol a b g i₀ c x y = hh a b i₀ x y := by
  unfold sol
  rw [dite_eq_right (h.notM_H hy), dite_eq_right (h.notM_H hx), ite_eq_right (h.notL_H hx), ite_eq_right (h.notL_H hy)]

theorem up_b : up a b (b i₀) = b i₀ := up_fixed (h.fixed_right i₀)

theorem up_ne {x : I} (hx : b i₀ ≤ x) (hxb : x ≠ b i₀) : up a b x ≠ b i₀ := fun he =>
  hxb (le_antisymm ((h.le_up x).trans_eq he) hx)

theorem hh_left (y : I) : hh a b i₀ (b i₀) y = up a b y := by unfold hh; rw [ite_eq_left rfl]

theorem hh_right (x : I) : hh a b i₀ x (b i₀) = up a b x := by
  by_cases hx : x = b i₀
  · rw [hx, h.hh_left]
  · unfold hh; rw [ite_eq_right hx, ite_eq_left rfl]

theorem hh_one {x y : I} (hx : x ≠ b i₀) (hy : y ≠ b i₀) : hh a b i₀ x y = 1 := by
  unfold hh; rw [ite_eq_right hx, ite_eq_right hy]

theorem hh_comm (x y : I) : hh a b i₀ x y = hh a b i₀ y x := by
  by_cases hx : x = b i₀
  · rw [hx, h.hh_left, h.hh_right]
  · by_cases hy : y = b i₀
    · rw [hy, h.hh_left, h.hh_right]
    · rw [h.hh_one hx hy, h.hh_one hy hx]

theorem hh_ge {x y : I} (hx : b i₀ ≤ x) (hy : b i₀ ≤ y) : b i₀ ≤ hh a b i₀ x y := by
  by_cases hxb : x = b i₀
  · rw [hxb, h.hh_left]; exact hy.trans (h.le_up y)
  · by_cases hyb : y = b i₀
    · rw [hyb, h.hh_right]; exact hx.trans (h.le_up x)
    · rw [h.hh_one hxb hyb]; exact unitInterval.le_one'

theorem hh_assoc {x y z : I} (hx : b i₀ ≤ x) (hy : b i₀ ≤ y) (hz : b i₀ ≤ z) :
    hh a b i₀ (hh a b i₀ x y) z = hh a b i₀ x (hh a b i₀ y z) := by
  have up_up : ∀ w, up a b (up a b w) = up a b w := fun w => up_fixed (h.fixed_up w)
  have up1 : up a b (1 : I) = 1 := up_fixed h.fixed_one
  have ne1 : ∀ w, b i₀ ≤ w → w ≠ b i₀ → (1 : I) ≠ b i₀ := fun w hw hwb he =>
    hwb (le_antisymm (he ▸ unitInterval.le_one') hw)
  by_cases hxb : x = b i₀
  · rw [hxb, h.hh_left, h.hh_left]
    by_cases hyb : y = b i₀
    · rw [hyb, h.up_b, h.hh_left, up_up]
    · by_cases hzb : z = b i₀
      · rw [hzb, h.hh_right, h.hh_right]
      · rw [h.hh_one (h.up_ne hy hyb) hzb, h.hh_one hyb hzb, up1]
  · by_cases hyb : y = b i₀
    · rw [hyb, h.hh_right, h.hh_left]
      by_cases hzb : z = b i₀
      · rw [hzb, h.hh_right, h.up_b, h.hh_right, up_up]
      · rw [h.hh_one (h.up_ne hx hxb) hzb, h.hh_one hxb (h.up_ne hz hzb)]
    · rw [h.hh_one hxb hyb]
      by_cases hzb : z = b i₀
      · rw [hzb, h.hh_right, h.hh_right, up1, h.hh_one hxb (h.up_ne hy hyb)]
      · rw [h.hh_one (ne1 x hx hxb) hzb, h.hh_one hyb hzb, h.hh_one hxb (ne1 x hx hxb)]

theorem hh_mono {x y z : I} (hy : b i₀ ≤ y) (hyz : y ≤ z) :
    hh a b i₀ x y ≤ hh a b i₀ x z := by
  by_cases hxb : x = b i₀
  · rw [hxb, h.hh_left, h.hh_left]; exact h.up_mono hyz
  · by_cases hyb : y = b i₀
    · rw [hyb, h.hh_right]
      by_cases hzb : z = b i₀
      · rw [hzb, h.hh_right]
      · rw [h.hh_one hxb hzb]; exact unitInterval.le_one'
    · rw [h.hh_one hxb hyb,
        h.hh_one hxb fun he => hyb (le_antisymm (hyz.trans_eq he) hy)]

theorem dil_ne {lam : ℝ} (hl : 0 < lam) {x : I} (hx : x ≠ b i₀) : dil g lam x ≠ b i₀ := by
  intro he
  have h1 := h.dil_dil lam⁻¹ hl x
  rw [he, h.dil_fixed _ (h.fixed_right i₀), inv_mul_cancel₀ hl.ne', h.dil_one] at h1
  exact hx h1.symm

theorem hh_dil {lam : ℝ} (hl : 0 < lam) (x y : I) :
    hh a b i₀ (dil g lam x) y = dil g lam (hh a b i₀ x y) := by
  by_cases hxb : x = b i₀
  · rw [hxb, h.dil_fixed lam (h.fixed_right i₀), h.hh_left, h.dil_up]
  · by_cases hyb : y = b i₀
    · rw [hyb, h.hh_right, h.hh_right, h.up_dil hl, h.dil_up]
    · rw [h.hh_one (h.dil_ne hl hxb) hyb, h.hh_one hxb hyb, h.dil_fixed lam h.fixed_one]

theorem sol_left {v : ℝ} (hv : 0 < v) (y : I) :
    sol a b g i₀ c (g i₀ v) y = dil g (v / c) y := by
  by_cases hy : ∃ w, 0 < w ∧ g i₀ w = y
  · obtain ⟨w, hw, rfl⟩ := hy
    rw [h.sol_right _ hw, h.dil_g _ hv, h.dil_g _ hw]
    congr 1; ring
  · have hex : ∃ w, 0 < w ∧ g i₀ w = g i₀ v := ⟨v, hv, rfl⟩
    unfold sol
    rw [dite_eq_right hy, dite_eq_left hex, h.inj hex.choose_spec.1 hv hex.choose_spec.2]

theorem sol_comm (x y : I) : sol a b g i₀ c x y = sol a b g i₀ c y x := by
  rcases h.cls i₀ x with ⟨u, hu, rfl⟩ | hx | hx
  · rw [h.sol_left hu, h.sol_right _ hu]
  · rcases h.cls i₀ y with ⟨v, hv, rfl⟩ | hy | hy
    · rw [h.sol_right _ hv, h.sol_left hv]
    · rw [h.sol_LL hx hy, h.sol_LL hy hx]
    · rw [h.sol_LH hx hy, h.sol_HL hy hx]
  · rcases h.cls i₀ y with ⟨v, hv, rfl⟩ | hy | hy
    · rw [h.sol_right _ hv, h.sol_left hv]
    · rw [h.sol_HL hx hy, h.sol_LH hy hx]
    · rw [h.sol_HH hx hy, h.sol_HH hy hx, h.hh_comm]

theorem dil_L {lam : ℝ} (hl : 0 < lam) {x : I} (hx : x ≤ a i₀) : dil g lam x ≤ a i₀ := by
  rw [← h.dil_fixed lam (h.fixed_left i₀)]; exact h.dil_mono hl hx

theorem dil_H {lam : ℝ} (hl : 0 < lam) {x : I} (hx : b i₀ ≤ x) : b i₀ ≤ dil g lam x :=
  h.fixed_le_dil hl hx (h.fixed_right i₀)

theorem up_L {x : I} (hx : x ≤ a i₀) : up a b x ≤ a i₀ := h.up_le hx (h.fixed_left i₀)

include hc0

theorem sol_dil {lam : ℝ} (hl : 0 < lam) (x y : I) :
    sol a b g i₀ c (dil g lam x) y = dil g lam (sol a b g i₀ c x y) := by
  rcases h.cls i₀ x with ⟨u, hu, rfl⟩ | hx | hx
  · rw [h.dil_g lam hu, h.sol_left (mul_pos hl hu), h.sol_left hu, h.dil_dil _ (div_pos hu hc0),
      mul_div_assoc]
  · rcases h.cls i₀ y with ⟨v, hv, rfl⟩ | hy | hy
    · rw [h.sol_right _ hv, h.sol_right _ hv, h.dil_dil _ hl, h.dil_dil _ (div_pos hv hc0),
        mul_comm]
    · rw [h.sol_LL (h.dil_L hl hx) hy, h.sol_LL hx hy, h.dil_fixed lam h.fixed_zero]
    · rw [h.sol_LH (h.dil_L hl hx) hy, h.sol_LH hx hy, h.up_dil hl, h.dil_up]
  · rcases h.cls i₀ y with ⟨v, hv, rfl⟩ | hy | hy
    · rw [h.sol_right _ hv, h.sol_right _ hv, h.dil_dil _ hl, h.dil_dil _ (div_pos hv hc0),
        mul_comm]
    · rw [h.sol_HL (h.dil_H hl hx) hy, h.sol_HL hx hy, h.dil_up]
    · rw [h.sol_HH (h.dil_H hl hx) hy, h.sol_HH hx hy, h.hh_dil hl]

theorem sol_dil_right {lam : ℝ} (hl : 0 < lam) (x y : I) :
    sol a b g i₀ c x (dil g lam y) = dil g lam (sol a b g i₀ c x y) := by
  rw [h.sol_comm, h.sol_dil hc0 hl, h.sol_comm]

theorem sol_assoc (x y z : I) :
    sol a b g i₀ c (sol a b g i₀ c x y) z = sol a b g i₀ c x (sol a b g i₀ c y z) := by
  have up_up : ∀ w, up a b (up a b w) = up a b w := fun w => up_fixed (h.fixed_up w)
  have up0 : up a b (0 : I) = 0 := up_fixed h.fixed_zero
  have z0 : (0 : I) ≤ a i₀ := unitInterval.nonneg'
  rcases h.cls i₀ y with ⟨v, hv, rfl⟩ | hy | hy
  · rw [h.sol_right _ hv, h.sol_left hv, h.sol_dil hc0 (div_pos hv hc0),
      h.sol_dil_right hc0 (div_pos hv hc0)]
  · rcases h.cls i₀ x with ⟨u, hu, rfl⟩ | hx | hx
    · rw [h.sol_left hu, h.sol_left hu, h.sol_dil hc0 (div_pos hu hc0)]
    · rcases h.cls i₀ z with ⟨w, hw, rfl⟩ | hz | hz
      · rw [h.sol_right _ hw, h.sol_right _ hw, h.sol_dil_right hc0 (div_pos hw hc0)]
      · rw [h.sol_LL hx hy, h.sol_LL hy hz, h.sol_LL z0 hz, h.sol_LL hx z0]
      · rw [h.sol_LL hx hy, h.sol_LH hy hz, h.sol_LH z0 hz, h.sol_LL hx (h.up_L hy), up0]
    · rcases h.cls i₀ z with ⟨w, hw, rfl⟩ | hz | hz
      · rw [h.sol_right _ hw, h.sol_right _ hw, h.sol_dil_right hc0 (div_pos hw hc0)]
      · rw [h.sol_HL hx hy, h.sol_LL hy hz, h.sol_LL (h.up_L hy) hz, h.sol_HL hx z0, up0]
      · rw [h.sol_HL hx hy, h.sol_LH hy hz, h.sol_LH (h.up_L hy) hz, h.sol_HL hx (h.up_L hy)]
  · rcases h.cls i₀ x with ⟨u, hu, rfl⟩ | hx | hx
    · rw [h.sol_left hu, h.sol_left hu, h.sol_dil hc0 (div_pos hu hc0)]
    · rcases h.cls i₀ z with ⟨w, hw, rfl⟩ | hz | hz
      · rw [h.sol_right _ hw, h.sol_right _ hw, h.sol_dil_right hc0 (div_pos hw hc0)]
      · rw [h.sol_LH hx hy, h.sol_HL hy hz, h.sol_LL (h.up_L hx) hz, h.sol_LL hx (h.up_L hz)]
      · rw [h.sol_LH hx hy, h.sol_HH hy hz, h.sol_LH (h.up_L hx) hz, h.sol_LH hx (h.hh_ge hy hz),
          up_up]
    · rcases h.cls i₀ z with ⟨w, hw, rfl⟩ | hz | hz
      · rw [h.sol_right _ hw, h.sol_right _ hw, h.sol_dil_right hc0 (div_pos hw hc0)]
      · rw [h.sol_HH hx hy, h.sol_HL hy hz, h.sol_HL (h.hh_ge hx hy) hz, h.sol_HL hx (h.up_L hz),
          up_up]
      · rw [h.sol_HH hx hy, h.sol_HH hy hz, h.sol_HH (h.hh_ge hx hy) hz,
          h.sol_HH hx (h.hh_ge hy hz), h.hh_assoc hx hy hz]

theorem sol_mono (x : I) {y z : I} (hyz : y ≤ z) :
    sol a b g i₀ c x y ≤ sol a b g i₀ c x z := by
  rcases h.cls i₀ x with ⟨u, hu, rfl⟩ | hx | hx
  · rw [h.sol_left hu, h.sol_left hu]; exact h.dil_mono (div_pos hu hc0) hyz
  · rcases h.cls i₀ y with ⟨v, hv, rfl⟩ | hy | hy
    · rcases h.cls i₀ z with ⟨w, hw, rfl⟩ | hz | hz
      · rw [h.sol_right _ hv, h.sol_right _ hw]
        have hvw : v ≤ w := not_lt.mp fun hlt =>
          absurd (h.strictMono i₀ w v hw hlt) (not_lt.mpr hyz)
        exact h.dil_le_dil (div_pos hv hc0) (by gcongr) x
      · exact absurd (hyz.trans hz) (not_le.mpr (h.mem i₀ v hv).1)
      · rw [h.sol_right _ hv, h.sol_LH hx hz]; exact h.dil_le_up (div_pos hv hc0) x
    · rw [h.sol_LL hx hy]; exact unitInterval.nonneg'
    · rcases h.cls i₀ z with ⟨w, hw, rfl⟩ | hz | hz
      · exact absurd (hy.trans hyz) (not_le.mpr (h.mem i₀ w hw).2)
      · exact absurd ((hy.trans hyz).trans hz) (not_le.mpr (h.lt i₀))
      · rw [h.sol_LH hx hy, h.sol_LH hx hz]
  · rcases h.cls i₀ z with ⟨w, hw, rfl⟩ | hz | hz
    · rcases h.cls i₀ y with ⟨v, hv, rfl⟩ | hy | hy
      · rw [h.sol_right _ hv, h.sol_right _ hw]
        have hvw : v ≤ w := not_lt.mp fun hlt =>
          absurd (h.strictMono i₀ w v hw hlt) (not_lt.mpr hyz)
        exact h.dil_le_dil (div_pos hv hc0) (by gcongr) x
      · rw [h.sol_HL hx hy, h.sol_right _ hw]
        exact (h.up_L hy).trans ((h.lt i₀).le.trans (h.dil_H (div_pos hw hc0) hx))
      · exact absurd (hy.trans hyz) (not_le.mpr (h.mem i₀ w hw).2)
    · rcases h.cls i₀ y with ⟨v, hv, rfl⟩ | hy | hy
      · exact absurd (hyz.trans hz) (not_le.mpr (h.mem i₀ v hv).1)
      · rw [h.sol_HL hx hy, h.sol_HL hx hz]; exact h.up_mono hyz
      · exact absurd ((hy.trans hyz).trans hz) (not_le.mpr (h.lt i₀))
    · rcases h.cls i₀ y with ⟨v, hv, rfl⟩ | hy | hy
      · rw [h.sol_right _ hv, h.sol_HH hx hz]
        by_cases hxb : x = b i₀
        · rw [hxb, h.dil_fixed _ (h.fixed_right i₀), h.hh_left]; exact hz.trans (h.le_up z)
        · by_cases hzb : z = b i₀
          · rw [hzb, h.hh_right]; exact h.dil_le_up (div_pos hv hc0) x
          · rw [h.hh_one hxb hzb]; exact unitInterval.le_one'
      · rw [h.sol_HL hx hy, h.sol_HH hx hz]
        exact (h.up_L hy).trans ((h.lt i₀).le.trans (h.hh_ge hx hz))
      · rw [h.sol_HH hx hy, h.sol_HH hx hz]; exact h.hh_mono hy hyz

theorem sol_isUninorm : IsUninorm (sol a b g i₀ c) (g i₀ c) where
  comm := h.sol_comm
  assoc := h.sol_assoc hc0
  mono := fun x _ _ hyz => h.sol_mono hc0 x hyz
  neutral := fun x => by rw [h.sol_right x hc0, div_self hc0.ne', h.dil_one]
  pos := lt_of_le_of_lt unitInterval.nonneg' (h.mem i₀ c hc0).1
  lt_one := lt_of_lt_of_le (h.mem i₀ c hc0).2 unitInterval.le_one'

omit hc0 in
theorem sol_explicit : Explicit (sol a b g i₀ c) a b g i₀ c := by
  refine ⟨fun i u v hu hv => ?_, fun x v hx hv => ?_⟩
  · rw [h.sol_right _ hv, h.dil_g _ hu]; congr 1; ring
  · rw [h.sol_right _ hv, h.dil_fixed _ hx]

omit hc0

/-- Left limits along `M`: for `y ∈ ]a, b]` the map `U x` is approached from inside the strip. -/
theorem sol_left_strip (hc0 : 0 < c) (x : I) {w : I} {v : ℝ} (hv : 0 < v)
    (hw : w < dil g (v / c) x) : ∃ v', 0 < v' ∧ v' < v ∧ w < dil g (v' / c) x := by
  rcases h.fixed_or x with hx | ⟨i, u, hu, rfl⟩
  · rw [h.dil_fixed _ hx] at hw
    exact ⟨v / 2, by positivity, by linarith, by rwa [h.dil_fixed _ hx]⟩
  · rw [h.dil_g _ hu] at hw
    by_cases hwi : w ∈ Set.Ioo (a i) (b i)
    · obtain ⟨s, hs, rfl⟩ := h.surj i w hwi
      have hsv : s < v / c * u := not_le.mp fun hle =>
        absurd (h.le_of_le (i := i) (mul_pos (div_pos hv hc0) hu) hle) (not_le.mpr hw)
      have h1 : s * c / u < v := by
        rw [div_lt_iff₀ hu]
        calc s * c < v / c * u * c := by gcongr
          _ = v * u := by field_simp
      have h0 : 0 < s * c / u := by positivity
      refine ⟨(s * c / u + v) / 2, by positivity, by linarith, ?_⟩
      rw [h.dil_g _ hu]
      refine h.strictMono i _ _ hs ?_
      have h2 : s * c / u < (s * c / u + v) / 2 := by linarith
      calc s = s * c / u / c * u := by field_simp
        _ < (s * c / u + v) / 2 / c * u := by gcongr
    · have hwa : w ≤ a i := not_lt.mp fun hlt =>
        hwi ⟨hlt, hw.trans (h.mem i _ (mul_pos (div_pos hv hc0) hu)).2⟩
      refine ⟨v / 2, by positivity, by linarith, ?_⟩
      rw [h.dil_g _ hu]
      exact hwa.trans_lt (h.mem i _ (by positivity)).1

theorem sol_left_up (hc0 : 0 < c) (x : I) {w : I} (hw : w < up a b x) :
    ∃ v, 0 < v ∧ w < dil g (v / c) x := by
  rcases h.fixed_or x with hx | ⟨i, u, hu, rfl⟩
  · rw [up_fixed hx] at hw
    exact ⟨1, one_pos, by rwa [h.dil_fixed _ hx]⟩
  · rw [h.up_mem (h.mem i u hu)] at hw
    by_cases hwi : w ∈ Set.Ioo (a i) (b i)
    · obtain ⟨s, hs, rfl⟩ := h.surj i w hwi
      refine ⟨(s + 1) * c / u, by positivity, ?_⟩
      rw [h.dil_g _ hu]
      refine h.strictMono i _ _ hs ?_
      calc s < s + 1 := by linarith
        _ = (s + 1) * c / u / c * u := by field_simp
    · have hwa : w ≤ a i := not_lt.mp fun hlt => hwi ⟨hlt, hw⟩
      refine ⟨1, one_pos, ?_⟩
      rw [h.dil_g _ hu]
      exact hwa.trans_lt (h.mem i _ (by positivity)).1

theorem up_left {y w : I} (hw : w < up a b y) : ∃ y', y' < y ∧ ∀ z, y' < z → z ≤ y →
    w < up a b z := by
  rcases h.fixed_or y with hy | ⟨i, u, hu, rfl⟩
  · rw [up_fixed hy] at hw
    exact ⟨w, hw, fun z hz _ => hz.trans_le (h.le_up z)⟩
  · refine ⟨a i, (h.mem i u hu).1, fun z hz hzy => ?_⟩
    rw [h.up_mem ⟨hz, hzy.trans_lt (h.mem i u hu).2⟩]
    rwa [h.up_mem (h.mem i u hu)] at hw

theorem sol_left_lim (hc0 : 0 < c) (x : I) {y w : I} (hw : w < sol a b g i₀ c x y) :
    ∃ y', y' < y ∧ ∀ z, y' < z → z ≤ y → w < sol a b g i₀ c x z := by
  rcases h.cls i₀ x with ⟨u, hu, rfl⟩ | hx | hx
  · -- a dilation is an order isomorphism
    rw [h.sol_left hu] at hw
    have hl : 0 < u / c := div_pos hu hc0
    have hi := inv_pos.mpr hl
    have hlt : ∀ z, dil g (u / c)⁻¹ w < z → w < dil g (u / c) z := fun z hz => by
      by_contra hcon
      have := h.dil_mono hi (not_lt.mp hcon)
      rw [h.dil_dil _ hl, inv_mul_cancel₀ hl.ne', h.dil_one] at this
      exact absurd hz (not_lt.mpr this)
    refine ⟨dil g (u / c)⁻¹ w, ?_, fun z hz _ => by rw [h.sol_left hu]; exact hlt z hz⟩
    by_contra hcon
    have := h.dil_mono hl (not_lt.mp hcon)
    rw [h.dil_dil _ hi, mul_inv_cancel₀ hl.ne', h.dil_one] at this
    exact absurd hw (not_lt.mpr this)
  all_goals
    have strip : ∀ z, a i₀ < z → z < b i₀ → ∃ v, 0 < v ∧ g i₀ v = z := fun z h1 h2 =>
      h.surj i₀ z ⟨h1, h2⟩
    -- the case `y ∈ M`
    have caseM : ∀ v, 0 < v → w < dil g (v / c) x →
        ∃ y', y' < g i₀ v ∧ ∀ z, y' < z → z ≤ g i₀ v → w < sol a b g i₀ c x z := by
      intro v hv hwv
      obtain ⟨v', hv', hlt, hwv'⟩ := h.sol_left_strip hc0 x hv hwv
      refine ⟨g i₀ v', h.strictMono i₀ v' v hv' hlt, fun z hz hzv => ?_⟩
      obtain ⟨t, ht, rfl⟩ := strip z ((h.mem i₀ v' hv').1.trans hz)
        (hzv.trans_lt (h.mem i₀ v hv).2)
      rw [h.sol_right _ ht]
      have hvt : v' ≤ t := not_lt.mp fun hl =>
        absurd (h.strictMono i₀ t v' ht hl) (not_lt.mpr hz.le)
      exact hwv'.trans_le (h.dil_le_dil (div_pos hv' hc0) (by gcongr) x)
    -- the case `y = b i₀`
    have caseB : sol a b g i₀ c x (b i₀) = up a b x → w < up a b x →
        ∃ y', y' < b i₀ ∧ ∀ z, y' < z → z ≤ b i₀ → w < sol a b g i₀ c x z := by
      intro heq hwu
      obtain ⟨v', hv', hwv'⟩ := h.sol_left_up hc0 x hwu
      refine ⟨g i₀ v', (h.mem i₀ v' hv').2, fun z hz hzb => ?_⟩
      rcases hzb.eq_or_lt with rfl | hlt
      · rwa [heq]
      · obtain ⟨t, ht, rfl⟩ := strip z ((h.mem i₀ v' hv').1.trans hz) hlt
        rw [h.sol_right _ ht]
        have hvt : v' ≤ t := not_lt.mp fun hl =>
          absurd (h.strictMono i₀ t v' ht hl) (not_lt.mpr hz.le)
        exact hwv'.trans_le (h.dil_le_dil (div_pos hv' hc0) (by gcongr) x)
  · rcases h.cls i₀ y with ⟨v, hv, rfl⟩ | hy | hy
    · rw [h.sol_right _ hv] at hw; exact caseM v hv hw
    · rw [h.sol_LL hx hy] at hw; exact absurd hw (not_lt.mpr unitInterval.nonneg')
    · rw [h.sol_LH hx hy] at hw
      rcases hy.eq_or_lt with rfl | hlt
      · exact caseB (h.sol_LH hx le_rfl) hw
      · exact ⟨b i₀, hlt, fun z hz _ => by rwa [h.sol_LH hx hz.le]⟩
  · rcases h.cls i₀ y with ⟨v, hv, rfl⟩ | hy | hy
    · rw [h.sol_right _ hv] at hw; exact caseM v hv hw
    · rw [h.sol_HL hx hy] at hw
      obtain ⟨y', h1, h2⟩ := h.up_left hw
      exact ⟨y', h1, fun z hz hzy => by rw [h.sol_HL hx (hzy.trans hy)]; exact h2 z hz hzy⟩
    · rw [h.sol_HH hx hy] at hw
      rcases hy.eq_or_lt with rfl | hlt
      · rw [h.hh_right] at hw
        exact caseB (by rw [h.sol_HH hx le_rfl, h.hh_right]) hw
      · by_cases hxb : x = b i₀
        · rw [hxb, h.hh_left] at hw
          obtain ⟨y', h1, h2⟩ := h.up_left hw
          refine ⟨Max.max y' (b i₀), max_lt h1 hlt, fun z hz hzy => ?_⟩
          rw [h.sol_HH hx ((le_max_right _ _).trans hz.le), hxb, h.hh_left]
          exact h2 z ((le_max_left _ _).trans_lt hz) hzy
        · rw [h.hh_one hxb hlt.ne'] at hw
          exact ⟨b i₀, hlt, fun z hz _ => by rwa [h.sol_HH hx hz.le, h.hh_one hxb hz.ne']⟩

end StrictOrdinalSum

end existence

/-- Left-continuity in the second variable; for a commutative `U` also in the first. -/
def LeftContinuous (U : I → I → I) : Prop :=
  ∀ x y, ContinuousWithinAt (fun z => U x z) (Set.Iic y) y

theorem StrictOrdinalSum.sol_leftContinuous {ι : Type} {a b : ι → I} {g : ι → ℝ → I}
    (h : StrictOrdinalSum S a b g) {i₀ : ι} {c : ℝ} (hc0 : 0 < c) :
    LeftContinuous (sol a b g i₀ c) := by
  intro x y
  refine tendsto_order.mpr ⟨fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨y', h1, h2⟩ := h.sol_left_lim hc0 x hw
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h1)] with z hz hz'
    exact h2 z hz' hz
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (h.sol_mono hc0 x hz).trans_lt hw

/-! ### Final statements -/

/-- **Complete answer to Problem 15 (a) and (b)** for a uninorm `U` and a continuous t-conorm `S`:
`U` is conditionally distributive over `S` iff it is distributive over `S`, iff either `S = max`,
or `S` is an ordinal sum of strict t-conorms, the neutral element lies in a summand, and `U` acts
from that summand by dilations. There is no further condition on `U` beyond being a uninorm. -/
theorem characterization (hU : IsUninorm U e) (hS : IsTConorm S)
    (hc : Continuous fun p : I × I => S p.1 p.2) :
    (CondDistrib U S ↔ Distrib U S) ∧
    (Distrib U S ↔ (∀ x y, S x y = max x y) ∨
      ∃ (ι : Type) (a b : ι → I) (g : ι → ℝ → I) (i₀ : ι) (c : ℝ),
        StrictOrdinalSum S a b g ∧ 0 < c ∧ g i₀ c = e ∧ Explicit U a b g i₀ c) := by
  refine ⟨(equivalence hU hS hc).1, fun hD => ?_, ?_⟩
  · have hCD := (equivalence hU hS hc).1.mpr hD
    by_cases he : S e e = e
    · exact Or.inl ((idem_iff_max hU hS hc hCD).mp he)
    · obtain ⟨g, hg⟩ := exists_strictOrdinalSum hS hc
        (fun x n hn hx => no_nilpotent hU hS hc hCD hn hx)
      rcases hg.fixed_or e with hf | ⟨i₀, c, hc0, rfl⟩
      · exact absurd (hg.idem hf) he
      · exact Or.inr ⟨_, _, _, g, i₀, c, hg, hc0, rfl,
          (hg.distrib_iff_explicit hS hc hc0 hU).mp hD⟩
  · rintro (hmax | ⟨ι, a, b, g, i₀, c, hg, hc0, rfl, hE⟩)
    · intro x y z
      rw [hmax, hmax]
      rcases le_total y z with h | h
      · rw [max_eq_right h, max_eq_right (hU.mono _ _ _ h)]
      · rw [max_eq_left h, max_eq_left (hU.mono _ _ _ h)]
    · exact (hg.distrib_iff_explicit hS hc hc0 hU).mpr hE

/-- **Which `S` and `e` admit a solution.** -/
theorem exists_iff (hS : IsTConorm S) (hc : Continuous fun p : I × I => S p.1 p.2)
    (he0 : 0 < e) (he1 : e < 1) :
    (∃ U, IsUninorm U e ∧ CondDistrib U S) ↔
      (∀ x y, S x y = max x y) ∨ (S e e ≠ e ∧ NoNilpotent S) := by
  constructor
  · rintro ⟨U, hU, hD⟩
    by_cases he : S e e = e
    · exact Or.inl ((idem_iff_max hU hS hc hD).mp he)
    · exact Or.inr ⟨he, fun x n hn hx => no_nilpotent hU hS hc hD hn hx⟩
  · rintro (hmax | ⟨he, hN⟩)
    · -- the uninorm that is `max` on `[e,1]²` and `min` elsewhere
      have hU : IsUninorm (fun x y => if e ≤ x ∧ e ≤ y then max x y else min x y) e :=
        { comm := fun x y => by simp only [and_comm, max_comm, min_comm]
          assoc := fun x y z => by
            rcases le_or_gt e x with hx | hx <;> rcases le_or_gt e y with hy | hy <;>
              rcases le_or_gt e z with hz | hz
            · simp [hx, hy, hz, le_max_of_le_left, max_assoc]
            · have h1 : ¬ e ≤ min y z := not_le.mpr (min_lt_of_right_lt hz)
              simp only [hx, hy, not_le.mpr hz, h1, le_max_of_le_left hx, and_true, and_false,
                ite_true, ite_false]
              rw [min_eq_right (hz.le.trans hy), min_eq_right (hz.le.trans hx),
                min_eq_right (hz.le.trans (hx.trans (le_max_left _ _)))]
            · have h1 : ¬ e ≤ min x y := not_le.mpr (min_lt_of_right_lt hy)
              have h2 : ¬ e ≤ min y z := not_le.mpr (min_lt_of_left_lt hy)
              simp only [hx, not_le.mpr hy, h1, h2, and_false, false_and, ite_false]
              rw [min_assoc]
            · have h1 : ¬ e ≤ min x y := not_le.mpr (min_lt_of_right_lt hy)
              have h2 : ¬ e ≤ min y z := not_le.mpr (min_lt_of_left_lt hy)
              simp only [hx, not_le.mpr hy, h1, h2, and_false, false_and, ite_false]
              rw [min_assoc]
            · have h1 : ¬ e ≤ min x y := not_le.mpr (min_lt_of_left_lt hx)
              simp only [not_le.mpr hx, hy, hz, h1, and_true, false_and, ite_true, ite_false]
              rw [min_eq_left (hx.le.trans hy), min_eq_left (hx.le.trans hz),
                min_eq_left (hx.le.trans (hy.trans (le_max_left _ _)))]
            · have h1 : ¬ e ≤ min x y := not_le.mpr (min_lt_of_left_lt hx)
              simp only [not_le.mpr hx, not_le.mpr hz, h1, and_false, false_and, ite_false]
              rw [min_assoc]
            · have h1 : ¬ e ≤ min x y := not_le.mpr (min_lt_of_left_lt hx)
              simp only [not_le.mpr hx, not_le.mpr hy, h1, false_and, and_false, ite_false]
              rw [min_assoc]
            · have h1 : ¬ e ≤ min x y := not_le.mpr (min_lt_of_left_lt hx)
              simp only [not_le.mpr hx, not_le.mpr hy, h1, false_and, and_false, ite_false]
              rw [min_assoc]
          mono := fun x y z hyz => by
            show (if e ≤ x ∧ e ≤ y then max x y else min x y) ≤
              (if e ≤ x ∧ e ≤ z then max x z else min x z)
            split_ifs with h1 h2 h2
            · exact max_le_max le_rfl hyz
            · exact absurd ⟨h1.1, h1.2.trans hyz⟩ h2
            · exact (min_le_left _ _).trans (le_max_left _ _)
            · exact min_le_min le_rfl hyz
          neutral := fun x => by
            show (if e ≤ x ∧ e ≤ e then max x e else min x e) = x
            split_ifs with h1
            · exact max_eq_left h1.1
            · exact min_eq_left (not_le.mp fun h => h1 ⟨h, le_rfl⟩).le
          pos := he0
          lt_one := he1 }
      exact ⟨_, hU, (equivalence hU hS hc).1.mpr ((characterization hU hS hc).2.mpr (Or.inl hmax))⟩
    · obtain ⟨g, hg⟩ := exists_strictOrdinalSum hS hc hN
      rcases hg.fixed_or e with hf | ⟨i₀, c, hc0, rfl⟩
      · exact absurd (hg.idem hf) he
      · have hU := hg.sol_isUninorm (i₀ := i₀) hc0
        exact ⟨_, hU, (equivalence hU hS hc).1.mpr
          ((hg.distrib_iff_explicit hS hc hc0 hU).mpr hg.sol_explicit)⟩

/-- Off `S = max`, whenever a solution exists there is a left-continuous one. -/
theorem exists_leftContinuous (hS : IsTConorm S) (hc : Continuous fun p : I × I => S p.1 p.2)
    (he : S e e ≠ e) (hN : NoNilpotent S) :
    ∃ U, IsUninorm U e ∧ LeftContinuous U ∧ Distrib U S := by
  obtain ⟨g, hg⟩ := exists_strictOrdinalSum hS hc hN
  rcases hg.fixed_or e with hf | ⟨i₀, c, hc0, rfl⟩
  · exact absurd (hg.idem hf) he
  · have hU := hg.sol_isUninorm (i₀ := i₀) hc0
    exact ⟨_, hU, hg.sol_leftContinuous hc0,
      (hg.distrib_iff_explicit hS hc hc0 hU).mpr hg.sol_explicit⟩

/-! ### A continuous t-conorm with two strict summands -/

noncomputable def pl (x : I) : ℝ := 1 - 2 * min (x : ℝ) (1 / 2)
noncomputable def pr (x : I) : ℝ := 2 - 2 * max (x : ℝ) (1 / 2)

theorem pl_mem (x : I) : 0 ≤ pl x ∧ pl x ≤ 1 := by
  unfold pl
  have h0 := x.2.1
  constructor
  · linarith [min_le_right (x : ℝ) (1 / 2)]
  · linarith [le_min h0 (by norm_num : (0 : ℝ) ≤ 1 / 2)]

theorem pr_mem (x : I) : 0 ≤ pr x ∧ pr x ≤ 1 := by
  unfold pr
  have h1 := x.2.2
  constructor
  · linarith [max_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  · linarith [le_max_right (x : ℝ) (1 / 2)]

theorem val_eq (x : I) : (x : ℝ) = 1 - (pl x + pr x) / 2 := by
  unfold pl pr; linarith [min_add_max (x : ℝ) (1 / 2)]

theorem pl_or (x : I) : pl x = 0 ∨ pr x = 1 := by
  unfold pl pr
  rcases le_total (x : ℝ) (1 / 2) with h | h
  · right; rw [max_eq_right h]; norm_num
  · left; rw [min_eq_right h]; norm_num

/-- Ordinal sum of two probabilistic sums, on `[0,1/2]` and `[1/2,1]`. -/
noncomputable def S₂ (x y : I) : I :=
  ⟨1 - (pl x * pl y + pr x * pr y) / 2, by
    have a1 := pl_mem x; have a2 := pl_mem y; have a3 := pr_mem x; have a4 := pr_mem y
    constructor
    · nlinarith [(mul_le_mul a1.2 a2.2 a2.1 zero_le_one).trans_eq (one_mul 1), (mul_le_mul a3.2 a4.2 a4.1 zero_le_one).trans_eq (one_mul 1)]
    · nlinarith [mul_nonneg a1.1 a2.1, mul_nonneg a3.1 a4.1]⟩

theorem S₂_proj (x y : I) : pl (S₂ x y) = pl x * pl y ∧ pr (S₂ x y) = pr x * pr y := by
  have a1 := pl_mem x; have a2 := pl_mem y; have a3 := pr_mem x; have a4 := pr_mem y
  have hv : ((S₂ x y : I) : ℝ) = 1 - (pl x * pl y + pr x * pr y) / 2 := rfl
  have key : pl x * pl y = 0 ∨ pr x * pr y = 1 := by
    rcases pl_or x with h | h
    · left; rw [h, zero_mul]
    · rcases pl_or y with h' | h'
      · left; rw [h', mul_zero]
      · right; rw [h, h', mul_one]
  have b1 : pl x * pl y ≤ 1 := (mul_le_mul a1.2 a2.2 a2.1 zero_le_one).trans_eq (one_mul 1)
  have b2 : pr x * pr y ≤ 1 := (mul_le_mul a3.2 a4.2 a4.1 zero_le_one).trans_eq (one_mul 1)
  have b3 : 0 ≤ pl x * pl y := mul_nonneg a1.1 a2.1
  rcases key with h | h
  · have hge : (1 / 2 : ℝ) ≤ (S₂ x y : I) := by rw [hv, h]; linarith
    constructor
    · rw [h]; unfold pl; rw [min_eq_right hge]; norm_num
    · unfold pr at *; rw [max_eq_left hge, hv, h]; ring
  · have hle : ((S₂ x y : I) : ℝ) ≤ 1 / 2 := by rw [hv, h]; linarith
    constructor
    · unfold pl at *; rw [min_eq_left hle, hv, h]; ring
    · rw [h]; unfold pr; rw [max_eq_right hle]; norm_num

theorem S₂_isTConorm : IsTConorm S₂ where
  comm x y := Subtype.ext (by
    show 1 - (pl x * pl y + pr x * pr y) / 2 = 1 - (pl y * pl x + pr y * pr x) / 2; ring)
  assoc x y z := Subtype.ext (by
    show 1 - (pl (S₂ x y) * pl z + pr (S₂ x y) * pr z) / 2 =
      1 - (pl x * pl (S₂ y z) + pr x * pr (S₂ y z)) / 2
    rw [(S₂_proj x y).1, (S₂_proj x y).2, (S₂_proj y z).1, (S₂_proj y z).2]; ring)
  mono x y z hyz := by
    show 1 - (pl x * pl y + pr x * pr y) / 2 ≤ 1 - (pl x * pl z + pr x * pr z) / 2
    have h : (y : ℝ) ≤ z := hyz
    have h1 : pl z ≤ pl y := by unfold pl; linarith [min_le_min_right (1 / 2 : ℝ) h]
    have h2 : pr z ≤ pr y := by unfold pr; linarith [max_le_max_right (1 / 2 : ℝ) h]
    nlinarith [mul_le_mul_of_nonneg_left h1 (pl_mem x).1,
      mul_le_mul_of_nonneg_left h2 (pr_mem x).1]
  zero x := Subtype.ext (by
    show 1 - (pl x * pl 0 + pr x * pr 0) / 2 = (x : ℝ)
    have h1 : pl 0 = 1 := by unfold pl; norm_num
    have h2 : pr 0 = 1 := by unfold pr; norm_num
    rw [h1, h2, val_eq x]; ring)

theorem S₂_continuous : Continuous fun p : I × I => S₂ p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  unfold pl pr
  fun_prop

theorem S₂_mul (n : ℕ) (x : I) : pl (mul S₂ n x) = pl x ^ n ∧ pr (mul S₂ n x) = pr x ^ n := by
  induction n with
  | zero =>
    show pl 0 = _ ∧ pr 0 = _
    constructor
    · unfold pl; norm_num
    · unfold pr; norm_num
  | succ n ih =>
    show pl (S₂ (mul S₂ n x) x) = _ ∧ pr (S₂ (mul S₂ n x) x) = _
    rw [(S₂_proj _ _).1, (S₂_proj _ _).2, ih.1, ih.2, pow_succ, pow_succ]
    exact ⟨rfl, rfl⟩

theorem sq_eq_of_pow {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (h : t ^ n * t ^ n = t ^ n) : t * t = t := by
  rcases h0.eq_or_lt with rfl | hpos
  · ring
  rcases h1.eq_or_lt with rfl | hlt
  · ring
  · have hp : 0 < t ^ n := pow_pos hpos n
    have : t ^ n < 1 := pow_lt_one₀ h0 hlt (by omega)
    nlinarith

theorem S₂_noNilpotent : NoNilpotent S₂ := by
  intro x n hn hx
  have h1 := congrArg pl hx
  have h2 := congrArg pr hx
  rw [(S₂_proj _ _).1, (S₂_mul n x).1] at h1
  rw [(S₂_proj _ _).2, (S₂_mul n x).2] at h2
  refine Subtype.ext ?_
  show 1 - (pl x * pl x + pr x * pr x) / 2 = (x : ℝ)
  rw [sq_eq_of_pow (pl_mem x).1 (pl_mem x).2 hn h1, sq_eq_of_pow (pr_mem x).1 (pr_mem x).2 hn h2,
    val_eq x]

/-- `S₂` has two different strict summands (`1/4` and `3/4` are not idempotent, `1/2` is), and it
still has left-continuous distributive uninorms, with neutral element in either summand. -/
theorem two_summands :
    IsTConorm S₂ ∧ (Continuous fun p : I × I => S₂ p.1 p.2) ∧
    ∃ e₁ m e₂ : I, (e₁ : ℝ) = 1 / 4 ∧ (m : ℝ) = 1 / 2 ∧ (e₂ : ℝ) = 3 / 4 ∧
      S₂ e₁ e₁ ≠ e₁ ∧ S₂ m m = m ∧ S₂ e₂ e₂ ≠ e₂ ∧
      (∃ U, IsUninorm U e₁ ∧ LeftContinuous U ∧ Distrib U S₂) ∧
      (∃ U, IsUninorm U e₂ ∧ LeftContinuous U ∧ Distrib U S₂) := by
  refine ⟨S₂_isTConorm, S₂_continuous, ⟨1 / 4, by norm_num, by norm_num⟩,
    ⟨1 / 2, by norm_num, by norm_num⟩, ⟨3 / 4, by norm_num, by norm_num⟩, rfl, rfl, rfl, ?_⟩
  have h1 : S₂ ⟨1 / 4, by norm_num, by norm_num⟩ ⟨1 / 4, by norm_num, by norm_num⟩ ≠
      ⟨1 / 4, by norm_num, by norm_num⟩ := by
    intro h; have := congrArg Subtype.val h; simp only [S₂, pl, pr] at this; norm_num at this
  have h2 : S₂ ⟨3 / 4, by norm_num, by norm_num⟩ ⟨3 / 4, by norm_num, by norm_num⟩ ≠
      ⟨3 / 4, by norm_num, by norm_num⟩ := by
    intro h; have := congrArg Subtype.val h; simp only [S₂, pl, pr] at this; norm_num at this
  have ex : ∀ e : I, S₂ e e ≠ e → ∃ U, IsUninorm U e ∧ LeftContinuous U ∧ Distrib U S₂ :=
    fun e he => exists_leftContinuous S₂_isTConorm S₂_continuous he S₂_noNilpotent
  refine ⟨h1, ?_, h2, ex _ h1, ex _ h2⟩
  refine Subtype.ext ?_
  simp only [S₂, pl, pr]; norm_num

end Linz15
