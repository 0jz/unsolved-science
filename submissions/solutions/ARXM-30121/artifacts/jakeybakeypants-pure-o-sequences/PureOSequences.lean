import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure O-sequences: Exact Order of Magnitude of `#P(*, e, t)` and Sharp Codimension-19 Nonunimodality (ARXM-30121)

Formalization addressing Open Problem 5 and Open Problem 4 of
Migliore–Nagel–Zanello, *Pure O-sequences: known results, applications, and open problems*
(`arXiv:1204.5247v2`):

1. **Exact Order of Magnitude for `#P(*, e, t)` (Open Problem 5):**
   For every socle degree `e ≥ 1`, let `pureOSeqSet e t` (`P(*, e, t)`) be the set of all
   pure `O`-sequences `(h₀, h₁, ..., h_e)` of socle degree `e` and type `t` across all
   codimensions `r`. We prove explicit non-asymptotic bounds establishing
   `#P(*, e, t) = Θ_e(t ^ (e - 1))` for all `t ≥ 1`:
   * Entrywise divisor bound (`hVector_le`): `h_k ≤ Nat.choose e k * t` for all `k ≤ e`,
     plus MNZ Proposition 4.3 (`codim_le_mul_type`): `r ≤ t * e`.
   * Explicit upper bound (`pureOSeq_ncard_le`):
     `(pureOSeqSet e t).ncard ≤ (∏ k ∈ Finset.Ico 1 e, Nat.choose e k) * t ^ (e - 1)`.
   * Explicit lower bound (`pureOSeq_ncard_ge`): using disjoint unions of complete degree-`e`
     truncations `T₁, ..., T_e` and finite-difference injectivity of the Pascal-shift matrix
     `Nat.choose (m + d) m` (`pascal_linear_injective`),
     `t ^ (e - 1) ≤ (max 1 (e - 1) * Nat.choose (2 * e - 1) e) ^ (e - 1) * (pureOSeqSet e t).ncard`.
   * Combined main theorem (`pureOSeq_order_of_magnitude`).

2. **Sharp Nonunimodal Socle Degree 4 Counterexample in Codimension 19 (Open Problem 4):**
   Boij–Migliore–Miró-Roig–Nagel–Zanello (2012) gave a nonunimodal pure `O`-sequence of
   socle degree `4` in codimension `49`, `(1, 49, 81, 79, 81)`. We construct and verify
   an explicit nonunimodal pure `O`-sequence of socle degree `4` in codimension `19` and
   type `33`: `h = (1, 19, 33, 32, 33)` (`nonunimodal_deg4_codim19`).
-/

open Finset

namespace PureOSequences

/-- A monomial in `r` variables represented by its exponent vector `Fin r → ℕ`. -/
abbrev Monom (r : ℕ) := Fin r → ℕ

/-- Total degree of a monomial. -/
def deg {r : ℕ} (m : Monom r) : ℕ := ∑ i : Fin r, m i

/-- The slice of monomials in `S` of exact degree `d`. -/
def degLayer {r : ℕ} (S : Finset (Monom r)) (d : ℕ) : Finset (Monom r) :=
  S.filter (fun m => deg m = d)

/-- The `d`-th entry of the `h`-vector of `S`. -/
def hVector {r : ℕ} (S : Finset (Monom r)) (d : ℕ) : ℕ :=
  (degLayer S d).card

/-- A finite set of monomials `S` in `r` variables is a pure monomial order ideal of
codimension `r`, socle degree `e`, and type `t` when it is nonempty, bounded by degree `e`,
closed under divisibility (`n ≤ m`), every element divides a degree-`e` element in `S`,
every variable appears in `S`, and `S` has exactly `t` elements of degree `e`. -/
structure IsPureOrderIdeal (r e t : ℕ) (S : Finset (Monom r)) : Prop where
  nonempty : S.Nonempty
  deg_le : ∀ m ∈ S, deg m ≤ e
  down_closed : ∀ m ∈ S, ∀ n : Monom r, n ≤ m → n ∈ S
  pure : ∀ m ∈ S, ∃ g ∈ S, deg g = e ∧ m ≤ g
  full_codim : ∀ i : Fin r, ∃ m ∈ S, 0 < m i
  type_eq : hVector S e = t

/-- `h : Fin (e + 1) → ℕ` is a pure `O`-sequence of socle degree `e` and type `t`
if it is the `h`-vector of a pure monomial order ideal in some codimension `r`. -/
def IsPureOSeq (e t : ℕ) (h : Fin (e + 1) → ℕ) : Prop :=
  ∃ (r : ℕ) (S : Finset (Monom r)),
    IsPureOrderIdeal r e t S ∧ ∀ d : Fin (e + 1), h d = hVector S d.1

/-- The set `P(*, e, t)` of all pure `O`-sequences of socle degree `e` and type `t`. -/
def pureOSeqSet (e t : ℕ) : Set (Fin (e + 1) → ℕ) :=
  {h | IsPureOSeq e t h}

/-- A sequence `h` on `{0, ..., e}` is unimodal if it is nondecreasing up to some peak `p ≤ e`
and nonincreasing from `p` to `e`. -/
def IsUnimodal (e : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ p ≤ e, (∀ i j, i ≤ j → j ≤ p → h i ≤ h j) ∧ (∀ i j, p ≤ i → i ≤ j → j ≤ e → h j ≤ h i)

theorem not_isUnimodal_of_valley {e : ℕ} {h : ℕ → ℕ} {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hke : k ≤ e) (hji : h j < h i) (hjk_val : h j < h k) :
    ¬ IsUnimodal e h := by
  rintro ⟨p, -, hinc, hdec⟩
  rcases le_or_gt j p with hjp | hpj
  · exact absurd (hinc i j hij.le hjp) (not_le.mpr hji)
  · exact absurd (hdec j k hpj.le hjk.le hke) (not_le.mpr hjk_val)

/-! ### Basic properties of monomials and order ideals -/

@[simp]
lemma deg_zero (r : ℕ) : deg (0 : Monom r) = 0 := by
  simp [deg]

lemma deg_eq_zero_iff {r : ℕ} {m : Monom r} : deg m = 0 ↔ m = 0 := by
  simp only [deg, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, funext_iff, Pi.zero_apply]

lemma deg_le_of_le {r : ℕ} {m n : Monom r} (hmn : m ≤ n) : deg m ≤ deg n :=
  Finset.sum_le_sum fun i _ => hmn i

lemma zero_mem_of_ideal {r e t : ℕ} {S : Finset (Monom r)} (hS : IsPureOrderIdeal r e t S) :
    (0 : Monom r) ∈ S := by
  obtain ⟨m, hm⟩ := hS.nonempty
  exact hS.down_closed m hm 0 (fun _ => Nat.zero_le _)

lemma hVector_zero {r e t : ℕ} {S : Finset (Monom r)} (hS : IsPureOrderIdeal r e t S) :
    hVector S 0 = 1 := by
  have hdeg : degLayer S 0 = {(0 : Monom r)} := by
    ext m
    simp only [degLayer, Finset.mem_filter, Finset.mem_singleton, deg_eq_zero_iff]
    exact ⟨fun ⟨_, hm⟩ => hm, fun hm => by subst hm; exact ⟨zero_mem_of_ideal hS, rfl⟩⟩
  simp [hVector, hdeg]

lemma exists_le_deg : ∀ {r : ℕ} (m : Monom r) {k : ℕ}, k ≤ deg m → ∃ n ≤ m, deg n = k
  | 0, m, k, hk => by
    have hk0 : k = 0 := by simpa [deg] using hk
    subst hk0
    exact ⟨m, le_rfl, rfl⟩
  | r + 1, m, k, hk => by
    have hdeg : deg m = m 0 + deg (fun j : Fin r => m j.succ) := by
      rw [deg, Fin.sum_univ_succ]; rfl
    by_cases hkm : k ≤ m 0
    · refine ⟨Fin.cons k 0, ?_, ?_⟩
      · intro i
        refine Fin.cases hkm (fun j => by simp) i
      · simp [deg, Fin.sum_univ_succ]
    · have hkgt : m 0 < k := Nat.lt_of_not_ge hkm
      have hk' : k - m 0 ≤ deg (fun j : Fin r => m j.succ) := by omega
      obtain ⟨n', hn'le, hn'deg⟩ := exists_le_deg (fun j : Fin r => m j.succ) hk'
      refine ⟨Fin.cons (m 0) n', ?_, ?_⟩
      · intro i
        refine Fin.cases le_rfl (fun j => hn'le j) i
      · simp only [deg, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        have hd : ∑ j : Fin r, n' j = k - m 0 := hn'deg
        omega

lemma hVector_pos {r e t : ℕ} {S : Finset (Monom r)} (hS : IsPureOrderIdeal r e t S)
    (ht : 1 ≤ t) {k : ℕ} (hk : k ≤ e) : 1 ≤ hVector S k := by
  have hne : (degLayer S e).Nonempty := by
    rw [← Finset.card_pos]
    change 0 < hVector S e
    rw [hS.type_eq]
    omega
  obtain ⟨g, hg⟩ := hne
  simp only [degLayer, Finset.mem_filter] at hg
  have hk' : k ≤ deg g := hg.2.symm ▸ hk
  obtain ⟨n, hng, hndeg⟩ := exists_le_deg g hk'
  have hnS : n ∈ degLayer S k := by
    simp only [degLayer, Finset.mem_filter]
    exact ⟨hS.down_closed g hg.1 n hng, hndeg⟩
  exact Finset.card_pos.mpr ⟨n, hnS⟩

lemma step_down_closed_aux {r : ℕ} (S : Finset (Monom r))
    (hstep : ∀ m ∈ S, ∀ i : Fin r, 0 < m i → Function.update m i (m i - 1) ∈ S) :
    ∀ k : ℕ, ∀ m ∈ S, ∀ n : Monom r, n ≤ m → (∑ i : Fin r, (m i - n i)) = k → n ∈ S := by
  intro k
  induction k with
  | zero =>
    intro m hm n hnm hsum
    have heq : n = m := by
      ext i
      have h0 : m i - n i = 0 := Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
      have hle : n i ≤ m i := hnm i
      omega
    exact heq ▸ hm
  | succ k ih =>
    intro m hm n hnm hsum
    have hne0 : (∑ i : Fin r, (m i - n i)) ≠ 0 := by omega
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have hmi_pos : 0 < m i := by
      have := hnm i
      omega
    let m' : Monom r := Function.update m i (m i - 1)
    have hm'S : m' ∈ S := hstep m hm i hmi_pos
    have hnm' : n ≤ m' := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [m', Function.update_self]
        have := hnm j
        omega
      · simp only [m', Function.update_of_ne hj]
        exact hnm j
    have hsum' : (∑ j : Fin r, (m' j - n j)) = k := by
      have hsub : ∑ j : Fin r, (m' j - n j) + 1 = ∑ j : Fin r, (m j - n j) := by
        have hsplit1 := Finset.add_sum_erase Finset.univ (fun j => m' j - n j) (Finset.mem_univ i)
        have hsplit2 := Finset.add_sum_erase Finset.univ (fun j => m j - n j) (Finset.mem_univ i)
        have hrest : ∑ j ∈ Finset.univ.erase i, (m' j - n j) =
            ∑ j ∈ Finset.univ.erase i, (m j - n j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [m', Function.update_of_ne hne]
        rw [← hsplit1, ← hsplit2, hrest]
        simp only [m', Function.update_self]
        have := hnm i
        omega
      omega
    exact ih m' hm'S n hnm' hsum'

lemma step_down_closed {r : ℕ} (S : Finset (Monom r))
    (hstep : ∀ m ∈ S, ∀ i : Fin r, 0 < m i → Function.update m i (m i - 1) ∈ S) :
    ∀ m ∈ S, ∀ n : Monom r, n ≤ m → n ∈ S :=
  fun m hm n hnm => step_down_closed_aux S hstep _ m hm n hnm rfl

/-! ### Upper bound for `#P(*, e, t)` (Open Problem 5, Upper Bound) -/

/-- The finite set of all monomials `m ≤ g` of exact degree `k`. -/
def divisorLayer (r : ℕ) (g : Monom r) (k : ℕ) : Finset (Monom r) :=
  (Fintype.piFinset fun i : Fin r => Finset.range (g i + 1)).filter (fun m => deg m = k)

lemma mem_divisorLayer {r : ℕ} {g m : Monom r} {k : ℕ} :
    m ∈ divisorLayer r g k ↔ m ≤ g ∧ deg m = k := by
  simp only [divisorLayer, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, Pi.le_def]

lemma sum_range_ite_choose_le (a e' : ℕ) :
    ∀ k : ℕ, (∑ j ∈ Finset.range (a + 1), if j ≤ k then Nat.choose e' (k - j) else 0) ≤
      Nat.choose (a + e') k := by
  induction a with
  | zero =>
    intro k
    simp
  | succ a ih =>
    intro k
    cases k with
    | zero =>
      have h0 : (∑ j ∈ Finset.range (a + 2), if j ≤ 0 then Nat.choose e' (0 - j) else 0) = 1 := by
        rw [Finset.sum_range_succ']
        simp [Nat.choose_zero_right]
      rw [h0]
      simp [Nat.choose_zero_right]
    | succ k =>
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      have h1 : Nat.choose e' (k + 1) ≤ Nat.choose (a + e') (k + 1) :=
        Nat.choose_le_choose (k + 1) (Nat.le_add_left e' a)
      have h2 := ih k
      have hsum : Nat.choose (a + e') (k + 1) + Nat.choose (a + e') k =
          Nat.choose (a + 1 + e') (k + 1) := by
        rw [Nat.add_right_comm a 1 e', Nat.choose_succ_succ, Nat.add_comm]
      omega

lemma sum_range_min_choose_le (a e' k : ℕ) :
    (∑ j ∈ Finset.range (min a k + 1), Nat.choose e' (k - j)) ≤ Nat.choose (a + e') k := by
  have heq : (∑ j ∈ Finset.range (min a k + 1), Nat.choose e' (k - j)) =
      ∑ j ∈ Finset.range (a + 1), if j ≤ k then Nat.choose e' (k - j) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun j _ => rfl
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [heq]
  exact sum_range_ite_choose_le a e' k

theorem divisorLayer_card_le :
    ∀ (r : ℕ) (g : Monom r) (k : ℕ), (divisorLayer r g k).card ≤ Nat.choose (deg g) k
  | 0, g, k => by
    cases k with
    | zero =>
      have hle : (divisorLayer 0 g 0).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun m₁ _ m₂ _ => ?_
        ext i; exact i.elim0
      simpa [deg] using hle
    | succ k =>
      have hemp : divisorLayer 0 g (k + 1) = ∅ := by
        ext m
        simp [mem_divisorLayer, deg]
      simp [hemp]
  | r + 1, g, k => by
    let tailg : Monom r := fun i => g i.succ
    let tgt : Finset ((_ : ℕ) × Monom r) :=
      (Finset.range (min (g 0) k + 1)).sigma (fun j => divisorLayer r tailg (k - j))
    have hinj : (divisorLayer (r + 1) g k : Set (Monom (r + 1))).InjOn
        (fun m => (⟨m 0, fun i : Fin r => m i.succ⟩ : (_ : ℕ) × Monom r)) := by
      intro m₁ _ m₂ _ h
      have h0 : m₁ 0 = m₂ 0 := congrArg Sigma.fst h
      have htl : (fun i : Fin r => m₁ i.succ) = (fun i : Fin r => m₂ i.succ) := by
        have hs := congrArg Sigma.snd h
        simpa using hs
      ext i
      refine Fin.cases h0 (fun j => congrFun htl j) i
    have hmap : Set.MapsTo
        (fun m : Monom (r + 1) => (⟨m 0, fun i : Fin r => m i.succ⟩ : (_ : ℕ) × Monom r))
        (divisorLayer (r + 1) g k) tgt := by
      intro m hm
      rw [Finset.mem_coe, mem_divisorLayer] at hm
      have hdegm : m 0 + deg (fun i : Fin r => m i.succ) = k := by
        have hs := Fin.sum_univ_succ m
        change deg m = m 0 + deg (fun i : Fin r => m i.succ) at hs
        omega
      have hm0_le_g0 : m 0 ≤ g 0 := hm.1 0
      have hm0_le_k : m 0 ≤ k := by omega
      simp only [Finset.mem_coe, tgt, Finset.mem_sigma, Finset.mem_range, mem_divisorLayer]
      refine ⟨by omega, fun i => hm.1 i.succ, by omega⟩
    have hcard_le := Finset.card_le_card_of_injOn _ hmap hinj
    rw [Finset.card_sigma] at hcard_le
    have hsum_le : (∑ j ∈ Finset.range (min (g 0) k + 1), (divisorLayer r tailg (k - j)).card) ≤
        ∑ j ∈ Finset.range (min (g 0) k + 1), Nat.choose (deg tailg) (k - j) :=
      Finset.sum_le_sum fun j _ => divisorLayer_card_le r tailg (k - j)
    have hdeg_g : deg g = g 0 + deg tailg := by
      have hs := Fin.sum_univ_succ g
      simpa [deg, tailg] using hs
    calc
      (divisorLayer (r + 1) g k).card
        ≤ ∑ j ∈ Finset.range (min (g 0) k + 1), Nat.choose (deg tailg) (k - j) :=
          hcard_le.trans hsum_le
      _ ≤ Nat.choose (g 0 + deg tailg) k := sum_range_min_choose_le (g 0) (deg tailg) k
      _ = Nat.choose (deg g) k := by rw [hdeg_g]

theorem hVector_le {r e t : ℕ} {S : Finset (Monom r)} (hS : IsPureOrderIdeal r e t S) (k : ℕ) :
    hVector S k ≤ Nat.choose e k * t := by
  have hsub : degLayer S k ⊆ (degLayer S e).biUnion (fun g => divisorLayer r g k) := by
    intro m hm
    simp only [degLayer, Finset.mem_filter] at hm
    obtain ⟨g, hgS, hgdeg, hmg⟩ := hS.pure m hm.1
    exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hgS, hgdeg⟩,
      mem_divisorLayer.mpr ⟨hmg, hm.2⟩⟩
  calc
    hVector S k = (degLayer S k).card := rfl
    _ ≤ ((degLayer S e).biUnion (fun g => divisorLayer r g k)).card := Finset.card_le_card hsub
    _ ≤ ∑ g ∈ degLayer S e, (divisorLayer r g k).card := Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ degLayer S e, Nat.choose e k := by
      refine Finset.sum_le_sum fun g hg => ?_
      have hgd : deg g = e := (Finset.mem_filter.mp hg).2
      simpa [hgd] using divisorLayer_card_le r g k
    _ = (degLayer S e).card * Nat.choose e k := Finset.sum_const_nat fun _ _ => rfl
    _ = Nat.choose e k * t := by
      rw [← hS.type_eq, hVector, Nat.mul_comm]

/-- Proposition 4.3 of Migliore–Nagel–Zanello: in codimension `r`, socle degree `e`, and type `t`,
we always have `r ≤ t * e`. -/
theorem codim_le_mul_type {r e t : ℕ} {S : Finset (Monom r)}
    (hS : IsPureOrderIdeal r e t S) : r ≤ t * e := by
  have hinj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).InjOn
      (fun i : Fin r => (Pi.single i 1 : Monom r)) := by
    intro i _ j _ hij
    by_contra hne
    have hval := congrFun hij i
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
  have hmap : Set.MapsTo (fun i : Fin r => (Pi.single i 1 : Monom r))
      (Finset.univ : Finset (Fin r)) (degLayer S 1) := by
    intro i _
    obtain ⟨m, hmS, hmi⟩ := hS.full_codim i
    have hle : (Pi.single i 1 : Monom r) ≤ m := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa [Nat.succ_le_iff] using hmi
      · simp [Pi.single_eq_of_ne hj]
    have hdeg1 : deg (Pi.single i 1 : Monom r) = 1 := by
      simp [deg]
    exact Finset.mem_filter.mpr ⟨hS.down_closed m hmS _ hle, hdeg1⟩
  have hrcard : r ≤ hVector S 1 := by
    simpa [hVector] using Finset.card_le_card_of_injOn _ hmap hinj
  have h1 := hVector_le hS 1
  simp only [Nat.choose_one_right] at h1
  linarith

/-- Explicit finite bounding box containing `pureOSeqSet e t` for `1 ≤ e`, `1 ≤ t`. -/
def seqBox (e t : ℕ) : Finset (Fin (e + 1) → ℕ) :=
  Fintype.piFinset fun k : Fin (e + 1) =>
    if k.1 = 0 then {1}
    else if k.1 = e then {t}
    else Finset.Icc 1 (Nat.choose e k.1 * t)

lemma pureOSeqSet_subset_seqBox {e t : ℕ} (he : 1 ≤ e) (ht : 1 ≤ t) :
    pureOSeqSet e t ⊆ (seqBox e t : Set (Fin (e + 1) → ℕ)) := by
  intro h hh
  rcases hh with ⟨r, S, hS, hdef⟩
  rw [Finset.mem_coe, seqBox, Fintype.mem_piFinset]
  intro k
  have he0 : e ≠ 0 := by omega
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceIte, Finset.mem_singleton]
    rw [hdef k, hk0, hVector_zero hS]
  · by_cases hke : k.1 = e
    · simp only [hke, he0, ↓reduceIte, Finset.mem_singleton]
      rw [hdef k, hke, hS.type_eq]
    · simp only [hk0, ↓reduceIte, hke, Finset.mem_Icc]
      rw [hdef k]
      exact ⟨hVector_pos hS ht (Nat.le_of_lt_succ k.2), hVector_le hS k.1⟩

lemma card_seqBox {e t : ℕ} (he : 1 ≤ e) :
    (seqBox e t).card = (∏ k ∈ Finset.Ico 1 e, Nat.choose e k) * t ^ (e - 1) := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [seqBox, Fintype.card_piFinset]
  have hprod_eq : (∏ k : Fin (e' + 2),
      (if k.1 = 0 then ({1} : Finset ℕ) else if k.1 = e' + 1 then {t}
        else Finset.Icc 1 (Nat.choose (e' + 1) k.1 * t)).card) =
      ∏ k ∈ Finset.range (e' + 2),
        (if k = 0 then 1 else if k = e' + 1 then 1 else Nat.choose (e' + 1) k * t) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · by_cases hke : k.1 = e' + 1
      · simp [hke]
      · simp [hk0, hke, Nat.card_Icc]
  rw [hprod_eq, Finset.prod_range_succ, Finset.prod_range_succ']
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_one]
  have hclean : (∏ x ∈ Finset.range e',
      (if x + 1 = e' + 1 then 1 else Nat.choose (e' + 1) (x + 1) * t)) =
      ∏ k ∈ Finset.Ico 1 (e' + 1), (Nat.choose (e' + 1) k * t) := by
    have h1 : (∏ x ∈ Finset.range e',
        (if x + 1 = e' + 1 then 1 else Nat.choose (e' + 1) (x + 1) * t)) =
        ∏ x ∈ Finset.range e', (Nat.choose (e' + 1) (x + 1) * t) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxlt : x < e' := Finset.mem_range.mp hx
      have hb : x + 1 ≠ e' + 1 := by omega
      rw [if_neg hb]
    rw [h1]
    have hmap : Finset.Ico 1 (e' + 1) = (Finset.range e').map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext y
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨hy1, hye⟩
        exact ⟨y - 1, by omega, by omega⟩
      · rintro ⟨x, hx, rfl⟩
        omega
    rw [hmap, Finset.prod_map]
    rfl
  rw [hclean, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]

theorem pureOSeq_ncard_le {e t : ℕ} (he : 1 ≤ e) (ht : 1 ≤ t) :
    (pureOSeqSet e t).Finite ∧
      (pureOSeqSet e t).ncard ≤ (∏ k ∈ Finset.Ico 1 e, Nat.choose e k) * t ^ (e - 1) := by
  have hsub := pureOSeqSet_subset_seqBox he ht
  have hfin : (pureOSeqSet e t).Finite := (seqBox e t).finite_toSet.subset hsub
  have hle : (pureOSeqSet e t).ncard ≤ (seqBox e t).card := by
    simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (seqBox e t).finite_toSet
  exact ⟨hfin, hle.trans_eq (card_seqBox he)⟩

/-! ### Disjoint union (tensor sum) of pure order ideals -/

def inlMonom {r₁ r₂ : ℕ} (m : Monom r₁) : Monom (r₁ + r₂) := Fin.append m 0

def inrMonom {r₁ r₂ : ℕ} (n : Monom r₂) : Monom (r₁ + r₂) := Fin.append 0 n

@[simp]
lemma deg_inlMonom {r₁ r₂ : ℕ} (m : Monom r₁) : deg (inlMonom (r₂ := r₂) m) = deg m := by
  simp [deg, inlMonom, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

@[simp]
lemma deg_inrMonom {r₁ r₂ : ℕ} (n : Monom r₂) : deg (inrMonom (r₁ := r₁) n) = deg n := by
  simp [deg, inrMonom, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma inlMonom_injective {r₁ r₂ : ℕ} : Function.Injective (inlMonom (r₁ := r₁) (r₂ := r₂)) := by
  intro m₁ m₂ h
  ext i
  have hi := congrFun h (Fin.castAdd r₂ i)
  simpa [inlMonom, Fin.append_left] using hi

lemma inrMonom_injective {r₁ r₂ : ℕ} : Function.Injective (inrMonom (r₁ := r₁) (r₂ := r₂)) := by
  intro n₁ n₂ h
  ext j
  have hj := congrFun h (Fin.natAdd r₁ j)
  simpa [inrMonom, Fin.append_right] using hj

lemma inlMonom_mono {r₁ r₂ : ℕ} {m₁ m₂ : Monom r₁} (h : m₁ ≤ m₂) :
    inlMonom (r₂ := r₂) m₁ ≤ inlMonom m₂ := by
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simpa [inlMonom, Fin.append_left] using h a
  · simp [inlMonom, Fin.append_right]

lemma inrMonom_mono {r₁ r₂ : ℕ} {n₁ n₂ : Monom r₂} (h : n₁ ≤ n₂) :
    inrMonom (r₁ := r₁) n₁ ≤ inrMonom n₂ := by
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [inrMonom, Fin.append_left]
  · simpa [inrMonom, Fin.append_right] using h b

lemma inlMonom_eq_inrMonom_iff {r₁ r₂ : ℕ} (m : Monom r₁) (n : Monom r₂) :
    inlMonom (r₂ := r₂) m = inrMonom (r₁ := r₁) n → m = 0 ∧ n = 0 := by
  intro h
  constructor
  · ext i
    have hi := congrFun h (Fin.castAdd r₂ i)
    simpa [inlMonom, inrMonom, Fin.append_left] using hi
  · ext j
    have hj := congrFun h (Fin.natAdd r₁ j)
    simpa [inlMonom, inrMonom, Fin.append_right] using hj.symm

lemma le_inlMonom_iff {r₁ r₂ : ℕ} {u : Monom (r₁ + r₂)} {m : Monom r₁} :
    u ≤ inlMonom (r₂ := r₂) m → ∃ u₁ ≤ m, u = inlMonom u₁ := by
  intro hum
  refine ⟨fun i => u (Fin.castAdd r₂ i), ?_, ?_⟩
  · intro i
    have := hum (Fin.castAdd r₂ i)
    simpa [inlMonom, Fin.append_left] using this
  · ext k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · simp [inlMonom, Fin.append_left]
    · have := hum (Fin.natAdd r₁ b)
      simp only [inlMonom, Fin.append_right, Pi.zero_apply, Nat.le_zero] at this
      simp [inlMonom, Fin.append_right, this]

lemma le_inrMonom_iff {r₁ r₂ : ℕ} {u : Monom (r₁ + r₂)} {n : Monom r₂} :
    u ≤ inrMonom (r₁ := r₁) n → ∃ u₂ ≤ n, u = inrMonom u₂ := by
  intro hun
  refine ⟨fun j => u (Fin.natAdd r₁ j), ?_, ?_⟩
  · intro j
    have := hun (Fin.natAdd r₁ j)
    simpa [inrMonom, Fin.append_right] using this
  · ext k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · have := hun (Fin.castAdd r₂ a)
      simp only [inrMonom, Fin.append_left, Pi.zero_apply, Nat.le_zero] at this
      simp [inrMonom, Fin.append_left, this]
    · simp [inrMonom, Fin.append_right]

def disjointUnion {r₁ r₂ : ℕ} (S₁ : Finset (Monom r₁)) (S₂ : Finset (Monom r₂)) :
    Finset (Monom (r₁ + r₂)) :=
  S₁.image inlMonom ∪ S₂.image inrMonom

lemma degLayer_disjointUnion {r₁ r₂ : ℕ} (S₁ : Finset (Monom r₁)) (S₂ : Finset (Monom r₂))
    {d : ℕ} (hd : 1 ≤ d) :
    degLayer (disjointUnion S₁ S₂) d =
      (degLayer S₁ d).image inlMonom ∪ (degLayer S₂ d).image inrMonom ∧
      Disjoint ((degLayer S₁ d).image inlMonom) ((degLayer S₂ d).image inrMonom) := by
  constructor
  · ext x
    simp only [degLayer, disjointUnion, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨(⟨m, hm, rfl⟩ | ⟨n, hn, rfl⟩), hdeg⟩
      · left; exact ⟨m, ⟨hm, by simpa using hdeg⟩, rfl⟩
      · right; exact ⟨n, ⟨hn, by simpa using hdeg⟩, rfl⟩
    · rintro (⟨m, ⟨hm, hdeg⟩, rfl⟩ | ⟨n, ⟨hn, hdeg⟩, rfl⟩)
      · exact ⟨Or.inl ⟨m, hm, rfl⟩, by simpa using hdeg⟩
      · exact ⟨Or.inr ⟨n, hn, rfl⟩, by simpa using hdeg⟩
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [degLayer, Finset.mem_image, Finset.mem_filter] at hx₁ hx₂
    rcases hx₁ with ⟨m, ⟨_, hdm⟩, rfl⟩
    rcases hx₂ with ⟨n, ⟨_, _⟩, hmn⟩
    have hm0 := (inlMonom_eq_inrMonom_iff m n hmn.symm).1
    rw [hm0, deg_zero] at hdm
    omega

theorem hVector_disjointUnion {r₁ r₂ : ℕ} (S₁ : Finset (Monom r₁)) (S₂ : Finset (Monom r₂))
    {d : ℕ} (hd : 1 ≤ d) :
    hVector (disjointUnion S₁ S₂) d = hVector S₁ d + hVector S₂ d := by
  obtain ⟨heq, hdisj⟩ := degLayer_disjointUnion S₁ S₂ hd
  rw [hVector, heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ inlMonom_injective,
    Finset.card_image_of_injective _ inrMonom_injective]
  rfl

theorem isPureOrderIdeal_disjointUnion {r₁ r₂ e t₁ t₂ : ℕ}
    {S₁ : Finset (Monom r₁)} {S₂ : Finset (Monom r₂)} (he : 1 ≤ e)
    (h₁ : IsPureOrderIdeal r₁ e t₁ S₁) (h₂ : IsPureOrderIdeal r₂ e t₂ S₂) :
    IsPureOrderIdeal (r₁ + r₂) e (t₁ + t₂) (disjointUnion S₁ S₂) := by
  refine
    { nonempty := ?_
      deg_le := ?_
      down_closed := ?_
      pure := ?_
      full_codim := ?_
      type_eq := ?_ }
  · obtain ⟨m, hm⟩ := h₁.nonempty
    exact ⟨inlMonom m, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · rcases Finset.mem_image.mp hx₁ with ⟨m, hm, rfl⟩
      simpa using h₁.deg_le m hm
    · rcases Finset.mem_image.mp hx₂ with ⟨n, hn, rfl⟩
      simpa using h₂.deg_le n hn
  · intro x hx u hux
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · rcases Finset.mem_image.mp hx₁ with ⟨m, hm, rfl⟩
      obtain ⟨u₁, hu₁m, rfl⟩ := le_inlMonom_iff hux
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (h₁.down_closed m hm u₁ hu₁m))
    · rcases Finset.mem_image.mp hx₂ with ⟨n, hn, rfl⟩
      obtain ⟨u₂, hu₂n, rfl⟩ := le_inrMonom_iff hux
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (h₂.down_closed n hn u₂ hu₂n))
  · intro x hx
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · rcases Finset.mem_image.mp hx₁ with ⟨m, hm, rfl⟩
      obtain ⟨g, hgS, hgdeg, hmg⟩ := h₁.pure m hm
      exact ⟨inlMonom g, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hgS),
        by simpa using hgdeg, inlMonom_mono hmg⟩
    · rcases Finset.mem_image.mp hx₂ with ⟨n, hn, rfl⟩
      obtain ⟨g, hgS, hgdeg, hng⟩ := h₂.pure n hn
      exact ⟨inrMonom g, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hgS),
        by simpa using hgdeg, inrMonom_mono hng⟩
  · intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · obtain ⟨m, hmS, hma⟩ := h₁.full_codim a
      exact ⟨inlMonom m, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmS),
        by simpa [inlMonom, Fin.append_left] using hma⟩
    · obtain ⟨n, hnS, hnb⟩ := h₂.full_codim b
      exact ⟨inrMonom n, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hnS),
        by simpa [inrMonom, Fin.append_right] using hnb⟩
  · rw [hVector_disjointUnion S₁ S₂ he, h₁.type_eq, h₂.type_eq]

/-- Bundled pure monomial order ideal of socle degree `e` for iterated tensor sums. -/
structure PureComp (e : ℕ) where
  r : ℕ
  t : ℕ
  S : Finset (Monom r)
  valid : IsPureOrderIdeal r e t S

def disjointComp {e : ℕ} (he : 1 ≤ e) (c₁ c₂ : PureComp e) : PureComp e where
  r := c₁.r + c₂.r
  t := c₁.t + c₂.t
  S := disjointUnion c₁.S c₂.S
  valid := isPureOrderIdeal_disjointUnion he c₁.valid c₂.valid

def combine {e : ℕ} (he : 1 ≤ e) : PureComp e → List (PureComp e) → PureComp e
  | acc, [] => acc
  | acc, x :: xs => combine he (disjointComp he acc x) xs

lemma combine_r {e : ℕ} (he : 1 ≤ e) :
    ∀ (acc : PureComp e) (L : List (PureComp e)),
      (combine he acc L).r = acc.r + (L.map (·.r)).sum
  | acc, [] => by simp [combine]
  | acc, x :: xs => by
    simp only [combine, List.map_cons, List.sum_cons]
    rw [combine_r he (disjointComp he acc x) xs]
    dsimp [disjointComp]
    omega

lemma combine_t {e : ℕ} (he : 1 ≤ e) :
    ∀ (acc : PureComp e) (L : List (PureComp e)),
      (combine he acc L).t = acc.t + (L.map (·.t)).sum
  | acc, [] => by simp [combine]
  | acc, x :: xs => by
    simp only [combine, List.map_cons, List.sum_cons]
    rw [combine_t he (disjointComp he acc x) xs]
    dsimp [disjointComp]
    omega

lemma combine_hVector {e : ℕ} (he : 1 ≤ e) :
    ∀ (acc : PureComp e) (L : List (PureComp e)) {d : ℕ} (_ : 1 ≤ d),
      hVector (combine he acc L).S d =
        hVector acc.S d + (L.map (fun x => hVector x.S d)).sum
  | acc, [], d, _ => by simp [combine]
  | acc, x :: xs, d, hd => by
    simp only [combine, List.map_cons, List.sum_cons]
    rw [combine_hVector he (disjointComp he acc x) xs hd]
    dsimp [disjointComp]
    rw [hVector_disjointUnion acc.S x.S hd]
    omega

/-! ### Complete truncations `T_m` and Pascal-shift linear independence -/

/-- Complete monomial order ideal of all monomials of degree `≤ e` in `m` variables. -/
def completeIdeal (m e : ℕ) : Finset (Monom m) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (e + 1)).filter (fun α => deg α ≤ e)

lemma hockey_stick (m' d : ℕ) :
    ∑ u ∈ Finset.range (d + 1), Nat.choose (m' + u) u = Nat.choose (m' + 1 + d) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show m' + 1 + d = m' + d + 1 from by omega,
        show m' + (d + 1) = m' + d + 1 from by omega,
        show m' + 1 + (d + 1) = m' + d + 2 from by omega]
    rw [Nat.choose_succ_succ (m' + d + 1) d]

lemma card_exact_deg :
    ∀ (m' d : ℕ),
      ((Fintype.piFinset fun _ : Fin (m' + 1) => Finset.range (d + 1)).filter
        (fun α => deg α = d)).card = Nat.choose (m' + d) d
  | 0, d => by
    have heq : (Fintype.piFinset fun _ : Fin 1 => Finset.range (d + 1)).filter
        (fun α => deg α = d) = {fun _ => d} := by
      ext α
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_singleton, deg, Fin.sum_univ_one]
      constructor
      · intro ⟨_, h0⟩
        ext i
        rw [Fin.eq_zero i]
        exact h0
      · intro hα
        subst hα
        simp
    rw [heq, Finset.card_singleton, Nat.zero_add, Nat.choose_self]
  | m' + 1, d => by
    let tgt := (Finset.range (d + 1)).sigma fun j =>
      (Fintype.piFinset fun _ : Fin (m' + 1) => Finset.range (d - j + 1)).filter
        (fun β => deg β = d - j)
    have hcard : ((Fintype.piFinset fun _ : Fin (m' + 2) => Finset.range (d + 1)).filter
        (fun α => deg α = d)).card = tgt.card := by
      refine Finset.card_bij
        (fun α _ => (⟨α 0, fun i : Fin (m' + 1) => α i.succ⟩ : (_ : ℕ) × Monom (m' + 1)))
        ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hα
        have hdegα : α 0 + deg (fun i : Fin (m' + 1) => α i.succ) = d := by
          have hs := Fin.sum_univ_succ α
          change deg α = α 0 + deg (fun i : Fin (m' + 1) => α i.succ) at hs
          omega
        simp only [tgt, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
          Fintype.mem_piFinset]
        refine ⟨by omega, ⟨fun i => ?_, by omega⟩⟩
        have hle : α i.succ ≤ deg (fun j : Fin (m' + 1) => α j.succ) := by
          change α i.succ ≤ ∑ j : Fin (m' + 1), α j.succ
          exact Finset.single_le_sum (f := fun j : Fin (m' + 1) => α j.succ)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · intro α₁ _ α₂ _ h
        have h0 : α₁ 0 = α₂ 0 := congrArg Sigma.fst h
        have htl : (fun i : Fin (m' + 1) => α₁ i.succ) = (fun i : Fin (m' + 1) => α₂ i.succ) := by
          have hs := congrArg Sigma.snd h
          simpa using hs
        ext i
        exact Fin.cases h0 (fun j => congrFun htl j) i
      · intro ⟨j, β⟩ hjβ
        simp only [tgt, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
          Fintype.mem_piFinset] at hjβ
        refine ⟨Fin.cons j β, ?_, ?_⟩
        · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          refine ⟨fun i => Fin.cases (by simp; omega)
            (fun k => by simp; have := hjβ.2.1 k; omega) i, ?_⟩
          rw [deg, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hdb : ∑ i : Fin (m' + 1), β i = d - j := hjβ.2.2
          omega
        · refine Sigma.ext (by simp) (heq_of_eq ?_)
          ext k; simp
    rw [hcard, Finset.card_sigma]
    have hsum : (∑ j ∈ Finset.range (d + 1),
        ((Fintype.piFinset fun _ : Fin (m' + 1) => Finset.range (d - j + 1)).filter
          (fun β => deg β = d - j)).card) =
        ∑ j ∈ Finset.range (d + 1), Nat.choose (m' + (d - j)) (d - j) :=
      Finset.sum_congr rfl fun j _ => card_exact_deg m' (d - j)
    have hrefl := Finset.sum_range_reflect (fun u => Nat.choose (m' + u) u) (d + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hsum, hrefl, hockey_stick]

theorem hVector_completeIdeal {m e d : ℕ} (hm : 1 ≤ m) (hd : d ≤ e) :
    hVector (completeIdeal m e) d = Nat.choose (m - 1 + d) (m - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hlayer : degLayer (completeIdeal (m' + 1) e) d =
      (Fintype.piFinset fun _ : Fin (m' + 1) => Finset.range (d + 1)).filter
        (fun α => deg α = d) := by
    ext α
    simp only [degLayer, completeIdeal, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, _⟩, hdeg⟩
      refine ⟨fun i => ?_, hdeg⟩
      have hle : α i ≤ deg α := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · rintro ⟨hmem, hdeg⟩
      refine ⟨⟨fun i => by have := hmem i; omega, by omega⟩, hdeg⟩
  rw [hVector, hlayer, card_exact_deg]
  simp only [Nat.succ_sub_one]
  rw [← Nat.choose_symm (Nat.le_add_left d m'), Nat.add_sub_cancel]

theorem isPureOrderIdeal_completeIdeal {m e : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) :
    IsPureOrderIdeal m e (Nat.choose (m - 1 + e) (m - 1)) (completeIdeal m e) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  refine
    { nonempty := ⟨0, by
        simp only [completeIdeal, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Pi.zero_apply, deg_zero]
        exact ⟨fun _ => Nat.zero_lt_succ e, Nat.zero_le e⟩⟩
      deg_le := fun α hα => (Finset.mem_filter.mp hα).2
      down_closed := ?_
      pure := ?_
      full_codim := ?_
      type_eq := hVector_completeIdeal hm le_rfl }
  · intro α hα β hβα
    simp only [completeIdeal, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hα ⊢
    exact ⟨fun i => lt_of_le_of_lt (hβα i) (hα.1 i), (deg_le_of_le hβα).trans hα.2⟩
  · intro α hα
    have hdegα : deg α ≤ e := (Finset.mem_filter.mp hα).2
    let g : Monom (m' + 1) := Function.update α 0 (α 0 + (e - deg α))
    have hg_deg : deg g = e := by
      have hsplit1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : Fin (m' + 1)))
      have hsplit2 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ (0 : Fin (m' + 1)))
      have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin (m' + 1)), g j =
          ∑ j ∈ Finset.univ.erase (0 : Fin (m' + 1)), α j :=
        Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ α
      change ∑ i, g i = e
      rw [← hsplit1, hrest]
      have hsum_α : α 0 + ∑ j ∈ Finset.univ.erase (0 : Fin (m' + 1)), α j = deg α := hsplit2
      simp only [g, Function.update_self]
      omega
    have hgS : g ∈ completeIdeal (m' + 1) e := by
      simp only [completeIdeal, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun i => ?_, by omega⟩
      have hle : g i ≤ deg g := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hαg : α ≤ g := by
      intro i
      by_cases hi : i = 0
      · subst hi; simp [g]
      · simp [g, Function.update_of_ne hi]
    exact ⟨g, hgS, hg_deg, hαg⟩
  · intro i
    refine ⟨Pi.single i 1, ?_, by simp⟩
    simp only [completeIdeal, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun j => ?_, by simp [deg]; omega⟩
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Pi.single_eq_of_ne hj]

/-- Bundled complete degree-`e` order ideal `T_m` in `m ≥ 1` variables. -/
def completeComp (m e : ℕ) (hm : 1 ≤ m) (he : 1 ≤ e) : PureComp e where
  r := m
  t := Nat.choose (m - 1 + e) (m - 1)
  S := completeIdeal m e
  valid := isPureOrderIdeal_completeIdeal hm he

/-! ### Finite-difference injectivity of the Pascal-shift matrix -/

def fwdDiff : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, f => f
  | k + 1, f => fun n => fwdDiff k f (n + 1) - fwdDiff k f n

lemma fwdDiff_linear {ι : Type*} (s : Finset ι) (z : ι → ℤ) (g : ι → ℕ → ℤ) :
    ∀ k d : ℕ, fwdDiff k (fun x => ∑ m ∈ s, z m * g m x) d =
      ∑ m ∈ s, z m * fwdDiff k (g m) d
  | 0, d => rfl
  | k + 1, d => by
    simp only [fwdDiff]
    rw [fwdDiff_linear s z g k (d + 1), fwdDiff_linear s z g k d, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

lemma fwdDiff_zero_of_eq_zero {e : ℕ} {f : ℕ → ℤ}
    (hf : ∀ d : ℕ, 1 ≤ d → d ≤ e → f d = 0) :
    ∀ k d : ℕ, 1 ≤ d → d + k ≤ e → fwdDiff k f d = 0
  | 0, d, hd1, hde => hf d hd1 hde
  | k + 1, d, hd1, hde => by
    simp only [fwdDiff]
    rw [fwdDiff_zero_of_eq_zero hf k (d + 1) (by omega) (by omega),
        fwdDiff_zero_of_eq_zero hf k d hd1 (by omega), sub_self]

lemma fwdDiff_choose :
    ∀ (k m d : ℕ), fwdDiff k (fun x => (Nat.choose (m + x) m : ℤ)) d =
      if k ≤ m then (Nat.choose ((m - k) + (d + k)) (m - k) : ℤ) else 0
  | 0, m, d => by simp [fwdDiff]
  | k + 1, m, d => by
    simp only [fwdDiff]
    rw [fwdDiff_choose k m (d + 1), fwdDiff_choose k m d]
    by_cases hkm : k ≤ m
    · by_cases hk1m : k + 1 ≤ m
      · simp only [hkm, ↓reduceIte, hk1m]
        have hmk : 1 ≤ m - k := by omega
        obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - k ≠ 0)
        have hmk1 : m - (k + 1) = p := by omega
        rw [hp, hmk1]
        have harg : p + 1 + (d + 1 + k) = (p + (d + (k + 1))) + 1 := by omega
        have harg2 : p + 1 + (d + k) = p + (d + (k + 1)) := by omega
        rw [harg, harg2, Nat.choose_succ_succ (p + (d + (k + 1))) p]
        push_cast
        ring
      · have hmk : m = k := by omega
        subst hmk
        simp
    · have hk1m : ¬ (k + 1 ≤ m) := by omega
      simp [hkm, hk1m]

private lemma nat_strong_ind (P : ℕ → Prop)
    (step : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  have h : ∀ M n, n ≤ M → P n := by
    intro M
    induction M with
    | zero =>
      intro n hn
      obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
      exact step 0 fun _ hm => by omega
    | succ M ih =>
      intro n hn
      exact step n fun m hm => ih m (by omega)
  exact fun n => h n n le_rfl

theorem pascal_linear_injective {e : ℕ} (a b : Fin e → ℕ)
    (h : ∀ d : ℕ, 1 ≤ d → d ≤ e →
      (∑ m : Fin e, a m * Nat.choose (m.1 + d) m.1) =
        ∑ m : Fin e, b m * Nat.choose (m.1 + d) m.1) :
    a = b := by
  let z : Fin e → ℤ := fun m => (a m : ℤ) - (b m : ℤ)
  let g : Fin e → ℕ → ℤ := fun m d => (Nat.choose (m.1 + d) m.1 : ℤ)
  have hf : ∀ d : ℕ, 1 ≤ d → d ≤ e → (∑ m : Fin e, z m * g m d) = 0 := by
    intro d hd1 hde
    have hd_nat := h d hd1 hde
    have hd_int : ((∑ m : Fin e, a m * Nat.choose (m.1 + d) m.1 : ℕ) : ℤ) =
        ((∑ m : Fin e, b m * Nat.choose (m.1 + d) m.1 : ℕ) : ℤ) := congrArg Nat.cast hd_nat
    push_cast at hd_int
    calc
      ∑ m : Fin e, z m * g m d =
          (∑ m : Fin e, (a m : ℤ) * (Nat.choose (m.1 + d) m.1 : ℤ)) -
            ∑ m : Fin e, (b m : ℤ) * (Nat.choose (m.1 + d) m.1 : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [z, g]; ring
      _ = 0 := sub_eq_zero.mpr hd_int
  have hdown : ∀ j : ℕ, ∀ hj : j < e, z ⟨e - 1 - j, by omega⟩ = 0 :=
    nat_strong_ind (fun j => ∀ hj : j < e, z ⟨e - 1 - j, by omega⟩ = 0) fun j ih hj => by
      let k : ℕ := e - 1 - j
      have hk_lt : k < e := by omega
      have hfd := fwdDiff_zero_of_eq_zero hf k 1 (by omega) (by omega)
      rw [fwdDiff_linear Finset.univ z g k 1] at hfd
      have hsingle : ∑ m : Fin e, z m * fwdDiff k (g m) 1 =
          z ⟨k, hk_lt⟩ * fwdDiff k (g ⟨k, hk_lt⟩) 1 := by
        refine Finset.sum_eq_single (⟨k, hk_lt⟩ : Fin e) ?_ ?_
        · intro m _ hmne
          have hm_ne_k : m.1 ≠ k := fun hmk => hmne (Fin.ext hmk)
          rcases lt_or_gt_of_ne hm_ne_k with hlt | hgt
          · have hdiff0 : fwdDiff k (g m) 1 = 0 := by
              simp [g, fwdDiff_choose, Nat.not_le_of_gt hlt]
            rw [hdiff0, mul_zero]
          · have hm_lt : m.1 < e := m.2
            have hk_def : k = e - 1 - j := rfl
            have hj' : e - 1 - m.1 < j := by omega
            have hzm : z m = 0 := by
              have hz' := ih (e - 1 - m.1) hj' (by omega)
              have hfin : (⟨e - 1 - (e - 1 - m.1), by omega⟩ : Fin e) = m :=
                Fin.ext (by dsimp; omega)
              rwa [hfin] at hz'
            rw [hzm, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsingle] at hfd
      have hdiag : fwdDiff k (g ⟨k, hk_lt⟩) 1 = 1 := by
        simp [g, fwdDiff_choose]
      rw [hdiag, mul_one] at hfd
      exact hfd
  ext m
  have hm_lt : m.1 < e := m.2
  have hm0 := hdown (e - 1 - m.1) (by omega)
  have hfin : (⟨e - 1 - (e - 1 - m.1), by omega⟩ : Fin e) = m := Fin.ext (by dsimp; omega)
  rw [hfin] at hm0
  have hsub : (a m : ℤ) = (b m : ℤ) := sub_eq_zero.mp hm0
  exact Int.ofNat.inj hsub

/-! ### Lower bound for `#P(*, e, t)` (Open Problem 5, Lower Bound) -/

def repeatComps {e : ℕ} : List (ℕ × PureComp e) → List (PureComp e)
  | [] => []
  | (cnt, comp) :: rest => List.replicate cnt comp ++ repeatComps rest

lemma repeatComps_sum_t {e : ℕ} :
    ∀ L : List (ℕ × PureComp e),
      ((repeatComps L).map (·.t)).sum = (L.map (fun p => p.1 * p.2.t)).sum
  | [] => rfl
  | (cnt, comp) :: rest => by
    simp [repeatComps, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul, repeatComps_sum_t rest]

lemma repeatComps_sum_h {e : ℕ} (d : ℕ) :
    ∀ L : List (ℕ × PureComp e),
      ((repeatComps L).map (fun x => hVector x.S d)).sum =
        (L.map (fun p => p.1 * hVector p.2.S d)).sum
  | [] => rfl
  | (cnt, comp) :: rest => by
    simp [repeatComps, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul, repeatComps_sum_h d rest]

def combineNonempty {e : ℕ} (he : 1 ≤ e) (L : List (PureComp e)) (hL : L ≠ []) : PureComp e :=
  match L with
  | [] => absurd rfl hL
  | hd :: tl => combine he hd tl

lemma combineNonempty_t {e : ℕ} (he : 1 ≤ e) (L : List (PureComp e)) (hL : L ≠ []) :
    (combineNonempty he L hL).t = (L.map (·.t)).sum := by
  cases L with
  | nil => exact absurd rfl hL
  | cons hd tl =>
    simp [combineNonempty, combine_t]

lemma combineNonempty_hVector {e : ℕ} (he : 1 ≤ e) (L : List (PureComp e)) (hL : L ≠ [])
    {d : ℕ} (hd : 1 ≤ d) :
    hVector (combineNonempty he L hL).S d = (L.map (fun x => hVector x.S d)).sum := by
  cases L with
  | nil => exact absurd rfl hL
  | cons hd' tl =>
    simp [combineNonempty, combine_hVector he hd' tl hd]

theorem pureOSeq_ncard_ge {e t : ℕ} (he : 1 ≤ e) (ht : 1 ≤ t) :
    t ^ (e - 1) ≤ (max 1 (e - 1) * Nat.choose (2 * e - 1) e) ^ (e - 1) *
      (pureOSeqSet e t).ncard := by
  obtain ⟨hfin, _⟩ := pureOSeq_ncard_le he ht
  by_cases he1 : e = 1
  · subst he1
    simp only [Nat.sub_self, pow_zero, one_mul]
    let hcomb := combine he (completeComp 1 1 he he)
      (List.replicate (t - 1) (completeComp 1 1 he he))
    have ht_eq : hcomb.t = t := by
      dsimp [hcomb]
      rw [combine_t]
      simp [completeComp]
      omega
    have hmem : (fun d : Fin 2 => hVector hcomb.S d.1) ∈ pureOSeqSet 1 t := by
      refine ⟨hcomb.r, hcomb.S, ?_, fun _ => rfl⟩
      simpa [ht_eq] using hcomb.valid
    exact (Set.ncard_pos hfin).mpr ⟨_, hmem⟩
  · have he2 : 2 ≤ e := by omega
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    have he'1 : 1 ≤ e' := by omega
    simp only [Nat.succ_sub_one] at hfin ⊢
    let M : ℕ := Nat.choose (2 * (e' + 1) - 1) (e' + 1)
    let K : ℕ := t / (e' * M)
    have hM_pos : 0 < M := Nat.choose_pos (by omega)
    have hden_pos : 0 < e' * M := Nat.mul_pos (by omega) hM_pos
    let coeffsOf : (Fin e' → Fin (K + 1)) → (Fin (e' + 1) → ℕ) := fun c m =>
      if hm0 : m.1 = 0 then
        t - ∑ j : Fin e', (c j).1 * Nat.choose (j.1 + 1 + (e' + 1)) (j.1 + 1)
      else
        (c ⟨m.1 - 1, by omega⟩).1
    have hsum_le : ∀ c : Fin e' → Fin (K + 1),
        (∑ j : Fin e', (c j).1 * Nat.choose (j.1 + 1 + (e' + 1)) (j.1 + 1)) ≤ t := by
      intro c
      calc
        ∑ j : Fin e', (c j).1 * Nat.choose (j.1 + 1 + (e' + 1)) (j.1 + 1)
          ≤ ∑ _j : Fin e', K * M := by
            refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul (Nat.le_of_lt_succ (c j).2) ?_
            rw [← Nat.choose_symm (show j.1 + 1 ≤ j.1 + 1 + (e' + 1) by omega)]
            simpa [M, show j.1 + 1 + (e' + 1) - (j.1 + 1) = e' + 1 from by omega] using
              Nat.choose_le_choose (e' + 1) (show j.1 + 1 + (e' + 1) ≤ 2 * (e' + 1) - 1 by omega)
        _ = e' * (K * M) := by simp [Finset.sum_const, smul_eq_mul]
        _ = K * (e' * M) := by ring
        _ ≤ t := Nat.div_mul_le_self t (e' * M)
    have hsum_t : ∀ c : Fin e' → Fin (K + 1),
        (∑ m : Fin (e' + 1), coeffsOf c m * Nat.choose (m.1 + (e' + 1)) m.1) = t := by
      intro c
      rw [Fin.sum_univ_succ]
      simp only [coeffsOf, Fin.val_zero, ↓reduceDIte, Nat.zero_add, Nat.choose_zero_right, mul_one,
        Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, Fin.eta]
      exact Nat.sub_add_cancel (hsum_le c)
    let pairsOf : (Fin e' → Fin (K + 1)) → List (ℕ × PureComp (e' + 1)) := fun c =>
      List.ofFn fun m : Fin (e' + 1) =>
        (coeffsOf c m, completeComp (m.1 + 1) (e' + 1) (by omega) he)
    have hpairs_t : ∀ c, ((repeatComps (pairsOf c)).map (·.t)).sum = t := by
      intro c
      rw [repeatComps_sum_t]
      simp only [pairsOf, List.map_ofFn, Function.comp_def, List.sum_ofFn, completeComp,
        Nat.add_sub_cancel]
      exact hsum_t c
    have hpairs_ne : ∀ c, repeatComps (pairsOf c) ≠ [] := by
      intro c hemp
      have h0 := hpairs_t c
      rw [hemp] at h0
      simp at h0
      omega
    let compOf : (Fin e' → Fin (K + 1)) → PureComp (e' + 1) := fun c =>
      combineNonempty he (repeatComps (pairsOf c)) (hpairs_ne c)
    let seqOf : (Fin e' → Fin (K + 1)) → (Fin (e' + 1 + 1) → ℕ) := fun c d =>
      hVector (compOf c).S d.1
    have hmaps : Set.MapsTo seqOf (Finset.univ : Finset (Fin e' → Fin (K + 1)))
        (pureOSeqSet (e' + 1) t) := by
      intro c _
      refine ⟨(compOf c).r, (compOf c).S, ?_, fun _ => rfl⟩
      have ht_eq : (compOf c).t = t := by
        dsimp [compOf]
        rw [combineNonempty_t]
        exact hpairs_t c
      simpa [ht_eq] using (compOf c).valid
    have hinj : ((Finset.univ : Finset (Fin e' → Fin (K + 1))) :
        Set (Fin e' → Fin (K + 1))).InjOn seqOf := by
      intro c₁ _ c₂ _ hseq
      have hsum_eq : ∀ d : ℕ, 1 ≤ d → d ≤ e' + 1 →
          (∑ m : Fin (e' + 1), coeffsOf c₁ m * Nat.choose (m.1 + d) m.1) =
            ∑ m : Fin (e' + 1), coeffsOf c₂ m * Nat.choose (m.1 + d) m.1 := by
        intro d hd1 hde
        have hd_fin : hVector (compOf c₁).S d = hVector (compOf c₂).S d :=
          congrFun hseq ⟨d, by omega⟩
        have hcomp_val : ∀ c, hVector (compOf c).S d =
            ∑ m : Fin (e' + 1), coeffsOf c m * Nat.choose (m.1 + d) m.1 := by
          intro c
          dsimp [compOf]
          rw [combineNonempty_hVector he _ _ hd1, repeatComps_sum_h]
          simp only [pairsOf, List.map_ofFn, Function.comp_def, List.sum_ofFn, completeComp]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hVector_completeIdeal (by omega) hde]
          simp
        rw [hcomp_val c₁, hcomp_val c₂] at hd_fin
        exact hd_fin
      have hcoeff_eq : coeffsOf c₁ = coeffsOf c₂ :=
        pascal_linear_injective (coeffsOf c₁) (coeffsOf c₂) hsum_eq
      ext j
      have hj := congrFun hcoeff_eq j.succ
      simp only [coeffsOf, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at hj
      exact hj
    have hncard_le : (K + 1) ^ e' ≤ (pureOSeqSet (e' + 1) t).ncard := by
      have hle := Set.ncard_le_ncard_of_injOn seqOf
        (fun c hc => hmaps hc) hinj hfin
      simpa [Set.ncard_coe_finset] using hle
    have ht_lt : t < (K + 1) * (e' * M) := by
      dsimp [K]
      rw [Nat.add_mul, one_mul]
      have := Nat.lt_div_mul_add hden_pos (a := t)
      omega
    have hpow_le : t ^ e' ≤ ((K + 1) * (e' * M)) ^ e' :=
      Nat.pow_le_pow_left ht_lt.le e'
    have hmax : max 1 e' = e' := by omega
    rw [hmax]
    calc
      t ^ e' ≤ ((K + 1) * (e' * M)) ^ e' := hpow_le
      _ = (e' * M) ^ e' * (K + 1) ^ e' := by rw [mul_pow, mul_comm]
      _ ≤ (e' * M) ^ e' * (pureOSeqSet (e' + 1) t).ncard :=
          Nat.mul_le_mul_left _ hncard_le

/-- **Main Theorem 1 (Resolution of Open Problem 5 of `arXiv:1204.5247v2`):**
For every fixed socle degree `e ≥ 1`, `#P(*, e, t) = Θ_e(t^(e - 1))` uniformly for all `t ≥ 1`,
with explicit positive constants `c₁, c₂` depending only on `e`. -/
theorem pureOSeq_order_of_magnitude {e : ℕ} (he : 1 ≤ e) :
    ∃ c₁ c₂ : ℕ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ t : ℕ, 1 ≤ t →
        (pureOSeqSet e t).Finite ∧
        t ^ (e - 1) ≤ c₁ * (pureOSeqSet e t).ncard ∧
        (pureOSeqSet e t).ncard ≤ c₂ * t ^ (e - 1) := by
  refine ⟨(max 1 (e - 1) * Nat.choose (2 * e - 1) e) ^ (e - 1),
    ∏ k ∈ Finset.Ico 1 e, Nat.choose e k, ?_, ?_, ?_⟩
  · exact pow_pos (Nat.mul_pos (by omega) (Nat.choose_pos (by omega))) _
  · exact Finset.prod_pos fun k hk =>
      Nat.choose_pos (le_of_lt (Finset.mem_Ico.mp hk).2)
  · intro t ht
    obtain ⟨hfin, hup⟩ := pureOSeq_ncard_le he ht
    exact ⟨hfin, pureOSeq_ncard_ge he ht, hup⟩

/-! ### Sharp Nonunimodal Socle Degree 4 Counterexample in Codimension 19 (Open Problem 4) -/

lemma eq_of_fin2 {a b : Monom 2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  exact Fin.cases h0 (Fin.cases h1 (fun j => j.elim0)) i

lemma eq_of_fin3 {a b : Monom 3} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  ext i
  exact Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (fun j => j.elim0))) i

lemma eq_of_fin5 {a b : Monom 5}
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) (h3 : a 3 = b 3) (h4 : a 4 = b 4) :
    a = b := by
  ext i
  exact Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3
    (Fin.cases h4 (fun j => j.elim0))))) i

lemma mem_completeIdeal {m e : ℕ} {α : Monom m} :
    α ∈ completeIdeal m e ↔ deg α ≤ e := by
  simp only [completeIdeal, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun hdeg => ⟨fun i => ?_, hdeg⟩⟩
  have hle : α i ≤ deg α := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

def sqPair : Finset (Monom 2) :=
  Fintype.piFinset fun _ : Fin 2 => Finset.range 3

lemma mem_sqPair {x : Monom 2} : x ∈ sqPair ↔ x 0 ≤ 2 ∧ x 1 ≤ 2 := by
  simp only [sqPair, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => ⟨Nat.lt_succ_iff.mp (h 0), Nat.lt_succ_iff.mp (h 1)⟩, fun ⟨h0, h1⟩ i => ?_⟩
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)) i
  · omega
  · change x 1 < 3; omega

lemma hVector_sqPair (d : ℕ) : hVector sqPair d = min d 2 + 1 - (d - 2) := by
  have hcard : (degLayer sqPair d).card = (Finset.Icc (d - 2) (min d 2)).card := by
    refine Finset.card_bij (fun x _ => x 0) ?_ ?_ ?_
    · intro x hx
      simp only [degLayer, Finset.mem_filter, mem_sqPair, deg, Fin.sum_univ_two] at hx
      simp only [Finset.mem_Icc]
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [degLayer, Finset.mem_filter, mem_sqPair, deg, Fin.sum_univ_two] at hx₁ hx₂
      exact eq_of_fin2 heq (by omega)
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      refine ⟨![a, d - a], ?_, rfl⟩
      simp only [degLayer, Finset.mem_filter, mem_sqPair, deg, Fin.sum_univ_two]
      have h0 : (![a, d - a] : Monom 2) 0 = a := rfl
      have h1 : (![a, d - a] : Monom 2) 1 = d - a := rfl
      rw [h0, h1]
      omega
  rw [hVector, hcard, Nat.card_Icc]

lemma sqPair_hVector :
    hVector sqPair 1 = 2 ∧ hVector sqPair 2 = 3 ∧ hVector sqPair 3 = 2 ∧ hVector sqPair 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hVector_sqPair] <;> omega

lemma isPureOrderIdeal_sqPair : IsPureOrderIdeal 2 4 1 sqPair := by
  refine
    { nonempty := ⟨0, mem_sqPair.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
      deg_le := ?_
      down_closed := ?_
      pure := ?_
      full_codim := ?_
      type_eq := sqPair_hVector.2.2.2 }
  · intro m hm
    rw [mem_sqPair] at hm
    rw [deg, Fin.sum_univ_two]
    omega
  · intro m hm n hnm
    rw [mem_sqPair] at hm ⊢
    exact ⟨(hnm 0).trans hm.1, (hnm 1).trans hm.2⟩
  · intro m hm
    rw [mem_sqPair] at hm
    refine ⟨![2, 2], mem_sqPair.mpr ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
    · simp [deg, Fin.sum_univ_two]
    · intro i
      refine Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)) i <;> [exact hm.1; exact hm.2]
  · intro i
    refine ⟨![2, 2], mem_sqPair.mpr ⟨le_rfl, le_rfl⟩, ?_⟩
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)) i <;> simp

def embA (m : Monom 3) : Monom 5 := ![m 0, m 1, 0, m 2, 0]
def embB (m : Monom 3) : Monom 5 := ![m 0, m 1, 0, m 2, 1]
def embC (m : Monom 2) : Monom 5 := ![0, 0, m 0, 0, m 1]

lemma embA_injective : Function.Injective embA := fun _ _ h =>
  eq_of_fin3 (congrFun h 0) (congrFun h 1) (congrFun h 3)

lemma embB_injective : Function.Injective embB := fun _ _ h =>
  eq_of_fin3 (congrFun h 0) (congrFun h 1) (congrFun h 3)

lemma embC_injective : Function.Injective embC := fun _ _ h =>
  eq_of_fin2 (congrFun h 2) (congrFun h 4)

@[simp]
lemma deg_embA (m : Monom 3) : deg (embA m) = deg m := by
  simp [deg, embA, Fin.sum_univ_five, Fin.sum_univ_three]

@[simp]
lemma deg_embB (m : Monom 3) : deg (embB m) = deg m + 1 := by
  simp [deg, embB, Fin.sum_univ_five, Fin.sum_univ_three]

@[simp]
lemma deg_embC (m : Monom 2) : deg (embC m) = deg m := by
  simp [deg, embC, Fin.sum_univ_five, Fin.sum_univ_two]

def core5 : Finset (Monom 5) :=
  (completeIdeal 3 4).image embA ∪ (completeIdeal 3 3).image embB ∪ sqPair.image embC

lemma mem_core5 {x : Monom 5} :
    x ∈ core5 ↔
      (x 2 = 0 ∧ x 4 ≤ 1 ∧ deg x ≤ 4) ∨
      (x 0 = 0 ∧ x 1 = 0 ∧ x 3 = 0 ∧ x 2 ≤ 2 ∧ x 4 ≤ 2) := by
  simp only [core5, Finset.mem_union, Finset.mem_image, mem_completeIdeal, mem_sqPair]
  constructor
  · rintro ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩)
    · left
      refine ⟨rfl, Nat.zero_le _, ?_⟩
      simpa [deg_embA] using hm
    · left
      refine ⟨rfl, le_rfl, ?_⟩
      rw [deg_embB]
      omega
    · right
      exact ⟨rfl, rfl, rfl, hm.1, hm.2⟩
  · rintro (⟨hx2, hx4, hdeg⟩ | ⟨hx0, hx1, hx3, hx2, hx4⟩)
    · have hxsum : x 0 + x 1 + x 3 + x 4 = deg x := by
        rw [deg, Fin.sum_univ_five, hx2]
        omega
      by_cases hx40 : x 4 = 0
      · left; left
        refine ⟨![x 0, x 1, x 3], ?_, eq_of_fin5 rfl rfl hx2.symm rfl hx40.symm⟩
        rw [deg, Fin.sum_univ_three]
        change x 0 + x 1 + x 3 ≤ 4
        omega
      · have hx41 : x 4 = 1 := by omega
        left; right
        refine ⟨![x 0, x 1, x 3], ?_, eq_of_fin5 rfl rfl hx2.symm rfl hx41.symm⟩
        rw [deg, Fin.sum_univ_three]
        change x 0 + x 1 + x 3 ≤ 3
        omega
    · right
      exact ⟨![x 2, x 4], ⟨hx2, hx4⟩, eq_of_fin5 hx0.symm hx1.symm rfl hx3.symm rfl⟩

lemma hVector_core5_one : hVector core5 1 = 5 := by
  have huniv : degLayer core5 1 =
      (Finset.univ : Finset (Fin 5)).image (fun i => (Pi.single i 1 : Monom 5)) := by
    ext x
    simp only [degLayer, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨_, hdeg⟩
      have hne : deg x ≠ 0 := by omega
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hx1 : x i = 1 := by
        have hle : x i ≤ deg x :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      refine ⟨i, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp [hx1]
      · have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        have hle : x j ≤ ∑ k ∈ Finset.univ.erase i, x k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_mem
        have hdeg' : x i + ∑ k ∈ Finset.univ.erase i, x k = 1 := by
          rw [hsplit]
          exact hdeg
        have hxj : x j = 0 := by omega
        simp [Pi.single_eq_of_ne hj, hxj]
    · rintro ⟨i, rfl⟩
      refine ⟨mem_core5.mpr ?_, by simp [deg]⟩
      by_cases hi2 : i = 2
      · subst hi2
        right
        simp [Fin.ext_iff]
      · left
        refine ⟨by simp [Pi.single_eq_of_ne (Ne.symm hi2)], ?_, by simp [deg]⟩
        by_cases hi4 : (4 : Fin 5) = i <;> simp [hi4]
  have hinj : Function.Injective (fun i : Fin 5 => (Pi.single i 1 : Monom 5)) := by
    intro i j hij
    by_contra hne
    have hval := congrFun hij i
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
  rw [hVector, huniv, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

lemma hVector_core5_of_ge_two {d : ℕ} (hd : 2 ≤ d) :
    hVector core5 d =
      hVector (completeIdeal 3 4) d + hVector (completeIdeal 3 3) (d - 1) + hVector sqPair d := by
  let A := (degLayer (completeIdeal 3 4) d).image embA
  let B := (degLayer (completeIdeal 3 3) (d - 1)).image embB
  let C := (degLayer sqPair d).image embC
  have hlayer : degLayer core5 d = A ∪ B ∪ C := by
    ext x
    simp only [A, B, C, degLayer, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hx, hdeg⟩
      rcases mem_core5.mp hx with ⟨hx2, hx4, hxle4⟩ | ⟨hx0, hx1, hx3, hx2, hx4⟩
      · have hxsum : x 0 + x 1 + x 3 + x 4 = d := by
          change deg x = d at hdeg
          rw [deg, Fin.sum_univ_five, hx2] at hdeg
          omega
        by_cases hx40 : x 4 = 0
        · left; left
          have hmdeg : deg ![x 0, x 1, x 3] = d := by
            rw [deg, Fin.sum_univ_three]; change x 0 + x 1 + x 3 = d; omega
          refine ⟨![x 0, x 1, x 3], ⟨mem_completeIdeal.mpr (by omega), hmdeg⟩,
            eq_of_fin5 rfl rfl hx2.symm rfl hx40.symm⟩
        · have hx41 : x 4 = 1 := by omega
          left; right
          have hmdeg : deg ![x 0, x 1, x 3] = d - 1 := by
            rw [deg, Fin.sum_univ_three]; change x 0 + x 1 + x 3 = d - 1; omega
          refine ⟨![x 0, x 1, x 3], ⟨mem_completeIdeal.mpr (by omega), hmdeg⟩,
            eq_of_fin5 rfl rfl hx2.symm rfl hx41.symm⟩
      · right
        have hmdeg : deg ![x 2, x 4] = d := by
          change deg x = d at hdeg
          rw [deg, Fin.sum_univ_five] at hdeg
          rw [deg, Fin.sum_univ_two]
          change x 2 + x 4 = d
          omega
        refine ⟨![x 2, x 4], ⟨mem_sqPair.mpr ⟨hx2, hx4⟩, hmdeg⟩,
          eq_of_fin5 hx0.symm hx1.symm rfl hx3.symm rfl⟩
    · rintro ((⟨m, ⟨hm, hmdeg⟩, rfl⟩ | ⟨m, ⟨hm, hmdeg⟩, rfl⟩) | ⟨m, ⟨hm, hmdeg⟩, rfl⟩)
      · exact ⟨mem_core5.mpr (Or.inl ⟨rfl, Nat.zero_le _, by
          rw [deg_embA]; exact mem_completeIdeal.mp hm⟩), by rw [deg_embA, hmdeg]⟩
      · exact ⟨mem_core5.mpr (Or.inl ⟨rfl, le_rfl, by
          rw [deg_embB]; have := mem_completeIdeal.mp hm; omega⟩), by rw [deg_embB, hmdeg]; omega⟩
      · exact ⟨mem_core5.mpr (Or.inr ⟨rfl, rfl, rfl, (mem_sqPair.mp hm).1, (mem_sqPair.mp hm).2⟩),
          by rw [deg_embC, hmdeg]⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨b, _, h⟩
    have h4 := congrFun h 4
    simp [embA, embB] at h4
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    rcases Finset.mem_image.mp hxA with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hxC with ⟨c, _, h⟩
    have hdeg : deg a = d := (Finset.mem_filter.mp ha).2
    have h0 : a 0 = 0 := by simpa [embA, embC] using (congrFun h 0).symm
    have h1 : a 1 = 0 := by simpa [embA, embC] using (congrFun h 1).symm
    have h2 : a 2 = 0 := by simpa [embA, embC] using (congrFun h 3).symm
    rw [deg, Fin.sum_univ_three, h0, h1, h2] at hdeg
    omega
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    rcases Finset.mem_image.mp hxB with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hxC with ⟨c, _, h⟩
    have hdeg : deg b = d - 1 := (Finset.mem_filter.mp hb).2
    have h0 : b 0 = 0 := by simpa [embB, embC] using (congrFun h 0).symm
    have h1 : b 1 = 0 := by simpa [embB, embC] using (congrFun h 1).symm
    have h2 : b 2 = 0 := by simpa [embB, embC] using (congrFun h 3).symm
    rw [deg, Fin.sum_univ_three, h0, h1, h2] at hdeg
    omega
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  rw [hVector, hlayer, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]
  rw [Finset.card_image_of_injective _ embA_injective,
    Finset.card_image_of_injective _ embB_injective,
    Finset.card_image_of_injective _ embC_injective]
  rfl

lemma core5_hVector :
    hVector core5 1 = 5 ∧ hVector core5 2 = 12 ∧ hVector core5 3 = 18 ∧ hVector core5 4 = 26 := by
  refine ⟨hVector_core5_one, ?_, ?_, ?_⟩
  · rw [hVector_core5_of_ge_two (by omega),
      hVector_completeIdeal (by omega) (by omega),
      hVector_completeIdeal (by omega) (by omega),
      hVector_sqPair]
    decide
  · rw [hVector_core5_of_ge_two (by omega),
      hVector_completeIdeal (by omega) (by omega),
      hVector_completeIdeal (by omega) (by omega),
      hVector_sqPair]
    decide
  · rw [hVector_core5_of_ge_two (by omega),
      hVector_completeIdeal (by omega) (by omega),
      hVector_completeIdeal (by omega) (by omega),
      hVector_sqPair]
    decide

lemma isPureOrderIdeal_core5 : IsPureOrderIdeal 5 4 26 core5 := by
  refine
    { nonempty := ⟨0, mem_core5.mpr (Or.inl ⟨rfl, Nat.zero_le _, by simp [deg_zero]⟩)⟩
      deg_le := ?_
      down_closed := ?_
      pure := ?_
      full_codim := ?_
      type_eq := core5_hVector.2.2.2 }
  · intro m hm
    rcases mem_core5.mp hm with ⟨_, _, hdeg⟩ | ⟨hm0, hm1, hm3, hm2, hm4⟩
    · exact hdeg
    · rw [deg, Fin.sum_univ_five]
      omega
  · intro m hm n hnm
    rw [mem_core5] at hm ⊢
    rcases hm with ⟨hm2, hm4, hmdeg⟩ | ⟨hm0, hm1, hm3, hm2, hm4⟩
    · left
      exact ⟨Nat.eq_zero_of_le_zero (hm2 ▸ hnm 2), (hnm 4).trans hm4, (deg_le_of_le hnm).trans hmdeg⟩
    · right
      exact ⟨Nat.eq_zero_of_le_zero (hm0 ▸ hnm 0), Nat.eq_zero_of_le_zero (hm1 ▸ hnm 1),
        Nat.eq_zero_of_le_zero (hm3 ▸ hnm 3), (hnm 2).trans hm2, (hnm 4).trans hm4⟩
  · intro m hm
    rcases mem_core5.mp hm with ⟨hm2, hm4, hmdeg⟩ | ⟨hm0, hm1, hm3, hm2, hm4⟩
    · let g : Monom 5 := Function.update m 0 (m 0 + (4 - deg m))
      have hg2 : g 2 = 0 := by simp [g, hm2]
      have hg4 : g 4 ≤ 1 := by simp [g, hm4]
      have hgdeg : deg g = 4 := by
        rw [deg, Fin.sum_univ_five]
        have hmdeg' : m 0 + m 1 + m 2 + m 3 + m 4 = deg m := (Fin.sum_univ_five m).symm
        simp only [g, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 5) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 5) ≠ 0),
          Function.update_of_ne (by decide : (3 : Fin 5) ≠ 0),
          Function.update_of_ne (by decide : (4 : Fin 5) ≠ 0)]
        omega
      refine ⟨g, mem_core5.mpr (Or.inl ⟨hg2, hg4, le_of_eq hgdeg⟩), hgdeg, fun i => ?_⟩
      by_cases hi : i = 0
      · subst hi; simp [g]
      · simp [g, Function.update_of_ne hi]
    · refine ⟨![0, 0, 2, 0, 2], mem_core5.mpr (Or.inr ⟨rfl, rfl, rfl, le_rfl, le_rfl⟩), ?_, ?_⟩
      · simp [deg, Fin.sum_univ_five]
      · intro i
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
          (Fin.cases ?_ (fun j => j.elim0))))) i
        · change m 0 ≤ 0; omega
        · change m 1 ≤ 0; omega
        · exact hm2
        · change m 3 ≤ 0; omega
        · exact hm4
  · intro i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (fun j => j.elim0))))) i
    · refine ⟨![1, 1, 0, 1, 0], mem_core5.mpr (Or.inl ⟨rfl, Nat.zero_le _, ?_⟩), by decide⟩
      simp [deg, Fin.sum_univ_five]
    · refine ⟨![1, 1, 0, 1, 0], mem_core5.mpr (Or.inl ⟨rfl, Nat.zero_le _, ?_⟩), by decide⟩
      simp [deg, Fin.sum_univ_five]
    · exact ⟨![0, 0, 2, 0, 2], mem_core5.mpr (Or.inr ⟨rfl, rfl, rfl, le_rfl, le_rfl⟩), by decide⟩
    · refine ⟨![1, 1, 0, 1, 0], mem_core5.mpr (Or.inl ⟨rfl, Nat.zero_le _, ?_⟩), by decide⟩
      simp [deg, Fin.sum_univ_five]
    · exact ⟨![0, 0, 2, 0, 2], mem_core5.mpr (Or.inr ⟨rfl, rfl, rfl, le_rfl, le_rfl⟩), by decide⟩

def sq2Pair := disjointUnion sqPair sqPair
def sq4Pair := disjointUnion sq2Pair sq2Pair
def sq6Pair := disjointUnion sq2Pair sq4Pair
def sq7Pair := disjointUnion sqPair sq6Pair
def counterex19S : Finset (Monom 19) := disjointUnion core5 sq7Pair

lemma isPureOrderIdeal_sq2 : IsPureOrderIdeal 4 4 2 sq2Pair :=
  isPureOrderIdeal_disjointUnion (by omega) isPureOrderIdeal_sqPair isPureOrderIdeal_sqPair

lemma isPureOrderIdeal_sq4 : IsPureOrderIdeal 8 4 4 sq4Pair :=
  isPureOrderIdeal_disjointUnion (by omega) isPureOrderIdeal_sq2 isPureOrderIdeal_sq2

lemma isPureOrderIdeal_sq6 : IsPureOrderIdeal 12 4 6 sq6Pair :=
  isPureOrderIdeal_disjointUnion (by omega) isPureOrderIdeal_sq2 isPureOrderIdeal_sq4

lemma isPureOrderIdeal_sq7 : IsPureOrderIdeal 14 4 7 sq7Pair :=
  isPureOrderIdeal_disjointUnion (by omega) isPureOrderIdeal_sqPair isPureOrderIdeal_sq6

lemma isPureOrderIdeal_counterex19 : IsPureOrderIdeal 19 4 33 counterex19S :=
  isPureOrderIdeal_disjointUnion (by omega) isPureOrderIdeal_core5 isPureOrderIdeal_sq7

/-- **Main Theorem 2 (Sharp Codimension Improvement for Open Problem 4 of `arXiv:1204.5247v2`):**
There exists a nonunimodal pure `O`-sequence of socle degree `4` and type `33` in codimension `19`,
namely `(1, 19, 33, 32, 33)` (`h₂ = 33 > 32 = h₃ < 33 = h₄`), improving the codimension-`49`
example `(1, 49, 81, 79, 81)` of Boij–Migliore–Miró-Roig–Nagel–Zanello (2012) by `30` variables. -/
theorem nonunimodal_deg4_codim19 :
    ∃ (S : Finset (Monom 19)),
      IsPureOrderIdeal 19 4 33 S ∧
      hVector S 0 = 1 ∧ hVector S 1 = 19 ∧ hVector S 2 = 33 ∧
      hVector S 3 = 32 ∧ hVector S 4 = 33 ∧
      ¬ IsUnimodal 4 (hVector S) := by
  refine ⟨counterex19S, isPureOrderIdeal_counterex19, ?_⟩
  have h0 : hVector counterex19S 0 = 1 := hVector_zero isPureOrderIdeal_counterex19
  have hd : ∀ d, 1 ≤ d → hVector counterex19S d = hVector core5 d + 7 * hVector sqPair d := by
    intro d hd
    dsimp [counterex19S, sq7Pair, sq6Pair, sq4Pair, sq2Pair]
    repeat rw [hVector_disjointUnion _ _ hd]
    omega
  obtain ⟨c1, c2, c3, c4⟩ := core5_hVector
  obtain ⟨s1, s2, s3, s4⟩ := sqPair_hVector
  have h1 : hVector counterex19S 1 = 19 := by rw [hd 1 (by omega), c1, s1]
  have h2 : hVector counterex19S 2 = 33 := by rw [hd 2 (by omega), c2, s2]
  have h3 : hVector counterex19S 3 = 32 := by rw [hd 3 (by omega), c3, s3]
  have h4 : hVector counterex19S 4 = 33 := by rw [hd 4 (by omega), c4, s4]
  have hnonuni : ¬ IsUnimodal 4 (hVector counterex19S) :=
    not_isUnimodal_of_valley (i := 2) (j := 3) (k := 4)
      (by omega) (by omega) le_rfl (by omega) (by omega)
  exact ⟨h0, h1, h2, h3, h4, hnonuni⟩

end PureOSequences
