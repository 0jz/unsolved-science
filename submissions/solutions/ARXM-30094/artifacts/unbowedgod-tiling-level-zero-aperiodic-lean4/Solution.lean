import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Kolountzakis–Lev, arXiv:2009.09410v2, §6.3.
Pointwise level-zero case of the negative answer in Tselishchev,
arXiv:2608.09354, Theorem 1.2, by finite-difference telescoping.
-/

namespace CompactTranslateTiling

open Finset Set MeasureTheory
open scoped Topology

noncomputable section

private def diff (a : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := g x - g (x - a)

private def hat (x : ℝ) : ℝ := max (1 - |x|) 0

private theorem hat_zero {x : ℝ} (hx : 1 ≤ |x|) : hat x = 0 :=
  max_eq_right (sub_nonpos.mpr hx)

private theorem diff_zero {a R : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, R ≤ |x| → g x = 0) {x : ℝ} (hx : R + |a| ≤ |x|) :
    diff a g x = 0 := by
  have hshift : |x| ≤ |x - a| + |a| := by
    simpa only [sub_add_cancel] using abs_add_le (x - a) a
  rw [diff, hg x (by linarith [abs_nonneg a]), hg (x - a) (by linarith), sub_self]

private theorem eventual_zero_on_ray {g : ℝ → ℝ} {R : ℝ}
    (hg : ∀ t, R ≤ |t| → g t = 0) (x d : ℝ) (hd : d ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g (x + (n : ℝ) * d) = 0 := by
  have hdpos : 0 < |d| := abs_pos.mpr hd
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + |x|) / |d|)
  refine ⟨N, fun n hn => hg _ ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hbound : R + |x| < (n : ℝ) * |d| :=
    (div_lt_iff₀ hdpos).mp (hN.trans_le hn')
  have htri := abs_add_le (x + (n : ℝ) * d) (-x)
  rw [show x + (n : ℝ) * d + -x = (n : ℝ) * d by ring,
    abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at htri
  linarith

private theorem telescoping (h : ℕ → ℝ) (hz : ∃ N, ∀ n ≥ N, h n = 0) :
    (∑' n : ℕ, (h n - h (n + 1))) = h 0 := by
  obtain ⟨N, hN⟩ := hz
  rw [tsum_eq_sum (s := range N)]
  · rw [sum_range_sub', hN N le_rfl, sub_zero]
  · intro n hn
    have hn' : N ≤ n := Nat.le_of_not_gt (fun h => hn (mem_range.mpr h))
    simp [hN n hn', hN (n + 1) (by omega)]

private theorem forward_sum {g : ℝ → ℝ} {R : ℝ}
    (hg : ∀ t, R ≤ |t| → g t = 0) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∑' n : ℕ, diff a g (x - (n : ℝ) * a)) = g x := by
  let h (n : ℕ) := g (x + (n : ℝ) * (-a))
  have heq (n : ℕ) : diff a g (x - (n : ℝ) * a) = h n - h (n + 1) := by
    unfold diff h
    push_cast
    ring_nf
  rw [tsum_congr heq, telescoping h (eventual_zero_on_ray hg x (-a) (by linarith))]
  simp [h]

private theorem backward_sum {g : ℝ → ℝ} {R : ℝ}
    (hg : ∀ t, R ≤ |t| → g t = 0) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∑' n : ℕ, diff a g (x + ((n : ℝ) + 1) * a)) = -g x := by
  let h (n : ℕ) := g (x + (n : ℝ) * a)
  have heq (n : ℕ) : diff a g (x + ((n : ℝ) + 1) * a) = -(h n - h (n + 1)) := by
    unfold diff h
    push_cast
    rw [show x + ((n : ℝ) + 1) * a - a = x + (n : ℝ) * a by ring]
    ring
  rw [tsum_congr heq, tsum_neg, telescoping h (eventual_zero_on_ray hg x a ha.ne')]
  simp [h]

abbrev Grid := ℕ × ℕ × ℕ
abbrev Index := Bool × Grid

private def grid (a b c : ℝ) (p : Grid) : ℝ :=
  (p.1 : ℝ) * a + (p.2.1 : ℝ) * b + (p.2.2 : ℝ) * c

private def center (a b c : ℝ) (p : Index) : ℝ :=
  if p.1 then -(a + b + c) - grid a b c p.2 else grid a b c p.2

private def tile (a b c : ℝ) : ℝ → ℝ := diff c (diff b (diff a hat))

private theorem tile_zero (a b c : ℝ) (x : ℝ)
    (hx : 1 + |a| + |b| + |c| ≤ |x|) : tile a b c x = 0 :=
  diff_zero (fun _ => diff_zero (fun _ => diff_zero (fun _ => hat_zero))) hx

private theorem tile_one {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    tile a b c 0 = 1 := by
  unfold tile diff
  simp only [zero_sub]
  have h (x : ℝ) (hx : x ≤ -1) : hat x = 0 := hat_zero (by rw [abs_of_nonpos (by linarith)]; linarith)
  rw [h (-a) (by linarith), h (-b) (by linarith), h (-b-a) (by linarith),
      h (-c) (by linarith), h (-c-a) (by linarith),
      h (-c-b) (by linarith), h (-c-b-a) (by linarith)]
  norm_num [hat]

private theorem tile_continuous (a b c : ℝ) : Continuous (tile a b c) := by
  unfold tile diff hat
  fun_prop

private theorem tile_compact (a b c : ℝ) : HasCompactSupport (tile a b c) := by
  let R := 1 + |a| + |b| + |c|
  apply HasCompactSupport.intro (K := Set.Icc (-R) R) isCompact_Icc
  intro x hx
  apply tile_zero
  by_contra! h
  exact hx (Set.mem_Icc.mpr (abs_le.mp h.le))

private def box (N : ℕ) : Finset Index :=
  Finset.univ.product ((range (N+1)).product ((range (N+1)).product (range (N+1))))

private theorem box_card (N : ℕ) : (box N).card = 2 * (N+1)^3 := by
  simp [box, pow_succ, mul_assoc]

private theorem mem_box_of_abs {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (p : Index) (N : ℕ) (hN : |center a b c p| ≤ N) : p ∈ box N := by
  obtain ⟨sgn, i, j, k⟩ := p
  have hi : (i : ℝ) ≤ (i : ℝ) * a := le_mul_of_one_le_right (by positivity) ha
  have hj : (j : ℝ) ≤ (j : ℝ) * b := le_mul_of_one_le_right (by positivity) hb
  have hk : (k : ℝ) ≤ (k : ℝ) * c := le_mul_of_one_le_right (by positivity) hc
  have hgrid : grid a b c (i,j,k) ≤ N := by
    cases sgn
    · exact (le_abs_self _).trans hN
    · have h := (neg_le_abs (center a b c (true,i,j,k))).trans hN
      simp [center] at h
      linarith
  simp only [grid] at hgrid
  have iN : (i : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
  have jN : (j : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) k]
  have kN : (k : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  rw [box]
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast iN)),
      Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast jN)),
          Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast kN))⟩⟩⟩

private theorem center_support {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (x : ℝ) :
    (Function.support (fun p : Index => tile a b c (x - center a b c p))).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|x| + (1 + |a| + |b| + |c|))
  apply (box N).finite_toSet.subset
  intro p hp
  apply mem_box_of_abs ha hb hc p
  by_contra! hout
  have htri := abs_add_le (x - center a b c p) (-x)
  rw [show x - center a b c p + -x = -center a b c p by ring, abs_neg, abs_neg] at htri
  exact hp (tile_zero a b c _ (by linarith))

private theorem center_summable {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (x : ℝ) : Summable (fun p : Index => tile a b c (x - center a b c p)) := by
  let h := center_support ha hb hc x
  apply summable_of_ne_finset_zero (s := h.toFinset)
  intro p hp
  by_contra! hn
  exact hp (h.mem_toFinset.mpr hn)

private theorem grid_tsum (f : Grid → ℝ) (hf : Summable f) :
    (∑' p, f p) = ∑' i, ∑' j, ∑' k, f (i,j,k) := by
  rw [hf.tsum_prod]
  exact tsum_congr fun i => (hf.prod_factor i).tsum_prod

private theorem tile_tsum {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (x : ℝ) : (∑' p : Index, tile a b c (x - center a b c p)) = 0 := by
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hcp : 0 < c := by linarith
  have h0 : ∀ t, 1 ≤ |t| → hat t = 0 := fun _ => hat_zero
  have h1 : ∀ t, 1 + |a| ≤ |t| → diff a hat t = 0 := fun _ => diff_zero h0
  have h2 : ∀ t, 1 + |a| + |b| ≤ |t| → diff b (diff a hat) t = 0 :=
    fun _ => diff_zero h1
  let g (p : Index) := tile a b c (x - center a b c p)
  have hs : Summable g := center_summable ha hb hc x
  change (∑' p : Index, g p) = 0
  have hpos : (∑' q : Grid, g (false,q)) = hat x := by
    rw [grid_tsum _ (hs.prod_factor false)]
    have harg (i j k : ℕ) :
        x - center a b c (false,i,j,k) = (x - (i : ℝ) * a - (j : ℝ) * b) - (k : ℝ) * c := by
      simp only [center, Bool.false_eq_true, ite_false, grid]
      ring
    simp only [g, tile, harg]
    simp_rw [forward_sum h2 hcp, forward_sum h1 hbp, forward_sum h0 hap]
  have hneg : (∑' q : Grid, g (true,q)) = -hat x := by
    rw [grid_tsum _ (hs.prod_factor true)]
    have harg (i j k : ℕ) :
        x - center a b c (true,i,j,k) =
          (x + ((i : ℝ) + 1) * a + ((j : ℝ) + 1) * b) + ((k : ℝ) + 1) * c := by
      simp only [center, ite_true, grid]
      ring
    have hj (i : ℕ) :
        (∑' j : ℕ, -diff b (diff a hat) (x + ((i : ℝ) + 1) * a + ((j : ℝ) + 1) * b)) =
          diff a hat (x + ((i : ℝ) + 1) * a) := by
      rw [tsum_neg, backward_sum h1 hbp, neg_neg]
    simp only [g, tile, harg]
    simp_rw [backward_sum h2 hcp, hj, backward_sum h0 hap]
  rw [hs.tsum_prod, tsum_fintype]
  simp [hpos, hneg]

private def t : ℝ := liouvilleNumber 2
private def b : ℝ := 1 + t
private def c : ℝ := 1 + t^2

private theorem t_nonneg : 0 ≤ t := by
  unfold t liouvilleNumber
  exact tsum_nonneg (fun _ => by positivity)

private theorem b_ge_one : 1 ≤ b := by unfold b; linarith [t_nonneg]
private theorem c_ge_one : 1 ≤ c := by unfold c; linarith [sq_nonneg t]

private theorem independent (i j k : ℤ) (h : (i : ℝ) + (j : ℝ) * b + (k : ℝ) * c = 0) :
    i = 0 ∧ j = 0 ∧ k = 0 := by
  open Polynomial in
  let p : Polynomial ℤ := C (i+j+k) + C j * X^1 + C k * X^2
  have hp : Polynomial.aeval t p = 0 := by
    dsimp [p]
    simp
    unfold b c at h
    linear_combination h
  have ht : Transcendental ℤ t := by
    unfold t
    exact_mod_cast transcendental_liouvilleNumber (m := 2) (by decide)
  have hz := transcendental_iff.mp ht p hp
  have h0 := congrArg (fun q : Polynomial ℤ => q.coeff 0) hz
  have h1 := congrArg (fun q : Polynomial ℤ => q.coeff 1) hz
  have h2 := congrArg (fun q : Polynomial ℤ => q.coeff 2) hz
  simp only [p, Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X_pow] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨by omega, h1, h2⟩

private theorem grid_injective : Function.Injective (grid 1 b c) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ heq
  have h := independent ((i : ℤ) - i') ((j : ℤ) - j') ((k : ℤ) - k') (by
    push_cast
    simp only [grid, mul_one] at heq
    linear_combination heq)
  obtain ⟨hi,hj,hk⟩ := h
  have hi' : i = i' := by omega
  have hj' : j = j' := by omega
  have hk' : k = k' := by omega
  simp [hi', hj', hk']

private theorem grid_nonneg (q : Grid) : 0 ≤ grid 1 b c q := by
  have hb : 0 ≤ b := by linarith [b_ge_one]
  have hc : 0 ≤ c := by linarith [c_ge_one]
  unfold grid
  positivity

private theorem center_injective : Function.Injective (center 1 b c) := by
  rintro ⟨s,p⟩ ⟨s',q⟩ heq
  have hp := grid_nonneg p
  have hq := grid_nonneg q
  cases s <;> cases s' <;> simp [center] at heq ⊢
  · exact grid_injective heq
  · linarith [b_ge_one, c_ge_one]
  · linarith [b_ge_one, c_ge_one]
  · exact grid_injective (by linarith)

private def shifts : Set ℝ := Set.range (center 1 b c)

private theorem shifts_in_box {N : ℕ} :
    shifts ∩ Set.Icc (-(N : ℝ)) N ⊆ center 1 b c '' (↑(box N) : Set Index) := by
  rintro _ ⟨⟨p, rfl⟩, hp⟩
  exact ⟨p, mem_box_of_abs le_rfl b_ge_one c_ge_one p N (abs_le.mpr hp), rfl⟩

private theorem natural_window_bound (N : ℕ) :
    (shifts ∩ Set.Icc (-(N : ℝ)) N).ncard ≤ 2 * (N+1)^3 := by
  have hfin := (box N).finite_toSet.image (center 1 b c)
  calc
    _ ≤ (center 1 b c '' (↑(box N) : Set Index)).ncard :=
      Set.ncard_le_ncard shifts_in_box hfin
    _ = 2 * (N+1)^3 := by
      rw [Set.ncard_image_of_injective _ center_injective, Set.ncard_coe_finset, box_card]

private theorem finite_window (u v : ℝ) : (shifts ∩ Set.Icc u v).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-u) v)
  apply ((box N).finite_toSet.image (center 1 b c)).subset
  intro y hy
  have hu := (le_max_left (-u) v).trans hN.le
  have hv := (le_max_right (-u) v).trans hN.le
  exact shifts_in_box ⟨hy.1, ⟨by linarith [hy.2.1], hy.2.2.trans hv⟩⟩

private theorem shifts_unbounded_density (M : ℕ) :
    ∃ x : ℝ, M < (shifts ∩ Set.Ico x (x+1)).ncard := by
  let x : ℤ := ⌊(M : ℝ) * b⌋
  let n (j : Fin (M+1)) : ℤ := x - ⌊(j.val : ℝ) * b⌋
  have hn (j : Fin (M+1)) : 0 ≤ n j := by
    apply sub_nonneg.mpr
    apply Int.floor_mono
    apply mul_le_mul_of_nonneg_right _ (by linarith [b_ge_one])
    exact_mod_cast Nat.le_of_lt_succ j.isLt
  let index (j : Fin (M+1)) : Index := (false, (n j).toNat, j.val, 0)
  let point (j : Fin (M+1)) : ℝ := center 1 b c (index j)
  have hpoint (j : Fin (M+1)) : point j = (x : ℝ) - ⌊(j.val : ℝ) * b⌋ + (j.val : ℝ) * b := by
    have hcast : (((n j).toNat : ℕ) : ℝ) = (n j : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hn j)
    simp [point, index, center, grid, hcast, n]
  have hsub : Set.range point ⊆ shifts ∩ Set.Ico (x : ℝ) (x+1) := by
    rintro _ ⟨j, rfl⟩
    refine ⟨⟨index j, rfl⟩, ?_⟩
    rw [hpoint]
    exact ⟨by linarith [Int.floor_le ((j.val : ℝ) * b)],
      by linarith [Int.lt_floor_add_one ((j.val : ℝ) * b)]⟩
  have hinj : Function.Injective point := by
    intro j k h
    exact Fin.ext (congrArg (fun p : Index => p.2.2.1) (center_injective h))
  have hf : (shifts ∩ Set.Ico (x : ℝ) (x+1)).Finite :=
    (finite_window x (x+1)).subset (fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩)
  refine ⟨x, lt_of_lt_of_le (Nat.lt_succ_self M) ?_⟩
  have hcard := Set.ncard_le_ncard hsub hf
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  exact hcard

private theorem shifts_no_period (d : ℝ) (hd : 0 < d) :
    ¬ Function.Periodic (fun y => y ∈ shifts) d := by
  intro hper
  let M := (shifts ∩ Set.Icc 0 (d+1)).ncard
  obtain ⟨x, hx⟩ := shifts_unbounded_density M
  let n : ℤ := ⌊x/d⌋
  have hlo := (le_div_iff₀ hd).mp (Int.floor_le (x/d))
  have hhi := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x/d))
  have hsub (y : ℝ) (hy : y ∈ shifts ∩ Set.Ico x (x+1)) :
      y - (n : ℝ)*d ∈ shifts ∩ Set.Icc 0 (d+1) := by
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · rw [show ((y - (n : ℝ)*d) ∈ shifts) = (y ∈ shifts) from hper.sub_int_mul_eq n]
      exact hy.1
    · change 0 ≤ y - (n : ℝ)*d
      linarith [hy.2.1]
    · change y - (n : ℝ)*d ≤ d+1
      linarith [hy.2.2, show (n : ℝ) = ⌊x/d⌋ from rfl]
  have := Set.ncard_le_ncard_of_injOn (fun y : ℝ => y - (n : ℝ)*d) hsub
    (fun _ _ _ _ heq => sub_left_injective heq) (finite_window 0 (d+1))
  exact (not_lt_of_ge this) hx

private theorem translates (x : ℝ) :
    (Function.support (fun p : shifts => tile 1 b c (x - p.val))).Finite ∧
    (∑' p : shifts, tile 1 b c (x - p.val)) = 0 := by
  let e := Equiv.ofInjective (center 1 b c) center_injective
  let g := fun p : shifts => tile 1 b c (x - p.val)
  have he (p : Index) : (e p).val = center 1 b c p := rfl
  constructor
  · apply ((center_support le_rfl b_ge_one c_ge_one x).image e).subset
    intro p hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    have hval := congrArg Subtype.val (e.apply_symm_apply p)
    rw [he] at hval
    change tile 1 b c (x - p.val) ≠ 0 at hp
    simpa only [Function.mem_support, hval] using hp
  · change (∑' p : shifts, g p) = 0
    calc
      (∑' p : shifts, g p) = ∑' p : Index, g (e p) := (e.tsum_eq g).symm
      _ = 0 := by simpa only [g, he] using tile_tsum le_rfl b_ge_one c_ge_one x

/-- A compactly supported nonzero integrable function tiles pointwise at level zero
by a locally finite set of tempered growth and unbounded density with no positive period. -/
theorem counterexample_section_6_3 :
    ∃ (f : ℝ → ℝ) (Λ : Set ℝ),
      Continuous f ∧ HasCompactSupport f ∧ Integrable f ∧
      ¬ (f =ᵐ[volume] (0 : ℝ → ℝ)) ∧
      (∀ u v : ℝ, (Λ ∩ Set.Icc u v).Finite) ∧
      (∀ N : ℕ, (Λ ∩ Set.Icc (-(N : ℝ)) N).ncard ≤ 2 * (N+1)^3) ∧
      (∀ M : ℕ, ∃ x : ℝ, M < (Λ ∩ Set.Ico x (x+1)).ncard) ∧
      (∀ d : ℝ, 0 < d → ¬ Function.Periodic (fun y => y ∈ Λ) d) ∧
      (∀ x : ℝ, (Function.support (fun p : Λ => f (x - p.val))).Finite ∧
        (∑' p : Λ, f (x - p.val)) = 0) := by
  let f := tile 1 b c
  have hcont : Continuous f := tile_continuous 1 b c
  have hcompact : HasCompactSupport f := tile_compact 1 b c
  refine ⟨f, shifts, hcont, hcompact, hcont.integrable_of_hasCompactSupport hcompact,
    ?_, finite_window, natural_window_bound, shifts_unbounded_density, shifts_no_period, translates⟩
  intro h
  have hzero := (hcont.ae_eq_iff_eq volume continuous_const).mp h
  have h0 : f 0 = 0 := congrFun hzero 0
  have hone : f 0 = 1 := tile_one le_rfl b_ge_one c_ge_one
  linarith

end
end CompactTranslateTiling
