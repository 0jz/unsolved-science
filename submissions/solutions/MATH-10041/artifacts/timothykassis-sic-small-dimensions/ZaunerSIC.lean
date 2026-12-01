import Mathlib

/-!
# SIC-POVMs in dimensions 2, 3, 4, 7, 8, 19 (explicit), and basic structure (MATH-10041)

A SIC in `ℂ^d`: `d²` unit vectors with `|⟨v_i, v_j⟩|² = 1/(d+1)` for all `i ≠ j`.

* `hasSIC_small` : SICs exist for `d = 2, 3, 4, 7, 8, 19`.
* `hasWHSIC_two/three/four/seven/nineteen` : the stronger Weyl-Heisenberg covariant form.
* `card_le_sq_of_equiangular` : at most `d²` equiangular lines in `ℂ^d`.
* `angle_eq_of_card_eq_sq`, `hasSIC_iff_equiangular` : the value `1/(d+1)` is forced.
* `IsSICFamily.sum_proj` : the projectors sum to `d • 1`, i.e. a SIC is a POVM.

ALL of these are classical results (Zauner 1999; Renes, Blume-Kohout, Scott, Caves 2004; Hoggar 1998;
Appleby 2005). The general conjecture is NOT proved in this file. See NOTES.md for its 2026 status.
-/

open scoped BigOperators ComplexConjugate InnerProductSpace
open Finset

namespace ZaunerSIC

/-- A SIC family indexed by `ι` in `ℂ^n`. -/
def IsSICFamily {ι n : Type*} [Fintype ι] [Fintype n] (v : ι → EuclideanSpace ℂ n) : Prop :=
  Fintype.card ι = Fintype.card n ^ 2 ∧ (∀ i, ‖v i‖ = 1) ∧
    ∀ i j, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ^ 2 = 1 / ((Fintype.card n : ℝ) + 1)

/-- A SIC-POVM exists in dimension `d`. -/
def HasSIC (d : ℕ) : Prop :=
  ∃ v : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d), (∀ i, ‖v i‖ = 1) ∧
    ∀ i j, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ^ 2 = 1 / ((d : ℝ) + 1)

/-- Weyl–Heisenberg displacement. -/
noncomputable def whD {d : ℕ} [NeZero d] (a b : ZMod d) (f : EuclideanSpace ℂ (ZMod d)) :
    EuclideanSpace ℂ (ZMod d) :=
  WithLp.toLp 2 fun k => ZMod.stdAddChar (b * k) * f (k - a)

noncomputable def whOrbit {d : ℕ} [NeZero d] (f : EuclideanSpace ℂ (ZMod d)) :
    ZMod d × ZMod d → EuclideanSpace ℂ (ZMod d) := fun p => whD p.1 p.2 f

/-- A Weyl–Heisenberg covariant SIC exists in dimension `d`. -/
def HasWHSIC (d : ℕ) [NeZero d] : Prop :=
  ∃ f : EuclideanSpace ℂ (ZMod d), IsSICFamily (whOrbit f)

theorem IsSICFamily.hasSIC {ι n : Type*} [Fintype ι] [Fintype n] {v : ι → EuclideanSpace ℂ n}
    (h : IsSICFamily v) : HasSIC (Fintype.card n) := by
  obtain ⟨hc, h1, h2⟩ := h
  let e : Fin (Fintype.card n ^ 2) ≃ ι := (Fintype.equivFinOfCardEq hc).symm
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Fintype.equivFin n)
  refine ⟨fun i => L (v (e i)), fun i => by rw [L.norm_map, h1], fun i j hij => ?_⟩
  rw [L.inner_map_map]
  exact h2 _ _ (fun h => hij (e.injective h))

theorem HasWHSIC.hasSIC {d : ℕ} [NeZero d] (h : HasWHSIC d) : HasSIC d := by
  obtain ⟨f, hf⟩ := h
  simpa [ZMod.card] using hf.hasSIC

/-- ambiguity function -/
noncomputable def amb {d : ℕ} [NeZero d] (u : ZMod d → ℂ) (a b : ZMod d) : ℂ :=
  ∑ k, conj (u k) * (ZMod.stdAddChar (b * k) * u (k - a))

noncomputable def autoG {d : ℕ} [NeZero d] (u : ZMod d → ℂ) (s t : ZMod d) : ℂ :=
  ∑ r, conj (u r) * u (r + s) * u (r + t) * conj (u (r + s + t))

theorem conj_chi {d : ℕ} [NeZero d] (x : ZMod d) :
    conj (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_conj]

theorem amb_mul_conj {d : ℕ} [NeZero d] (u : ZMod d → ℂ) (a b : ZMod d) :
    amb u a b * conj (amb u a b) = ∑ t, ZMod.stdAddChar (b * t) * autoG u a t := by
  have h1 : amb u a b = ∑ k, conj (u (k + a)) * (ZMod.stdAddChar (b * (k + a)) * u k) := by
    unfold amb
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    simp
  rw [h1, map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  have h2 : ∀ l : ZMod d, (∑ k, conj (u (k + a)) * (ZMod.stdAddChar (b * (k + a)) * u k) *
      conj (conj (u (l + a)) * (ZMod.stdAddChar (b * (l + a)) * u l))) =
      ∑ t, ZMod.stdAddChar (b * t) * (conj (u l) * u (l + a) * u (l + t) * conj (u (l + a + t))) := by
    intro l
    rw [← Equiv.sum_comp (Equiv.addLeft l)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Equiv.coe_addLeft, map_mul, Complex.conj_conj, conj_chi]
    have : (ZMod.stdAddChar (b * t) : ℂ) =
        ZMod.stdAddChar (b * (l + t + a)) * ZMod.stdAddChar (-(b * (l + a))) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [this, show l + a + t = l + t + a by ring]
    ring
  rw [Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [autoG, Finset.mul_sum]

theorem inner_whD {d : ℕ} [NeZero d] (f : EuclideanSpace ℂ (ZMod d)) (p q : ZMod d × ZMod d) :
    ‖⟪whOrbit f p, whOrbit f q⟫_ℂ‖ = ‖amb (fun k => f k) (q.1 - p.1) (q.2 - p.2)‖ := by
  have : ⟪whOrbit f p, whOrbit f q⟫_ℂ =
      ZMod.stdAddChar ((q.2 - p.2) * p.1) * amb (fun k => f k) (q.1 - p.1) (q.2 - p.2) := by
    rw [PiLp.inner_apply, ← Equiv.sum_comp (Equiv.addRight p.1), amb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [whOrbit, whD, Equiv.coe_addRight, RCLike.inner_apply, map_mul, conj_chi,
      add_sub_cancel_right]
    have : (ZMod.stdAddChar ((q.2 - p.2) * p.1) : ℂ) * ZMod.stdAddChar ((q.2 - p.2) * k) =
        ZMod.stdAddChar (q.2 * (k + p.1)) * ZMod.stdAddChar (-(p.2 * (k + p.1))) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
    rw [show k + p.1 - q.1 = k - (q.1 - p.1) by ring]
    linear_combination (-(conj (f k)) * f (k - (q.1 - p.1))) * this
  rw [this, norm_mul, AddChar.norm_apply, one_mul]

/-- Criterion: a polynomial autocorrelation identity certifies a WH fiducial. -/
theorem isSIC_of_autoG {d : ℕ} [NeZero d] (u : ZMod d → ℂ) (N : ℝ) (hN : 0 < N)
    (h : ∀ s t, autoG u s t =
      ((if s = 0 then 1 else 0) + (if t = 0 then 1 else 0)) * ((N : ℂ) ^ 2 / (d + 1))) :
    IsSICFamily (whOrbit (WithLp.toLp 2 fun k => ((1 / Real.sqrt N : ℝ) : ℂ) * u k)) := by
  set c : ℂ := ((1 / Real.sqrt N : ℝ) : ℂ) with hc
  have hs : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  have hsp : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hcc : ‖c‖ ^ 2 = 1 / N := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, hs, one_pow]
  have hamb : ∀ a b, ‖amb (fun k => c * u k) a b‖ ^ 2 = ‖amb u a b‖ ^ 2 / N ^ 2 := by
    intro a b
    have : amb (fun k => c * u k) a b = (conj c * c) * amb u a b := by
      unfold amb; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul]; ring
    rw [this, norm_mul, norm_mul, RCLike.norm_conj, ← sq, mul_pow, hcc]; field_simp
  have hd : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hdr : ((d : ℝ) + 1) ≠ 0 := by positivity
  have key : ∀ a b, ‖amb u a b‖ ^ 2 =
      (1 + if a = 0 ∧ b = 0 then (d : ℝ) else 0) * (N ^ 2 / (d + 1)) := by
    intro a b
    have h1 := amb_mul_conj u a b
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    simp only [h] at h1
    have h3 : ∑ t : ZMod d, (ZMod.stdAddChar (b * t) : ℂ) = if b = 0 then (d : ℂ) else 0 := by
      have := AddChar.sum_mulShift (R := ZMod d) (R' := ℂ) b (ZMod.isPrimitive_stdAddChar d)
      simp only [ZMod.card, Nat.cast_ite, Nat.cast_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun t _ => by rw [mul_comm]
    have h2 : ∑ t : ZMod d, (ZMod.stdAddChar (b * t) : ℂ) *
        (((if a = 0 then 1 else 0) + (if t = 0 then 1 else 0)) * ((N : ℂ) ^ 2 / (d + 1))) =
        (1 + if a = 0 ∧ b = 0 then (d : ℂ) else 0) * ((N : ℂ) ^ 2 / (d + 1)) := by
      simp only [← mul_assoc, mul_add, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, h3]
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, AddChar.map_zero_eq_one]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, add_comm]
    rw [h2] at h1
    have : ((‖amb u a b‖ ^ 2 : ℝ) : ℂ) =
      (((1 + if a = 0 ∧ b = 0 then (d : ℝ) else 0) * (N ^ 2 / (d + 1)) : ℝ) : ℂ) := by
      rw [h1]; push_cast; split_ifs <;> simp
    exact_mod_cast this
  refine ⟨by simp [ZMod.card, sq], fun p => ?_, fun p q hpq => ?_⟩
  · have h0 := inner_whD (WithLp.toLp 2 fun k => c * u k) p p
    rw [inner_self_eq_norm_sq_to_K] at h0
    simp only [sub_self] at h0
    have h1 := hamb 0 0
    rw [key] at h1
    rw [← h0] at h1
    simp only [and_self, ite_true, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
    have h2 : (‖whOrbit (WithLp.toLp 2 fun k => c * u k) p‖ ^ 2) ^ 2 = 1 := by
      rw [h1]; field_simp; ring
    nlinarith [norm_nonneg (whOrbit (WithLp.toLp 2 fun k => c * u k) p),
      sq_nonneg (‖whOrbit (WithLp.toLp 2 fun k => c * u k) p‖ ^ 2 - 1),
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 4 ≠ 0)).1
        (by rw [← h2]; ring : ‖whOrbit (WithLp.toLp 2 fun k => c * u k) p‖ ^ 4 = 1)]
  · rw [inner_whD]
    simp only
    rw [hamb, key, ite_eq_right, ZMod.card]
    · field_simp; ring
    · rintro ⟨h1, h2⟩
      exact hpq (Prod.ext (sub_eq_zero.1 h1).symm (sub_eq_zero.1 h2).symm)


/-! ### General structure: the `d²` bound, the forced angle, and the resolution of identity -/

section Structure
variable {ι n : Type*} [Fintype ι] [Fintype n]

/-- The rank-one projector `|v⟩⟨v|`. -/
def proj (v : EuclideanSpace ℂ n) : Matrix n n ℂ := Matrix.of fun k l => v k * conj (v l)

theorem trace_proj_mul (v w : EuclideanSpace ℂ n) :
    (proj v * proj w).trace = ((‖⟪v, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  have : ((‖⟪v, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ⟪v, w⟫_ℂ * conj ⟪v, w⟫_ℂ := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, inner_conj_symm, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum, Matrix.trace,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [proj, Matrix.of_apply, RCLike.inner_apply]; ring

theorem trace_proj (v : EuclideanSpace ℂ n) : (proj v).trace = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Matrix.trace, proj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem trace_sum_smul_mul (v : ι → EuclideanSpace ℂ n) (α : ℝ) (h1 : ∀ i, ‖v i‖ = 1)
    (h2 : ∀ i j, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ^ 2 = α) (c : ι → ℂ) (j : ι) :
    ((∑ i, c i • proj (v i)) * proj (v j)).trace = α * ∑ i, c i + (1 - α) * c j := by
  classical
  rw [Finset.sum_mul, Matrix.trace_sum]
  have : ∀ i, ((c i • proj (v i)) * proj (v j)).trace =
      α * c i + (1 - α) * (if i = j then c i else 0) := by
    intro i
    rw [Matrix.smul_mul, Matrix.trace_smul, trace_proj_mul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [inner_self_eq_norm_sq_to_K, h1]; simp; ring
    · rw [h2 i j hij]; simp [hij]; ring
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ j]
  simp

theorem linearIndependent_proj (v : ι → EuclideanSpace ℂ n) (α : ℝ) (h0 : 0 ≤ α) (hα : α < 1)
    (h1 : ∀ i, ‖v i‖ = 1) (h2 : ∀ i j, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ^ 2 = α) :
    LinearIndependent ℂ fun i => proj (v i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hne : ((1 - α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hα).ne'
  have key : ∀ j, (α : ℂ) * ∑ i, c i + (1 - α) * c j = 0 := by
    intro j
    rw [← trace_sum_smul_mul v α h1 h2 c j, hc]; simp
  have hsum : ((Fintype.card ι * α + (1 - α) : ℝ) : ℂ) * ∑ i, c i = 0 := by
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => key j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_zero] at this
    push_cast; linear_combination this
  have hpos : ((Fintype.card ι * α + (1 - α) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card ι * α + (1 - α) := by
      have : 0 ≤ Fintype.card ι * α := by positivity
      linarith
    exact_mod_cast this.ne'
  have hz := (mul_eq_zero.1 hsum).resolve_left hpos
  intro j
  have := key j
  rw [hz, mul_zero, zero_add] at this
  refine (mul_eq_zero.1 this).resolve_left ?_
  simpa using hne

/-- **Absolute bound**: at most `d²` complex equiangular lines in `ℂ^d`, whatever the angle. -/
theorem card_le_sq_of_equiangular (v : ι → EuclideanSpace ℂ n) (α : ℝ) (hα : α < 1)
    (h1 : ∀ i, ‖v i‖ = 1) (h2 : ∀ i j, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ^ 2 = α) :
    Fintype.card ι ≤ Fintype.card n ^ 2 := by
  classical
  by_cases h0 : 0 ≤ α
  · have := (linearIndependent_proj v α h0 hα h1 h2).fintype_card_le_finrank
    rwa [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at this
  · have hs : Subsingleton ι := ⟨fun i j => by
      by_contra hij
      exact h0 (h2 i j hij ▸ by positivity)⟩
    by_contra hlt
    have hc := Fintype.card_le_one_iff_subsingleton.2 hs
    have hn : Fintype.card n = 0 := by
      by_contra hn
      have : 1 ≤ Fintype.card n ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hn)
      omega
    have : IsEmpty n := Fintype.card_eq_zero_iff.1 hn
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have := h1 i
    rw [Subsingleton.elim (v i) 0, norm_zero] at this
    exact zero_ne_one this

theorem span_proj_eq_top (v : ι → EuclideanSpace ℂ n) (α : ℝ) (h0 : 0 ≤ α) (hα : α < 1)
    (hc : Fintype.card ι = Fintype.card n ^ 2)
    (h1 : ∀ i, ‖v i‖ = 1) (h2 : ∀ i j, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ^ 2 = α) :
    Submodule.span ℂ (Set.range fun i => proj (v i)) = ⊤ := by
  classical
  refine (linearIndependent_proj v α h0 hα h1 h2).span_eq_top_of_card_eq_finrank' ?_
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, hc, sq]

/-- **The angle is forced**: `d²` equiangular lines in `ℂ^d` (`d ≥ 2`) have squared overlap
`1/(d+1)`. -/
theorem angle_eq_of_card_eq_sq (v : ι → EuclideanSpace ℂ n) (α : ℝ) (hα : α < 1)
    (hd : 2 ≤ Fintype.card n) (hc : Fintype.card ι = Fintype.card n ^ 2)
    (h1 : ∀ i, ‖v i‖ = 1) (h2 : ∀ i j, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ^ 2 = α) :
    α = 1 / ((Fintype.card n : ℝ) + 1) := by
  classical
  have hcard : 1 < Fintype.card ι := by rw [hc]; nlinarith
  obtain ⟨i₀, j₀, hij⟩ := Fintype.one_lt_card_iff.1 hcard
  have h0 : 0 ≤ α := h2 i₀ j₀ hij ▸ by positivity
  have hmem : (1 : Matrix n n ℂ) ∈ Submodule.span ℂ (Set.range fun i => proj (v i)) := by
    rw [span_proj_eq_top v α h0 hα hc h1 h2]; trivial
  obtain ⟨c, hcs⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  have hS : ∑ i, c i = Fintype.card n := by
    have := congrArg Matrix.trace hcs
    rw [Matrix.trace_sum, Matrix.trace_one] at this
    simpa [Matrix.trace_smul, trace_proj, h1] using this
  have key : ∀ j, (α : ℂ) * ∑ i, c i + (1 - α) * c j = 1 := by
    intro j
    rw [← trace_sum_smul_mul v α h1 h2 c j, hcs, one_mul, trace_proj, h1]; simp
  have hsum : (Fintype.card n : ℂ) ^ 2 * (α * Fintype.card n) + (1 - α) * Fintype.card n =
      (Fintype.card n : ℂ) ^ 2 := by
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => key j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS] at this
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hc, Nat.cast_pow] at this
    linear_combination this
  have hr : (Fintype.card n : ℝ) ^ 2 * (α * Fintype.card n) + (1 - α) * Fintype.card n =
      (Fintype.card n : ℝ) ^ 2 := by exact_mod_cast hsum
  have hd' : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hd
  set D : ℝ := (Fintype.card n : ℝ)
  have hfac : (D * (D - 1)) * (α * (D + 1) - 1) = 0 := by linear_combination hr
  have hne : D * (D - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have := (mul_eq_zero.1 hfac).resolve_left hne
  rw [eq_div_iff (by linarith)]; linarith

/-- **A SIC is a POVM**: the projectors of a SIC family sum to `d • 1`. -/
theorem IsSICFamily.sum_proj [DecidableEq n] {v : ι → EuclideanSpace ℂ n} (h : IsSICFamily v) :
    ∑ i, proj (v i) = (Fintype.card n : ℂ) • (1 : Matrix n n ℂ) := by
  obtain ⟨hc, h1, h2⟩ := h
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  have hpos : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set α : ℝ := 1 / ((Fintype.card n : ℝ) + 1) with hαd
  have h0 : 0 ≤ α := by positivity
  have hα : α < 1 := by rw [hαd, div_lt_one (by linarith)]; linarith
  have hspan := span_proj_eq_top v α h0 hα hc h1 h2
  set X := ∑ i, proj (v i) - (Fintype.card n : ℂ) • (1 : Matrix n n ℂ) with hX
  have hXj : ∀ j, (X * proj (v j)).trace = 0 := by
    intro j
    have := trace_sum_smul_mul v α h1 h2 (fun _ => 1) j
    simp only [one_smul, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, mul_one] at this
    rw [hX, sub_mul, Matrix.trace_sub, this, Matrix.smul_mul, one_mul, Matrix.trace_smul,
      trace_proj, h1, hαd]
    have : ((Fintype.card n : ℂ) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (Fintype.card n)
    push_cast; simp only [smul_eq_mul]; field_simp; ring
  have hXall : ∀ Y : Matrix n n ℂ, (X * Y).trace = 0 := by
    intro Y
    have hY : Y ∈ Submodule.span ℂ (Set.range fun i => proj (v i)) := by rw [hspan]; trivial
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hXj j
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, Matrix.trace_add, hx, hy, add_zero]
    | smul a x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]
  have : X = 0 := by
    ext k l
    have := hXall (Matrix.single l k 1)
    simpa [Matrix.trace_mul_single] using this
  exact sub_eq_zero.1 this

end Structure

/-! ### Dimensions 2, 3, 4 -/

theorem autoG2 (u : ZMod 2 → ℂ) (s t : ZMod 2) : autoG u s t =
    conj (u 0) * u (0 + s) * u (0 + t) * conj (u (0 + s + t)) +
    conj (u 1) * u (1 + s) * u (1 + t) * conj (u (1 + s + t)) :=
  Fin.sum_univ_two (f := fun r : ZMod 2 => conj (u r) * u (r + s) * u (r + t) * conj (u (r + s + t)))

theorem autoG3 (u : ZMod 3 → ℂ) (s t : ZMod 3) : autoG u s t =
    conj (u 0) * u (0 + s) * u (0 + t) * conj (u (0 + s + t)) +
    conj (u 1) * u (1 + s) * u (1 + t) * conj (u (1 + s + t)) +
    conj (u 2) * u (2 + s) * u (2 + t) * conj (u (2 + s + t)) :=
  Fin.sum_univ_three (f := fun r : ZMod 3 =>
    conj (u r) * u (r + s) * u (r + t) * conj (u (r + s + t)))

theorem autoG4 (u : ZMod 4 → ℂ) (s t : ZMod 4) : autoG u s t =
    conj (u 0) * u (0 + s) * u (0 + t) * conj (u (0 + s + t)) +
    conj (u 1) * u (1 + s) * u (1 + t) * conj (u (1 + s + t)) +
    conj (u 2) * u (2 + s) * u (2 + t) * conj (u (2 + s + t)) +
    conj (u 3) * u (3 + s) * u (3 + t) * conj (u (3 + s + t)) :=
  Fin.sum_univ_four (f := fun r : ZMod 4 =>
    conj (u r) * u (r + s) * u (r + t) * conj (u (r + s + t)))

theorem forall2 {P : ZMod 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ s, P s := fun s => by
  fin_cases s
  exacts [h0, h1]

theorem forall3 {P : ZMod 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ s, P s := fun s => by
  fin_cases s
  exacts [h0, h1, h2]

theorem forall4 {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ s, P s :=
  fun s => by
    fin_cases s
    exacts [h0, h1, h2, h3]

/-- `√x` as a complex number. -/
noncomputable def rt (x : ℝ) : ℂ := ((Real.sqrt x : ℝ) : ℂ)

theorem rt_sq {x : ℝ} (hx : 0 ≤ x) : rt x ^ 2 = (x : ℂ) := by
  unfold rt; exact_mod_cast congrArg (fun y : ℝ => (y : ℂ)) (Real.sq_sqrt hx)

theorem conj_rt (x : ℝ) : conj (rt x) = rt x := Complex.conj_ofReal _

/-- `e^{iπ/4} = (1 + i)/√2`. -/
noncomputable def w8 : ℂ := (1 + Complex.I) * (rt 2 / 2)

theorem w8_sq : w8 ^ 2 = Complex.I := by
  have := rt_sq (x := 2) (by norm_num)
  unfold w8
  push_cast at this
  linear_combination ((1 + Complex.I) ^ 2 / 4) * this + (1 / 2 : ℂ) * Complex.I_sq

theorem conj_w8 : conj w8 = (1 - Complex.I) * (rt 2 / 2) := by
  have h2 : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
  simp only [w8, map_mul, map_add, map_one, map_div₀, conj_rt, Complex.conj_I, h2]
  ring

theorem w8_mul_conj : w8 * conj w8 = 1 := by
  rw [conj_w8, w8]
  have := rt_sq (x := 2) (by norm_num)
  push_cast at this
  linear_combination ((1 - Complex.I ^ 2) / 4) * this - (1 / 2 : ℂ) * Complex.I_sq

/-- Unnormalised tetrahedral fiducial, `d = 2` (squared norm 6). -/
noncomputable def u2 : ZMod 2 → ℂ :=
  (![rt (3 + Real.sqrt 3), w8 * rt (3 - Real.sqrt 3)] : Fin 2 → ℂ)

/-- Unnormalised Hesse fiducial, `d = 3` (squared norm 2). -/
noncomputable def u3 : ZMod 3 → ℂ := (![0, 1, -1] : Fin 3 → ℂ)

/-- Unnormalised fiducial, `d = 4` (squared norm `10 + 2√5`), `x = √(2+√5)`, `w = e^{iπ/4}`. -/
noncomputable def u4 : ZMod 4 → ℂ :=
  (![rt (2 + Real.sqrt 5) + w8, w8 + 1, rt (2 + Real.sqrt 5) - w8, w8 - 1] : Fin 4 → ℂ)

theorem sic2 : IsSICFamily (whOrbit (WithLp.toLp 2 fun k => ((1 / Real.sqrt 6 : ℝ) : ℂ) * u2 k)) := by
  refine isSIC_of_autoG u2 6 (by norm_num) ?_
  have h3 : rt 3 ^ 2 = 3 := by simpa using rt_sq (x := 3) (by norm_num)
  have hlt : Real.sqrt 3 ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have ha : rt (3 + Real.sqrt 3) ^ 2 = 3 + rt 3 := by
    rw [rt_sq (by positivity)]; simp [rt]
  have hb : rt (3 - Real.sqrt 3) ^ 2 = 3 - rt 3 := by
    rw [rt_sq (by linarith)]; simp [rt]
  have hI := Complex.I_sq
  have hw := w8_sq
  have hw' := w8_mul_conj
  have e0 : u2 0 = rt (3 + Real.sqrt 3) := rfl
  have e1 : u2 1 = w8 * rt (3 - Real.sqrt 3) := rfl
  simp only [autoG2]
  generalize hA : rt (3 + Real.sqrt 3) = A at *
  generalize hB : rt (3 - Real.sqrt 3) = B at *
  have cA : conj A = A := by rw [← hA]; exact conj_rt _
  have cB : conj B = B := by rw [← hB]; exact conj_rt _
  generalize hW : conj w8 = W at *
  refine forall2 (forall2 ?_ ?_) (forall2 ?_ ?_) <;>
    simp [e0, e1, cA, zero_add, cB, hW, show (1 : ZMod 2) + 1 = 0 from rfl] <;> grind

theorem sic3 : IsSICFamily (whOrbit (WithLp.toLp 2 fun k => ((1 / Real.sqrt 2 : ℝ) : ℂ) * u3 k)) := by
  refine isSIC_of_autoG u3 2 (by norm_num) ?_
  have e0 : u3 0 = 0 := rfl
  have e1 : u3 1 = 1 := rfl
  have e2 : u3 2 = -1 := rfl
  simp only [autoG3]
  refine forall3 (forall3 ?_ ?_ ?_) (forall3 ?_ ?_ ?_) (forall3 ?_ ?_ ?_) <;>
    norm_num [e0, e1, e2, show u3 3 = 0 from rfl, show u3 4 = 1 from rfl,
      show u3 5 = -1 from rfl, show u3 6 = 0 from rfl, show (1 : ZMod 3) + 1 = 2 from rfl, show (1 : ZMod 3) + 2 = 0 from rfl,
      show (2 : ZMod 3) + 1 = 0 from rfl, show (2 : ZMod 3) + 2 = 1 from rfl,
      show (2 : ZMod 3) ≠ 0 by decide]

theorem sic4 : IsSICFamily (whOrbit (WithLp.toLp 2 fun k =>
    ((1 / Real.sqrt (10 + 2 * Real.sqrt 5) : ℝ) : ℂ) * u4 k)) := by
  refine isSIC_of_autoG u4 (10 + 2 * Real.sqrt 5) (by positivity) ?_
  have h5 : rt 5 ^ 2 = 5 := by simpa using rt_sq (x := 5) (by norm_num)
  have ha : rt (2 + Real.sqrt 5) ^ 2 = 2 + rt 5 := by
    rw [rt_sq (by positivity)]; simp [rt]
  have hN : (((10 + 2 * Real.sqrt 5 : ℝ)) : ℂ) = 10 + 2 * rt 5 := by simp [rt]
  have hI := Complex.I_sq
  have hw := w8_sq
  have hw' := w8_mul_conj
  have e0 : u4 0 = rt (2 + Real.sqrt 5) + w8 := rfl
  have e1 : u4 1 = w8 + 1 := rfl
  have e2 : u4 2 = rt (2 + Real.sqrt 5) - w8 := rfl
  have e3 : u4 3 = w8 - 1 := rfl
  simp only [autoG4, hN]
  generalize hA : rt (2 + Real.sqrt 5) = A at *
  have cA : conj A = A := by rw [← hA]; exact conj_rt _
  generalize hW : conj w8 = W at *
  have hW2 : W ^ 2 = -Complex.I := by grind
  refine forall4 (forall4 ?_ ?_ ?_ ?_) (forall4 ?_ ?_ ?_ ?_) (forall4 ?_ ?_ ?_ ?_) (forall4 ?_ ?_ ?_ ?_) <;>
    simp [e0, e1, e2, e3, cA, hW, show (1 : ZMod 4) + 1 = 2 from rfl,
      show (1 : ZMod 4) + 2 = 3 from rfl, show (1 : ZMod 4) + 3 = 0 from rfl,
      show (2 : ZMod 4) + 1 = 3 from rfl, show (2 : ZMod 4) + 2 = 0 from rfl,
      show (2 : ZMod 4) + 3 = 1 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl,
      show (3 : ZMod 4) + 2 = 1 from rfl, show (3 : ZMod 4) + 3 = 2 from rfl,
      show (2 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide] <;> grind

/-! ### Exact arithmetic in `ℤ[y, e]/(y⁴ = α y² + β, e² = σ y e - 1)` for dimensions 7 and 19 -/

/-- `c₀ + c₁ y + c₂ y² + c₃ y³`. -/
abbrev B := ℤ × ℤ × ℤ × ℤ

/-- `p + q e`. -/
abbrev A := B × B

def B.add (p q : B) : B := (p.1 + q.1, p.2.1 + q.2.1, p.2.2.1 + q.2.2.1, p.2.2.2 + q.2.2.2)

def B.neg (p : B) : B := (-p.1, -p.2.1, -p.2.2.1, -p.2.2.2)

def B.mul (α β : ℤ) : B → B → B
  | (a0, a1, a2, a3), (b0, b1, b2, b3) =>
    let c0 := a0 * b0
    let c1 := a0 * b1 + a1 * b0
    let c2 := a0 * b2 + a1 * b1 + a2 * b0
    let c3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
    let c4 := a1 * b3 + a2 * b2 + a3 * b1
    let c5 := a2 * b3 + a3 * b2
    let c6 := a3 * b3
    (c0 + β * c4 + α * β * c6, c1 + β * c5, c2 + α * c4 + (α * α + β) * c6, c3 + α * c5)

def A.add (p q : A) : A := (B.add p.1 q.1, B.add p.2 q.2)

def A.mul (α β σ : ℤ) (p q : A) : A :=
  let pr := B.mul α β p.1 q.1
  let ps := B.mul α β p.1 q.2
  let qr := B.mul α β p.2 q.1
  let qs := B.mul α β p.2 q.2
  (B.add pr (B.neg qs), B.add (B.add ps qr) (B.mul α β (0, σ, 0, 0) qs))

def B.ev (y : ℂ) (p : B) : ℂ := p.1 + p.2.1 * y + p.2.2.1 * y ^ 2 + p.2.2.2 * y ^ 3

def A.ev (y e : ℂ) (p : A) : ℂ := B.ev y p.1 + B.ev y p.2 * e

theorem B.ev_add (y : ℂ) (p q : B) : B.ev y (B.add p q) = B.ev y p + B.ev y q := by
  simp only [B.ev, B.add]; push_cast; ring

theorem B.ev_neg (y : ℂ) (p : B) : B.ev y (B.neg p) = -B.ev y p := by
  simp only [B.ev, B.neg]; push_cast; ring

theorem B.ev_mul {α β : ℤ} {y : ℂ} (h : y ^ 4 = α * y ^ 2 + β) (p q : B) :
    B.ev y (B.mul α β p q) = B.ev y p * B.ev y q := by
  obtain ⟨a0, a1, a2, a3⟩ := p
  obtain ⟨b0, b1, b2, b3⟩ := q
  simp only [B.ev, B.mul]; push_cast
  linear_combination (-((a1 * b3 + a2 * b2 + a3 * b1 : ℂ) + (a2 * b3 + a3 * b2) * y
    + a3 * b3 * (y ^ 2 + α))) * h

theorem A.ev_add (y e : ℂ) (p q : A) : A.ev y e (A.add p q) = A.ev y e p + A.ev y e q := by
  simp only [A.ev, A.add, B.ev_add]; ring

theorem A.ev_mul {α β σ : ℤ} {y e : ℂ} (h : y ^ 4 = α * y ^ 2 + β) (he : e ^ 2 = σ * y * e - 1)
    (p q : A) : A.ev y e (A.mul α β σ p q) = A.ev y e p * A.ev y e q := by
  have hs : B.ev y (0, σ, 0, 0) = σ * y := by simp [B.ev]
  simp only [A.ev, A.mul, B.ev_add, B.ev_neg, B.ev_mul h, hs]
  linear_combination (-(B.ev y p.2 * B.ev y q.2)) * he

/-- Coordinates: `a` at `0`, `e` at nonzero squares, `ē = σ y - e` at non-squares. -/
def coef (σ : ℤ) (a : B) : Fin 3 → A
  | 0 => (a, (0, 0, 0, 0))
  | 1 => ((0, 0, 0, 0), (1, 0, 0, 0))
  | 2 => ((0, σ, 0, 0), (-1, 0, 0, 0))

/-- complex conjugation swaps `e` and `ē`. -/
def cj : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 2
  | 2 => 1

theorem cj_spec {σ : ℤ} {a : B} {y e : ℂ} (hy : conj y = y) (he : conj e = σ * y - e) (i : Fin 3) :
    conj (A.ev y e (coef σ a i)) = A.ev y e (coef σ a (cj i)) := by
  fin_cases i <;> simp [coef, cj, A.ev, B.ev, hy, he]; ring

/-- `0 ↦ 0`, nonzero squares `↦ 1`, non-squares `↦ 2`; table lookup. -/
def cls7 (r : Fin 7) : Fin 3 := ![0, 1, 1, 2, 1, 2, 2] r

def cls19 (r : Fin 19) : Fin 3 :=
  ![0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 2, 1, 2, 2, 2, 2, 1, 1, 2] r

def termA (α β σ : ℤ) (a : B) (i j k l : Fin 3) : A :=
  A.mul α β σ (A.mul α β σ (A.mul α β σ (coef σ a (cj i)) (coef σ a j)) (coef σ a k))
    (coef σ a (cj l))

/-- List sum of the `autoG` terms in exact arithmetic. -/
def GA {d : ℕ} [NeZero d] (α β σ : ℤ) (a : B) (cls : Fin d → Fin 3) (s t : Fin d) : A :=
  ((List.finRange d).map fun r =>
    termA α β σ a (cls r) (cls (r + s)) (cls (r + t)) (cls (r + s + t))).foldr A.add
      ((0, 0, 0, 0), (0, 0, 0, 0))

theorem ev_GA {d : ℕ} [NeZero d] {α β σ : ℤ} {a : B} {y e : ℂ} (h : y ^ 4 = α * y ^ 2 + β)
    (he : e ^ 2 = σ * y * e - 1) (hy : conj y = y) (hce : conj e = σ * y - e)
    (cls : Fin d → Fin 3) (s t : Fin d) :
    A.ev y e (GA α β σ a cls s t) = ∑ r : Fin d,
      conj (A.ev y e (coef σ a (cls r))) * A.ev y e (coef σ a (cls (r + s))) *
        A.ev y e (coef σ a (cls (r + t))) * conj (A.ev y e (coef σ a (cls (r + s + t)))) := by
  have hl : ∀ (l : List (Fin d)) (g : Fin d → A),
      A.ev y e ((l.map g).foldr A.add ((0, 0, 0, 0), (0, 0, 0, 0))) =
        (l.map fun r => A.ev y e (g r)).sum := by
    intro l g
    induction l with
    | nil => simp [A.ev, B.ev]
    | cons x l ih => simp [A.ev_add, ih]
  rw [GA, hl, ← List.ofFn_eq_map, List.sum_ofFn]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [termA, A.ev_mul h he, cj_spec hy hce]

/-- the integer certificate: `(d+1) G(s,t) = (δ_{s0}+δ_{t0}) N²` in exact arithmetic. -/
def cert {d : ℕ} [NeZero d] (α β σ : ℤ) (a N2 : B) (cls : Fin d → Fin 3) : Prop :=
  ∀ s t : Fin d, A.mul α β σ (((d : ℤ) + 1, 0, 0, 0), (0, 0, 0, 0)) (GA α β σ a cls s t) =
    A.mul α β σ ((((if s = 0 then 1 else 0) + (if t = 0 then 1 else 0)), 0, 0, 0), (0, 0, 0, 0))
      (N2, (0, 0, 0, 0))

instance {d : ℕ} [NeZero d] (α β σ : ℤ) (a N2 : B) (cls : Fin d → Fin 3) :
    Decidable (cert α β σ a N2 cls) := by unfold cert; infer_instance

theorem autoG_of_cert {m : ℕ} {α β σ : ℤ} {a N2 : B} {y e : ℂ}
    (h : y ^ 4 = α * y ^ 2 + β)
    (he : e ^ 2 = σ * y * e - 1) (hy : conj y = y) (hce : conj e = σ * y - e)
    (cls : Fin (m + 1) → Fin 3) (hc : cert α β σ a N2 cls) (N : ℝ) (hN : (N : ℂ) ^ 2 = B.ev y N2)
    (s t : ZMod (m + 1)) :
    autoG (d := m + 1) (fun r => A.ev y e (coef σ a (cls r))) s t =
      ((if s = 0 then 1 else 0) + (if t = 0 then 1 else 0)) *
        ((N : ℂ) ^ 2 / (((m + 1 : ℕ) : ℂ) + 1)) := by
  have h1 : autoG (d := m + 1) (fun r => A.ev y e (coef σ a (cls r))) s t =
      A.ev y e (GA α β σ a cls s t) := (ev_GA h he hy hce cls s t).symm
  have h2 := congrArg (A.ev y e) (hc s t)
  rw [A.ev_mul h he, A.ev_mul h he] at h2
  have h3 : ∀ z : ℤ, A.ev y e ((z, 0, 0, 0), (0, 0, 0, 0)) = z := by intro z; simp [A.ev, B.ev]
  have h4 : A.ev y e (N2, (0, 0, 0, 0)) = (N : ℂ) ^ 2 := by rw [hN]; simp [A.ev, B.ev]
  rw [h3, h3, h4] at h2
  have hd : (((m + 1 : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  rw [h1, ← mul_div_assoc, eq_div_iff hd]
  push_cast at h2 ⊢
  exact (mul_comm _ _).trans h2

/-- A unit-modulus complex number with prescribed real part `c`. -/
noncomputable def eC (c : ℝ) : ℂ := (c : ℂ) + (Real.sqrt (1 - c ^ 2) : ℝ) * Complex.I

theorem conj_eC (c : ℝ) : conj (eC c) = 2 * c - eC c := by
  simp only [eC, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

theorem eC_sq {c : ℝ} (hc : c ^ 2 ≤ 1) : eC c ^ 2 = 2 * c * eC c - 1 := by
  have : ((Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (c : ℂ) ^ 2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (Real.sq_sqrt (by linarith : 0 ≤ 1 - c ^ 2))
    push_cast at this; exact this
  simp only [eC]
  linear_combination Complex.I ^ 2 * this + (1 - (c : ℂ) ^ 2) * Complex.I_sq

/-- `d = 7`: `y = √(1+√2)`. -/
noncomputable def y7 : ℝ := Real.sqrt (1 + Real.sqrt 2)

theorem y7_sq : y7 ^ 2 = 1 + Real.sqrt 2 := Real.sq_sqrt (by positivity)

theorem cert7 : cert 2 1 (-1) (0, -1, 0, 1) (40, 0, 32, 0) cls7 := by decide +kernel

/-- Appleby's `d = 7` fiducial, unnormalised (squared norm `8 + 2√2`): `√2 · y` at `0`, `e` at the
nonzero squares, `ē` at the non-squares, where `|e| = 1`, `Re e = -y/2`. -/
noncomputable def u7 : ZMod 7 → ℂ := fun r =>
  A.ev y7 (eC (-y7 / 2)) (coef (-1) (0, -1, 0, 1) (cls7 r))

theorem sic7 : IsSICFamily (whOrbit (WithLp.toLp 2 fun k =>
    ((1 / Real.sqrt (8 + 2 * Real.sqrt 2) : ℝ) : ℂ) * u7 k)) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hyr : y7 ^ 4 = 2 * y7 ^ 2 + 1 := by
    linear_combination (y7 ^ 2 + Real.sqrt 2 - 1) * y7_sq + h2
  have hy : (y7 : ℂ) ^ 4 = ((2 : ℤ) : ℂ) * (y7 : ℂ) ^ 2 + ((1 : ℤ) : ℂ) := by
    have : ((y7 ^ 4 : ℝ) : ℂ) = ((2 * y7 ^ 2 + 1 : ℝ) : ℂ) := by rw [hyr]
    push_cast at this ⊢; exact this
  have hcc : (-y7 / 2) ^ 2 ≤ 1 := by nlinarith [y7_sq]
  have hNr : (8 + 2 * Real.sqrt 2) ^ 2 = 40 + 32 * y7 ^ 2 := by
    linear_combination 4 * h2 - 32 * y7_sq
  refine isSIC_of_autoG u7 _ (by positivity) fun s t => ?_
  refine autoG_of_cert (m := 6) hy ?_ (Complex.conj_ofReal _) ?_ cls7 cert7 _ ?_ s t
  · rw [eC_sq hcc]; push_cast; ring
  · rw [conj_eC]; push_cast; ring
  · have : (((8 + 2 * Real.sqrt 2) ^ 2 : ℝ) : ℂ) = ((40 + 32 * y7 ^ 2 : ℝ) : ℂ) := by rw [hNr]
    simp only [B.ev]; push_cast at this ⊢; rw [this]; ring

/-- `d = 19`: `y = √((√5-1)/2)`. -/
noncomputable def y19 : ℝ := Real.sqrt ((Real.sqrt 5 - 1) / 2)

theorem one_le_sqrt5 : 1 ≤ Real.sqrt 5 := by
  rw [Real.le_sqrt' (by norm_num)]; norm_num

theorem y19_sq : y19 ^ 2 = (Real.sqrt 5 - 1) / 2 :=
  Real.sq_sqrt (by linarith [one_le_sqrt5])

theorem cert19 : cert (-1) 1 1 (0, 2, 0, 2) (500, 0, 160, 0) cls19 := by decide +kernel

/-- Appleby's `d = 19` fiducial, unnormalised (squared norm `20 + 2√5`): `2(y³ + y) = 2/y` at `0`,
`e` at the nonzero squares, `ē` at the non-squares, where `|e| = 1`, `Re e = y/2`. -/
noncomputable def u19 : ZMod 19 → ℂ := fun r =>
  A.ev y19 (eC (y19 / 2)) (coef 1 (0, 2, 0, 2) (cls19 r))

theorem sic19 : IsSICFamily (whOrbit (WithLp.toLp 2 fun k =>
    ((1 / Real.sqrt (20 + 2 * Real.sqrt 5) : ℝ) : ℂ) * u19 k)) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 5 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hyr : y19 ^ 4 = -y19 ^ 2 + 1 := by
    linear_combination (y19 ^ 2 + (Real.sqrt 5 - 1) / 2 + 1) * y19_sq + h5 / 4
  have hy : (y19 : ℂ) ^ 4 = ((-1 : ℤ) : ℂ) * (y19 : ℂ) ^ 2 + ((1 : ℤ) : ℂ) := by
    have : ((y19 ^ 4 : ℝ) : ℂ) = ((-y19 ^ 2 + 1 : ℝ) : ℂ) := by rw [hyr]
    push_cast at this ⊢; rw [this]; ring
  have hcc : (y19 / 2) ^ 2 ≤ 1 := by nlinarith [y19_sq]
  have hNr : (20 + 2 * Real.sqrt 5) ^ 2 = 500 + 160 * y19 ^ 2 := by
    linear_combination 4 * h5 - 160 * y19_sq
  refine isSIC_of_autoG u19 _ (by positivity) fun s t => ?_
  refine autoG_of_cert (m := 18) hy ?_ (Complex.conj_ofReal _) ?_ cls19 cert19 _ ?_ s t
  · rw [eC_sq hcc]; push_cast; ring
  · rw [conj_eC]; push_cast; ring
  · have : (((20 + 2 * Real.sqrt 5) ^ 2 : ℝ) : ℂ) = ((500 + 160 * y19 ^ 2 : ℝ) : ℂ) := by rw [hNr]
    simp only [B.ev]; push_cast at this ⊢; rw [this]; ring

/-! ### Dimension 8: the Hoggar lines -/

/-- Bitwise dot product mod 2 (as a parity) of two 3-bit indices. -/
def dot3 (b k : Fin 8) : Bool :=
  (b.val.testBit 0 && k.val.testBit 0) ^^ (b.val.testBit 1 && k.val.testBit 1) ^^
    (b.val.testBit 2 && k.val.testBit 2)

/-- Gaussian-integer coordinates of the Hoggar vectors: the orbit of `(-1+2i,1,…,1)` under the
three-qubit Pauli group; `p.1` is the bit-flip mask, `p.2` the sign mask. -/
def hogZ (p : Fin 8 × Fin 8) (k : Fin 8) : ℤ × ℤ :=
  let s : ℤ := if dot3 p.2 k then -1 else 1
  if k.val ^^^ p.1.val = 0 then (-s, 2 * s) else (s, 0)

/-- Real and imaginary parts of `⟨hog p, hog q⟩`. -/
def hogIP (p q : Fin 8 × Fin 8) : ℤ × ℤ :=
  (∑ k, ((hogZ p k).1 * (hogZ q k).1 + (hogZ p k).2 * (hogZ q k).2),
   ∑ k, ((hogZ p k).1 * (hogZ q k).2 - (hogZ p k).2 * (hogZ q k).1))

theorem hog_cert : ∀ p q : Fin 8 × Fin 8,
    (hogIP p q).1 ^ 2 + (hogIP p q).2 ^ 2 = if p = q then 144 else 16 := by decide +kernel

/-- The Hoggar vectors, normalised. -/
noncomputable def hoggar (p : Fin 8 × Fin 8) : EuclideanSpace ℂ (Fin 8) :=
  WithLp.toLp 2 fun k => ((1 / Real.sqrt 12 : ℝ) : ℂ) *
    (((hogZ p k).1 : ℂ) + ((hogZ p k).2 : ℂ) * Complex.I)

theorem inner_hoggar (p q : Fin 8 × Fin 8) : ⟪hoggar p, hoggar q⟫_ℂ =
    (1 / 12 : ℂ) * (((hogIP p q).1 : ℂ) + ((hogIP p q).2 : ℂ) * Complex.I) := by
  have h12 : (((1 / Real.sqrt 12 : ℝ) : ℂ)) ^ 2 = 1 / 12 := by
    have : (1 / Real.sqrt 12) ^ 2 = 1 / 12 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have := congrArg (fun x : ℝ => (x : ℂ)) this
    push_cast at this ⊢; exact this
  rw [PiLp.inner_apply]
  simp only [hogIP]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hoggar, RCLike.inner_apply, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
    map_intCast]
  rw [← h12]
  linear_combination (-(((1 / Real.sqrt 12 : ℝ) : ℂ)) ^ 2 * (hogZ p k).2 * (hogZ q k).2) *
    Complex.I_sq

theorem norm_inner_hoggar (p q : Fin 8 × Fin 8) :
    ‖⟪hoggar p, hoggar q⟫_ℂ‖ ^ 2 = if p = q then 1 else 1 / 9 := by
  rw [inner_hoggar, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq (_ + _)]
  have h1 : Complex.normSq (((hogIP p q).1 : ℂ) + ((hogIP p q).2 : ℂ) * Complex.I) =
      (((hogIP p q).1 ^ 2 + (hogIP p q).2 ^ 2 : ℤ) : ℝ) := by
    simp [Complex.normSq_apply]; ring
  rw [h1, hog_cert]
  split_ifs <;> norm_num

theorem sic8 : IsSICFamily hoggar := by
  refine ⟨by simp, fun p => ?_, fun p q hpq => ?_⟩
  · have := norm_inner_hoggar p p
    rw [inner_self_eq_norm_sq_to_K] at this
    simp only [norm_pow, RCLike.norm_ofReal, abs_norm, ite_true] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 4 ≠ 0)).1
      (by rw [← this]; ring)
  · rw [norm_inner_hoggar]; simp [hpq]; norm_num

/-! ### Main statements -/

theorem hasWHSIC_two : HasWHSIC 2 := ⟨_, sic2⟩
theorem hasWHSIC_three : HasWHSIC 3 := ⟨_, sic3⟩
theorem hasWHSIC_four : HasWHSIC 4 := ⟨_, sic4⟩
theorem hasWHSIC_seven : HasWHSIC 7 := ⟨_, sic7⟩
theorem hasWHSIC_nineteen : HasWHSIC 19 := ⟨_, sic19⟩

theorem hasSIC_eight : HasSIC 8 := by simpa using sic8.hasSIC

/-- **Main theorem.** SIC-POVMs exist in dimensions 2, 3, 4, 7, 8 and 19. -/
theorem hasSIC_small : HasSIC 2 ∧ HasSIC 3 ∧ HasSIC 4 ∧ HasSIC 7 ∧ HasSIC 8 ∧ HasSIC 19 :=
  ⟨hasWHSIC_two.hasSIC, hasWHSIC_three.hasSIC, hasWHSIC_four.hasSIC, hasWHSIC_seven.hasSIC,
    hasSIC_eight, hasWHSIC_nineteen.hasSIC⟩

/-- Faithfulness check for `HasSIC`: for `d ≥ 2`, a SIC exists iff there are `d²` unit vectors whose
pairwise squared overlaps are all equal to *some* common `α < 1`; the value `1/(d+1)` is automatic. -/
theorem hasSIC_iff_equiangular {d : ℕ} (hd : 2 ≤ d) : HasSIC d ↔
    ∃ (α : ℝ) (v : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d)), α < 1 ∧ (∀ i, ‖v i‖ = 1) ∧
      ∀ i j, i ≠ j → ‖⟪v i, v j⟫_ℂ‖ ^ 2 = α := by
  constructor
  · rintro ⟨v, h1, h2⟩
    refine ⟨1 / ((d : ℝ) + 1), v, ?_, h1, h2⟩
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_lt_one (by linarith)]; linarith
  · rintro ⟨α, v, hα, h1, h2⟩
    have := angle_eq_of_card_eq_sq v α hα (by simpa using hd) (by simp) h1 h2
    refine ⟨v, h1, fun i j hij => ?_⟩
    rw [h2 i j hij, this, Fintype.card_fin]

end ZaunerSIC
