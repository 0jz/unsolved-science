import Mathlib

/-
MATH-10059 baseline around Lehmer's problem. NOT a proof of Lehmer's conjecture.
All mathematics here is classical; `kronecker` is assembled from Mathlib's number-field Kronecker
theorem and its Mahler-measure corollaries. `LehmerConjecture` and `StrongLehmerConjecture` are
only *defined*; no theorem below asserts either one.
-/

open Polynomial

namespace Lehmer

/-- Mahler measure of an integer polynomial: Mathlib's analytic Mahler measure
`exp (average over the unit circle of log |p|)` of the image of `p` in `ℂ[X]`. -/
noncomputable def M (p : ℤ[X]) : ℝ := (p.map (Int.castRingHom ℂ)).mahlerMeasure

lemma map_ne_zero' {p : ℤ[X]} (hp : p ≠ 0) : p.map (Int.castRingHom ℂ) ≠ 0 :=
  (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 hp

/-- Jensen's formula for monic integer polynomials (from Mathlib). -/
theorem M_monic {p : ℤ[X]} (hp : p.Monic) :
    M p = ((p.map (Int.castRingHom ℂ)).roots.map (fun a ↦ max 1 ‖a‖)).prod := by
  rw [M, mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hp.map _).leadingCoeff]; simp

theorem M_mul (p q : ℤ[X]) : M (p * q) = M p * M q := by
  simp [M, mahlerMeasure_mul]

theorem one_le_M {p : ℤ[X]} (hp : p ≠ 0) : 1 ≤ M p := one_le_mahlerMeasure_of_ne_zero hp

theorem M_eq_one_of_roots {p : ℤ[X]} (hp : p.Monic)
    (h : ∀ z : ℂ, aeval z p = 0 → ‖z‖ ≤ 1) : M p = 1 := by
  rw [M_monic hp]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  have : aeval a p = 0 := by
    have := (mem_roots'.1 ha).2
    simpa [IsRoot.def, eval_map, aeval_def] using this
  exact max_eq_left (h a this)

/-- **(1) Kronecker's theorem (1857), polynomial form.** -/
theorem kronecker (p : ℤ[X]) (hp : p.Monic) (h0 : p.coeff 0 ≠ 0)
    (h : ∀ z : ℂ, aeval z p = 0 → ‖z‖ ≤ 1) :
    ∀ z : ℂ, aeval z p = 0 → ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
  intro z hz
  refine pow_eq_one_of_mahlerMeasure_eq_one (p := p) (M_eq_one_of_roots hp h) ?_ ?_
  · rintro rfl
    apply h0
    have h1 : ((p.coeff 0 : ℤ) : ℂ) = 0 := by simpa [aeval_def] using hz
    exact_mod_cast h1
  · exact (mem_aroots.2 ⟨hp.ne_zero, hz⟩)

/-- Every product of cyclotomic polynomials (indices `≥ 0`, with `Φ₀ = 1`) has Mahler measure 1. -/
theorem M_prod_cyclotomic (s : Multiset ℕ) : M ((s.map (fun n ↦ cyclotomic n ℤ)).prod) = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [M]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, M_mul, ih, mul_one]
    exact cyclotomic_mahlerMeasure_eq_one (R := ℤ) a

/-- **(1') Kronecker, Mahler-measure form.** For a monic integer polynomial with nonzero constant
term, `M p = 1` iff `p` is a product of cyclotomic polynomials. -/
theorem M_eq_one_iff (p : ℤ[X]) (hp : p.Monic) (h0 : p.coeff 0 ≠ 0) :
    M p = 1 ↔ ∃ s : Multiset ℕ, (∀ n ∈ s, 0 < n) ∧ p = (s.map (fun n ↦ cyclotomic n ℤ)).prod := by
  constructor
  · intro hM
    induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
    | _ d ih =>
    by_cases hdeg : p.natDegree = 0
    · exact ⟨0, by simp, by simpa using hp.natDegree_eq_zero.1 hdeg⟩
    · have hX : ¬ X ∣ p := by rwa [X_dvd_iff]
      obtain ⟨n, hn, q, rfl⟩ := cyclotomic_dvd_of_mahlerMeasure_eq_one (p := p) hM hX
        (fun h ↦ hdeg (natDegree_eq_of_degree_eq_some h))
      have hc := cyclotomic.monic n ℤ
      have hq : q.Monic := hc.of_mul_monic_left hp
      have hq0 : q.coeff 0 ≠ 0 := by
        intro h; apply h0; rw [mul_coeff_zero, h, mul_zero]
      have hMq : M q = 1 := by
        have := M_mul (cyclotomic n ℤ) q
        rw [hM, show M (cyclotomic n ℤ) = 1 from cyclotomic_mahlerMeasure_eq_one (R := ℤ) n,
          one_mul] at this
        exact this.symm
      have hlt : q.natDegree < d := by
        rw [← hd, hc.natDegree_mul hq, natDegree_cyclotomic]
        have := Nat.totient_pos.2 hn
        omega
      obtain ⟨s, hs, hs'⟩ := ih _ hlt q hq hq0 hMq rfl
      refine ⟨n ::ₘ s, ?_, ?_⟩
      · intro m hm
        rcases Multiset.mem_cons.1 hm with rfl | hm
        · exact hn
        · exact hs m hm
      · rw [Multiset.map_cons, Multiset.prod_cons, ← hs']
  · rintro ⟨s, -, rfl⟩
    exact M_prod_cyclotomic s

/-- **Lehmer's polynomial** `x¹⁰ + x⁹ - x⁷ - x⁶ - x⁵ - x⁴ - x³ + x + 1`. -/
noncomputable def L : ℤ[X] :=
  X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

/-- Its trace polynomial: `L(x) = x⁵ T(x + 1/x)`. -/
noncomputable def T : ℤ[X] := X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3

lemma L_natDegree : L.natDegree = 10 := by unfold L; compute_degree!
lemma T_natDegree : T.natDegree = 5 := by unfold T; compute_degree!
lemma L_monic : L.Monic := by unfold L; monicity!
lemma T_monic : T.Monic := by unfold T; monicity!
lemma L_coeff_zero : L.coeff 0 = 1 := by simp [L, coeff_zero_eq_eval_zero]

lemma aeval_L {A : Type*} [CommRing A] (z : A) :
    aeval z L = z ^ 10 + z ^ 9 - z ^ 7 - z ^ 6 - z ^ 5 - z ^ 4 - z ^ 3 + z + 1 := by simp [L]
lemma aeval_T {A : Type*} [CommRing A] (z : A) :
    aeval z T = z ^ 5 + z ^ 4 - 5 * z ^ 3 - 5 * z ^ 2 + 4 * z + 3 := by simp [T, map_ofNat]

lemma L_eq_T {K : Type*} [Field K] (z : K) (hz : z ≠ 0) :
    aeval z L = z ^ 5 * aeval (z + z⁻¹) T := by
  rw [aeval_L, aeval_T]; field_simp; ring

/-- Intermediate value theorem for `T`, sign change up. -/
lemma ivt_up {a b : ℝ} (hab : a ≤ b) (ha : aeval a T < 0) (hb : 0 < aeval b T) :
    ∃ y, a < y ∧ y < b ∧ aeval y T = 0 := by
  have hc : ContinuousOn (fun x : ℝ ↦ aeval x T) (Set.Icc a b) :=
    (Polynomial.continuous_aeval T).continuousOn
  obtain ⟨y, hy, h⟩ := intermediate_value_Ioo hab hc ⟨ha, hb⟩
  exact ⟨y, hy.1, hy.2, h⟩
lemma ivt_down {a b : ℝ} (hab : a ≤ b) (ha : 0 < aeval a T) (hb : aeval b T < 0) :
    ∃ y, a < y ∧ y < b ∧ aeval y T = 0 := by
  have hc : ContinuousOn (fun x : ℝ ↦ aeval x T) (Set.Icc a b) :=
    (Polynomial.continuous_aeval T).continuousOn
  obtain ⟨y, hy, h⟩ := intermediate_value_Ioo' hab hc ⟨hb, ha⟩
  exact ⟨y, hy.1, hy.2, h⟩

/-- A monic real quintic with five distinct known roots splits accordingly. -/
lemma T_split {a b c d e : ℝ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e)
    (ha : aeval a T = 0) (hb : aeval b T = 0) (hc : aeval c T = 0) (hd : aeval d T = 0)
    (he : aeval e T = 0) :
    T.map (Int.castRingHom ℝ) = (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e) := by
  have hT : (T.map (Int.castRingHom ℝ)).Monic := T_monic.map _
  let s : Finset ℝ := {a, b, c, d, e}
  have hs : s.card = 5 := by
    simp only [s]
    repeat rw [Finset.card_insert_of_notMem]
    · simp
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals (repeat' constructor) <;> apply ne_of_lt <;> linarith
  have hroot : ∀ x ∈ s, aeval x T = 0 := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hdvd : (∏ x ∈ s, (X - C x)) ∣ T.map (Int.castRingHom ℝ) := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hxy).isUnit
    · intro x hx
      rw [dvd_iff_isRoot, IsRoot.def, eval_map]
      simpa [aeval_def] using hroot x hx
  have hm : (∏ x ∈ s, (X - C x)).Monic := monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C x
  have hdeg : (∏ x ∈ s, (X - C x)).natDegree = 5 := by
    rw [natDegree_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C x]; simp [hs]
  have := eq_of_monic_of_dvd_of_natDegree_le hm hT hdvd
    (by rw [hdeg, natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int, T_natDegree])
  rw [this]
  simp only [s]
  repeat rw [Finset.prod_insert]
  · simp [mul_assoc]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  all_goals (repeat' constructor) <;> apply ne_of_lt <;> linarith

/-- The five real roots of `T`: four in `(-2,2)`, one just above 2. -/
lemma T_roots : ∃ a b c d l : ℝ, |a| ≤ 2 ∧ |b| ≤ 2 ∧ |c| ≤ 2 ∧ |d| ≤ 2 ∧
    1.1762808182 < l ∧ l < 1.1762808183 ∧ aeval (l + l⁻¹) T = 0 ∧ aeval l L = 0 ∧
    T.map (Int.castRingHom ℝ) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C (l + l⁻¹)) := by
  obtain ⟨a, a1, a2, ha⟩ := ivt_up (a := -2) (b := -1.5) (by norm_num)
    (by rw [aeval_T]; norm_num) (by rw [aeval_T]; norm_num)
  obtain ⟨b, b1, b2, hb⟩ := ivt_down (a := -1.5) (b := -1) (by norm_num)
    (by rw [aeval_T]; norm_num) (by rw [aeval_T]; norm_num)
  obtain ⟨c, c1, c2, hc⟩ := ivt_up (a := -1) (b := 0) (by norm_num)
    (by rw [aeval_T]; norm_num) (by rw [aeval_T]; norm_num)
  obtain ⟨d, d1, d2, hd⟩ := ivt_down (a := 0) (b := 1) (by norm_num)
    (by rw [aeval_T]; norm_num) (by rw [aeval_T]; norm_num)
  have hcont : ContinuousOn (fun x : ℝ ↦ aeval x L) (Set.Icc 1.1762808182 1.1762808183) :=
    (Polynomial.continuous_aeval L).continuousOn
  obtain ⟨l, ⟨l1, l2⟩, hl⟩ := intermediate_value_Ioo (by norm_num) hcont
    (show (0 : ℝ) ∈ _ by constructor <;> (simp only [aeval_L]; norm_num))
  have hl' : aeval l L = 0 := hl
  have l0 : l ≠ 0 := by intro h; rw [h] at l1; norm_num at l1
  have he : aeval (l + l⁻¹) T = 0 := by
    have := L_eq_T l l0
    rw [hl'] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero 5 l0)
  have hl2 : 2 < l + l⁻¹ := by
    have hp : 0 < l := by linarith
    have : l + l⁻¹ - 2 = (l - 1) ^ 2 / l := by field_simp; ring
    have h2 : 0 < (l - 1) ^ 2 / l := div_pos (pow_pos (by linarith) 2) hp
    linarith
  refine ⟨a, b, c, d, l, ?_, ?_, ?_, ?_, l1, l2, he, hl', ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · exact T_split (by linarith) (by linarith) (by linarith) (by linarith) ha hb hc hd he

/-- Roots of `z² - y z + 1` with `y ∈ [-2,2]` lie on the unit circle. -/
lemma quad_norm {y : ℝ} (hy : |y| ≤ 2) {z : ℂ} (h : z ^ 2 - y * z + 1 = 0) : ‖z‖ = 1 := by
  have hy' := abs_le.1 hy
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two] at hre him
  have key : z.re * z.re + z.im * z.im = 1 := by
    by_cases hi : z.im = 0
    · rw [hi] at hre ⊢
      have h1 : (z.re - y / 2) ^ 2 + (1 - y ^ 2 / 4) = 0 := by linarith
      have h2 : 0 ≤ 1 - y ^ 2 / 4 := by nlinarith
      have h3 : (z.re - y / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (z.re - y / 2)]
      have h4 : z.re = y / 2 := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h3]
      nlinarith
    · have h1 : 2 * z.re = y := by
        apply mul_right_cancel₀ hi; linarith
      rw [← h1] at hre; nlinarith
  rw [Complex.norm_def, Complex.normSq_apply, key, Real.sqrt_one]

/-- Complete root location for `L`. -/
theorem L_root_location : ∃ l : ℝ, 1.1762808182 < l ∧ l < 1.1762808183 ∧ aeval l L = 0 ∧
    ∀ z : ℂ, aeval z L = 0 → z = l ∨ z = (l : ℂ)⁻¹ ∨ ‖z‖ = 1 := by
  obtain ⟨a, b, c, d, l, ha, hb, hc, hd, l1, l2, -, hl, hT⟩ := T_roots
  refine ⟨l, l1, l2, hl, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := by rintro rfl; simp [aeval_L] at hz
  have hl0 : (l : ℂ) ≠ 0 := by
    have : l ≠ 0 := by intro h; rw [h] at l1; norm_num at l1
    exact_mod_cast this
  have h1 : aeval (z + z⁻¹) T = 0 := by
    rw [L_eq_T z hz0] at hz
    exact (mul_eq_zero.1 hz).resolve_left (pow_ne_zero 5 hz0)
  have h2 : aeval (z + z⁻¹) (T.map (Int.castRingHom ℝ)) = 0 := by
    rw [← h1, show Int.castRingHom ℝ = algebraMap ℤ ℝ from rfl, aeval_map_algebraMap]
  rw [hT] at h2
  simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, Complex.coe_algebraMap] at h2
  have q : ∀ y : ℝ, z + z⁻¹ - (y : ℂ) = 0 → z ^ 2 - y * z + 1 = 0 := by
    intro y h
    have : z ^ 2 - y * z + 1 = z * (z + z⁻¹ - y) := by field_simp; ring
    rw [this, h, mul_zero]
  rcases h2 with (((h | h) | h) | h) | h
  · exact .inr (.inr (quad_norm ha (q _ h)))
  · exact .inr (.inr (quad_norm hb (q _ h)))
  · exact .inr (.inr (quad_norm hc (q _ h)))
  · exact .inr (.inr (quad_norm hd (q _ h)))
  · have h' := q _ h
    push_cast at h'
    have : (z - l) * (z - (l : ℂ)⁻¹) = 0 := by
      rw [← h']; field_simp; ring
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (sub_eq_zero.1 h)
    · exact .inr (.inl (sub_eq_zero.1 h))

/-- Mahler measure of `x² - y x + 1`, `y ∈ [-2,2]`. -/
lemma quad_mahler {y : ℝ} (hy : |y| ≤ 2) :
    (X ^ 2 - C (y : ℂ) * X + 1 : ℂ[X]).mahlerMeasure = 1 := by
  have hm : (X ^ 2 - C (y : ℂ) * X + 1 : ℂ[X]).Monic := by monicity!
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hm.leadingCoeff, norm_one, one_mul]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
  have := (mem_roots'.1 hr).2
  rw [IsRoot.def] at this
  rw [quad_norm hy (z := r) (by simpa using this)]; simp

/-- Factorization of `L` over `ℂ` into the five quadratics. -/
lemma L_factor {a b c d l : ℝ} (hl : 0 < l)
    (hT : T.map (Int.castRingHom ℝ) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C (l + l⁻¹))) :
    L.map (Int.castRingHom ℂ) =
      (X ^ 2 - C (a : ℂ) * X + 1) * (X ^ 2 - C (b : ℂ) * X + 1) * (X ^ 2 - C (c : ℂ) * X + 1) *
      (X ^ 2 - C (d : ℂ) * X + 1) * ((X - C (l : ℂ)) * (X - C (l : ℂ)⁻¹)) := by
  apply Polynomial.funext
  intro z
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have e1 : eval z (L.map (Int.castRingHom ℂ)) = aeval z L := by
    rw [eval_map]; rfl
  rw [e1]
  by_cases hz : z = 0
  · subst hz; simp [aeval_L, hl0]
  · have h2 : aeval (z + z⁻¹) (T.map (Int.castRingHom ℝ)) = aeval (z + z⁻¹) T := by
      rw [show Int.castRingHom ℝ = algebraMap ℤ ℝ from rfl, aeval_map_algebraMap]
    rw [L_eq_T z hz, ← h2, hT]
    simp only [map_mul, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, eval_mul, eval_sub,
      eval_add, eval_pow, eval_X, eval_C, eval_one, Complex.ofReal_add, Complex.ofReal_inv]
    field_simp
    ring

/-- **(2) Exact Mahler measure of Lehmer's polynomial.** `M(L)` is the real root `l` of `L`
in `(1.1762808182, 1.1762808183)`; all roots other than `l` lie in the closed unit disk. -/
theorem M_L : ∃ l : ℝ, 1.1762808182 < l ∧ l < 1.1762808183 ∧ aeval l L = 0 ∧ M L = l := by
  obtain ⟨a, b, c, d, l, ha, hb, hc, hd, l1, l2, -, hl, hT⟩ := T_roots
  refine ⟨l, l1, l2, hl, ?_⟩
  have hp : 0 < l := by linarith
  rw [M, L_factor hp hT]
  simp only [mahlerMeasure_mul, quad_mahler ha, quad_mahler hb, quad_mahler hc, quad_mahler hd,
    one_mul, mahlerMeasure_X_sub_C, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  rw [max_eq_right (by linarith), max_eq_left (inv_le_one_of_one_le₀ (by linarith)), mul_one]

/-- Numerical bracket for `M(L)`; in particular `1 < M(L) < 1.18`. -/
theorem M_L_bounds : 1.1762808182 < M L ∧ M L < 1.1762808183 := by
  obtain ⟨l, h1, h2, -, h⟩ := M_L; rw [h]; exact ⟨h1, h2⟩

theorem one_lt_M_L : 1 < M L := by linarith [M_L_bounds.1]
theorem M_L_lt : M L < 1.18 := by linarith [M_L_bounds.2]

/-- `L` is not a product of cyclotomic polynomials (`Φ₀ = 1` allowed). -/
theorem L_not_prod_cyclotomic (s : Multiset ℕ) : L ≠ (s.map (fun n ↦ cyclotomic n ℤ)).prod := by
  intro h
  have := M_prod_cyclotomic s
  rw [← h] at this
  exact one_lt_M_L.ne' this

/-! ### `L` has no root of unity as a root, and is irreducible -/

lemma T_mod_two_irreducible : Irreducible (T.map (Int.castRingHom (ZMod 2))) := by
  have hT : T.map (Int.castRingHom (ZMod 2)) = X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1 := by
    have h5 : (5 : (ZMod 2)[X]) = 1 := by
      rw [show (5 : (ZMod 2)[X]) = C 5 from rfl, show (5 : ZMod 2) = 1 from rfl, C_1]
    have h4 : (4 : (ZMod 2)[X]) = 0 := by
      rw [show (4 : (ZMod 2)[X]) = C 4 from rfl, show (4 : ZMod 2) = 0 from rfl, C_0]
    have h3 : (3 : (ZMod 2)[X]) = 1 := by
      rw [show (3 : (ZMod 2)[X]) = C 3 from rfl, show (3 : ZMod 2) = 1 from rfl, C_1]
    simp only [T, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      map_X, Polynomial.map_ofNat, h5, h4, h3, CharTwo.sub_eq_add]
    ring
  have hm : (T.map (Int.castRingHom (ZMod 2))).Monic := T_monic.map _
  have hd : (T.map (Int.castRingHom (ZMod 2))).natDegree = 5 := by
    rw [T_monic.natDegree_map, T_natDegree]
  have hne : T.map (Int.castRingHom (ZMod 2)) ≠ 1 := by
    intro h; rw [h] at hd; simp at hd
  have noroot : ∀ r : ZMod 2, eval r (T.map (Int.castRingHom (ZMod 2))) ≠ 0 := by
    rw [hT]; simp only [eval_add, eval_pow, eval_X, eval_one]; decide
  rw [hm.irreducible_iff_lt_natDegree_lt hne, hd]
  intro q hq hqd hdvd
  have h12 : q.natDegree = 1 ∨ q.natDegree = 2 := by
    simp only [Finset.mem_Ioc] at hqd; omega
  have qroot : ∀ r : ZMod 2, eval r q ≠ 0 := fun r h ↦
    noroot r (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h)
  rcases h12 with h1 | h2
  · apply qroot (-q.coeff 0)
    rw [hq.eq_X_add_C h1]; simp [CharTwo.add_self_eq_zero]
  · have hq2 : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      conv_lhs => rw [hq.as_sum, h2]
      simp [Finset.sum_range_succ]; ring
    have hc : ∀ u v : ZMod 2, (∀ r : ZMod 2, r ^ 2 + u * r + v ≠ 0) → u = 1 ∧ v = 1 := by decide
    obtain ⟨hu, hv⟩ := hc (q.coeff 1) (q.coeff 0) (fun r ↦ by
      have := qroot r; rw [hq2] at this; simpa using this)
    rw [hu, hv] at hq2
    have hx : (T.map (Int.castRingHom (ZMod 2))) = q * (X ^ 3 + 1) + X := by
      have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
      rw [hT, hq2]; simp only [C_1]; linear_combination (-X) * h2
    have : q ∣ X := by
      rw [hx] at hdvd; exact (dvd_add_right (dvd_mul_right _ _)).1 hdvd
    have := natDegree_le_of_dvd this X_ne_zero
    rw [h2, natDegree_X] at this; omega

lemma T_irreducible : Irreducible T :=
  T_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ T_mod_two_irreducible

lemma chebyshev_C_eval {K : Type*} [Field K] (z : K) (hz : z ≠ 0) (n : ℕ) :
    aeval (z + z⁻¹) (Polynomial.Chebyshev.C ℤ n) = z ^ n + (z ^ n)⁻¹ := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Chebyshev.C_zero, map_ofNat]; norm_num
  | one => simp [Chebyshev.C_one]
  | more n h0 h1 =>
    have := Chebyshev.C_add_two ℤ (n : ℤ)
    push_cast at h1 ⊢
    rw [this, map_sub, map_mul, aeval_X, h0, h1]
    field_simp; ring

/-- No root of `L` is a root of unity. -/
theorem L_no_root_of_unity (z : ℂ) (hz : aeval z L = 0) (n : ℕ) (hn : 0 < n) : z ^ n ≠ 1 := by
  intro hzn
  obtain ⟨_, _, _, _, l, _, _, _, _, l1, _, hlT, _, _⟩ := T_roots
  have hz0 : z ≠ 0 := by rintro rfl; simp [aeval_L] at hz
  have h1 : aeval (z + z⁻¹) T = 0 := by
    rw [L_eq_T z hz0] at hz
    exact (mul_eq_zero.1 hz).resolve_left (pow_ne_zero 5 hz0)
  have hint : IsIntegral ℤ (z + z⁻¹) := ⟨T, T_monic, h1⟩
  have hdvd : minpoly ℤ (z + z⁻¹) ∣ T := minpoly.isIntegrallyClosed_dvd hint h1
  have hTdvd : T ∣ minpoly ℤ (z + z⁻¹) :=
    ((T_irreducible.dvd_iff.1 hdvd).resolve_left (minpoly.not_isUnit ℤ _)).dvd
  have h2 : aeval (z + z⁻¹) (Chebyshev.C ℤ n - 2) = 0 := by
    rw [map_sub, chebyshev_C_eval z hz0, hzn, map_ofNat]; norm_num
  obtain ⟨g, hg⟩ := hTdvd.trans (minpoly.isIntegrallyClosed_dvd hint h2)
  have hl0 : l ≠ 0 := by intro h; rw [h] at l1; norm_num at l1
  have h3 : aeval (l + l⁻¹) (Chebyshev.C ℤ n - 2) = 0 := by rw [hg, map_mul, hlT, zero_mul]
  rw [map_sub, chebyshev_C_eval l hl0, map_ofNat] at h3
  have h4 : 1 < l ^ n := one_lt_pow₀ (by linarith) hn.ne'
  have h5 : (l ^ n - 1) ^ 2 = 0 := by
    have : (l ^ n) * (l ^ n + (l ^ n)⁻¹ - 2) = 0 := by rw [h3, mul_zero]
    rw [mul_sub, mul_add, mul_inv_cancel₀ (by positivity)] at this
    linear_combination this
  have := pow_eq_zero_iff two_ne_zero |>.1 h5
  linarith

/-- No cyclotomic polynomial `Φₙ`, `n ≥ 1`, divides `L`. -/
theorem cyclotomic_not_dvd_L (n : ℕ) (hn : 0 < n) : ¬ cyclotomic n ℤ ∣ L := by
  rintro ⟨q, hq⟩
  have hp := Complex.isPrimitiveRoot_exp n hn.ne'
  refine L_no_root_of_unity _ ?_ n hn hp.pow_eq_one
  rw [hq, map_mul, cyclotomic_eq_minpoly hp hn, minpoly.aeval, zero_mul]

/-- **`L` is irreducible over `ℤ`**, deduced from Kronecker's theorem and the root location. -/
theorem L_irreducible : Irreducible L := by
  have hne1 : L ≠ 1 := by
    intro h; have := L_natDegree; rw [h] at this; simp at this
  rw [L_monic.irreducible_iff_natDegree' , and_iff_right hne1]
  intro f g hf hg hfg hgd
  -- a monic nonconstant factor of `L` has Mahler measure `> 1`
  have key : ∀ q : ℤ[X], q.Monic → q ∣ L → 0 < q.natDegree → 1 < M q := by
    intro q hq hdvd hqd
    rcases (one_le_M hq.ne_zero).lt_or_eq with h | h
    · exact h
    · exfalso
      have hX : ¬ X ∣ q := fun hX ↦ by
        have := X_dvd_iff.1 (hX.trans hdvd); rw [L_coeff_zero] at this; omega
      obtain ⟨n, hn, hnd⟩ := cyclotomic_dvd_of_mahlerMeasure_eq_one (p := q) h.symm hX
        (fun h ↦ hqd.ne' (natDegree_eq_of_degree_eq_some h))
      exact cyclotomic_not_dvd_L n hn (hnd.trans hdvd)
  -- but then both factors would have the single root outside the disk
  obtain ⟨l, l1, l2, hl, hloc⟩ := L_root_location
  have hroot : ∀ q : ℤ[X], q.Monic → q ∣ L → 0 < q.natDegree → aeval (l : ℂ) q = 0 := by
    intro q hq hdvd hqd
    by_contra hne
    have hM := key q hq hdvd hqd
    refine hM.ne' (M_eq_one_of_roots hq fun z hz ↦ ?_)
    have hzL : aeval z L = 0 := by
      obtain ⟨r, hr⟩ := hdvd; rw [hr, map_mul, hz, zero_mul]
    rcases hloc z hzL with rfl | rfl | h
    · exact absurd hz hne
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact inv_le_one_of_one_le₀ (by linarith)
    · exact h.le
  have hgd' := Finset.mem_Ioc.1 hgd
  have hdeg : f.natDegree + g.natDegree = 10 := by
    rw [← hf.natDegree_mul hg, hfg, L_natDegree]
  rw [L_natDegree] at hgd'
  have rf := hroot f hf ⟨g, hfg.symm⟩ (by omega)
  have rg := hroot g hg ⟨f, by rw [mul_comm]; exact hfg.symm⟩ (by omega)
  -- `l` would be a double root, so `L'(l) = 0`
  have hder : aeval (l : ℂ) (derivative L) = 0 := by
    rw [← hfg, derivative_mul, map_add, map_mul, map_mul, rf, rg]; ring
  have hder' : aeval l (derivative L) = 0 := by
    have : ((aeval l (derivative L) : ℝ) : ℂ) = 0 := by
      rw [← hder]; exact (aeval_algebraMap_apply ℂ l (derivative L)).symm
    exact_mod_cast this
  have : aeval l (derivative L) = 10 * l ^ 9 + 9 * l ^ 8 - 7 * l ^ 6 - 6 * l ^ 5 - 5 * l ^ 4
      - 4 * l ^ 3 - 3 * l ^ 2 + 1 := by
    simp [L, map_ofNat]
  rw [this] at hder'
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, l = 1 + t := ⟨l - 1, by ring⟩
  have ht : 0 < t := by linarith
  have e : -5 + 52 * t + (402 * t ^ 2 + 1120 * t ^ 3 + 1750 * t ^ 4 + 1716 * t ^ 5 + 1085 * t ^ 6 + 432 * t ^ 7 + 99 * t ^ 8 + 10 * t ^ 9) = 0 := by
    rw [← hder']; ring
  have : 0 < 402 * t ^ 2 + 1120 * t ^ 3 + 1750 * t ^ 4 + 1716 * t ^ 5 + 1085 * t ^ 6 + 432 * t ^ 7 + 99 * t ^ 8 + 10 * t ^ 9 := by positivity
  linarith

/-! ### (3) What remains open, stated precisely (nothing below claims the conjecture) -/

/-- Lehmer's conjecture: a uniform gap above 1. **Open; only defined here, not proved.** -/
def LehmerConjecture : Prop := ∃ c : ℝ, 1 < c ∧ ∀ p : ℤ[X], p ≠ 0 → M p = 1 ∨ c ≤ M p

/-- Strong form: `L` attains the minimum. **Open; only defined here, not proved.** -/
def StrongLehmerConjecture : Prop := ∀ p : ℤ[X], p ≠ 0 → M p = 1 ∨ M L ≤ M p

theorem strong_imp_lehmer (h : StrongLehmerConjecture) : LehmerConjecture :=
  ⟨M L, one_lt_M_L, h⟩

/-- Any admissible Lehmer constant is at most `M(L) < 1.1762808183`. -/
theorem lehmer_constant_le (c : ℝ) (h : ∀ p : ℤ[X], p ≠ 0 → M p = 1 ∨ c ≤ M p) :
    c ≤ M L ∧ c < 1.1762808183 := by
  have : c ≤ M L := (h L L_monic.ne_zero).resolve_left one_lt_M_L.ne'
  exact ⟨this, this.trans_lt M_L_bounds.2⟩

/-- Bounded degree is settled (Northcott, from Mathlib): the open content is uniformity in degree. -/
theorem lehmer_bounded_degree (d : ℕ) :
    ∃ c : ℝ, 1 < c ∧ ∀ p : ℤ[X], p ≠ 0 → p.natDegree ≤ d → M p = 1 ∨ c ≤ M p := by
  have hfin := finite_mahlerMeasure_le d 2
  have hfin' : (M '' {p : ℤ[X] | p.natDegree ≤ d ∧
      (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ((2 : NNReal) : ℝ)} ∩ Set.Ioi 1).Finite :=
    (hfin.image M).inter_of_left _
  obtain ⟨c, hc1, hc⟩ : ∃ c : ℝ, 1 < c ∧ ∀ x ∈ hfin'.toFinset, c ≤ x := by
    rcases hfin'.toFinset.eq_empty_or_nonempty with h | h
    · exact ⟨2, by norm_num, fun x hx ↦ by rw [h] at hx; simp at hx⟩
    · refine ⟨hfin'.toFinset.min' h, ?_, fun x hx ↦ Finset.min'_le _ _ hx⟩
      exact ((hfin'.mem_toFinset).1 (Finset.min'_mem _ h)).2
  refine ⟨min c 2, lt_min hc1 (by norm_num), fun p hp hpd ↦ ?_⟩
  rcases (one_le_M hp).eq_or_lt with h | h
  · exact .inl h.symm
  · right
    by_cases h2 : M p ≤ 2
    · exact (min_le_left _ _).trans
        (hc _ ((hfin'.mem_toFinset).2 ⟨⟨p, ⟨hpd, by exact_mod_cast h2⟩, rfl⟩, h⟩))
    · exact (min_le_right _ _).trans (not_le.1 h2).le

theorem leadingCoeff_le_M (p : ℤ[X]) : |(p.leadingCoeff : ℝ)| ≤ M p := by
  have := leadingCoeff_le_mahlerMeasure (p.map (Int.castRingHom ℂ))
  rw [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int] at this
  simpa [M] using this

theorem M_neg (p : ℤ[X]) : M (-p) = M p := by
  have h1 : M (-1) = 1 := by
    have : M (-1) * M (-1) = 1 := by rw [← M_mul]; simp [M]
    have h0 : 0 ≤ M (-1) := mahlerMeasure_nonneg _
    nlinarith
  rw [← neg_one_mul, M_mul, h1, one_mul]

/-- Reduction: it suffices to treat monic irreducible polynomials. -/
theorem lehmer_iff_monic_irreducible :
    LehmerConjecture ↔
      ∃ c : ℝ, 1 < c ∧ ∀ p : ℤ[X], p.Monic → Irreducible p → M p = 1 ∨ c ≤ M p := by
  constructor
  · rintro ⟨c, hc, h⟩; exact ⟨c, hc, fun p hp _ ↦ h p hp.ne_zero⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨min c 2, lt_min hc (by norm_num), fun p ↦ ?_⟩
    have hirr : ∀ q : ℤ[X], Irreducible q → M q = 1 ∨ min c 2 ≤ M q := by
      intro q hq
      have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq.ne_zero
      by_cases h1 : q.leadingCoeff = 1
      · exact (h q h1 hq).imp id (min_le_left _ _).trans
      by_cases h2 : q.leadingCoeff = -1
      · have hm : (-q).Monic := by rw [Monic, leadingCoeff_neg, h2]; norm_num
        have := h (-q) hm ((Associated.refl q).neg_left.irreducible_iff.2 hq)
        rw [M_neg] at this
        exact this.imp id (min_le_left _ _).trans
      · right
        have h3 : (2 : ℤ) ≤ |q.leadingCoeff| := by
          rcases abs_cases q.leadingCoeff with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have h4 : (2 : ℝ) ≤ |(q.leadingCoeff : ℝ)| := by exact_mod_cast h3
        exact (min_le_right _ _).trans (h4.trans (leadingCoeff_le_M q))
    induction p using WfDvdMonoid.induction_on_irreducible with
    | zero => intro h; exact absurd rfl h
    | unit u hu =>
      intro _
      left
      obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.1 hu
      rcases Int.isUnit_iff.1 hr with rfl | rfl
      · simp [M]
      · rw [C_neg, M_neg]; simp [M]
    | mul a q ha hq ih =>
      intro _
      rw [M_mul]
      have ga := one_le_M ha
      have gq := one_le_M hq.ne_zero
      rcases hirr q hq with e | e <;> rcases ih ha with e' | e'
      · left; rw [e, e', one_mul]
      · right; rw [e, one_mul]; exact e'
      · right; rw [e', mul_one]; exact e
      · right; nlinarith

/-! ### Loopholes in the one-line catalog title -/

/-- Reading the title literally ("non-cyclotomic" = "irreducible and not a cyclotomic polynomial",
gap above 1) is **false**: `x` has Mahler measure 1. -/
theorem literal_reading_false :
    ¬ ∃ c : ℝ, 1 < c ∧ ∀ p : ℤ[X], p.Monic → Irreducible p → (∀ n, p ≠ cyclotomic n ℤ) → c ≤ M p := by
  rintro ⟨c, hc, h⟩
  have := h X monic_X irreducible_X (fun n hn ↦ by
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · have := cyclotomic_coeff_zero ℤ h1; rw [← hn] at this; simp at this
    · interval_cases n
      · have := congrArg (eval 0) hn; simp at this
      · have := congrArg (eval 0) hn; simp at this)
  have hM : M (X : ℤ[X]) = 1 := by simp [M, mahlerMeasure, logMahlerMeasure_X]
  linarith

/-- Excluding `x` does not repair the literal reading: `x² - 1 = Φ₁Φ₂` is monic, has nonzero
constant term, is not itself a cyclotomic polynomial, and has Mahler measure 1. -/
theorem literal_reading_false' :
    ¬ ∃ c : ℝ, 1 < c ∧ ∀ p : ℤ[X], p.Monic → p.coeff 0 ≠ 0 → (∀ n, p ≠ cyclotomic n ℤ) → c ≤ M p := by
  rintro ⟨c, hc, h⟩
  have he : (X - 1) * (X + 1) = (({1, 2} : Multiset ℕ).map (fun n ↦ cyclotomic n ℤ)).prod := by
    simp [cyclotomic_one, cyclotomic_two]
  have hM : M ((X - 1) * (X + 1)) = 1 := by rw [he]; exact M_prod_cyclotomic _
  have d1 : (X - 1 : ℤ[X]).natDegree = 1 := natDegree_X_sub_C (1 : ℤ)
  have d2 : (X + 1 : ℤ[X]).natDegree = 1 := natDegree_X_add_C (1 : ℤ)
  have := h ((X - 1) * (X + 1)) ((monic_X_sub_C (1 : ℤ)).mul (monic_X_add_C (1 : ℤ)))
    (by simp [mul_coeff_zero]) (fun n hn ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | h1
      · have := congrArg (eval 1) hn; simp at this
      · have hi := cyclotomic.irreducible h1
        rw [← hn] at hi
        rcases hi.isUnit_or_isUnit rfl with hu | hu
        · have := natDegree_eq_zero_of_isUnit hu; omega
        · have := natDegree_eq_zero_of_isUnit hu; omega)
  linarith

/-- Integrality of the coefficients is essential: over `ℚ` there is no gap above 1. -/
theorem rational_reading_false (c : ℝ) (hc : 1 < c) : ∃ p : ℚ[X], p.Monic ∧
    1 < (p.map (algebraMap ℚ ℂ)).mahlerMeasure ∧ (p.map (algebraMap ℚ ℂ)).mahlerMeasure < c := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hc
  refine ⟨X - C q, monic_X_sub_C q, ?_⟩
  have hn : ‖(q : ℂ)‖ = q := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [Polynomial.map_sub, map_X, map_C, mahlerMeasure_X_sub_C, eq_ratCast, hn,
    max_eq_right h1.le]
  exact ⟨h1, h2⟩

end Lehmer
