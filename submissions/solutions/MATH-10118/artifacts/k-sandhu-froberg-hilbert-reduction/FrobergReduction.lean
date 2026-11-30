import Mathlib

/-! Basic identities for the Fröberg series and its finite-dimensional
linear-algebraic reduction. -/

namespace FrobergReduction

def baseHilbert (n m : ℕ) : ℕ :=
  if n = 0 then (if m = 0 then 1 else 0) else Nat.choose (m + n - 1) (n - 1)

def hilbertCoeff (n : ℕ) : List ℕ → ℕ → ℤ
  | [], m => baseHilbert n m
  | d :: ds, m => hilbertCoeff n ds m - (if d ≤ m then hilbertCoeff n ds (m - d) else 0)

def frobergSeries (n : ℕ) (ds : List ℕ) (m : ℕ) : ℕ :=
  if ∀ j ≤ m, 0 < hilbertCoeff n ds j then (hilbertCoeff n ds m).toNat else 0

theorem hilbertCoeff_comm (n d1 d2 : ℕ) (ds : List ℕ) (m : ℕ) :
    hilbertCoeff n (d1 :: d2 :: ds) m = hilbertCoeff n (d2 :: d1 :: ds) m := by
  simp only [hilbertCoeff]
  simp only [Nat.sub_sub, Nat.add_comm d2 d1]
  split_ifs <;> omega


theorem frobergSeries_mono_zero (n : ℕ) (ds : List ℕ) {m1 m2 : ℕ}
    (hle : m1 ≤ m2) (h0 : frobergSeries n ds m1 = 0) : frobergSeries n ds m2 = 0 := by
  by_cases h : ∀ j ≤ m2, 0 < hilbertCoeff n ds j
  · have h' : ∀ j ≤ m1, 0 < hilbertCoeff n ds j :=
      fun j hj => h j (le_trans hj hle)
    have hp := h' m1 (le_refl m1)
    simp only [frobergSeries, if_pos h'] at h0
    omega
  · simp [frobergSeries, h]
theorem frobergSeries_step_pos (n d : ℕ) (ds : List ℕ) (m : ℕ) (hd : 1 ≤ d)
    (hpos : ∀ j ≤ m, 0 < hilbertCoeff n (d :: ds) j) :
    ∀ j ≤ m, 0 < hilbertCoeff n ds j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hp := hpos j hj
    simp only [hilbertCoeff] at hp
    by_cases h : d ≤ j
    · simp only [if_pos h] at hp
      have := ih (j-d) (by omega) (by omega)
      omega
    · simp only [if_neg h, sub_zero] at hp
      exact hp


private theorem linear_base (n m : ℕ) (hn : 1 ≤ n) :
    hilbertCoeff n [1] m = hilbertCoeff (n - 1) [] m := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      cases m <;> simp [hilbertCoeff, baseHilbert]
    | succ n =>
      cases m with
      | zero => simp [hilbertCoeff, baseHilbert]
      | succ m =>
        simp only [hilbertCoeff, baseHilbert]
        simp only [reduceCtorEq, if_false, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
          Nat.one_le_iff_ne_zero, Nat.succ_ne_zero, if_true, Nat.succ_eq_add_one]
        have h1 : m + 1 + (n + 1 + 1) - 1 = (m + n + 1) + 1 := by omega
        have h2 : m + (n + 1 + 1) - 1 = m + n + 1 := by omega
        have h3 : m + 1 + (n + 1) - 1 = m + n + 1 := by omega
        rw [h1, h2, h3]
        have h := Nat.choose_succ_succ (m + n + 1) n
        simp only [Nat.succ_eq_add_one] at h
        omega
theorem hilbertCoeff_linear_form (n : ℕ) (hn : 1 ≤ n) (ds : List ℕ) (m : ℕ) :
    hilbertCoeff n (1 :: ds) m = hilbertCoeff (n - 1) ds m := by
  induction ds generalizing m with
  | nil => exact linear_base n m hn
  | cons d ds ih =>
    rw [hilbertCoeff_comm]
    change hilbertCoeff n (1 :: ds) m - (if d ≤ m then hilbertCoeff n (1 :: ds) (m-d) else 0) = hilbertCoeff (n - 1) ds m - (if d ≤ m then hilbertCoeff (n - 1) ds (m-d) else 0)
    rw [ih m]
    split_ifs with h
    · rw [ih (m-d)]
    · rfl

theorem frobergSeries_linear_form (n : ℕ) (hn : 1 ≤ n) (ds : List ℕ) (m : ℕ) :
    frobergSeries n (1 :: ds) m = frobergSeries (n - 1) ds m := by
  simp only [frobergSeries, hilbertCoeff_linear_form n hn ds]
private theorem one_coeff_of_lt (ds : List ℕ) (m : ℕ)
    (h : ∀ d ∈ ds, m < d) : hilbertCoeff 1 ds m = 1 := by
  induction ds with
  | nil => simp [hilbertCoeff, baseHilbert]
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht : ∀ e ∈ ds, m < e := by
      intro e he
      exact h e (by simp [he])
    simp [hilbertCoeff, Nat.not_le_of_gt hd, ih ht]

private theorem one_pos_iff (ds : List ℕ) (hds : ∀ d ∈ ds, 1 ≤ d) (m : ℕ) :
    (∀ j ≤ m, 0 < hilbertCoeff 1 ds j) ↔ ∀ d ∈ ds, m < d := by
  constructor
  · intro hp
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have hd : 1 ≤ d := hds d (by simp)
      have hds' : ∀ e ∈ ds, 1 ≤ e := by
        intro e he
        exact hds e (by simp [he])
      have hp' := frobergSeries_step_pos 1 d ds m hd hp
      have ht := ih hds' hp'
      have hdm : m < d := by
        by_contra hh
        have hdm : d ≤ m := Nat.le_of_not_gt hh
        have hc := hp d hdm
        have h1 := one_coeff_of_lt ds d (by
          intro e he
          exact lt_of_le_of_lt hdm (ht e he))
        have h0 := one_coeff_of_lt ds 0 (by
          intro e he
          have := hds' e he
          omega)
        simp [hilbertCoeff, h1, h0] at hc
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact hdm
      · exact ht e he
  · intro h j hj
    rw [one_coeff_of_lt ds j (by
      intro d hd
      exact lt_of_le_of_lt hj (h d hd))]
    norm_num

theorem frobergSeries_one_var (ds : List ℕ) (hpos : ∀ d ∈ ds, 1 ≤ d) (m : ℕ) :
    frobergSeries 1 ds m = if ∀ d ∈ ds, m < d then 1 else 0 := by
  simp only [frobergSeries, one_pos_iff ds hpos m]
  split_ifs with h
  · rw [one_coeff_of_lt ds m h]
    rfl
  · rfl
section LinearAlgebra
variable {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
  [FiniteDimensional k U] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem quotient_finrank_eq_sub_rank (μ : U →ₗ[k] V) :
    Module.finrank k (V ⧸ LinearMap.range μ) =
      Module.finrank k V - Module.finrank k (LinearMap.range μ) := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.range μ)
  omega

theorem quotient_finrank_ge_sub (μ : U →ₗ[k] V) :
    Module.finrank k V - Module.finrank k U ≤
      Module.finrank k (V ⧸ LinearMap.range μ) := by
  rw [quotient_finrank_eq_sub_rank]
  exact Nat.sub_le_sub_left (LinearMap.finrank_range_le μ) _

theorem quotient_finrank_eq_sub_iff_max_rank (μ : U →ₗ[k] V) :
    Module.finrank k (V ⧸ LinearMap.range μ) = Module.finrank k V - Module.finrank k U ↔
      Function.Injective μ ∨ Function.Surjective μ := by
  have hr := LinearMap.finrank_range_add_finrank_ker μ
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range μ)
  have hv := Submodule.finrank_le (LinearMap.range μ)
  constructor
  · intro h
    by_cases hc : Module.finrank k V ≤ Module.finrank k U
    · right
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      omega
    · left
      apply LinearMap.ker_eq_bot.mp
      apply Submodule.finrank_eq_zero.mp
      omega
  · rintro (hi | hs)
    · have hk : μ.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
      have hk0 : Module.finrank k μ.ker = 0 := Submodule.finrank_eq_zero.mpr hk
      omega
    · have ht : μ.range = ⊤ := LinearMap.range_eq_top.mpr hs
      have hv' : Module.finrank k μ.range = Module.finrank k V := by rw [ht]; simp
      omega

end LinearAlgebra
section Tower
variable {k : Type*} [Field k] (A : ℕ → Type*)
  [∀ m, AddCommGroup (A m)] [∀ m, Module k (A m)] [∀ m, FiniteDimensional k (A m)]

/-- The degreewise maximal-rank condition is exactly the quotient-dimension
    subtraction formula, once the preceding graded dimensions are known. -/
theorem froberg_step_exact_iff_max_rank (n d : ℕ) (ds : List ℕ)
    (μ : ∀ m, A m →ₗ[k] A (m + d))
    (hA : ∀ m, Module.finrank k (A m) = frobergSeries n ds m) (m : ℕ) :
    Module.finrank k (A (m + d) ⧸ LinearMap.range (μ m)) =
        frobergSeries n ds (m + d) - frobergSeries n ds m ↔
      Function.Injective (μ m) ∨ Function.Surjective (μ m) := by
  rw [← hA (m + d), ← hA m]
  exact quotient_finrank_eq_sub_iff_max_rank (μ m)
theorem regular_sequence_step_eq (n d : ℕ) (ds : List ℕ)
    (μ : ∀ m, A m →ₗ[k] A (m + d))
    (hA : ∀ m, (Module.finrank k (A m) : ℤ) = hilbertCoeff n ds m)
    (hinj : ∀ m, Function.Injective (μ m)) :
    (∀ m, m < d → (Module.finrank k (A m) : ℤ) = hilbertCoeff n (d :: ds) m) ∧
    (∀ m, (Module.finrank k (A (m + d) ⧸ LinearMap.range (μ m)) : ℤ) =
      hilbertCoeff n (d :: ds) (m + d)) := by
  constructor
  · intro m hm
    simp [hilbertCoeff, Nat.not_le_of_gt hm, hA]
  · intro m
    have hq := (quotient_finrank_eq_sub_iff_max_rank (μ m)).mpr (Or.inl (hinj m))
    have hle : Module.finrank k (A m) ≤ Module.finrank k (A (m + d)) := by
      have hr := LinearMap.finrank_range_add_finrank_ker (μ m)
      have hk : (μ m).ker = ⊥ := LinearMap.ker_eq_bot.mpr (hinj m)
      have hk0 : Module.finrank k (μ m).ker = 0 := Submodule.finrank_eq_zero.mpr hk
      have hv := Submodule.finrank_le (μ m).range
      omega
    simp only [hilbertCoeff, Nat.le_add_left, if_true, Nat.add_sub_cancel_right]
    rw [← hA (m+d), ← hA m, hq, Nat.cast_sub hle]

/-- Truncation-aware Fröberg inductive tower reduction:
    if `A` achieves `frobergSeries n ds`, the quotient dimensions `qdim` satisfy
    standard-graded zero persistence (`qdim j = 0 → qdim (j + 1) = 0`), and every
    multiplication map `μ m : A m →ₗ[k] A (m + d)` has maximal rank, then `qdim`
    achieves `frobergSeries n (d :: ds)` in every degree `m`. -/
theorem froberg_next_step_eq (n d : ℕ) (ds : List ℕ) (hd : 1 ≤ d)
    (μ : ∀ m, A m →ₗ[k] A (m + d))
    (hA : ∀ m, Module.finrank k (A m) = frobergSeries n ds m)
    (qdim : ℕ → ℕ)
    (hq_lt : ∀ m, m < d → qdim m = Module.finrank k (A m))
    (hq_ge : ∀ m, qdim (m + d) = Module.finrank k (A (m + d) ⧸ LinearMap.range (μ m)))
    (hgen : ∀ j, qdim j = 0 → qdim (j + 1) = 0)
    (hmax : ∀ m, Function.Injective (μ m) ∨ Function.Surjective (μ m)) :
    ∀ m, qdim m = frobergSeries n (d :: ds) m := by
  have hzero_mono : ∀ j m, j ≤ m → qdim j = 0 → qdim m = 0 := by
    intro j m hle hj
    induction hle with
    | refl => exact hj
    | step _ ih => exact hgen _ ih
  intro m
  by_cases hpos : ∀ j ≤ m, 0 < hilbertCoeff n (d :: ds) j
  · have hpos_ds : ∀ j ≤ m, 0 < hilbertCoeff n ds j :=
      frobergSeries_step_pos n d ds m hd hpos
    simp only [frobergSeries, if_pos hpos]
    by_cases hdm : d ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + d := ⟨m - d, (Nat.sub_add_cancel hdm).symm⟩
      rw [hq_ge r, (froberg_step_exact_iff_max_rank A n d ds μ hA r).mpr (hmax r)]
      have hpos_r : ∀ j ≤ r, 0 < hilbertCoeff n ds j := fun j hj => hpos_ds j (by omega)
      simp only [frobergSeries, if_pos hpos_ds, if_pos hpos_r, hilbertCoeff,
        Nat.le_add_left, if_true, Nat.add_sub_cancel_right]
      have h1 := hpos_ds (r + d) (le_refl _)
      have h2 := hpos_r r (le_refl _)
      have h3 := hpos (r + d) (le_refl _)
      simp only [hilbertCoeff, Nat.le_add_left, if_true, Nat.add_sub_cancel_right] at h3
      omega
    · have hlt : m < d := Nat.lt_of_not_ge hdm
      rw [hq_lt m hlt, hA m]
      simp only [frobergSeries, if_pos hpos_ds, hilbertCoeff, if_neg hdm, sub_zero]
  · simp only [frobergSeries, if_neg hpos]
    push Not at hpos
    rcases hpos with ⟨j₀, hj₀m, hj₀le⟩
    have hq_j₀ : qdim j₀ = 0 := by
      by_cases hdj : d ≤ j₀
      · obtain ⟨r, rfl⟩ : ∃ r, j₀ = r + d := ⟨j₀ - d, (Nat.sub_add_cancel hdj).symm⟩
        rw [hq_ge r, (froberg_step_exact_iff_max_rank A n d ds μ hA r).mpr (hmax r)]
        by_cases hds_pos : ∀ j ≤ r + d, 0 < hilbertCoeff n ds j
        · have hds_r : ∀ j ≤ r, 0 < hilbertCoeff n ds j := fun j hj => hds_pos j (by omega)
          simp only [frobergSeries, if_pos hds_pos, if_pos hds_r]
          simp only [hilbertCoeff, Nat.le_add_left, if_true, Nat.add_sub_cancel_right] at hj₀le
          have h1 := hds_pos (r + d) (le_refl _)
          have h2 := hds_r r (le_refl _)
          omega
        · simp only [frobergSeries, if_neg hds_pos, Nat.zero_sub]
      · have hlt : j₀ < d := Nat.lt_of_not_ge hdj
        rw [hq_lt j₀ hlt, hA j₀]
        simp only [hilbertCoeff, if_neg hdj, sub_zero] at hj₀le
        have hnot : ¬ ∀ j ≤ j₀, 0 < hilbertCoeff n ds j := by
          intro hall
          have := hall j₀ (le_refl _)
          omega
        simp only [frobergSeries, if_neg hnot]
    exact hzero_mono j₀ m hj₀m hq_j₀

end Tower

section PolynomialBase

variable {k : Type*} [Field k]

private lemma toFinsupp_weight_one (n : ℕ) (t : Multiset (Fin n)) :
    (Finsupp.weight (1 : Fin n → ℕ)) (Multiset.toFinsupp t) = t.card := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton, map_add, ih]
    simp [Finsupp.weight_apply, add_comm]

/-- Equivalence between degree-`m` exponent vectors in `Fin n →₀ ℕ` and `Sym (Fin n) m`. -/
private noncomputable def degFinsuppEquivSym (n m : ℕ) :
    {s : Fin n →₀ ℕ // (Finsupp.weight (1 : Fin n → ℕ)) s = m} ≃ Sym (Fin n) m where
  toFun s := ⟨Multiset.toFinsupp.symm s.1, by
    have h := toFinsupp_weight_one n (Multiset.toFinsupp.symm s.1)
    simp only [AddEquiv.apply_symm_apply] at h
    rw [← h, s.2]⟩
  invFun t := ⟨Multiset.toFinsupp t.1, by
    rw [toFinsupp_weight_one, t.2]⟩
  left_inv s := by ext; simp
  right_inv t := by ext; simp

private lemma card_degFinsupp (n m : ℕ) :
    Nat.card {s : Fin n →₀ ℕ // (Finsupp.weight (1 : Fin n → ℕ)) s = m} = baseHilbert n m := by
  rw [Nat.card_congr (degFinsuppEquivSym n m), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_multichoose, Fintype.card_fin]
  cases n with
  | zero =>
    cases m <;> simp [baseHilbert]
  | succ n =>
    simp only [baseHilbert, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : m + (n + 1) - 1 = m + n := by omega
    rw [hsub, Nat.multichoose_eq, Nat.add_comm (n + 1) m, hsub]
    have hsymm := Nat.choose_symm (show m ≤ m + n by omega)
    rw [Nat.add_sub_cancel_left] at hsymm
    exact hsymm.symm

/-- Exact base case for `MvPolynomial (Fin n) k`: the degree-`m` homogeneous component
    has dimension `baseHilbert n m` (`choose (m + n - 1) (n - 1)` for `n ≥ 1`, and
    `if m = 0 then 1 else 0` for `n = 0`), matching `hilbertCoeff n [] m`. -/
theorem finrank_mvPolynomial_homogeneous (n m : ℕ) :
    Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin n) k m) = baseHilbert n m := by
  let I := {s : Fin n →₀ ℕ // (Finsupp.weight (1 : Fin n → ℕ)) s = m}
  let v : I → MvPolynomial.homogeneousSubmodule (Fin n) k m :=
    fun s => ⟨MvPolynomial.monomial s.1 (1 : k), by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      intro d hd
      rw [MvPolynomial.coeff_monomial] at hd
      split_ifs at hd with hds
      · rw [← hds]; exact s.2
      · exact absurd rfl hd⟩
  have hli : LinearIndependent k v := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have hval : (∑ s ∈ t, c s • (v s : MvPolynomial (Fin n) k)) = 0 := by
      have := congrArg Subtype.val hc
      simpa [Submodule.coe_sum, Submodule.coe_smul] using this
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) k => p.coeff i.1) hval
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_zero, v] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa [MvPolynomial.coeff_monomial] using hcoeff
    · intro j _ hji
      have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      simp [MvPolynomial.coeff_monomial, hne]
    · intro hni; exact absurd hi hni
  have hspan : ⊤ ≤ Submodule.span k (Set.range v) := by
    intro p _
    rcases p with ⟨p, hp⟩
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    have hsum : p = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) :=
      p.as_sum
    have hmem : ∀ s ∈ p.support, (Finsupp.weight (1 : Fin n → ℕ)) s = m := by
      intro s hs
      exact hp (MvPolynomial.mem_support_iff.mp hs)
    have hsub : (⟨p, by rwa [MvPolynomial.mem_homogeneousSubmodule]⟩ :
        MvPolynomial.homogeneousSubmodule (Fin n) k m) =
        ∑ s ∈ p.support.attach,
          p.coeff s.1 • v ⟨s.1, hmem s.1 s.2⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, v, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_one]
      rw [Finset.sum_attach p.support (fun s => MvPolynomial.monomial s (p.coeff s))]
      exact hsum
    rw [hsub]
    refine Submodule.sum_mem _ (fun s _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s.1, hmem s.1 s.2⟩, rfl⟩)
  let b : Module.Basis I k (MvPolynomial.homogeneousSubmodule (Fin n) k m) :=
    Module.Basis.mk hli hspan
  rw [Module.finrank_eq_nat_card_basis b]
  exact card_degFinsupp n m

end PolynomialBase

end FrobergReduction







