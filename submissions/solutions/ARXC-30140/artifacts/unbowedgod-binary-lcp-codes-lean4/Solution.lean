import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Option

/-!
# Binary linear complementary pairs (ARXC-30140)

A reconstruction of Li–Shi–Ling, arXiv:2312.09482v1, Theorems 3.4, 3.6, and 4.6.
The proof minimizes the dimension of the left radical over coordinate permutations.
A single transposition strictly shrinks a nonzero radical by testing against a
nonconstant vector in the right radical.
-/

namespace ARXC30140

open LinearMap Module
open scoped BigOperators

abbrev F₂ := ZMod 2
abbrev Word (ι : Type*) := ι → F₂
abbrev Code (ι : Type*) := Submodule F₂ (Word ι)

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι]

def pairing : LinearMap.BilinForm F₂ (Word ι) := dotProductBilin F₂ F₂

lemma pairing_apply (x y : Word ι) : pairing x y = ∑ i, x i * y i := rfl

lemma pairing_symm (x y : Word ι) : pairing x y = pairing y x := by
  simp only [pairing_apply, mul_comm]

lemma pairing_refl : (pairing (ι := ι)).IsRefl :=
  fun x y h => (pairing_symm y x).trans h

lemma pairing_nondegenerate : (pairing (ι := ι)).Nondegenerate := by
  classical
  constructor
  · intro x hx
    funext i
    simpa [pairing_apply, mul_ite] using hx (fun j => if j = i then 1 else 0)
  · intro y hy
    funext i
    simpa [pairing_apply, ite_mul] using hy (fun j => if j = i then 1 else 0)

def dual (C : Code ι) : Code ι := pairing.orthogonal C

lemma mem_dual {C : Code ι} {x : Word ι} :
    x ∈ dual C ↔ ∀ y ∈ C, pairing y x = 0 := Iff.rfl

@[simp] lemma dual_dual (C : Code ι) : dual (dual C) = C :=
  LinearMap.BilinForm.orthogonal_orthogonal (B := pairing (ι := ι))
    pairing_nondegenerate pairing_refl C

lemma dual_sup (C D : Code ι) : dual (C ⊔ D) = dual C ⊓ dual D := by
  ext x
  simp only [Submodule.mem_inf, mem_dual]
  constructor
  · intro h
    exact ⟨fun y hy => h y (Submodule.mem_sup_left hy), fun y hy => h y (Submodule.mem_sup_right hy)⟩
  · rintro ⟨hC, hD⟩ y hy
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, LinearMap.add_apply, hC c hc, hD d hd, add_zero]

lemma dim_dual (C : Code ι) :
    finrank F₂ C + finrank F₂ (dual C) = finrank F₂ (Word ι) := by
  have hk : (pairing (ι := ι)).ker = ⊥ := pairing_nondegenerate.ker_eq_bot
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := pairing (ι := ι)) C
  rw [hk, inf_bot_eq, finrank_bot, add_zero] at h
  exact h

lemma dim_radicals (C D : Code ι) (h : finrank F₂ C = finrank F₂ D) :
    finrank F₂ (C ⊓ dual D : Code ι) = finrank F₂ (D ⊓ dual C : Code ι) := by
  have h₁ := dim_dual D
  have h₂ := dim_dual (C ⊔ dual D)
  rw [dual_sup, dual_dual, inf_comm] at h₂
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq C (dual D)
  omega

lemma isCompl_dual_of_inf_bot (C D : Code ι)
    (h : finrank F₂ C = finrank F₂ D) (hbot : C ⊓ dual D = ⊥) :
    IsCompl C (dual D) := by
  refine ⟨disjoint_iff.mpr hbot, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have h₁ := dim_dual D
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq C (dual D)
  rw [hbot, finrank_bot, add_zero] at h₂
  omega

def reindex (p : Equiv.Perm ι) : Word ι ≃ₗ[F₂] Word ι where
  toFun x := x ∘ p
  invFun x := x ∘ p.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma reindex_apply (p : Equiv.Perm ι) (x : Word ι) (i : ι) :
    reindex p x i = x (p i) := rfl

def permCode (p : Equiv.Perm ι) (C : Code ι) : Code ι :=
  C.map (reindex p).toLinearMap

lemma mem_permCode {p : Equiv.Perm ι} {C : Code ι} {x : Word ι} :
    x ∈ permCode p C ↔ ∃ y ∈ C, reindex p y = x := Iff.rfl

lemma permCode_trans (p q : Equiv.Perm ι) (C : Code ι) :
    permCode p (permCode q C) = permCode (p.trans q) C := by
  unfold permCode
  rw [← Submodule.map_comp]
  rfl

lemma dim_permCode (p : Equiv.Perm ι) (C : Code ι) :
    finrank F₂ (permCode p C) = finrank F₂ C :=
  (reindex p).finrank_map_eq C

def ones : Word ι := fun _ => 1

lemma pairing_reindex_ones (p : Equiv.Perm ι) (x : Word ι) :
    pairing (reindex p x) ones = pairing x ones := by
  simp only [pairing_apply, reindex_apply, ones, mul_one]
  exact Fintype.sum_equiv p _ _ (fun _ => rfl)

@[simp] lemma ones_mem_permCode (p : Equiv.Perm ι) (C : Code ι) :
    ones ∈ permCode p C ↔ ones ∈ C := by
  constructor
  · intro h
    obtain ⟨x, hx, heq⟩ := mem_permCode.mp h
    have : x = ones := (reindex p).injective heq
    simpa [this] using hx
  · intro h
    exact mem_permCode.mpr ⟨ones, h, rfl⟩

@[simp] lemma ones_mem_dual_permCode (p : Equiv.Perm ι) (C : Code ι) :
    ones ∈ dual (permCode p C) ↔ ones ∈ dual C := by
  simp only [mem_dual]
  constructor
  · intro h x hx
    rw [← pairing_reindex_ones p x]
    exact h _ (mem_permCode.mpr ⟨x, hx, rfl⟩)
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := mem_permCode.mp hy
    rw [pairing_reindex_ones]
    exact h x hx

lemma common_difference (x y : Word ι) (hx : x ≠ 0) (hx₁ : x ≠ ones)
    (hy : y ≠ 0) (hy₁ : y ≠ ones) :
    ∃ i j, x i ≠ x j ∧ y i ≠ y j := by
  classical
  have nonconstant (z : Word ι) (h₀ : z ≠ 0) (h₁ : z ≠ ones) :
      ∃ i j, z i ≠ z j := by
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact h₀ (funext h)
    obtain ⟨j, hj⟩ : ∃ j, z j ≠ 1 := by
      by_contra! h
      exact h₁ (funext h)
    have binary (c : F₂) : c = 0 ∨ c = 1 := by
      have hc := ZMod.val_lt c
      have hv : c.val = 0 ∨ c.val = 1 := by omega
      exact hv.imp (fun h => ZMod.val_injective 2 (by simpa using h))
        (fun h => ZMod.val_injective 2 (by rw [ZMod.val_one_eq_one_mod]; exact h))
    exact ⟨i, j, fun heq => hj (heq.symm.trans ((binary (z i)).resolve_left hi))⟩
  obtain ⟨i, j, hij⟩ := nonconstant x hx hx₁
  by_cases h : y i = y j
  · obtain ⟨l, hl⟩ : ∃ l, y i ≠ y l := by
      by_contra! hc
      obtain ⟨r, s, hrs⟩ := nonconstant y hy hy₁
      exact hrs ((hc r).symm.trans (hc s))
    by_cases h' : x i = x l
    · exact ⟨j, l, fun hjl => hij (h'.trans hjl.symm), fun hjl => hl (h.trans hjl)⟩
    · exact ⟨i, l, h', hl⟩
  · exact ⟨i, j, hij, h⟩

lemma swap_pairing [DecidableEq ι] (x y : Word ι) {i j : ι} (hij : i ≠ j) :
    pairing (reindex (Equiv.swap i j) y) x =
      pairing y x + (x i - x j) * (y j - y i) := by
  simp only [pairing_apply, reindex_apply]
  have hsum :
      (∑ r, (y (Equiv.swap i j r) * x r - y r * x r)) =
        ∑ r ∈ ({i, j} : Finset ι), (y (Equiv.swap i j r) * x r - y r * x r) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [Equiv.swap_apply_of_ne_of_ne hr.1 hr.2, sub_self]
  rw [Finset.sum_sub_distrib, Finset.sum_insert (by simpa using hij),
    Finset.sum_singleton, Equiv.swap_apply_left, Equiv.swap_apply_right] at hsum
  linear_combination hsum

lemma swap_shrinks_radical [DecidableEq ι] (C D : Code ι)
    {a b : Word ι} (ha : a ∈ C ⊓ dual D) (hb : b ∈ D ⊓ dual C)
    {i j : ι} (hai : a i ≠ a j) (hbi : b i ≠ b j) :
    C ⊓ dual (permCode (Equiv.swap i j) D) < C ⊓ dual D := by
  have hij : i ≠ j := fun heq => hai (congrArg a heq)
  have swap_mem (y : Word ι) (hy : y ∈ D) :
      reindex (Equiv.swap i j) y ∈ permCode (Equiv.swap i j) D :=
    mem_permCode.mpr ⟨y, hy, rfl⟩
  apply lt_of_le_not_ge
  · intro x hx
    have hxC : x ∈ C := hx.1
    have hxD := mem_dual.mp hx.2
    have hzero := hxD _ (swap_mem b hb.1)
    rw [swap_pairing x b hij, pairing_symm b x, mem_dual.mp hb.2 x hxC, zero_add] at hzero
    have hxi : x i - x j = 0 :=
      (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr (Ne.symm hbi))
    refine ⟨hxC, mem_dual.mpr (fun y hy => ?_)⟩
    simpa [swap_pairing x y hij, hxi] using hxD _ (swap_mem y hy)
  · intro h
    have hzero := mem_dual.mp (h ha).2 _ (swap_mem b hb.1)
    rw [swap_pairing a b hij, mem_dual.mp ha.2 b hb.1, zero_add] at hzero
    exact (mul_ne_zero (sub_ne_zero.mpr hai) (sub_ne_zero.mpr (Ne.symm hbi))) hzero

/-- Theorem 3.4 of arXiv:2312.09482v1, for positive length. -/
theorem permutation_lcp_iff [Nonempty ι] (C D : Code ι)
    (hdim : finrank F₂ C = finrank F₂ D) :
    (∃ p : Equiv.Perm ι, IsCompl C (dual (permCode p D))) ↔
      ones ∉ C ⊓ dual D ∧ ones ∉ D ⊓ dual C := by
  classical
  have hones : (ones : Word ι) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    intro h
    exact one_ne_zero (congrFun h i)
  constructor
  · rintro ⟨p, hp⟩
    have hbot := hp.disjoint.eq_bot
    have hdim' : finrank F₂ C = finrank F₂ (permCode p D) := by
      rwa [dim_permCode]
    have hbot' : permCode p D ⊓ dual C = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      rw [← dim_radicals C (permCode p D) hdim', hbot, finrank_bot]
    constructor
    · intro h
      have hp' : ones ∈ C ⊓ dual (permCode p D) :=
        ⟨h.1, (ones_mem_dual_permCode p D).mpr h.2⟩
      exact hones ((Submodule.mem_bot F₂).mp (hbot ▸ hp'))
    · intro h
      have hp' : ones ∈ permCode p D ⊓ dual C :=
        ⟨(ones_mem_permCode p D).mpr h.1, h.2⟩
      exact hones ((Submodule.mem_bot F₂).mp (hbot' ▸ hp'))
  · rintro ⟨hC, hD⟩
    let attainable (m : ℕ) :=
      ∃ p : Equiv.Perm ι, finrank F₂ (C ⊓ dual (permCode p D) : Code ι) = m
    have hex : ∃ m, attainable m := ⟨_, Equiv.refl ι, rfl⟩
    obtain ⟨p, hp⟩ := Nat.find_spec hex
    refine ⟨p, isCompl_dual_of_inf_bot _ _ (hdim.trans (dim_permCode p D).symm) ?_⟩
    by_contra hbot
    have hbot' : permCode p D ⊓ dual C ≠ ⊥ := by
      intro h
      apply hbot
      apply Submodule.finrank_eq_zero.mp
      rw [dim_radicals C (permCode p D) (hdim.trans (dim_permCode p D).symm),
        h, finrank_bot]
    obtain ⟨a, ha, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨b, hb, hb₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot'
    have ha₁ : a ≠ ones := by
      rintro rfl
      exact hC ⟨ha.1, (ones_mem_dual_permCode p D).mp ha.2⟩
    have hb₁ : b ≠ ones := by
      rintro rfl
      exact hD ⟨(ones_mem_permCode p D).mp hb.1, hb.2⟩
    obtain ⟨i, j, hai, hbi⟩ := common_difference a b ha₀ ha₁ hb₀ hb₁
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (swap_shrinks_radical C (permCode p D) ha hb hai hbi)
    rw [permCode_trans, hp] at hlt
    exact (not_lt_of_ge (Nat.find_min' hex ⟨(Equiv.swap i j).trans p, rfl⟩)) hlt

/-- Adjoin a zero at the new coordinate `none`. -/
def pad : Word ι →ₗ[F₂] Word (Option ι) where
  toFun x := fun i => i.elim 0 x
  map_add' x y := by funext i; cases i <;> simp
  map_smul' r x := by funext i; cases i <;> simp

def unpad : Word (Option ι) →ₗ[F₂] Word ι where
  toFun x := fun i => x (some i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def padCode (C : Code ι) : Code (Option ι) := C.map pad

lemma pad_injective : Function.Injective (pad (ι := ι)) := by
  intro x y h
  funext i
  exact congrFun h (some i)

@[simp] lemma dim_padCode (C : Code ι) :
    finrank F₂ (padCode C) = finrank F₂ C := (Submodule.equivMapOfInjective pad pad_injective C).finrank_eq.symm

lemma ones_not_mem_padCode (C : Code ι) : ones ∉ padCode C := by
  rintro ⟨x, _, heq⟩
  exact zero_ne_one (congrFun heq none)

/-- Theorem 3.6 of arXiv:2312.09482v1, resolving the open problem in [13]. -/
theorem padded_permutation_lcp (C D : Code ι) (h : finrank F₂ C = finrank F₂ D) :
    ∃ p : Equiv.Perm (Option ι), IsCompl (padCode C) (dual (permCode p (padCode D))) := by
  apply (permutation_lcp_iff (padCode C) (padCode D) (by simpa using h)).mpr
  exact ⟨fun hC => ones_not_mem_padCode C hC.1, fun hD => ones_not_mem_padCode D hD.1⟩

/-- Hamming weight of a word. -/
def weight (x : Word ι) : ℕ := ∑ i, if x i = 0 then 0 else 1

lemma weight_le_length (x : Word ι) : weight x ≤ Fintype.card ι := by
  calc
    weight x ≤ ∑ _ : ι, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> decide
    _ = _ := by simp

lemma weight_perm (p : Equiv.Perm ι) (x : Word ι) :
    weight (reindex p x) = weight x :=
  Fintype.sum_equiv p _ _ (fun _ => rfl)

lemma weight_pad (x : Word ι) : weight (pad x) = weight x := by
  unfold weight
  rw [Fintype.sum_option]
  change (if (0 : F₂) = 0 then 0 else 1) + weight x = weight x
  simp

lemma weight_le_weight_unpad_add_one (x : Word (Option ι)) :
    weight x ≤ weight (unpad x) + 1 := by
  unfold weight
  rw [Fintype.sum_option]
  change (if x none = 0 then 0 else 1) + weight (unpad x) ≤ weight (unpad x) + 1
  split_ifs <;> omega

/-- Every nonzero codeword has Hamming weight at least `d`. -/
def DistanceAtLeast (C : Code ι) (d : ℕ) : Prop :=
  ∀ x ∈ C, x ≠ 0 → d ≤ weight x

lemma distanceAtLeast_perm {C : Code ι} {d : ℕ} (h : DistanceAtLeast C d)
    (p : Equiv.Perm ι) : DistanceAtLeast (permCode p C) d := by
  intro y hy hy₀
  obtain ⟨x, hx, rfl⟩ := mem_permCode.mp hy
  rw [weight_perm]
  exact h x hx (fun hx₀ => hy₀ (hx₀ ▸ map_zero (reindex p)))

lemma distanceAtLeast_pad {C : Code ι} {d : ℕ} (h : DistanceAtLeast C d) :
    DistanceAtLeast (padCode C) d := by
  intro y hy hy₀
  obtain ⟨x, hx, rfl⟩ := hy
  rw [weight_pad]
  exact h x hx (fun hx₀ => hy₀ (hx₀ ▸ map_zero pad))

lemma pairing_pad_unpad (x : Word ι) (y : Word (Option ι)) :
    pairing (pad x) y = pairing x (unpad y) := by
  simp only [pairing_apply, Fintype.sum_option]
  change 0 * y none + ∑ i, x i * y (some i) = ∑ i, x i * y (some i)
  rw [zero_mul, zero_add]

lemma dim_dual_of_isCompl {C D : Code ι} (h : IsCompl C D) :
    finrank F₂ (dual D) = finrank F₂ C := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq C D
  rw [h.disjoint.eq_bot, h.codisjoint.eq_top, finrank_bot, finrank_top, add_zero] at h₁
  have h₂ := dim_dual D
  omega

/-- Puncturing the adjoined coordinate preserves the cross pairing and hence the LCP. -/
lemma puncture_padded (C : Code ι) (B : Code (Option ι))
    (h : IsCompl (padCode C) (dual B)) :
    IsCompl C (dual (B.map unpad)) := by
  classical
  have hdim : finrank F₂ (padCode C) = finrank F₂ B := by
    have hd := dim_dual_of_isCompl h
    rw [dual_dual] at hd
    exact hd.symm
  have hR : B ⊓ dual (padCode C) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [← dim_radicals (padCode C) B hdim, h.disjoint.eq_bot, finrank_bot]
  have hkill (w : B) (hw : unpad (w : Word (Option ι)) = 0) : w = 0 := by
    have hB : (w : Word (Option ι)) ∈ dual (padCode C) := by
      apply mem_dual.mpr
      rintro _ ⟨x, _, rfl⟩
      rw [pairing_pad_unpad, hw, map_zero]
    have hmem : (w : Word (Option ι)) ∈ B ⊓ dual (padCode C) := ⟨w.property, hB⟩
    exact Subtype.ext ((Submodule.mem_bot F₂).mp (hR ▸ hmem))
  let f : B →ₗ[F₂] Word ι := unpad.comp B.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact hkill
  have hdim' := LinearMap.finrank_range_of_inj hf
  change finrank F₂ (LinearMap.range (unpad.comp B.subtype)) = _ at hdim'
  rw [LinearMap.range_comp, Submodule.range_subtype] at hdim'
  apply isCompl_dual_of_inf_bot C (B.map unpad)
    (by rw [hdim', ← hdim, dim_padCode])
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hmem : pad x ∈ padCode C ⊓ dual B := by
    refine ⟨⟨x, hx.1, rfl⟩, mem_dual.mpr ?_⟩
    intro y hy
    rw [pairing_symm y, pairing_pad_unpad, pairing_symm x]
    exact mem_dual.mp hx.2 _ ⟨y, hy, rfl⟩
  apply pad_injective
  rw [map_zero]
  exact (Submodule.mem_bot F₂).mp (h.disjoint.eq_bot ▸ hmem)

def CodeAttains (ι : Type*) [Fintype ι] (k d : ℕ) : Prop :=
  ∃ C : Code ι, finrank F₂ C = k ∧ DistanceAtLeast C d

def LCPAttains (ι : Type*) [Fintype ι] (k d : ℕ) : Prop :=
  ∃ C D : Code ι, finrank F₂ C = k ∧ IsCompl C D ∧
    DistanceAtLeast C d ∧ DistanceAtLeast (dual D) d

lemma lcpAttains_of_codeAttains_sub_one {k d : ℕ} (h : CodeAttains ι k d) :
    LCPAttains ι k (d - 1) := by
  obtain ⟨C, hk, hd⟩ := h
  obtain ⟨p, hp⟩ := padded_permutation_lcp C C rfl
  let B := permCode p (padCode C)
  refine ⟨C, dual (B.map unpad), hk, puncture_padded C B hp, ?_, ?_⟩
  · exact fun x hx hx₀ => (Nat.sub_le _ _).trans (hd x hx hx₀)
  · rw [dual_dual]
    intro x hx hx₀
    obtain ⟨y, hy, rfl⟩ := hx
    have hdy := distanceAtLeast_perm (distanceAtLeast_pad hd) p y hy
      (fun hy₀ => hx₀ (hy₀ ▸ map_zero unpad))
    have hw := weight_le_weight_unpad_add_one y
    omega

lemma codeAttains_upper_bound {k d : ℕ} (hk : 0 < k) (h : CodeAttains ι k d) :
    d ≤ Fintype.card ι := by
  obtain ⟨C, hdim, hd⟩ := h
  have hne : C ≠ ⊥ := by
    intro heq
    rw [heq, finrank_bot] at hdim
    omega
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact (hd x hx hx₀).trans (weight_le_length x)

lemma codeAttains_zero {k : ℕ} (hk : k ≤ Fintype.card ι) : CodeAttains ι k 0 := by
  have hk' : k ≤ finrank F₂ (Word ι) := by simpa using hk
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hk'
  exact ⟨Submodule.span F₂ (Set.range f), by simpa using finrank_span_eq_card hf,
    fun _ _ _ => Nat.zero_le _⟩

/-- The largest attainable minimum distance at length `Fintype.card ι` and dimension `k`. -/
noncomputable def dL (ι : Type*) [Fintype ι] (k : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (CodeAttains ι k) (Fintype.card ι)

/-- The largest attainable security parameter at length `Fintype.card ι`. -/
noncomputable def dLCP (ι : Type*) [Fintype ι] (k : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (LCPAttains ι k) (Fintype.card ι)

lemma dL_attained {k : ℕ} (hk : k ≤ Fintype.card ι) : CodeAttains ι k (dL ι k) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (codeAttains_zero hk)

lemma dLCP_attained {k : ℕ} (hk : k ≤ Fintype.card ι) : LCPAttains ι k (dLCP ι k) := by
  classical
  have hz : LCPAttains ι k 0 := by
    simpa using lcpAttains_of_codeAttains_sub_one (codeAttains_zero hk)
  exact Nat.findGreatest_spec (Nat.zero_le _) hz

lemma le_dL_of_attains {k d : ℕ} (hk : 0 < k) (h : CodeAttains ι k d) : d ≤ dL ι k := by
  classical
  exact Nat.le_findGreatest (codeAttains_upper_bound hk h) h

lemma le_dLCP_of_attains {k d : ℕ} (hk : 0 < k) (h : LCPAttains ι k d) :
    d ≤ dLCP ι k := by
  classical
  have hcode : CodeAttains ι k d := by
    obtain ⟨C, _, hdim, _, hdist, _⟩ := h
    exact ⟨C, hdim, hdist⟩
  exact Nat.le_findGreatest (codeAttains_upper_bound hk hcode) h

lemma codeAttains_one {k : ℕ} (hk : k ≤ Fintype.card ι) :
    CodeAttains ι k 1 := by
  obtain ⟨C, hdim, _⟩ := codeAttains_zero hk
  refine ⟨C, hdim, fun x _ hx => ?_⟩
  classical
  have hex : ∃ i, x i ≠ 0 := by
    by_contra! heq
    exact hx (funext heq)
  obtain ⟨i, hi⟩ := hex
  have h := Finset.single_le_sum
    (f := fun i => if x i = 0 then (0 : ℕ) else 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa [hi, weight] using h

/-- Theorem 4.6 of arXiv:2312.09482v1. Membership in the dual is even-likeness
when tested on the all-one word. `DistanceAtLeast` at the maximum specifies optimality. -/
theorem optimal_security_gap_iff [Nonempty ι] {k : ℕ}
    (hk : 0 < k) (hk' : k ≤ Fintype.card ι) :
    dLCP ι k = dL ι k - 1 ↔
      ∀ C : Code ι, finrank F₂ C = k → DistanceAtLeast C (dL ι k) →
        ones ∈ C ⊓ dual C := by
  have hpos : 1 ≤ dL ι k := le_dL_of_attains hk (codeAttains_one hk')
  constructor
  · intro h C hdim hd
    by_contra hn
    obtain ⟨p, hp⟩ := (permutation_lcp_iff C C rfl).mpr ⟨hn, hn⟩
    have hlcp : LCPAttains ι k (dL ι k) :=
      ⟨C, dual (permCode p C), hdim, hp, hd, by simpa using distanceAtLeast_perm hd p⟩
    have hle := le_dLCP_of_attains hk hlcp
    omega
  · intro h
    have hlow := le_dLCP_of_attains hk (lcpAttains_of_codeAttains_sub_one (dL_attained hk'))
    obtain ⟨C, D, hdim, hcompl, hC, hD⟩ := dLCP_attained hk'
    have hupp := le_dL_of_attains hk ⟨C, hdim, hC⟩
    by_contra hne
    have heq : dLCP ι k = dL ι k := by omega
    rw [heq] at hC hD
    have hC₁ := (h C hdim hC).1
    have hD₁ := (h (dual D) ((dim_dual_of_isCompl hcompl).trans hdim) hD).2
    rw [dual_dual] at hD₁
    have hmem : ones ∈ C ⊓ D := ⟨hC₁, hD₁⟩
    rw [hcompl.disjoint.eq_bot] at hmem
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact one_ne_zero (congrFun ((Submodule.mem_bot F₂).mp hmem) i)

end ARXC30140
