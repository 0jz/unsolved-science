import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-! The group-algebra part of the obstruction in arXiv:2511.20377v3, Problem 27.
The operator-algebra realization is justified in the accompanying audit. -/

namespace SequentialCommutationBridge

abbrev Base := FreeGroup Bool
abbrev Side := FreeGroup (Sum Bool Bool)
abbrev Ambient := Base × Side
abbrev GroupAlgebra := MonoidAlgebra ℂ Ambient

def a : Side := FreeGroup.of (Sum.inl false)
def b : Side := FreeGroup.of (Sum.inr false)
def c : Base := FreeGroup.of false

def u₁ : Ambient := (1, a)
def u₂ : Ambient := (1, b)
def w : Ambient := (c, 1)
def v₁ : Ambient := u₁
def v₂ : Ambient := u₁⁻¹

noncomputable def groupElement : Ambient →* GroupAlgebra :=
  MonoidAlgebra.of ℂ Ambient

noncomputable def trace (x : GroupAlgebra) : ℂ :=
  x.coeff 1

/-- The Fourier coefficients of the conditional expectation onto the base group. -/
noncomputable def expect (x : GroupAlgebra) : Base →₀ ℂ :=
  x.coeff.comapDomain (fun g => (g, 1)) (fun _ _ _ _ h => congrArg Prod.fst h)

def Haar (g : Ambient) : Prop :=
  ∀ n : ℕ, n ≠ 0 → trace (groupElement g ^ n) = 0

private theorem generator_pow_ne_one {α : Type} (i : α) {n : ℕ} (hn : n ≠ 0) :
    (FreeGroup.of i) ^ n ≠ 1 := by
  let degree : FreeGroup α →* Multiplicative ℤ := FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)
  intro h
  have degree_eq := congrArg (fun x => Multiplicative.toAdd (degree x)) h
  simp [degree, hn] at degree_eq

private theorem expect_pow_zero (g : Ambient)
    (hg : ∀ n : ℕ, n ≠ 0 → g.2 ^ n ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    expect (groupElement g ^ n) = 0 := by
  rw [← map_pow]
  ext k
  have hne : g ^ n ≠ (k, 1) := by
    intro h
    exact hg n hn (by simpa using congrArg Prod.snd h)
  simp [expect, groupElement, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]

private theorem haar_of_pow_ne_one (g : Ambient)
    (hg : ∀ n : ℕ, n ≠ 0 → g ^ n ≠ 1) : Haar g := by
  intro n hn
  rw [← map_pow]
  simp [trace, groupElement, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (hg n hn).symm]

private theorem haar_of_expect_pow_zero (g : Ambient)
    (hg : ∀ n : ℕ, n ≠ 0 → expect (groupElement g ^ n) = 0) : Haar g := by
  intro n hn
  have h : expect (groupElement g ^ n) (1 : Base) = 0 :=
    DFunLike.congr_fun (hg n hn) 1
  change (groupElement g ^ n).coeff ((1 : Base), (1 : Side)) = 0 at h
  exact h

theorem initial_and_endpoint_moments (n : ℕ) (hn : n ≠ 0) :
    expect (groupElement u₁ ^ n) = 0 ∧ expect (groupElement u₂ ^ n) = 0 ∧
    expect (groupElement v₁ ^ n) = 0 ∧ expect (groupElement v₂ ^ n) = 0 := by
  have h₁ := expect_pow_zero u₁ (fun _ hk => generator_pow_ne_one (Sum.inl false) hk) hn
  have h₂ := expect_pow_zero u₂ (fun _ hk => generator_pow_ne_one (Sum.inr false) hk) hn
  refine ⟨h₁, h₂, h₁, expect_pow_zero v₂ (fun k hk => ?_) hn⟩
  change a⁻¹ ^ k ≠ 1
  intro h
  exact generator_pow_ne_one (Sum.inl false) hk (by simpa [a, inv_pow] using h)

theorem witness_haar : Haar u₁ ∧ Haar u₂ ∧ Haar v₁ ∧ Haar v₂ ∧ Haar w := by
  refine ⟨haar_of_expect_pow_zero u₁ (fun n hn => (initial_and_endpoint_moments n hn).1),
    haar_of_expect_pow_zero u₂ (fun n hn => (initial_and_endpoint_moments n hn).2.1),
    haar_of_expect_pow_zero v₁ (fun n hn => (initial_and_endpoint_moments n hn).2.2.1),
    haar_of_expect_pow_zero v₂ (fun n hn => (initial_and_endpoint_moments n hn).2.2.2),
    haar_of_pow_ne_one w (fun n hn h => ?_)⟩
  exact generator_pow_ne_one false hn (by simpa [w, c] using congrArg Prod.fst h)

theorem commuting_paths :
    Commute (groupElement u₁) (groupElement w) ∧ Commute (groupElement w) (groupElement v₁) ∧
    Commute (groupElement u₂) (groupElement w) ∧ Commute (groupElement w) (groupElement v₂) := by
  have commutesWithBridge (g : Side) : Commute ((1, g) : Ambient) w := by
    show (1, g) * w = w * (1, g)
    simp [w, Prod.mul_def]
  exact ⟨(commutesWithBridge a).map groupElement, ((commutesWithBridge a).map groupElement).symm,
    (commutesWithBridge b).map groupElement, ((commutesWithBridge a⁻¹).map groupElement).symm⟩

theorem centered_alternating_moment : trace (groupElement v₁ * groupElement v₂) = 1 := by
  rw [← map_mul]
  simp [v₁, v₂, trace, groupElement, MonoidAlgebra.coeff_single]

theorem endpoints_distinct : v₁ ≠ v₂ := by
  intro h
  have hsq : a ^ 2 = 1 := by
    have h' : a = a⁻¹ := congrArg Prod.snd h
    simpa [pow_two, ← h'] using mul_inv_cancel a
  exact generator_pow_ne_one (Sum.inl false) (by decide) hsq

end SequentialCommutationBridge
