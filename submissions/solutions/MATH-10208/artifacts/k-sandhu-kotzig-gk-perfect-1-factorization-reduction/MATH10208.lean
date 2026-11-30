import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Formal Reduction for MATH-10208 (Kotzig's Perfect 1-Factorization Conjecture, 1963/1964)

**Conjecture (`MATH-10208`, Anton Kotzig 1963/1964):**
> Every complete graph $K_{2n}$ ($n \ge 2$) on an even number of vertices admits a
> **perfect 1-factorization**: a partition of $E(K_{2n})$ into $2n - 1$ perfect matchings
> $F_1, \dots, F_{2n-1}$ such that the union $F_i \cup F_j$ of any two distinct matchings
> is a single Hamiltonian cycle of length $2n$.

We formalize 1-factorizations and perfect 1-factorizations of complete graphs on any
finite vertex type `V` in Lean 4.36.0 + Mathlib v4.36.0 (with zero `sorry`s and standard
axioms only) and prove:

1. **Kotzig's Infinite Family $GK_{p+1}$ (`kotzigGK_perfect`):**
   For every odd prime $p$, the algebraic 1-factorization $GK_{p+1}$ on
   $V = \mathrm{Option}\,(\mathbb{Z}/p\mathbb{Z})$ defined by the fixed-point-free
   involutions
   $$\sigma_a(\infty) = a, \quad \sigma_a(a) = \infty, \quad \sigma_a(x) = 2a - x \;(x \ne a)$$
   is a **perfect 1-factorization** of $K_{p+1}$: for every $a \ne b$ in $\mathbb{Z}/p\mathbb{Z}$,
   the alternating walk $w_0 = \infty$, $w_{k+1} = \sigma_a(w_k)$ (even $k$),
   $w_{k+1} = \sigma_b(w_k)$ (odd $k$) is a bijection $\mathrm{Fin}\,(p + 1) \to V$ closing
   with $\sigma_b(w_p) = w_0$.
2. **Transport & Composite Reduction (`perfectOneFactorization_fin_of_prime`, `kotzig_reduction`):**
   For every $n \ge 2$ such that $2n - 1$ is prime, $K_{2n}$ (on `Fin (2 * n)`) admits a
   perfect 1-factorization. Hence Kotzig's conjecture reduces strictly to orders $2n$ with
   $2n - 1$ composite.
-/

namespace MATH10208

/-- Alternating walk of length `N` starting at `v₀`, stepping by `f` on even steps
(`0 → 1, 2 → 3, ...`) and by `g` on odd steps (`1 → 2, 3 → 4, ...`). -/
def altWalk {V : Type} (f g : V → V) (v₀ : V) : ℕ → V
  | 0 => v₀
  | k + 1 => if k % 2 = 0 then f (altWalk f g v₀ k) else g (altWalk f g v₀ k)

/-- A **1-factorization** of the complete graph on a finite type `V`, indexed by `I`:
each `F i` is a fixed-point-free involution (perfect matching), and every pair of distinct
vertices `u ≠ v` is matched by a unique index `i : I`. -/
structure OneFactorization (V I : Type) [Fintype V] [Fintype I] where
  F : I → V → V
  invol : ∀ i v, F i (F i v) = v
  no_fixed : ∀ i v, F i v ≠ v
  partition : ∀ u v : V, u ≠ v → ∃! i : I, F i u = v

/-- A 1-factorization of `K_V` is **perfect** if for every pair of distinct 1-factors `i ≠ j`,
there exists a starting vertex `v₀` whose alternating walk `k ↦ altWalk (F i) (F j) v₀ k`
is a bijection `Fin (Fintype.card V) → V` (a Hamiltonian cycle) closing back to `v₀` at step
`Fintype.card V`. -/
def OneFactorization.IsPerfect {V I : Type} [Fintype V] [Fintype I]
    (OF : OneFactorization V I) : Prop :=
  ∀ i j : I, i ≠ j →
    ∃ v₀ : V,
      Function.Bijective (fun k : Fin (Fintype.card V) => altWalk (OF.F i) (OF.F j) v₀ k.val) ∧
      altWalk (OF.F i) (OF.F j) v₀ (Fintype.card V) = v₀

/-- Transport a perfect 1-factorization across a bijection of vertex sets `e : V ≃ W`. -/
def OneFactorization.mapEquiv {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
    (OF : OneFactorization V I) (e : V ≃ W) : OneFactorization W I where
  F := fun i w => e (OF.F i (e.symm w))
  invol := fun i w => by simp [OF.invol]
  no_fixed := fun i w h => OF.no_fixed i (e.symm w) (by simpa using congrArg e.symm h)
  partition := fun u v huv => by
    have hne : e.symm u ≠ e.symm v := fun h => huv (by simpa using congrArg e h)
    obtain ⟨i, hi, huniq⟩ := OF.partition (e.symm u) (e.symm v) hne
    refine ⟨i, by simp [hi], fun j hj => huniq j (by simpa using congrArg e.symm hj)⟩

lemma altWalk_mapEquiv {V W : Type} (f g : V → V) (e : V ≃ W) (v₀ : V) :
    ∀ k : ℕ, altWalk (fun w => e (f (e.symm w))) (fun w => e (g (e.symm w))) (e v₀) k =
      e (altWalk f g v₀ k)
  | 0 => rfl
  | k + 1 => by
    simp only [altWalk, altWalk_mapEquiv f g e v₀ k, Equiv.symm_apply_apply]
    split_ifs <;> rfl

lemma OneFactorization.isPerfect_mapEquiv {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
    {OF : OneFactorization V I} (hP : OF.IsPerfect) (e : V ≃ W) :
    (OF.mapEquiv e).IsPerfect := by
  intro i j hij
  obtain ⟨v₀, hbij, hclose⟩ := hP i j hij
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.symm
  refine ⟨e v₀, ?_, ?_⟩
  · have hfn : (fun k : Fin (Fintype.card W) =>
        altWalk ((OF.mapEquiv e).F i) ((OF.mapEquiv e).F j) (e v₀) k.val) =
        e ∘ (fun k : Fin (Fintype.card V) => altWalk (OF.F i) (OF.F j) v₀ k.val) ∘
          (Fin.cast hcard) := by
      ext k
      simp only [Function.comp_apply, Fin.val_cast, OneFactorization.mapEquiv]
      exact altWalk_mapEquiv (OF.F i) (OF.F j) e v₀ k.val
    rw [hfn]
    exact e.bijective.comp (hbij.comp (Fin.castOrderIso hcard).toEquiv.bijective)
  · rw [hcard]
    simp only [OneFactorization.mapEquiv]
    rw [altWalk_mapEquiv (OF.F i) (OF.F j) e v₀ (Fintype.card V), hclose]

/-! ### Kotzig's Algebraic Family `GK_{p+1}` for Odd Primes `p` -/

section KotzigGK

variable (p : ℕ) [hp : Fact (Nat.Prime p)]

/-- Helper: `2 ≠ 0` in `ZMod p` when `p` is an odd prime. -/
lemma two_ne_zero_zmod (hodd : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := hp.out.two_le
  omega

/-- Kotzig's involution `σ_a` on `Option (ZMod p)`:
`none ↦ some a`, `some a ↦ none`, `some x ↦ some (2a - x)` for `x ≠ a`. -/
def kotzigStep (a : ZMod p) : Option (ZMod p) → Option (ZMod p)
  | none => some a
  | some x => if x = a then none else some (2 * a - x)

lemma kotzigStep_invol (a : ZMod p) (v : Option (ZMod p)) :
    kotzigStep p a (kotzigStep p a v) = v := by
  cases v with
  | none => simp [kotzigStep]
  | some x =>
    by_cases hx : x = a
    · subst hx; simp [kotzigStep]
    · simp only [kotzigStep, if_neg hx]
      have hne : 2 * a - x ≠ a := by
        intro h; apply hx
        linear_combination -h
      simp only [if_neg hne]
      congr 1; ring

lemma kotzigStep_no_fixed (hodd : p ≠ 2) (a : ZMod p) (v : Option (ZMod p)) :
    kotzigStep p a v ≠ v := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hodd
  cases v with
  | none => simp [kotzigStep]
  | some x =>
    by_cases hx : x = a
    · subst hx; simp [kotzigStep]
    · simp only [kotzigStep, if_neg hx, ne_eq, Option.some.injEq]
      intro h
      have h2ax : (2 : ZMod p) * (a - x) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h2ax with h2z | hax
      · exact h2 h2z
      · exact hx (sub_eq_zero.1 hax).symm

/-- Kotzig's 1-factorization `GK_{p+1}` on `Option (ZMod p)` indexed by `ZMod p`. -/
def kotzigGK (hodd : p ≠ 2) : OneFactorization (Option (ZMod p)) (ZMod p) where
  F := kotzigStep p
  invol := kotzigStep_invol p
  no_fixed := kotzigStep_no_fixed p hodd
  partition := by
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hodd
    intro u v huv
    cases u with
    | none =>
      cases v with
      | none => exact absurd rfl huv
      | some y =>
        refine ⟨y, by simp [kotzigStep], fun a ha => ?_⟩
        simpa [kotzigStep] using ha
    | some x =>
      cases v with
      | none =>
        refine ⟨x, by simp [kotzigStep], fun a ha => ?_⟩
        by_cases hxa : x = a
        · exact hxa.symm
        · simp [kotzigStep, if_neg hxa] at ha
      | some y =>
        have hxy : x ≠ y := fun h => huv (congrArg some h)
        let a : ZMod p := (x + y) * (2 : ZMod p)⁻¹
        have h2a : 2 * a = x + y := by
          dsimp only [a]
          rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2, mul_one]
        have hxa : x ≠ a := by
          intro h; apply hxy
          linear_combination 2 * h + h2a
        refine ⟨a, ?_, ?_⟩
        · simp only [kotzigStep, if_neg hxa, Option.some.injEq]
          linear_combination h2a
        · intro a' ha'
          by_cases hxa' : x = a'
          · simp [kotzigStep, if_pos hxa'] at ha'
          · simp only [kotzigStep, if_neg hxa', Option.some.injEq] at ha'
            have h2a' : (2 : ZMod p) * (a' - a) = 0 := by linear_combination ha' - h2a
            rcases mul_eq_zero.1 h2a' with h2z | haa'
            · exact absurd h2z h2
            · exact sub_eq_zero.1 haa'

/-- Closed-form formula for the alternating walk of `kotzigStep p a` and `kotzigStep p b`
starting from `none` (`∞`), for `1 ≤ k ≤ p`:
- if `k = 2m + 1` (odd): `some (a - (k - 1 : ℕ) * (b - a))`
- if `k = 2m` (even, `k ≥ 2`): `some (a + (k : ℕ) * (b - a))`. -/
lemma kotzig_altWalk_formula (a b : ZMod p) (hab : a ≠ b) :
    ∀ k : ℕ, 1 ≤ k → k ≤ p →
      altWalk (kotzigStep p a) (kotzigStep p b) none k =
        if k % 2 = 1 then some (a - ((k - 1 : ℕ) : ZMod p) * (b - a))
        else some (a + (k : ZMod p) * (b - a)) := by
  have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
    intro h1 hkp
    by_cases hk0 : k = 0
    · subst hk0
      simp [altWalk, kotzigStep]
    · have hprev := ih (by omega) (by omega)
      simp only [altWalk, hprev]
      by_cases hpar : k % 2 = 0
      · -- `k` is even (`2 ≤ k ≤ p - 1`), so `k + 1` is odd, and we apply `kotzigStep p a`!
        have hpar_prev : k % 2 ≠ 1 := by omega
        have hpar_next : (k + 1) % 2 = 1 := by omega
        simp only [if_pos hpar, if_neg hpar_prev, if_pos hpar_next, kotzigStep]
        -- Show `a + k * (b - a) ≠ a` (since `1 ≤ k < p` and `b - a ≠ 0` in `ZMod p`)
        have hk_ne : (k : ZMod p) ≠ 0 := by
          intro hz
          have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).1 hz
          have hle : p ≤ k := Nat.le_of_dvd (by omega) hdvd
          omega
        have hne_a : a + (k : ZMod p) * (b - a) ≠ a := by
          intro heq
          have : (k : ZMod p) * (b - a) = 0 := by linear_combination heq
          rcases mul_eq_zero.1 this with h1' | h2'
          · exact hk_ne h1'
          · exact hd h2'
        simp only [if_neg hne_a, Option.some.injEq, Nat.add_sub_cancel]
        ring
      · -- `k` is odd (`1 ≤ k ≤ p - 1`), so `k + 1` is even, and we apply `kotzigStep p b`!
        have hpar_prev : k % 2 = 1 := by omega
        have hpar_next : (k + 1) % 2 ≠ 1 := by omega
        simp only [if_neg hpar, if_pos hpar_prev, if_neg hpar_next, kotzigStep]
        -- Show `a - (k - 1) * (b - a) ≠ b` (i.e. `k * (b - a) ≠ 0`, since `1 ≤ k < p`!)
        have hk_ne : (k : ZMod p) ≠ 0 := by
          intro hz
          have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).1 hz
          have hle : p ≤ k := Nat.le_of_dvd (by omega) hdvd
          omega
        have hne_b : a - ((k - 1 : ℕ) : ZMod p) * (b - a) ≠ b := by
          intro heq
          have hk1 : ((k - 1 : ℕ) : ZMod p) + 1 = (k : ZMod p) := by
            have h1 : (k - 1) + 1 = k := by omega
            simpa using congrArg (Nat.cast (R := ZMod p)) h1
          have : (k : ZMod p) * (b - a) = 0 := by
            rw [← hk1]
            linear_combination -heq
          rcases mul_eq_zero.1 this with h1' | h2'
          · exact hk_ne h1'
          · exact hd h2'
        simp only [if_neg hne_b, Option.some.injEq]
        have hk1 : ((k - 1 : ℕ) : ZMod p) + 1 = (k : ZMod p) := by
          have h1 : (k - 1) + 1 = k := by omega
          simpa using congrArg (Nat.cast (R := ZMod p)) h1
        push_cast
        linear_combination (b - a) * hk1

/-- **Theorem 1 (Kotzig's Perfect 1-Factorization $GK_{p+1}$):**
For every odd prime `p`, `kotzigGK p hodd` is a perfect 1-factorization of `K_{p+1}`. -/
theorem kotzigGK_isPerfect (hodd : p ≠ 2) : (kotzigGK p hodd).IsPerfect := by
  have hp_odd : p % 2 = 1 := by
    have h2le := hp.out.two_le
    rcases Nat.Prime.eq_two_or_odd hp.out with rfl | h
    · exact absurd rfl hodd
    · exact h
  have hd_ne : ∀ a b : ZMod p, a ≠ b → b - a ≠ 0 := fun a b h => sub_ne_zero.2 h.symm
  intro a b hab
  have hd : b - a ≠ 0 := hd_ne a b hab
  refine ⟨none, ?_, ?_⟩
  · -- Prove `k ↦ altWalk ... none k.val` is bijective on `Fin (Fintype.card (Option (ZMod p)))`.
    -- Since both types have the same finite cardinality, it suffices to prove injectivity!
    have hcard : Fintype.card (Fin (Fintype.card (Option (ZMod p)))) =
        Fintype.card (Option (ZMod p)) := Fintype.card_fin _
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, hcard⟩
    have hcard_opt : Fintype.card (Option (ZMod p)) = p + 1 := by
      rw [Fintype.card_option, ZMod.card]
    -- Define the residue index `idx k : ℕ` such that `w(k) = some (a - idx k * (b - a))` for `1 ≤ k ≤ p`:
    -- odd `k` ↦ `k - 1` (even, in `0..p-1`), even `k` ↦ `p - k` (odd, in `1..p-2`).
    have hval_eq : ∀ k : ℕ, 1 ≤ k → k ≤ p →
        altWalk (kotzigStep p a) (kotzigStep p b) none k =
          some (a - ((if k % 2 = 1 then k - 1 else p - k : ℕ) : ZMod p) * (b - a)) := by
      intro k hk1 hkp
      rw [kotzig_altWalk_formula p a b hab k hk1 hkp]
      split_ifs with hpar
      · rfl
      · congr 1
        have hpk : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
          have h1 : (p - k) + k = p := Nat.sub_add_cancel hkp
          have h2 : ((p - k : ℕ) : ZMod p) + (k : ZMod p) = (p : ZMod p) := by
            simpa using congrArg (Nat.cast (R := ZMod p)) h1
          rw [ZMod.natCast_self] at h2
          linear_combination h2
        rw [hpk]
        ring
    intro k₁ k₂ heq
    dsimp only [kotzigGK] at heq
    have hk₁_le : k₁.val ≤ p := by have := k₁.isLt; omega
    have hk₂_le : k₂.val ≤ p := by have := k₂.isLt; omega
    by_cases h1 : k₁.val = 0 <;> by_cases h2 : k₂.val = 0
    · exact Fin.ext (h1.trans h2.symm)
    · exfalso
      simp only [h1, altWalk] at heq
      rw [hval_eq k₂.val (by omega) hk₂_le] at heq
      cases heq
    · exfalso
      simp only [h2, altWalk] at heq
      rw [hval_eq k₁.val (by omega) hk₁_le] at heq
      cases heq
    · rw [hval_eq k₁.val (by omega) hk₁_le, hval_eq k₂.val (by omega) hk₂_le] at heq
      simp only [Option.some.injEq] at heq
      let r₁ : ℕ := if k₁.val % 2 = 1 then k₁.val - 1 else p - k₁.val
      let r₂ : ℕ := if k₂.val % 2 = 1 then k₂.val - 1 else p - k₂.val
      have hr₁_lt : r₁ < p := by dsimp only [r₁]; split_ifs <;> omega
      have hr₂_lt : r₂ < p := by dsimp only [r₂]; split_ifs <;> omega
      have hdiff : ((r₁ : ZMod p) - (r₂ : ZMod p)) * (b - a) = 0 := by
        dsimp only [r₁, r₂]
        linear_combination -heq
      rcases mul_eq_zero.1 hdiff with hrz | hdz
      · have hreq : (r₁ : ZMod p) = (r₂ : ZMod p) := sub_eq_zero.1 hrz
        have hr_nat : r₁ = r₂ := by
          have := congrArg ZMod.val hreq
          rw [ZMod.val_natCast_of_lt hr₁_lt, ZMod.val_natCast_of_lt hr₂_lt] at this
          exact this
        -- Since `r₁` is even iff `k₁` is odd (and `p` is odd!), `r₁ = r₂` forces `k₁ = k₂`!
        apply Fin.ext
        dsimp only [r₁, r₂] at hr_nat
        split_ifs at hr_nat <;> omega
      · exact absurd hdz hd
  · -- Closing step: `altWalk ... none (p + 1) = none`!
    have hcard_opt : Fintype.card (Option (ZMod p)) = p + 1 := by
      rw [Fintype.card_option, ZMod.card]
    rw [hcard_opt]
    dsimp only [kotzigGK]
    simp only [altWalk, show p % 2 ≠ 0 by omega, ↓reduceIte]
    rw [kotzig_altWalk_formula p a b hab p hp.out.one_le (le_refl p), if_pos hp_odd]
    have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.one_le
      have h2 : ((p - 1 : ℕ) : ZMod p) + 1 = (p : ZMod p) := by
        simpa using congrArg (Nat.cast (R := ZMod p)) h1
      rw [ZMod.natCast_self] at h2
      linear_combination h2
    rw [hp1]
    have hval : a - (-1 : ZMod p) * (b - a) = b := by ring
    rw [hval]
    simp [kotzigStep]

end KotzigGK

/-! ### Theorem 2: Reduction of Kotzig's Conjecture to Composite `2n - 1` -/

/-- **Theorem 2 (Prime-Order Resolution & Reduction to Composite `2n - 1`):**
For every `n ≥ 2` such that `2n - 1` is prime, the complete graph on `Fin (2 * n)`
admits a perfect 1-factorization. Consequently, Kotzig's conjecture (`MATH-10208`)
reduces to even orders `2n` where `2n - 1` is composite. -/
theorem perfectOneFactorization_fin_of_prime (n : ℕ) (hn : 2 ≤ n)
    (hprime : Nat.Prime (2 * n - 1)) :
    ∃ OF : OneFactorization (Fin (2 * n)) (Fin (2 * n - 1)), OF.IsPerfect := by
  haveI : Fact (Nat.Prime (2 * n - 1)) := ⟨hprime⟩
  haveI : NeZero (2 * n - 1) := ⟨by omega⟩
  have hodd : 2 * n - 1 ≠ 2 := by omega
  have hcard : Fintype.card (Option (ZMod (2 * n - 1))) = Fintype.card (Fin (2 * n)) := by
    rw [Fintype.card_option, ZMod.card, Fintype.card_fin]
    omega
  let e : Option (ZMod (2 * n - 1)) ≃ Fin (2 * n) := Fintype.equivOfCardEq hcard
  let OF := (kotzigGK (2 * n - 1) hodd).mapEquiv e
  have hP : OF.IsPerfect :=
    OneFactorization.isPerfect_mapEquiv (kotzigGK_isPerfect (2 * n - 1) hodd) e
  let eI : Fin (2 * n - 1) ≃ ZMod (2 * n - 1) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ZMod.card])
  refine ⟨{
    F := fun i => OF.F (eI i)
    invol := fun i => OF.invol (eI i)
    no_fixed := fun i => OF.no_fixed (eI i)
    partition := fun u v huv => by
      obtain ⟨j, hj, huniq⟩ := OF.partition u v huv
      exact ⟨eI.symm j, by simpa using hj, fun i hi => by
        have := huniq (eI i) hi
        exact eI.injective (by simpa using this)⟩
  }, fun i j hij => hP (eI i) (eI j) (fun h => hij (eI.injective h))⟩

/-- **Corollary (Reduction Statement):**
If `K_{2n}` admits a perfect 1-factorization whenever `n ≥ 2` and `2n - 1` is composite,
then Kotzig's conjecture holds for all `n ≥ 2`. -/
theorem kotzig_reduction_to_composite
    (hcomp : ∀ n : ℕ, 2 ≤ n → ¬ Nat.Prime (2 * n - 1) →
      ∃ OF : OneFactorization (Fin (2 * n)) (Fin (2 * n - 1)), OF.IsPerfect) :
    ∀ n : ℕ, 2 ≤ n →
      ∃ OF : OneFactorization (Fin (2 * n)) (Fin (2 * n - 1)), OF.IsPerfect := by
  intro n hn
  by_cases hp : Nat.Prime (2 * n - 1)
  · exact perfectOneFactorization_fin_of_prime n hn hp
  · exact hcomp n hn hp

end MATH10208
