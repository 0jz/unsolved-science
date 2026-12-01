import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# PHYS-20188: how far the structural hypothesis (2) can be relaxed

Source: A. Arapostathis, "Open Problem - Convergence and Asymptotic Optimality of the Relative
Value Iteration in Ergodic Control", Stochastic Systems 9(3), 2019, doi 10.1287/stsy.2019.0040.

The source considers a Markov decision process on the state space `{0,1,2,...}` with a compact
metric action space, the value iteration (1) started at `0`, and the structural hypothesis
(2) `min_u r(i,u) >= theta_1 V(i) - theta_2`, under which the rolling-horizon control becomes
stabilizing after finitely many steps. Question (A) asks for structural properties that give this
conclusion, question (B) for conditions giving asymptotic optimality.

Main results (none of them settles (A) or (B) in general):

* `RVI.sharpness`: for every `psi` with `psi x / x -> 0` there is a two-action process satisfying
  all standing assumptions and `min_u r >= psi(V) - kappa`, whose optimal control has a geometric
  Foster-Lyapunov drift to `{0}`, such that for EVERY `n` the rolling-horizon control has infinite
  average cost from every initial state.
* `RVI.suffices_of_linear`: linear growth suffices (this is the known direction, Theorem 6.2 of
  Arapostathis-Borkar, arXiv:1902.01048, in the present countable setting with zero initial value).
* `RVI.dichotomy`, `RVI.power_threshold`: the resulting exact threshold.
* `RVI.positive_half_nonvacuous`: the hypotheses of the positive half are satisfiable.
-/

open scoped ENNReal NNReal Topology
open Filter Finset

namespace RVI

/-- Expectation of a nonnegative extended function under a law on the state space `ℕ`. -/
noncomputable def EE (p : PMF ℕ) (f : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' j, p j * f j

/-- A controlled Markov chain on `ℕ`: transition laws `P_u(i, ·)` and a nonnegative running cost
`r(i, u)`. -/
structure MDP (U : Type) where
  /-- transition law `P_u(i, ·)` -/
  P : ℕ → U → PMF ℕ
  /-- running cost `r(i, u)` -/
  r : ℕ → U → ℝ≥0

namespace MDP

variable {U : Type} (M : MDP U)

/-- Law of `X_k` from `X_0 = i` under the Markov strategy `s = (s 0, s 1, ...)`. -/
noncomputable def law (s : ℕ → ℕ → U) (i : ℕ) : ℕ → PMF ℕ
  | 0 => PMF.pure i
  | k + 1 => (law s i k).bind fun j => M.P j (s k j)

/-- `E_i [r(X_k, s_k(X_k))]`. -/
noncomputable def cost (s : ℕ → ℕ → U) (i k : ℕ) : ℝ≥0∞ :=
  EE (M.law s i k) fun j => M.r j (s k j)

/-- Ergodic cost `J = limsup_N (1/N) ∑_{k<N} E_i [r(X_k, s_k(X_k))]`. -/
noncomputable def J (s : ℕ → ℕ → U) (i : ℕ) : ℝ≥0∞ :=
  limsup (fun N : ℕ => (∑ k ∈ range N, M.cost s i k) / (N : ℝ≥0∞)) atTop

/-- Optimal `n`-stage cost, `h_0 = 0`, `h_{n+1} = min_u [r + P_u h_n]`. In the notation of (1),
`φ_n = h_n - n ρ`, so `h_n`, the iterates (1) and the relative iterates differ by constants in the
state and have the same minimizers. See also `RealVI`. -/
noncomputable def h : ℕ → ℕ → ℝ≥0∞
  | 0, _ => 0
  | n + 1, i => ⨅ u, ((M.r i u : ℝ≥0∞) + EE (M.P i u) (h n))

/-- `v` is a selector from the minimizer in the `(n+1)`-st step of the value iteration. -/
def IsRollingHorizon (n : ℕ) (v : ℕ → U) : Prop :=
  ∀ i u, (M.r i (v i) : ℝ≥0∞) + EE (M.P i (v i)) (M.h n) ≤ M.r i u + EE (M.P i u) (M.h n)

/-- The average cost optimality equation `min_u [P_u V(i) + r(i,u)] = ρ + V(i)`. -/
def Bellman (ρ : ℝ≥0) (V : ℕ → ℝ≥0) : Prop :=
  ∀ i, ⨅ u, ((M.r i u : ℝ≥0∞) + EE (M.P i u) fun j => V j) = ρ + V i

/-- `ρ` is the infimum of `J` over all Markov strategies. -/
def IsOptimalCost (ρ : ℝ≥0) : Prop := ∀ i, ⨅ s, M.J s i = ρ

/-- Standing assumptions of the source: continuity in the action, irreducibility and aperiodicity
(under every stationary Markov control), and `liminf_i min_u r(i,u) = ∞`. -/
structure Standing [TopologicalSpace U] : Prop where
  contP : ∀ i j, Continuous fun u => M.P i u j
  contR : ∀ i, Continuous fun u => M.r i u
  irreducible : ∀ v : ℕ → U, ∀ i j, ∃ k, M.law (fun _ => v) i k j ≠ 0
  aperiodic : ∀ v : ℕ → U, ∀ i, ∃ K, ∀ k ≥ K, M.law (fun _ => v) i k i ≠ 0
  normLike : ∀ B : ℝ≥0, ∃ m, ∀ i ≥ m, ∀ u, B ≤ M.r i u

end MDP

/-! ### Expectations -/

lemma EE_mono (p : PMF ℕ) {f g : ℕ → ℝ≥0∞} (hfg : ∀ j, f j ≤ g j) : EE p f ≤ EE p g :=
  tsum_le_tsum fun j => by dsimp only; gcongr; exact hfg j

lemma EE_add (p : PMF ℕ) (f g : ℕ → ℝ≥0∞) : EE p (fun j => f j + g j) = EE p f + EE p g := by
  simp only [EE, mul_add, tsum_add]

lemma EE_const (p : PMF ℕ) (c : ℝ≥0∞) : EE p (fun _ => c) = c := by
  simp [EE, ENNReal.tsum_mul_right, p.tsum_coe]

lemma EE_const_mul (p : PMF ℕ) (c : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    EE p (fun j => c * f j) = c * EE p f := by
  simp only [EE, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun j => by ring

lemma EE_pure (i : ℕ) (f : ℕ → ℝ≥0∞) : EE (PMF.pure i) f = f i := by
  unfold EE
  rw [tsum_eq_single i]
  · simp
  · intro j hj; simp [PMF.pure_apply, hj]

lemma tsum_bind {α : Type} (p : PMF α) (κ : α → PMF ℕ) (f : ℕ → ℝ≥0∞) :
    EE (p.bind κ) f = ∑' i, p i * EE (κ i) f := by
  simp only [EE, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun i => tsum_congr fun j => by ring

namespace MDP
variable {U : Type} (M : MDP U)

lemma EE_law_succ (s : ℕ → ℕ → U) (i k : ℕ) (f : ℕ → ℝ≥0∞) :
    EE (M.law s i (k + 1)) f = EE (M.law s i k) fun j => EE (M.P j (s k j)) f := by
  show EE ((M.law s i k).bind _) f = _
  rw [tsum_bind]; rfl

/-- Upper drift inequality, summed along the trajectory. -/
lemma upper (s : ℕ → ℕ → U) (f : ℕ → ℝ≥0∞) (a c : ℝ≥0∞)
    (H : ∀ k j, EE (M.P j (s k j)) f + a * M.r j (s k j) ≤ f j + c) (i N : ℕ) :
    EE (M.law s i N) f + a * ∑ k ∈ range N, M.cost s i k ≤ f i + N * c := by
  induction N with
  | zero => simp [law, EE_pure]
  | succ N ih =>
    have h1 : EE (M.law s i (N + 1)) f + a * M.cost s i N ≤ EE (M.law s i N) f + c := by
      rw [EE_law_succ, cost, ← EE_const_mul, ← EE_add]
      refine (EE_mono _ (H N)).trans ?_
      rw [EE_add, EE_const]
    calc EE (M.law s i (N + 1)) f + a * ∑ k ∈ range (N + 1), M.cost s i k
        = (EE (M.law s i (N + 1)) f + a * M.cost s i N) + a * ∑ k ∈ range N, M.cost s i k := by
          rw [sum_range_succ]; ring
      _ ≤ (EE (M.law s i N) f + c) + a * ∑ k ∈ range N, M.cost s i k := by gcongr
      _ = (EE (M.law s i N) f + a * ∑ k ∈ range N, M.cost s i k) + c := by ring
      _ ≤ f i + N * c + c := by gcongr
      _ = f i + (N + 1 : ℕ) * c := by push_cast; ring

/-- Lower drift inequality, summed along the trajectory. -/
lemma lower (s : ℕ → ℕ → U) (f : ℕ → ℝ≥0∞) (c e : ℝ≥0∞)
    (H : ∀ k j, f j + c ≤ EE (M.P j (s k j)) f + M.r j (s k j) + e) (i N : ℕ) :
    f i + N * c ≤ EE (M.law s i N) f + ∑ k ∈ range N, M.cost s i k + N * e := by
  induction N with
  | zero => simp [law, EE_pure]
  | succ N ih =>
    have h1 : EE (M.law s i N) f + c ≤ EE (M.law s i (N + 1)) f + M.cost s i N + e := by
      rw [EE_law_succ, cost]
      have := EE_mono (M.law s i N) (H N)
      rwa [EE_add, EE_const, EE_add, EE_add, EE_const] at this
    calc f i + (N + 1 : ℕ) * c = f i + N * c + c := by push_cast; ring
      _ ≤ EE (M.law s i N) f + ∑ k ∈ range N, M.cost s i k + N * e + c := by gcongr
      _ = (EE (M.law s i N) f + c) + (∑ k ∈ range N, M.cost s i k + N * e) := by ring
      _ ≤ (EE (M.law s i (N + 1)) f + M.cost s i N + e)
            + (∑ k ∈ range N, M.cost s i k + N * e) := by gcongr
      _ = _ := by rw [sum_range_succ]; push_cast; ring

lemma J_le (s : ℕ → ℕ → U) (i : ℕ) (A : ℝ≥0∞) (c : ℝ≥0) (hA : A ≠ ⊤)
    (H : ∀ N : ℕ, ∑ k ∈ range N, M.cost s i k ≤ A + N * c) : M.J s i ≤ c := by
  have h0 : Tendsto (fun N : ℕ => A * (N : ℝ≥0∞)⁻¹ + c) atTop (𝓝 (A * 0 + c)) :=
    (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hA)).add
      tendsto_const_nhds
  have h1 : M.J s i ≤ limsup (fun N : ℕ => A * (N : ℝ≥0∞)⁻¹ + c) atTop := by
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [ENNReal.div_le_iff hN0 (ENNReal.natCast_ne_top N)]
    refine (H N).trans (le_of_eq ?_)
    rw [add_mul, mul_assoc, ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N)]
    ring
  rw [h0.limsup_eq] at h1
  simpa using h1

lemma le_J (s : ℕ → ℕ → U) (i : ℕ) (B : ℝ≥0) (c e : ℝ≥0)
    (H : ∀ N : ℕ, (N : ℝ≥0∞) * c ≤ B + ∑ k ∈ range N, M.cost s i k + N * e) :
    (c : ℝ≥0∞) ≤ M.J s i + e := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have h0 : Tendsto (fun N : ℕ => (B : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) atTop (𝓝 ((B : ℝ≥0∞) * 0)) :=
    ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h0
  have h1 : ∀ᶠ N : ℕ in atTop, (c : ℝ≥0∞) - (e + δ) ≤ (∑ k ∈ range N, M.cost s i k) / N := by
    filter_upwards [eventually_ge_atTop 1,
      h0.eventually (ge_mem_nhds (show (0 : ℝ≥0∞) < δ by exact_mod_cast hδ))] with N hN hB
    have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    rw [tsub_le_iff_right, ← ENNReal.mul_le_mul_iff_right hN0 hNt]
    refine (H N).trans ?_
    have hB' : (B : ℝ≥0∞) ≤ N * δ := by
      calc (B : ℝ≥0∞) = N * (B * (N : ℝ≥0∞)⁻¹) := by
            rw [mul_left_comm, ENNReal.mul_inv_cancel hN0 hNt, mul_one]
        _ ≤ N * δ := by gcongr
    have hS : (N : ℝ≥0∞) * ((∑ k ∈ range N, M.cost s i k) / N) = ∑ k ∈ range N, M.cost s i k :=
      ENNReal.mul_div_cancel hN0 hNt
    rw [mul_add, hS, mul_add]
    calc (B : ℝ≥0∞) + ∑ k ∈ range N, M.cost s i k + N * e
        ≤ N * δ + ∑ k ∈ range N, M.cost s i k + N * e := by gcongr
      _ = _ := by ring
  have h2 : (c : ℝ≥0∞) - (e + δ) ≤ M.J s i :=
    le_limsup_of_frequently_le h1.frequently (by isBoundedDefault)
  rw [add_assoc]
  exact tsub_le_iff_right.mp h2

lemma J_top (s : ℕ → ℕ → U) (i : ℕ) (C : ℝ≥0) (H : ∀ k : ℕ, (k : ℝ≥0∞) ≤ C * M.cost s i k) :
    M.J s i = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun x => ?_
  have h1 : ∀ᶠ N : ℕ in atTop, (x : ℝ≥0∞) ≤ (∑ k ∈ range N, M.cost s i k) / N := by
    obtain ⟨m, hm⟩ := exists_nat_ge (2 * C * x)
    filter_upwards [eventually_ge_atTop (m + 1)] with N hN
    have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    set S := ∑ k ∈ range N, M.cost s i k with hS
    have hsum : ((∑ k ∈ range N, k : ℕ) : ℝ≥0∞) ≤ C * S := by
      rw [hS, mul_sum]; push_cast
      exact sum_le_sum fun k _ => H k
    have hid : (∑ k ∈ range N, k) * 2 = N * (N - 1) := sum_range_id_mul_two N
    have key : (N : ℝ≥0∞) * (2 * C * x) ≤ 2 * C * S := by
      calc (N : ℝ≥0∞) * (2 * C * x) ≤ N * ((N - 1 : ℕ) : ℝ≥0∞) := by
            gcongr
            have : (2 * C * x : ℝ≥0) ≤ ((N - 1 : ℕ) : ℝ≥0) :=
              hm.trans (by exact_mod_cast (by omega : m ≤ N - 1))
            exact_mod_cast this
        _ = ((∑ k ∈ range N, k : ℕ) : ℝ≥0∞) * 2 := by exact_mod_cast hid.symm
        _ ≤ C * S * 2 := by gcongr
        _ = 2 * C * S := by ring
    by_cases hC : C = 0
    · exfalso
      have := H 1
      simp [hC] at this
    rw [ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl hNt)]
    have h2C0 : (2 * C : ℝ≥0∞) ≠ 0 := by simp [hC]
    have h2Ct : (2 * C : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top
    rw [← ENNReal.mul_le_mul_iff_right h2C0 h2Ct]
    calc (2 * C : ℝ≥0∞) * (x * N) = N * (2 * C * x) := by ring
      _ ≤ _ := key
  exact le_limsup_of_frequently_le h1.frequently (by isBoundedDefault)

end MDP
end RVI

namespace RVI
namespace MDP
variable {U : Type} (M : MDP U)

/-! ### Positive half: linear growth suffices (Arapostathis--Borkar, Theorem 6.2) -/

lemma h_le {ρ : ℝ≥0} {V : ℕ → ℝ≥0} (hB : M.Bellman ρ V) (n i : ℕ) :
    M.h n i ≤ n * ρ + V i := by
  induction n generalizing i with
  | zero => simp [h]
  | succ n ih =>
    calc M.h (n + 1) i ≤ ⨅ u, ((n * ρ : ℝ≥0∞) + (M.r i u + EE (M.P i u) fun j => V j)) := by
          refine iInf_mono fun u => ?_
          calc (M.r i u : ℝ≥0∞) + EE (M.P i u) (M.h n)
              ≤ M.r i u + EE (M.P i u) (fun j => (n * ρ : ℝ≥0∞) + V j) := by
                gcongr; exact EE_mono _ fun j => ih j
            _ = _ := by rw [EE_add, EE_const]; ring
      _ = n * ρ + (ρ + V i) := by rw [← ENNReal.add_iInf, hB i]
      _ = _ := by push_cast; ring

lemma h_lower {ρ κ₁ κ₂ θ c : ℝ≥0} {V : ℕ → ℝ≥0} (hB : M.Bellman ρ V) (hθ : θ + κ₁ = 1)
    (hc : κ₁ * c = ρ + κ₂) (hr : ∀ i u, κ₁ * V i ≤ M.r i u + κ₂) (a : ℕ → ℝ≥0)
    (ha0 : a 0 = 0) (ha : ∀ n, a (n + 1) = a n + θ ^ n * κ₁) (n i : ℕ) :
    (n * ρ + a n * V i : ℝ≥0∞) ≤ M.h n i + a n * c := by
  have hsum : ∀ n, a n + θ ^ n = 1 := by
    intro n
    induction n with
    | zero => simp [ha0]
    | succ n ih => rw [ha, add_assoc, pow_succ, ← mul_add, add_comm κ₁, hθ, mul_one, ih]
  induction n generalizing i with
  | zero => simp [ha0]
  | succ n ih =>
    rw [h, ENNReal.iInf_add]
    refine le_iInf fun u => ?_
    have hBu : (ρ + V i : ℝ≥0∞) ≤ M.r i u + EE (M.P i u) (fun j => V j) := by
      rw [← hB i]; exact iInf_le _ u
    have hE : (n * ρ + a n * EE (M.P i u) (fun j => V j) : ℝ≥0∞)
        ≤ EE (M.P i u) (M.h n) + a n * c := by
      have := EE_mono (M.P i u) (fun j => ih j)
      rwa [EE_add, EE_add, EE_const, EE_const, EE_const_mul] at this
    have hru := hr i u
    generalize EE (M.P i u) (fun j => (V j : ℝ≥0∞)) = Y at hBu hE
    generalize EE (M.P i u) (M.h n) = X at hE ⊢
    have hs := hsum n
    have ha1 := ha n
    induction X using ENNReal.recTopCoe with
    | top => simp
    | coe X =>
    induction Y using ENNReal.recTopCoe with
    | top =>
      have haz : a n = 0 := by
        by_contra hne
        rw [ENNReal.mul_top (by exact_mod_cast hne), add_top, top_le_iff] at hE
        exact absurd hE (by finiteness)
      rw [haz, zero_add] at ha1 hs
      rw [haz] at hE
      rw [hs, one_mul] at ha1
      rw [ha1]
      have hX : (n * ρ : ℝ≥0) ≤ X := by
        have : (n * ρ : ℝ≥0∞) ≤ X := by simpa using (le_self_add).trans hE
        exact_mod_cast this
      have goal : (((n + 1 : ℕ) : ℝ≥0) * ρ + κ₁ * V i) ≤ M.r i u + X + κ₁ * c := by
        rw [hc]
        have h1 : ((n : ℝ≥0) : ℝ) * ρ ≤ X := by exact_mod_cast hX
        have h2 : (κ₁ : ℝ) * V i ≤ M.r i u + κ₂ := by exact_mod_cast hru
        rw [← NNReal.coe_le_coe]; push_cast
        push_cast at h1
        linarith
      exact_mod_cast goal
    | coe Y =>
      have h1 : (ρ : ℝ) + V i ≤ M.r i u + Y := by exact_mod_cast hBu
      have h2 : (n : ℝ) * ρ + a n * Y ≤ X + a n * c := by exact_mod_cast hE
      have h3 : (κ₁ : ℝ) * V i ≤ M.r i u + κ₂ := by exact_mod_cast hru
      have h4 : (a n : ℝ) + θ ^ n = 1 := by exact_mod_cast hs
      have h5 : (κ₁ : ℝ) * c = ρ + κ₂ := by exact_mod_cast hc
      have h6 := mul_le_mul_of_nonneg_left h1 (a n).coe_nonneg
      have h7 := mul_le_mul_of_nonneg_left h3 (θ ^ n).coe_nonneg
      push_cast at h7
      rw [ha1]
      have goal : (((n + 1 : ℕ) : ℝ≥0) * ρ + (a n + θ ^ n * κ₁) * V i)
          ≤ M.r i u + X + (a n + θ ^ n * κ₁) * c := by
        rw [← NNReal.coe_le_coe]; push_cast
        have e1 : (θ : ℝ) ^ n = 1 - a n := by linarith
        rw [e1] at h7 ⊢
        have e2 : ((a n : ℝ) + (1 - a n) * κ₁) * c = a n * c + (1 - a n) * (ρ + κ₂) := by
          rw [← h5]; ring
        rw [e2]
        nlinarith
      exact_mod_cast goal

/-- Hypothesis (2) makes the rolling-horizon control stabilizing after finitely many steps. -/
theorem stabilizing_of_linear {ρ κ₁ κ₂ : ℝ≥0} {V : ℕ → ℝ≥0} (hB : M.Bellman ρ V) (hκ : 0 < κ₁)
    (hr : ∀ i u, κ₁ * V i ≤ M.r i u + κ₂) :
    ∃ n₀, ∀ n ≥ n₀, ∀ v, M.IsRollingHorizon n v → ∀ i, M.J (fun _ => v) i < ⊤ := by
  wlog hκ1 : κ₁ ≤ 1 / 2 generalizing κ₁
  · refine this (κ₁ := min κ₁ (1 / 2)) (by positivity) (fun i u => ?_) (min_le_right _ _)
    exact le_trans (by gcongr; exact min_le_left _ _) (hr i u)
  set θ : ℝ≥0 := 1 - κ₁ with hθdef
  have hκle : κ₁ ≤ 1 := hκ1.trans (by norm_num [← NNReal.coe_le_coe])
  have hθ : θ + κ₁ = 1 := tsub_add_cancel_of_le hκle
  have hθ1 : θ < 1 := by rw [hθdef]; exact tsub_lt_self one_pos hκ
  set c : ℝ≥0 := (ρ + κ₂) / κ₁ with hcdef
  have hc : κ₁ * c = ρ + κ₂ := by rw [hcdef, mul_div_cancel₀ _ hκ.ne']
  let a : ℕ → ℝ≥0 := fun n => ∑ k ∈ range n, θ ^ k * κ₁
  have ha0 : a 0 = 0 := by simp [a]
  have ha : ∀ n, a (n + 1) = a n + θ ^ n * κ₁ := fun n => by simp [a, sum_range_succ]
  have hsum : ∀ n, a n + θ ^ n = 1 := by
    intro n
    induction n with
    | zero => simp [ha0]
    | succ n ih => rw [ha, add_assoc, pow_succ, ← mul_add, add_comm κ₁, hθ, mul_one, ih]
  have hlim : Tendsto (fun n : ℕ => θ ^ n) atTop (𝓝 0) := by
    rw [NNReal.tendsto_pow_atTop_nhds_zero_iff]; exact hθ1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (hlim.eventually (ge_mem_nhds (show (0 : ℝ≥0) < κ₁ / 2 by positivity)))
  refine ⟨n₀, fun n hn v hv i => ?_⟩
  have hd : ∀ j, EE (M.P j (v j)) (fun l => (a n * V l : ℝ≥0∞))
      + ((1 / 2 : ℝ≥0) : ℝ≥0∞) * M.r j (v j) ≤ a n * V j + ((ρ + κ₂ + c : ℝ≥0) : ℝ≥0∞) := by
    intro j
    have e0 : (M.r j (v j) : ℝ≥0∞) + EE (M.P j (v j)) (M.h n) ≤ (n + 1 : ℕ) * ρ + V j := by
      refine le_trans ?_ (M.h_le hB (n + 1) j)
      exact le_iInf fun u => hv j u
    have e1 : (n * ρ + EE (M.P j (v j)) (fun l => (a n * V l : ℝ≥0∞)) : ℝ≥0∞)
        ≤ EE (M.P j (v j)) (M.h n) + a n * c := by
      have := EE_mono (M.P j (v j)) (fun l => M.h_lower hB hθ hc hr a ha0 ha n l)
      rwa [EE_add, EE_add, EE_const, EE_const] at this
    have e2 : EE (M.P j (v j)) (M.h n) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (le_add_self.trans e0)
      finiteness
    have e3 : EE (M.P j (v j)) (fun l => (a n * V l : ℝ≥0∞)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (le_add_self.trans e1)
      finiteness
    lift EE (M.P j (v j)) (M.h n) to ℝ≥0 using e2 with X
    lift EE (M.P j (v j)) (fun l => (a n * V l : ℝ≥0∞)) to ℝ≥0 using e3 with Y
    have f0 : (M.r j (v j) : ℝ) + X ≤ (n + 1) * ρ + V j := by exact_mod_cast e0
    have f1 : (n : ℝ) * ρ + Y ≤ X + a n * c := by exact_mod_cast e1
    have f2 : (κ₁ : ℝ) * V j ≤ M.r j (v j) + κ₂ := by exact_mod_cast hr j (v j)
    have f3 : (θ : ℝ) ^ n ≤ κ₁ / 2 := by exact_mod_cast hn₀ n hn
    have f4 : (a n : ℝ) + θ ^ n = 1 := by exact_mod_cast hsum n
    have f5 : (θ : ℝ) ^ n * V j ≤ κ₁ / 2 * V j := by gcongr
    have f6 : (a n : ℝ) * c ≤ c := by
      have : (a n : ℝ) ≤ 1 := by
        have : (0 : ℝ) ≤ θ ^ n := by positivity
        linarith
      nlinarith [c.coe_nonneg]
    have f7 : (V j : ℝ) = a n * V j + θ ^ n * V j := by rw [← add_mul, f4, one_mul]
    have goal : Y + (1 / 2 : ℝ≥0) * M.r j (v j) ≤ a n * V j + (ρ + κ₂ + c) := by
      rw [← NNReal.coe_le_coe]; push_cast
      have := κ₂.coe_nonneg
      nlinarith
    exact_mod_cast goal
  have hS : ∀ N : ℕ, ∑ k ∈ range N, M.cost (fun _ => v) i k
      ≤ ((2 * (a n * V i) : ℝ≥0) : ℝ≥0∞) + N * ((2 * (ρ + κ₂ + c) : ℝ≥0) : ℝ≥0∞) := by
    intro N
    have := M.upper (fun _ => v) (fun l => (a n * V l : ℝ≥0∞)) ((1 / 2 : ℝ≥0) : ℝ≥0∞)
      ((ρ + κ₂ + c : ℝ≥0) : ℝ≥0∞) (fun _ j => hd j) i N
    have h2 := le_add_self.trans this
    have hhalf : ((2 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_mul]; norm_num
    calc ∑ k ∈ range N, M.cost (fun _ => v) i k
        = ((2 : ℝ≥0) : ℝ≥0∞) * (((1 / 2 : ℝ≥0) : ℝ≥0∞) * ∑ k ∈ range N, M.cost (fun _ => v) i k) := by
          rw [← mul_assoc, hhalf, one_mul]
      _ ≤ ((2 : ℝ≥0) : ℝ≥0∞) * (a n * V i + N * ((ρ + κ₂ + c : ℝ≥0) : ℝ≥0∞)) := by gcongr
      _ = _ := by push_cast; ring
  exact (M.J_le _ i _ _ ENNReal.coe_ne_top hS).trans_lt ENNReal.coe_lt_top

end MDP
end RVI

namespace RVI

namespace MDP
variable {U : Type} (M : MDP U)

/-- Equation (1) of the source with real values, an arbitrary initial function `φ 0` and an
arbitrary normalizer `c n`: `c n = ρ` is the value iteration (1), `c n = φ n 0` is the relative
value iteration. -/
def RealVI (c : ℕ → ℝ) (φ : ℕ → ℕ → ℝ) : Prop :=
  ∀ n i, φ (n + 1) i = (⨅ u, ((M.r i u : ℝ) + ∑' j, (M.P i u j).toReal * φ n j)) - c n

/-- `v` is a selector from the minimizer of `r + P_u f`, with real-valued expectations. -/
def IsGreedy (f : ℕ → ℝ) (v : ℕ → U) : Prop :=
  ∀ i u, (M.r i (v i) : ℝ) + ∑' j, (M.P i (v i) j).toReal * f j
    ≤ M.r i u + ∑' j, (M.P i u j).toReal * f j

lemma growth (s : ℕ → ℕ → U) (f : ℕ → ℝ≥0∞)
    (H : ∀ k j, f j + 1 ≤ EE (M.P j (s k j)) f) (i k : ℕ) :
    (k : ℝ≥0∞) ≤ EE (M.law s i k) f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [EE_law_succ]
    calc ((k + 1 : ℕ) : ℝ≥0∞) = k + 1 := by push_cast; ring
      _ ≤ EE (M.law s i k) f + 1 := by gcongr
      _ = EE (M.law s i k) (fun j => f j + 1) := by rw [EE_add, EE_const]
      _ ≤ _ := EE_mono _ (H k)

end MDP

/-! ### The example -/

/-- Slowly growing increments. -/
structure Slow (w : ℕ → ℝ) : Prop where
  zero : w 0 = 1
  mono : ∀ i, w i ≤ w (i + 1)
  ratio : ∀ i, w (i + 1) ≤ 5 / 4 * w i
  lin : ∀ i : ℕ, ((i : ℝ) + 4) / 4 ≤ w i
  slow : ∀ δ > 0, ∃ I, ∀ i ≥ I, w (i + 1) - w i ≤ δ * w i

/-- `x (i - 1)`, with value `0` at the boundary. -/
def prev (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => x i

/-- partial sums -/
def S (x : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, x j

/-- running cost; `true` is the cheap action that drifts up, `false` the costly one that drifts down -/
noncomputable def rr (w : ℕ → ℝ) (i : ℕ) : Bool → ℝ
  | true => 1 + prev w i / 8
  | false => 1 + prev w i / 2 - w i / 4

def step (i : ℕ) (u : Bool) : Fin 4 → ℕ := ![i + 1, i, i - 1, if u then i + 1 else i - 1]

/-- uniform law on four outcomes -/
noncomputable def unif4 : PMF (Fin 4) := PMF.ofFintype (fun _ => 4⁻¹) (by
  rw [Fin.sum_univ_four, ← two_mul, add_assoc]; rw [← two_mul, ← two_mul, ← mul_assoc]
  norm_num
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

noncomputable def ex (w : ℕ → ℝ) : MDP Bool where
  P i u := unif4.map (step i u)
  r i u := (rr w i u).toNNReal

noncomputable def Er (f : ℕ → ℝ) (i : ℕ) (u : Bool) : ℝ :=
  (f (i + 1) + f i + f (i - 1) + f (if u then i + 1 else i - 1)) / 4

lemma unif4_apply (k : Fin 4) : unif4 k = 4⁻¹ := rfl

lemma EE_ex (w : ℕ → ℝ) (i : ℕ) (u : Bool) (F : ℕ → ℝ≥0∞) :
    EE ((ex w).P i u) F = (F (i + 1) + F i + F (i - 1) + F (if u then i + 1 else i - 1)) / 4 := by
  show EE (unif4.bind fun k => PMF.pure (step i u k)) F = _
  rw [tsum_bind, tsum_fintype, Fin.sum_univ_four]
  simp only [EE_pure, unif4_apply, step]
  simp [ENNReal.div_eq_inv_mul, mul_add]

lemma EE_ofReal (w f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (i : ℕ) (u : Bool) :
    EE ((ex w).P i u) (fun j => ENNReal.ofReal (f j)) = ENNReal.ofReal (Er f i u) := by
  rw [EE_ex, Er, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_add, ENNReal.ofReal_add,
    ENNReal.ofReal_add]
  · norm_num
  all_goals first | exact hf _ | (have := hf (i + 1); have := hf i; have := hf (i - 1); linarith)

lemma tsum_ex (w f : ℕ → ℝ) (i : ℕ) (u : Bool) :
    ∑' j, ((ex w).P i u j).toReal * f j = Er f i u := by
  have key : ∀ j, ((ex w).P i u j).toReal * f j
      = ∑ k : Fin 4, if j = step i u k then f (step i u k) / 4 else 0 := by
    intro j
    show ((PMF.map (step i u) unif4) j).toReal * f j = _
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (by
      intro k _; split_ifs <;> simp [unif4_apply]), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · simp [← hk, unif4_apply]; ring
    · simp
  simp_rw [key]
  rw [Summable.tsum_finsetSum fun k _ => (hasSum_ite_eq (step i u k) _).summable]
  simp only [tsum_ite_eq]
  rw [Fin.sum_univ_four, Er]
  simp only [step]
  simp
  ring

lemma Er_S (x : ℕ → ℝ) (i : ℕ) :
    Er (S x) i true = S x i + x i / 2 - prev x i / 4 ∧
    Er (S x) i false = S x i + x i / 4 - prev x i / 2 := by
  have h1 : S x (i + 1) = S x i + x i := sum_range_succ _ _
  have h2 : S x (i - 1) = S x i - prev x i := by
    cases i with
    | zero => simp [prev]
    | succ i => simp [prev, S, sum_range_succ]
  constructor <;> simp [Er, h1, h2] <;> ring

lemma iInf_bool (f : Bool → ℝ≥0∞) : ⨅ b, f b = min (f true) (f false) :=
  le_antisymm (le_min (iInf_le _ _) (iInf_le _ _))
    (le_iInf (Bool.forall_bool.2 ⟨min_le_right _ _, min_le_left _ _⟩))

section
variable {w : ℕ → ℝ} (hw : Slow w)
include hw

lemma Slow.one_le (i : ℕ) : 1 ≤ w i := by
  have := hw.lin i
  have : (0 : ℝ) ≤ i := by positivity
  linarith

lemma Slow.prev_nonneg (i : ℕ) : 0 ≤ prev w i := by
  cases i with
  | zero => simp [prev]
  | succ i => have := hw.one_le i; simp only [prev]; linarith

lemma Slow.le_rr (i : ℕ) (u : Bool) : prev w i / 8 ≤ rr w i u := by
  cases u with
  | true => simp only [rr]; linarith
  | false =>
    cases i with
    | zero => simp only [rr, prev, hw.zero]; norm_num
    | succ i =>
      have h1 := hw.ratio i
      have h2 := hw.one_le i
      simp only [rr, prev]; linarith

lemma Slow.rr_nonneg (i : ℕ) (u : Bool) : 0 ≤ rr w i u := by
  have h1 := hw.le_rr i u
  have h2 := hw.prev_nonneg i
  linarith

lemma Slow.lin_rr (i : ℕ) (u : Bool) : (i : ℝ) / 32 ≤ rr w i u := by
  refine le_trans ?_ (hw.le_rr i u)
  cases i with
  | zero => simp [prev]
  | succ i =>
    have := hw.lin i
    simp only [prev]; push_cast; linarith

lemma coe_r (i : ℕ) (u : Bool) : (((ex w).r i u : ℝ≥0) : ℝ) = rr w i u :=
  Real.coe_toNNReal _ (hw.rr_nonneg i u)

omit hw in
lemma coe_r' (i : ℕ) (u : Bool) : (((ex w).r i u : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (rr w i u) := rfl

omit hw in
lemma S_nonneg {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ℕ) : 0 ≤ S x i := by
  exact sum_nonneg fun j _ => hx j

/-! #### standing assumptions -/

omit hw in
lemma mem_P (i : ℕ) (u : Bool) (k : Fin 4) : (ex w).P i u (step i u k) ≠ 0 := by
  rw [← PMF.mem_support_iff]
  show _ ∈ (PMF.map (step i u) unif4).support
  rw [PMF.mem_support_map_iff]
  exact ⟨k, by rw [PMF.mem_support_iff, unif4_apply]; simp, rfl⟩

omit hw in
lemma law_step {s : ℕ → ℕ → Bool} {i k j j' : ℕ} (h1 : (ex w).law s i k j ≠ 0)
    (h2 : (ex w).P j (s k j) j' ≠ 0) : (ex w).law s i (k + 1) j' ≠ 0 := by
  rw [← PMF.mem_support_iff] at *
  show _ ∈ (PMF.bind _ _).support
  rw [PMF.mem_support_bind_iff]
  exact ⟨j, h1, h2⟩

lemma standing : (ex w).Standing where
  contP i j := continuous_of_discreteTopology
  contR i := continuous_of_discreteTopology
  irreducible v i j := by
    have up : ∀ m, (ex w).law (fun _ => v) i m (i + m) ≠ 0 := by
      intro m
      induction m with
      | zero => simp [MDP.law]
      | succ m ih => exact law_step ih (mem_P (i + m) (v (i + m)) 0)
    have dn : ∀ m, (ex w).law (fun _ => v) i m (i - m) ≠ 0 := by
      intro m
      induction m with
      | zero => simp [MDP.law]
      | succ m ih => exact law_step ih (mem_P (i - m) (v (i - m)) 2)
    rcases le_total i j with hij | hij
    · exact ⟨j - i, by simpa [Nat.add_sub_cancel' hij] using up (j - i)⟩
    · exact ⟨i - j, by simpa [Nat.sub_sub_self hij] using dn (i - j)⟩
  aperiodic v i := by
    refine ⟨0, fun k _ => ?_⟩
    clear * -
    induction k with
    | zero => simp [MDP.law]
    | succ k ih => exact law_step ih (mem_P i (v i) 1)
  normLike B := by
    obtain ⟨m, hm⟩ := exists_nat_ge (32 * (B : ℝ))
    refine ⟨m, fun i hi u => ?_⟩
    rw [← NNReal.coe_le_coe, coe_r hw]
    have h1 := hw.lin_rr i u
    have h2 : (m : ℝ) ≤ i := by exact_mod_cast hi
    linarith

/-! #### Bellman equation and optimal cost -/

lemma Vnn (i : ℕ) : 0 ≤ S w i :=
  S_nonneg (fun j => by have := hw.one_le j; linarith) i

lemma sum_ex (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (i : ℕ) (u : Bool) :
    (((ex w).r i u : ℝ≥0) : ℝ≥0∞) + EE ((ex w).P i u) (fun j => ENNReal.ofReal (f j))
      = ENNReal.ofReal (rr w i u + Er f i u) := by
  rw [coe_r', EE_ofReal w f hf, ENNReal.ofReal_add (hw.rr_nonneg i u)]
  unfold Er
  have := hf (i + 1); have := hf i; have := hf (i - 1); have := hf (if u then i + 1 else i - 1)
  positivity

omit hw in
lemma bell_false (i : ℕ) : rr w i false + Er (S w) i false = 1 + S w i := by
  rw [(Er_S w i).2]; simp only [rr]; ring

lemma bell_true (i : ℕ) : 1 + S w i < rr w i true + Er (S w) i true := by
  rw [(Er_S w i).1]; simp only [rr]
  cases i with
  | zero => simp only [prev, hw.zero]; norm_num
  | succ i =>
    have h1 := hw.mono i
    have h2 := hw.one_le i
    simp only [prev]; linarith

lemma bellman : (ex w).Bellman 1 (fun i => (S w i).toNNReal) := by
  intro i
  rw [iInf_bool]
  have e := fun u => sum_ex hw (S w) (Vnn hw) i u
  have e1 := e true
  have e2 := e false
  simp only [ENNReal.ofReal] at e1 e2
  rw [e1, e2, bell_false, min_eq_right]
  · rw [Real.toNNReal_add (by norm_num) (Vnn hw i)]
    simp
  · exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (bell_true hw i).le)

lemma bellman_unique (V : ℕ → ℝ≥0) (hV : (ex w).Bellman 1 V) (i : ℕ) :
    V i = (S w i).toNNReal + V 0 := by
  have hmin : ∀ i, min (rr w i true + Er (fun j => (V j : ℝ)) i true)
      (rr w i false + Er (fun j => (V j : ℝ)) i false) = 1 + V i := by
    intro i
    have e := hV i
    rw [iInf_bool] at e
    have e0 := fun u => sum_ex hw (fun j => (V j : ℝ)) (fun j => (V j).coe_nonneg) i u
    simp only [ENNReal.ofReal_coe_nnreal] at e0
    rw [e0, e0, ← (ENNReal.ofReal_mono).map_min] at e
    have hR : (0 : ℝ) ≤ 1 + V i := by positivity
    have e3 : ((1 : ℝ≥0) : ℝ≥0∞) + V i = ENNReal.ofReal (1 + V i) := by
      rw [ENNReal.ofReal_add (by norm_num) (V i).coe_nonneg]; simp
    rw [e3] at e
    have pos : ∀ u, 0 ≤ rr w i u + Er (fun j => (V j : ℝ)) i u := by
      intro u
      have := hw.rr_nonneg i u
      unfold Er
      positivity
    exact (ENNReal.ofReal_eq_ofReal_iff (le_min (pos _) (pos _)) hR).1 e
  -- increments agree
  have hinc : ∀ i, (V (i + 1) : ℝ) = V i + w i ∧ (V (i - 1) : ℝ) = V i - prev w i := by
    intro i
    induction i with
    | zero =>
      refine ⟨?_, by simp [prev]⟩
      have e := hmin 0
      simp only [Er, rr, prev, hw.zero] at e
      norm_num at e
      rcases min_choice (1 + ((V 1 : ℝ) + V 0 + V 0 + V 1) / 4)
        (1 - 1 / 4 + ((V 1 : ℝ) + V 0 + V 0 + V 0) / 4) with h | h
      all_goals
        have l1 := min_le_left (1 + ((V 1 : ℝ) + V 0 + V 0 + V 1) / 4)
          (1 - 1 / 4 + ((V 1 : ℝ) + V 0 + V 0 + V 0) / 4)
        have l2 := min_le_right (1 + ((V 1 : ℝ) + V 0 + V 0 + V 1) / 4)
          (1 - 1 / 4 + ((V 1 : ℝ) + V 0 + V 0 + V 0) / 4)
        have e' : min (1 + ((V 1 : ℝ) + V 0 + V 0 + V 1) / 4)
          (1 - 1 / 4 + ((V 1 : ℝ) + V 0 + V 0 + V 0) / 4) = 1 + V 0 := by
          have := hmin 0
          simpa [Er, rr, prev, hw.zero] using this
        rw [zero_add, hw.zero]
        linarith
    | succ i ih =>
      have hd : (V (i + 1 - 1) : ℝ) = V (i + 1) - prev w (i + 1) := by
        simp only [prev, Nat.add_sub_cancel]; linarith [ih.1]
      refine ⟨?_, hd⟩
      have e := hmin (i + 1)
      simp only [Er, rr, hd] at e
      simp only [prev, ite_true, Bool.false_eq_true, ite_false, hd] at e
      have o := hw.one_le i
      have m := hw.mono i
      rcases min_choice (1 + w i / 8 + ((V (i + 1 + 1) : ℝ) + V (i + 1) + (V (i + 1) - w i)
          + V (i + 1 + 1)) / 4)
        (1 + w i / 2 - w (i + 1) / 4 + ((V (i + 1 + 1) : ℝ) + V (i + 1) + (V (i + 1) - w i)
          + (V (i + 1) - w i)) / 4) with h | h
      all_goals
        have l1 := min_le_left (1 + w i / 8 + ((V (i + 1 + 1) : ℝ) + V (i + 1)
          + (V (i + 1) - w i) + V (i + 1 + 1)) / 4)
          (1 + w i / 2 - w (i + 1) / 4 + ((V (i + 1 + 1) : ℝ) + V (i + 1) + (V (i + 1) - w i)
          + (V (i + 1) - w i)) / 4)
        have l2 := min_le_right (1 + w i / 8 + ((V (i + 1 + 1) : ℝ) + V (i + 1)
          + (V (i + 1) - w i) + V (i + 1 + 1)) / 4)
          (1 + w i / 2 - w (i + 1) / 4 + ((V (i + 1 + 1) : ℝ) + V (i + 1) + (V (i + 1) - w i)
          + (V (i + 1) - w i)) / 4)
        linarith
  have hR : ∀ i, (V i : ℝ) = S w i + V 0 := by
    intro i
    induction i with
    | zero => simp [S]
    | succ i ih => rw [(hinc i).1, ih, S, S, sum_range_succ]; ring
  rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal _ (Vnn hw i), hR i]

lemma J_false_le (i : ℕ) : (ex w).J (fun _ _ => false) i ≤ 1 := by
  refine (ex w).J_le _ i (ENNReal.ofReal (S w i)) 1 ENNReal.ofReal_ne_top fun N => ?_
  have := (ex w).upper (fun _ _ => false) (fun j => ENNReal.ofReal (S w j)) 1 1 (fun k j => by
    rw [one_mul, add_comm, sum_ex hw _ (Vnn hw), bell_false,
      ENNReal.ofReal_add (by norm_num) (Vnn hw j), ENNReal.ofReal_one, add_comm]) i N
  rw [one_mul] at this
  exact le_add_self.trans (by simpa using this)

/-- Truncated increments used as a bounded test function. -/
noncomputable def tr (w : ℕ → ℝ) (η : ℝ) (i : ℕ) : ℝ := max (w i - η * 2 ^ i) 0

lemma w_le_pow (i : ℕ) : w i ≤ (5 / 4) ^ i := by
  induction i with
  | zero => simp [hw.zero]
  | succ i ih => have := hw.ratio i; rw [pow_succ]; linarith

lemma tr_bdd {η : ℝ} (hη : 0 < η) : ∃ B, ∀ i, S (tr w η) i ≤ B := by
  have hlim : Tendsto (fun i : ℕ => ((8 : ℝ) / 5) ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨I, hI⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop (1 / η))
  have hz : ∀ i ≥ I, tr w η i = 0 := by
    intro i hi
    refine max_eq_right ?_
    have h1 := hI i hi
    have h2 := w_le_pow hw i
    have h3 : (5 / 4 : ℝ) ^ i ≤ η * 2 ^ i := by
      have : (2 : ℝ) ^ i = (8 / 5) ^ i * (5 / 4) ^ i := by rw [← mul_pow]; norm_num
      rw [this, ← mul_assoc]
      have h4 : 1 ≤ η * (8 / 5) ^ i := by
        rw [div_le_iff₀ hη] at h1; linarith
      have : (0 : ℝ) ≤ (5 / 4) ^ i := by positivity
      nlinarith
    linarith
  refine ⟨S (tr w η) I, fun i => ?_⟩
  rcases le_total i I with h | h
  · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun j _ _ => le_max_right _ _
  · unfold S
    rw [← sum_range_add_sum_Ico _ h, sum_eq_zero (s := Ico I i) (fun j hj => hz j (mem_Ico.1 hj).1),
      add_zero]

lemma tr_drift {η : ℝ} (hη : 0 < η) (i : ℕ) (u : Bool) :
    S (tr w η) i + 1 ≤ Er (S (tr w η)) i u + rr w i u + η / 4 := by
  cases u with
  | false =>
    rw [(Er_S _ i).2]; simp only [rr]
    cases i with
    | zero =>
      simp only [prev, hw.zero, tr, pow_zero]
      have := le_max_left (1 - η * 1) 0
      linarith
    | succ i =>
      simp only [prev, tr]
      have h1 := hw.ratio i
      have h2 := hw.one_le i
      have h3 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
      rw [h3]
      have h4 : 0 ≤ η * 2 ^ i := by positivity
      have h5 := le_max_left (w (i + 1) - η * (2 * 2 ^ i)) 0
      have h6 := le_max_right (w (i + 1) - η * (2 * 2 ^ i)) 0
      rcases max_choice (w i - η * 2 ^ i) 0 with h | h <;> rw [h] <;> nlinarith
  | true =>
    rw [(Er_S _ i).1]; simp only [rr]
    cases i with
    | zero =>
      have h0 : 0 ≤ tr w η 0 := le_max_right _ _
      simp only [prev]
      linarith
    | succ i =>
      simp only [prev, tr]
      have h1 := hw.mono i
      have h2 := hw.one_le i
      have h3 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
      rw [h3]
      have h4 : 0 ≤ η * 2 ^ i := by positivity
      have h5 := le_max_left (w (i + 1) - η * (2 * 2 ^ i)) 0
      have h6 := le_max_right (w (i + 1) - η * (2 * 2 ^ i)) 0
      rcases max_choice (w i - η * 2 ^ i) 0 with h | h <;> rw [h] <;> nlinarith

lemma one_le_J (s : ℕ → ℕ → Bool) (i : ℕ) : 1 ≤ (ex w).J s i := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hη : (0 : ℝ) < 4 * ε := by positivity
  obtain ⟨B, hB⟩ := tr_bdd hw hη
  have hnn : ∀ j, 0 ≤ S (tr w (4 * ε)) j := S_nonneg fun j => le_max_right _ _
  have hlow := (ex w).lower s (fun j => ENNReal.ofReal (S (tr w (4 * ε)) j)) 1 ε (fun k j => by
    have hd := tr_drift hw hη j (s k j)
    rw [add_comm (EE _ _), sum_ex hw _ hnn]
    have e1 : ENNReal.ofReal (S (tr w (4 * ε)) j) + 1 = ENNReal.ofReal (S (tr w (4 * ε)) j + 1) := by
      rw [ENNReal.ofReal_add (hnn j) (by norm_num), ENNReal.ofReal_one]
    have hp : 0 ≤ rr w j (s k j) + Er (S (tr w (4 * ε))) j (s k j) := by
      have := hw.rr_nonneg j (s k j)
      unfold Er
      have := hnn (j + 1); have := hnn j; have := hnn (j - 1)
      have := hnn (if s k j then j + 1 else j - 1)
      positivity
    have e2 : ENNReal.ofReal (rr w j (s k j) + Er (S (tr w (4 * ε))) j (s k j)) + (ε : ℝ≥0∞)
        = ENNReal.ofReal (rr w j (s k j) + Er (S (tr w (4 * ε))) j (s k j) + ε) := by
      rw [ENNReal.ofReal_add hp ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [e1, e2]
    exact ENNReal.ofReal_le_ofReal (by linarith)) i
  have := (ex w).le_J s i B.toNNReal 1 ε fun N => by
    refine (le_add_self.trans (hlow N)).trans ?_
    gcongr
    refine (EE_mono _ fun j => ENNReal.ofReal_le_ofReal (hB j)).trans ?_
    rw [EE_const]; rfl
  simpa using this

lemma optimalCost : (ex w).IsOptimalCost 1 := fun i =>
  le_antisymm ((iInf_le _ fun _ _ => false).trans (by simpa using J_false_le hw i))
    (le_iInf fun s => by simpa using one_le_J hw s i)

/-! #### instability -/

noncomputable def ge (I i : ℕ) : ℝ := 4 * (2 ^ (min i I + 1) - 1)

lemma unstable (v : ℕ → Bool) (hv : ∃ I, ∀ i ≥ I, v i = true) (i : ℕ) :
    (ex w).J (fun _ => v) i = ⊤ := by
  obtain ⟨I, hI⟩ := hv
  have pw : ∀ m : ℕ, (1 : ℝ) ≤ 2 ^ m := fun m => one_le_pow₀ (by norm_num)
  have gnn : ∀ j, 0 ≤ ge I j := fun j => by have := pw (min j I + 1); unfold ge; linarith
  have Snn : ∀ j, 0 ≤ S (ge I) j := S_nonneg gnn
  have hd : ∀ j, S (ge I) j + 1 ≤ Er (S (ge I)) j (v j) := by
    intro j
    cases hvj : v j with
    | false =>
      have hj : j < I := by
        by_contra hcon
        rw [hI j (not_lt.1 hcon)] at hvj; exact absurd hvj (by simp)
      rw [(Er_S _ j).2]
      cases j with
      | zero => simp only [prev, ge, Nat.zero_min]; norm_num
      | succ j =>
        simp only [prev, ge, min_eq_left hj.le, min_eq_left (Nat.le_of_succ_le hj.le)]
        rw [pow_succ 2 (j + 1)]; linarith
    | true =>
      rw [(Er_S _ j).1]
      cases j with
      | zero => simp only [prev, ge, Nat.zero_min]; norm_num
      | succ j =>
        simp only [prev, ge]
        have h1 : (2 : ℝ) ^ (min j I + 1) ≤ 2 ^ (min (j + 1) I + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (2 : ℝ) ^ (min j I + 1) = 2 * 2 ^ (min j I) := by rw [pow_succ]; ring
        have h3 := pw (min j I)
        linarith
  have hle : ∀ j u, S (ge I) j ≤ 32 * (4 * 2 ^ (I + 1)) * rr w j u := by
    intro j u
    have h1 : S (ge I) j ≤ j * (4 * 2 ^ (I + 1)) := by
      unfold S
      refine (sum_le_card_nsmul _ _ (4 * 2 ^ (I + 1)) fun l _ => ?_).trans (by simp)
      have : (2 : ℝ) ^ (min l I + 1) ≤ 2 ^ (I + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      unfold ge; linarith
    have h2 := hw.lin_rr j u
    have h3 : (0 : ℝ) < 4 * 2 ^ (I + 1) := by positivity
    nlinarith
  refine (ex w).J_top _ i (Real.toNNReal (32 * (4 * 2 ^ (I + 1)))) fun k => ?_
  refine ((ex w).growth (fun _ => v) (fun j => ENNReal.ofReal (S (ge I) j)) (fun _ j => ?_) i k).trans ?_
  · rw [EE_ofReal w _ Snn, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Snn j) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (hd j)
  · rw [MDP.cost, ← EE_const_mul]
    refine EE_mono _ fun j => ?_
    rw [coe_r']
    show _ ≤ ENNReal.ofReal _ * _
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hle j (v j))

/-- `f` has increments `o(w)`. -/
def Flat (w f : ℕ → ℝ) : Prop := ∀ δ > 0, ∃ I, ∀ i ≥ I, |f (i + 1) - f i| ≤ δ * w i

lemma select {f : ℕ → ℝ} (hf : Flat w f) :
    ∃ I, ∀ i ≥ I, rr w i true + Er f i true < rr w i false + Er f i false := by
  obtain ⟨I, hI⟩ := hf (1 / 16) (by norm_num)
  refine ⟨I + 1, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h1 := abs_le.1 (hI j (by omega))
  have h2 := abs_le.1 (hI (j + 1) (by omega))
  have h3 := hw.ratio j
  have h4 := hw.one_le j
  simp only [rr, prev, Er, Nat.add_sub_cancel, ite_true, Bool.false_eq_true, ite_false]
  linarith [h1.2, h2.2]

lemma flat_min {f g : ℕ → ℝ} (hf : Flat w f) (c : ℝ)
    (hg : ∀ i, g i = min (rr w i true + Er f i true) (rr w i false + Er f i false) - c) :
    Flat w g := by
  intro δ hδ
  obtain ⟨I, hI⟩ := hf (δ / 8) (by positivity)
  obtain ⟨I', hI'⟩ := hw.slow (δ / 8) (by positivity)
  refine ⟨max I I' + 1, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have a1 := abs_le.1 (hI j (by omega))
  have a2 := abs_le.1 (hI (j + 1) (by omega))
  have a3 := abs_le.1 (hI (j + 1 + 1) (by omega))
  have b1 := hI' j (by omega)
  have b2 := hI' (j + 1) (by omega)
  have m1 := hw.mono j
  have m2 := hw.mono (j + 1)
  have r2 := hw.ratio (j + 1)
  have o := hw.one_le j
  have t1 : |(rr w (j + 1 + 1) true + Er f (j + 1 + 1) true)
      - (rr w (j + 1) true + Er f (j + 1) true)| ≤ δ * w (j + 1) := by
    simp only [rr, prev, Er, Nat.add_sub_cancel, ite_true]
    rw [abs_le]
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have t2 : |(rr w (j + 1 + 1) false + Er f (j + 1 + 1) false)
      - (rr w (j + 1) false + Er f (j + 1) false)| ≤ δ * w (j + 1) := by
    simp only [rr, prev, Er, Nat.add_sub_cancel, Bool.false_eq_true, ite_false]
    rw [abs_le]
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  rw [hg, hg, sub_sub_sub_cancel_right]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le t1 t2)

/-- real form of the stage costs -/
noncomputable def H (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, i => min (rr w i true + Er (H w n) i true) (rr w i false + Er (H w n) i false)

lemma H_nonneg (n i : ℕ) : 0 ≤ H w n i := by
  induction n generalizing i with
  | zero => simp [H]
  | succ n ih =>
    have : ∀ u, 0 ≤ rr w i u + Er (H w n) i u := by
      intro u
      have := hw.rr_nonneg i u
      unfold Er
      have := ih (i + 1); have := ih i; have := ih (i - 1); have := ih (if u then i + 1 else i - 1)
      positivity
    exact le_min (this _) (this _)

lemma h_eq (n i : ℕ) : (ex w).h n i = ENNReal.ofReal (H w n i) := by
  induction n generalizing i with
  | zero => simp [MDP.h, H]
  | succ n ih =>
    have e : (ex w).h n = fun j => ENNReal.ofReal (H w n j) := funext ih
    rw [MDP.h, e, iInf_bool, sum_ex hw _ (H_nonneg hw n), sum_ex hw _ (H_nonneg hw n), H,
      (ENNReal.ofReal_mono).map_min]

lemma flat_H (n : ℕ) : Flat w (H w n) := by
  induction n with
  | zero =>
    intro δ hδ
    refine ⟨0, fun i _ => ?_⟩
    have := hw.one_le i
    simp only [H, sub_self, abs_zero]; positivity
  | succ n ih => exact flat_min hw ih 0 fun i => by simp [H]

/-- Every rolling-horizon control of the example has infinite average cost. -/
theorem rollingHorizon_unstable (n : ℕ) (v : ℕ → Bool) (hv : (ex w).IsRollingHorizon n v)
    (i : ℕ) : (ex w).J (fun _ => v) i = ⊤ := by
  refine unstable hw v ?_ i
  obtain ⟨I, hI⟩ := select hw (flat_H hw n)
  refine ⟨I, fun j hj => ?_⟩
  by_contra hcon
  have hf : v j = false := by simpa using hcon
  have h1 := hv j true
  have e : (ex w).h n = fun j => ENNReal.ofReal (H w n j) := funext (h_eq hw n)
  rw [hf, e, sum_ex hw _ (H_nonneg hw n), sum_ex hw _ (H_nonneg hw n)] at h1
  have h2 := hI j hj
  have hp : 0 ≤ rr w j true + Er (H w n) j true := by
    have := hw.rr_nonneg j true
    unfold Er
    have := H_nonneg hw n (j + 1); have := H_nonneg hw n j; have := H_nonneg hw n (j - 1)
    have := H_nonneg hw n (if true then j + 1 else j - 1)
    positivity
  exact absurd ((ENNReal.ofReal_le_ofReal_iff hp).1 h1) (not_le.2 h2)

/-- The same for the iteration written in real numbers with any normalizer. -/
theorem greedy_unstable (c : ℕ → ℝ) (φ : ℕ → ℕ → ℝ) (hφ : (ex w).RealVI c φ)
    (hK : ∃ K, ∀ i, |φ 0 (i + 1) - φ 0 i| ≤ K) (n : ℕ) (v : ℕ → Bool)
    (hv : (ex w).IsGreedy (φ n) v) (i : ℕ) : (ex w).J (fun _ => v) i = ⊤ := by
  have hflat : ∀ n, Flat w (φ n) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨K, hK⟩ := hK
      intro δ hδ
      obtain ⟨m, hm⟩ := exists_nat_ge (4 * K / δ)
      refine ⟨m, fun i hi => (hK i).trans ?_⟩
      have h1 := hw.lin i
      have h2 : (m : ℝ) ≤ i := by exact_mod_cast hi
      rw [div_le_iff₀ hδ] at hm
      nlinarith
    | succ n ih =>
      refine flat_min hw ih (c n) fun i => ?_
      rw [hφ n i]
      simp only [tsum_ex, coe_r hw]
      congr 1
      refine le_antisymm (le_min (ciInf_le (Set.finite_range _).bddBelow _)
        (ciInf_le (Set.finite_range _).bddBelow _)) (le_ciInf (Bool.forall_bool.2
          ⟨min_le_right _ _, min_le_left _ _⟩))
  refine unstable hw v ?_ i
  obtain ⟨I, hI⟩ := select hw (hflat n)
  refine ⟨I, fun j hj => ?_⟩
  by_contra hcon
  have hf : v j = false := by simpa using hcon
  have h1 := hv j true
  rw [hf] at h1
  simp only [tsum_ex, coe_r hw] at h1
  exact absurd h1 (not_le.2 (hI j hj))

omit hw in
/-- Geometric Foster--Lyapunov drift to the single state `0` under the optimal control. -/
lemma geometric (i : ℕ) : EE ((ex w).P i false) (fun j => (((3 / 2 : ℝ≥0) ^ j : ℝ≥0) : ℝ≥0∞))
    ≤ (((23 / 24 : ℝ≥0) * (3 / 2) ^ i + if i = 0 then 1 else 0 : ℝ≥0) : ℝ≥0∞) := by
  have e : ∀ j : ℕ, (((3 / 2 : ℝ≥0) ^ j : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((3 / 2 : ℝ) ^ j) := by
    intro j
    rw [ENNReal.ofReal, Real.toNNReal_pow (by norm_num)]
    have : Real.toNNReal (3 / 2) = 3 / 2 := by
      rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by norm_num)]; norm_num
    rw [this]
  simp only [e]
  rw [EE_ofReal w _ (fun j => by positivity), ENNReal.ofReal, ENNReal.coe_le_coe,
    Real.toNNReal_le_iff_le_coe]
  cases i with
  | zero => simp [Er]; norm_num
  | succ i =>
    simp [Er, pow_succ]
    have : (0 : ℝ) < (3 / 2) ^ i := by positivity
    nlinarith

end
end RVI

namespace RVI

/-! ### Choosing the weights for a given sublinear `ψ` -/

noncomputable def sup10 (ψ : ℝ≥0 → ℝ≥0) (k : ℕ) : ℝ :=
  ⨆ x : {x : ℝ≥0 // (k : ℝ≥0) ≤ x}, min (10 * ((ψ x / x : ℝ≥0) : ℝ)) 1

noncomputable def eps (ψ : ℝ≥0 → ℝ≥0) (k : ℕ) : ℝ := max (1 / ((k : ℝ) + 4)) (min (1 / 4) (sup10 ψ k))

noncomputable def wt (ψ : ℝ≥0 → ℝ≥0) : ℕ → ℝ
  | 0 => 1
  | k + 1 => wt ψ k * (1 + eps ψ k)

section
variable (ψ : ℝ≥0 → ℝ≥0)

lemma sup10_bdd (k : ℕ) : BddAbove (Set.range fun x : {x : ℝ≥0 // (k : ℝ≥0) ≤ x} =>
    min (10 * ((ψ x / x : ℝ≥0) : ℝ)) 1) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact min_le_right _ _⟩

instance (k : ℕ) : Nonempty {x : ℝ≥0 // (k : ℝ≥0) ≤ x} := ⟨⟨k, le_rfl⟩⟩

lemma sup10_anti (k : ℕ) : sup10 ψ (k + 1) ≤ sup10 ψ k :=
  ciSup_le fun x => le_ciSup (sup10_bdd ψ k) ⟨x.1, le_trans (by push_cast; exact le_self_add) x.2⟩

lemma sup10_lim (hψ : Tendsto (fun x : ℝ≥0 => ψ x / x) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ I, ∀ k ≥ I, sup10 ψ k ≤ δ := by
  have h1 : ∀ᶠ x : ℝ≥0 in atTop, ψ x / x ≤ Real.toNNReal (δ / 10) :=
    hψ.eventually (ge_mem_nhds (by simpa using hδ))
  obtain ⟨X, hX⟩ := eventually_atTop.1 h1
  obtain ⟨I, hI⟩ := exists_nat_ge X
  refine ⟨I, fun k hk => ciSup_le fun x => (min_le_left _ _).trans ?_⟩
  have hx : X ≤ x.1 := hI.trans (le_trans (by exact_mod_cast hk) x.2)
  have := hX x.1 hx
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)] at this
  linarith

lemma eps_anti (k : ℕ) : eps ψ (k + 1) ≤ eps ψ k := by
  unfold eps
  refine max_le_max ?_ (min_le_min le_rfl (sup10_anti ψ k))
  apply one_div_le_one_div_of_le (by positivity)
  push_cast; linarith

lemma eps_pos (k : ℕ) : 0 < eps ψ k := lt_of_lt_of_le (by positivity) (le_max_left _ _)

lemma eps_le (k : ℕ) : eps ψ k ≤ 1 / 4 := by
  refine max_le ?_ (min_le_left _ _)
  apply one_div_le_one_div_of_le (by norm_num)
  have : (0 : ℝ) ≤ k := by positivity
  linarith

lemma wt_pos (k : ℕ) : 0 < wt ψ k := by
  induction k with
  | zero => simp [wt]
  | succ k ih => have := eps_pos ψ k; rw [wt]; positivity

lemma slow_wt (hψ : Tendsto (fun x : ℝ≥0 => ψ x / x) atTop (𝓝 0)) : Slow (wt ψ) where
  zero := rfl
  mono i := by have := eps_pos ψ i; have := wt_pos ψ i; rw [wt]; nlinarith
  ratio i := by have := eps_le ψ i; have := wt_pos ψ i; rw [wt]; nlinarith
  lin i := by
    induction i with
    | zero => simp [wt]
    | succ i ih =>
      have h1 : 1 / ((i : ℝ) + 4) ≤ eps ψ i := le_max_left _ _
      have h2 : (0 : ℝ) < (i : ℝ) + 4 := by positivity
      have h3 : ((i : ℝ) + 4) / 4 * (1 + 1 / ((i : ℝ) + 4)) = ((i + 1 : ℕ) + 4) / 4 := by
        push_cast; field_simp; ring
      rw [wt, ← h3]
      have := (wt_pos ψ i).le
      gcongr
  slow δ hδ := by
    obtain ⟨I, hI⟩ := sup10_lim ψ hψ hδ
    obtain ⟨m, hm⟩ := exists_nat_ge (1 / δ)
    refine ⟨max I m, fun i hi => ?_⟩
    have h1 : eps ψ i ≤ δ := by
      refine max_le ?_ ((min_le_right _ _).trans (hI i (by omega)))
      rw [div_le_iff₀ hδ] at hm
      have h2 : (m : ℝ) ≤ i := by exact_mod_cast (by omega : m ≤ i)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have := wt_pos ψ i
    rw [wt]; nlinarith

lemma eps_S (i : ℕ) : eps ψ i * S (wt ψ) (i + 1) ≤ (1 + eps ψ i) * wt ψ i := by
  induction i with
  | zero => have := eps_pos ψ 0; simp [S, wt]
  | succ i ih =>
    have e : S (wt ψ) (i + 1 + 1) = S (wt ψ) (i + 1) + wt ψ (i + 1) := sum_range_succ _ _
    have hS : 0 ≤ S (wt ψ) (i + 1) := S_nonneg (fun j => (wt_pos ψ j).le) _
    have h1 := eps_anti ψ i
    rw [e]
    have e2 : wt ψ (i + 1) = wt ψ i * (1 + eps ψ i) := rfl
    nlinarith

lemma psi_bound (hψ : Tendsto (fun x : ℝ≥0 => ψ x / x) atTop (𝓝 0)) :
    ∃ κ : ℝ≥0, ∀ i u, ψ ((S (wt ψ) i).toNNReal) ≤ (ex (wt ψ)).r i u + κ := by
  have hw := slow_wt ψ hψ
  obtain ⟨I, hI⟩ := sup10_lim ψ hψ (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨∑ j ∈ range (I + 1), ψ ((S (wt ψ) j).toNNReal), fun i u => ?_⟩
  rcases Nat.lt_or_ge i (I + 1) with hi | hi
  · exact le_add_of_nonneg_of_le zero_le
      (single_le_sum (f := fun j => ψ ((S (wt ψ) j).toNNReal)) (fun _ _ => zero_le)
        (mem_range.2 hi))
  refine le_add_of_le_of_nonneg ?_ zero_le
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  set x := (S (wt ψ) (j + 1)).toNNReal with hx
  have hSnn : 0 ≤ S (wt ψ) (j + 1) := Vnn hw _
  have hxc : (x : ℝ) = S (wt ψ) (j + 1) := Real.coe_toNNReal _ hSnn
  have hjS : ((j : ℝ) + 1) ≤ S (wt ψ) (j + 1) := by
    have : ∑ l ∈ range (j + 1), (1 : ℝ) ≤ S (wt ψ) (j + 1) :=
      sum_le_sum fun l _ => hw.one_le l
    simpa using this
  have hjx : (j : ℝ≥0) ≤ x := by
    rw [← NNReal.coe_le_coe, hxc]; push_cast; linarith
  have h1 : min (10 * ((ψ x / x : ℝ≥0) : ℝ)) 1 ≤ sup10 ψ j :=
    le_ciSup (sup10_bdd ψ j) ⟨x, hjx⟩
  have h2 := hI j (by omega)
  have h3 : 10 * ((ψ x / x : ℝ≥0) : ℝ) ≤ eps ψ j := by
    rcases min_choice (10 * ((ψ x / x : ℝ≥0) : ℝ)) 1 with h | h
    · rw [h] at h1
      exact le_max_of_le_right (le_min (h1.trans h2) h1)
    · rw [h] at h1; linarith
  have hxpos : (0 : ℝ) < x := by
    rw [hxc]
    have : (0 : ℝ) ≤ j := by positivity
    linarith
  push_cast at h3
  rw [← mul_div_assoc, div_le_iff₀ hxpos, hxc] at h3
  have h4 := eps_S ψ j
  have h5 := eps_le ψ j
  have h6 := wt_pos ψ j
  have h7 := hw.le_rr (j + 1) u
  rw [← NNReal.coe_le_coe, coe_r hw]
  simp only [prev] at h7
  nlinarith

/-! ### Main theorems -/

/-- **Sharpness of (2).** For every sublinear `ψ` there is a process (two actions, `false` optimal)
satisfying all standing assumptions with `ρ = 1`, whose Bellman solution `V` is unique up to
constants, with `min_u r ≥ ψ(V) - κ`, whose strictly optimal control `false` attains `ρ` and has a
geometric drift `P L ≤ (23/24) L + 1_{0}` with `L i = (3/2)^i`, and such that for every `n` every
rolling-horizon control has infinite average cost from every state. The last item is the same for
the real-valued (relative) value iteration with any normalizer and any Lipschitz initial
function. -/
theorem sharpness (hψ : Tendsto (fun x : ℝ≥0 => ψ x / x) atTop (𝓝 0)) :
    ∃ (M : MDP Bool) (V : ℕ → ℝ≥0) (κ : ℝ≥0),
      M.Standing ∧ M.IsOptimalCost 1 ∧ M.Bellman 1 V ∧
      (∀ V', M.Bellman 1 V' → ∀ i, V' i = V i + V' 0) ∧
      (∀ i u, ψ (V i) ≤ M.r i u + κ) ∧
      (∀ i, (M.r i false : ℝ≥0∞) + EE (M.P i false) (fun j => V j)
          < M.r i true + EE (M.P i true) fun j => V j) ∧
      (∀ i, M.J (fun _ _ => false) i = 1) ∧
      (∀ i, EE (M.P i false) (fun j => (((3 / 2 : ℝ≥0) ^ j : ℝ≥0) : ℝ≥0∞))
          ≤ (((23 / 24 : ℝ≥0) * (3 / 2) ^ i + if i = 0 then 1 else 0 : ℝ≥0) : ℝ≥0∞)) ∧
      (∀ n v, M.IsRollingHorizon n v → ∀ i, M.J (fun _ => v) i = ⊤) ∧
      (∀ c φ, M.RealVI c φ → (∃ K, ∀ i, |φ 0 (i + 1) - φ 0 i| ≤ K) →
        ∀ n v, M.IsGreedy (φ n) v → ∀ i, M.J (fun _ => v) i = ⊤) := by
  have hw := slow_wt ψ hψ
  obtain ⟨κ, hκ⟩ := psi_bound ψ hψ
  refine ⟨ex (wt ψ), fun i => (S (wt ψ) i).toNNReal, κ, standing hw, optimalCost hw, bellman hw,
    bellman_unique hw, hκ, fun i => ?_, fun i => le_antisymm (J_false_le hw i) (one_le_J hw _ i),
    geometric, rollingHorizon_unstable hw, greedy_unstable hw⟩
  have e := fun u => sum_ex hw (S (wt ψ)) (Vnn hw) i u
  have e1 := e true
  have e2 := e false
  simp only [ENNReal.ofReal] at e1 e2
  rw [e1, e2, bell_false]
  refine ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_toNNReal_iff ?_).2 (bell_true hw i))
  have := bell_true hw i
  have := Vnn hw i
  linarith

/-- "The comparison `min_u r(i,u) ≥ ψ(V(i)) - κ` forces the rolling-horizon control to be
stabilizing after finitely many steps." -/
def Suffices : Prop :=
  ∀ (U : Type) [TopologicalSpace U] [CompactSpace U] [TopologicalSpace.MetrizableSpace U]
    [Nonempty U] (M : MDP U) (ρ : ℝ≥0) (V : ℕ → ℝ≥0) (κ : ℝ≥0),
    M.Standing → M.IsOptimalCost ρ → M.Bellman ρ V → (∀ i u, ψ (V i) ≤ M.r i u + κ) →
    ∃ n₀, ∀ n ≥ n₀, ∀ v, M.IsRollingHorizon n v → ∀ i, M.J (fun _ => v) i < ⊤

variable {ψ}

/-- Linear comparison suffices: hypothesis (2) of the source. -/
theorem suffices_of_linear {κ₁ κ₂ : ℝ≥0} (hκ : 0 < κ₁) (h : ∀ x, κ₁ * x ≤ ψ x + κ₂) :
    Suffices ψ := by
  intro U _ _ _ _ M ρ V κ _ _ hB hr
  refine M.stabilizing_of_linear (κ₂ := κ + κ₂) hB hκ fun i u => (h (V i)).trans ?_
  rw [← add_assoc]
  exact add_le_add (hr i u) le_rfl

/-- No sublinear comparison suffices. -/
theorem not_suffices (hψ : Tendsto (fun x : ℝ≥0 => ψ x / x) atTop (𝓝 0)) : ¬ Suffices ψ := by
  intro hs
  obtain ⟨M, V, κ, hst, hρ, hB, -, hκ, -, -, -, hbad, -⟩ := sharpness ψ hψ
  obtain ⟨n₀, hn₀⟩ := hs Bool M 1 V κ hst hρ hB hκ
  have hsel : ∀ i, ∃ u, ∀ u', (M.r i u : ℝ≥0∞) + EE (M.P i u) (M.h n₀)
      ≤ M.r i u' + EE (M.P i u') (M.h n₀) := fun i => Finite.exists_min _
  choose v hv using hsel
  exact (hn₀ n₀ le_rfl v hv 0).ne (hbad n₀ v hv 0)

/-- Exact threshold: if `ψ x / x → ℓ ∈ [0,∞]`, the comparison condition suffices iff `ℓ > 0`. -/
theorem dichotomy {ℓ : ℝ≥0∞} (hψ : Tendsto (fun x : ℝ≥0 => ((ψ x / x : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 ℓ)) :
    Suffices ψ ↔ 0 < ℓ := by
  constructor
  · intro hs
    by_contra h0
    have h0 : ℓ = 0 := by simpa using h0
    rw [h0, ← ENNReal.coe_zero, ENNReal.tendsto_coe] at hψ
    exact not_suffices hψ hs
  · intro hℓ
    obtain ⟨c, hc0, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hℓ
    obtain ⟨X, hX⟩ := eventually_atTop.1 (hψ.eventually (lt_mem_nhds hc))
    refine suffices_of_linear (κ₁ := c) (κ₂ := c * X) (by exact_mod_cast hc0) fun x => ?_
    rcases le_total X x with h | h
    · refine le_add_of_le_of_nonneg ?_ zero_le
      have h1 : c ≤ ψ x / x := by exact_mod_cast (hX x h).le
      calc c * x ≤ ψ x / x * x := by gcongr
        _ ≤ ψ x := by
          rcases eq_or_ne x 0 with rfl | hx
          · simp
          · rw [div_mul_cancel₀ _ hx]
    · exact le_add_of_nonneg_of_le zero_le (by gcongr)

/-- Among power comparisons `min_u r ≥ V ^ β - κ` the threshold exponent is exactly `1`. -/
theorem power_threshold (β : ℝ) : Suffices (fun x => x ^ β) ↔ 1 ≤ β := by
  constructor
  · intro hs
    by_contra hβ
    have hβ : 0 < 1 - β := by linarith [not_le.1 hβ]
    refine not_suffices ?_ hs
    have h1 : Tendsto (fun x : ℝ≥0 => (x ^ (1 - β))⁻¹) atTop (𝓝 0) :=
      (NNReal.tendsto_rpow_atTop hβ).inv_tendsto_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [NNReal.rpow_sub hx.ne', NNReal.rpow_one, inv_div]
  · intro hβ
    refine suffices_of_linear (κ₁ := 1) (κ₂ := 1) one_pos fun x => ?_
    rw [one_mul]
    rcases le_total x 1 with h | h
    · exact h.trans le_add_self
    · refine le_add_of_le_of_nonneg ?_ zero_le
      calc x = x ^ (1 : ℝ) := (NNReal.rpow_one x).symm
        _ ≤ x ^ β := NNReal.rpow_le_rpow_of_exponent_le h hβ

end
end RVI

namespace RVI

/-! ### Non-vacuity of the positive half

One action; from `i` the chain resets to `0` with probability `3/4` and moves to `i + 1` with
probability `1/4`; the running cost is `i`. Then `ρ = 1/3`, `V i = (4/3) i`, and `r = (3/4) V`. -/

def stepR (i : ℕ) : Fin 4 → ℕ := ![0, 0, 0, i + 1]

noncomputable def reset : MDP Unit where
  P i _ := unif4.map (stepR i)
  r i _ := i

lemma EE_reset (i : ℕ) (F : ℕ → ℝ≥0∞) :
    EE (reset.P i ()) F = (F 0 + F 0 + F 0 + F (i + 1)) / 4 := by
  show EE (unif4.bind fun k => PMF.pure (stepR i k)) F = _
  rw [tsum_bind, tsum_fintype, Fin.sum_univ_four]
  simp only [EE_pure, unif4_apply, stepR]
  simp [ENNReal.div_eq_inv_mul, mul_add]

noncomputable def VR (i : ℕ) : ℝ≥0 := 4 / 3 * i

lemma EE_VR (i : ℕ) : EE (reset.P i ()) (fun j => VR j) = ((VR i / 4 + 1 / 3 : ℝ≥0) : ℝ≥0∞) := by
  rw [EE_reset]
  have : (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) := by norm_num
  rw [this, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add,
    ← ENNReal.coe_div (by norm_num), ENNReal.coe_inj, ← NNReal.coe_inj]
  unfold VR; push_cast; ring

lemma mem_reset (i : ℕ) (k : Fin 4) : reset.P i () (stepR i k) ≠ 0 := by
  rw [← PMF.mem_support_iff]
  show _ ∈ (PMF.map (stepR i) unif4).support
  rw [PMF.mem_support_map_iff]
  exact ⟨k, by rw [PMF.mem_support_iff, unif4_apply]; simp, rfl⟩

lemma law_reset {s : ℕ → ℕ → Unit} {i k j j' : ℕ} (h1 : reset.law s i k j ≠ 0)
    (h2 : reset.P j (s k j) j' ≠ 0) : reset.law s i (k + 1) j' ≠ 0 := by
  rw [← PMF.mem_support_iff] at *
  show _ ∈ (PMF.bind _ _).support
  rw [PMF.mem_support_bind_iff]
  exact ⟨j, h1, h2⟩

lemma reach_reset (v : ℕ → Unit) (i a m : ℕ) : reset.law (fun _ => v) i (1 + a + m) m ≠ 0 := by
  have h0 : reset.law (fun _ => v) i 0 i ≠ 0 := by simp [MDP.law]
  induction m with
  | zero =>
    induction a with
    | zero => exact law_reset h0 (mem_reset i 0)
    | succ a ih => exact law_reset ih (mem_reset 0 0)
  | succ m ih => exact law_reset ih (mem_reset m 3)

lemma reset_cost : reset.IsOptimalCost (1 / 3) := by
  intro i
  have drift : ∀ j, EE (reset.P j ()) (fun l => VR l) + reset.r j ()
      = VR j + ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
    intro j
    rw [EE_VR]
    show ((VR j / 4 + 1 / 3 : ℝ≥0) : ℝ≥0∞) + ((j : ℝ≥0) : ℝ≥0∞) = _
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
    unfold VR; push_cast; ring
  have hJ : ∀ s, reset.J s i = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
    intro s
    refine le_antisymm (reset.J_le s i (VR i) _ ENNReal.coe_ne_top fun N => ?_) ?_
    · have := reset.upper s (fun l => VR l) 1 ((1 / 3 : ℝ≥0) : ℝ≥0∞)
        (fun k j => by rw [one_mul]; exact (drift j).le) i N
      rw [one_mul] at this
      exact le_add_self.trans this
    · have hb : ∀ N, EE (reset.law s i N) (fun l => VR l) ≤ ((VR i + 1 : ℝ≥0) : ℝ≥0∞) := by
        intro N
        induction N with
        | zero => rw [MDP.law, EE_pure]; exact_mod_cast le_self_add
        | succ N ih =>
          rw [MDP.EE_law_succ]
          have e : (fun j => EE (reset.P j (s N j)) (fun l => VR l))
              = fun j => ((1 / 4 : ℝ≥0) : ℝ≥0∞) * VR j + ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
            funext j
            refine (EE_VR j).trans ?_
            rw [← ENNReal.coe_mul, ← ENNReal.coe_add]
            congr 2; rw [← NNReal.coe_inj]; push_cast; ring
          rw [e, EE_add, EE_const, EE_const_mul]
          calc ((1 / 4 : ℝ≥0) : ℝ≥0∞) * EE (reset.law s i N) (fun j => VR j) + ((1 / 3 : ℝ≥0) : ℝ≥0∞)
              ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) * ((VR i + 1 : ℝ≥0) : ℝ≥0∞) + ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
                gcongr
            _ ≤ ((VR i + 1 : ℝ≥0) : ℝ≥0∞) := by
                rw [← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
                push_cast
                have := (VR i).coe_nonneg
                linarith
      have := reset.le_J s i (VR i + 1) (1 / 3) 0 fun N => by
        have h1 := reset.lower s (fun l => VR l) ((1 / 3 : ℝ≥0) : ℝ≥0∞) 0
          (fun k j => by rw [add_zero]; exact (drift j).ge) i N
        refine (le_add_self.trans h1).trans ?_
        gcongr
        · exact hb N
        · simp
      simpa using this
  simp only [hJ, ciInf_const]

/-- All hypotheses of the positive half hold for `reset`, so it is not vacuous. -/
theorem positive_half_nonvacuous :
    reset.Standing ∧ reset.IsOptimalCost (1 / 3) ∧ reset.Bellman (1 / 3) VR ∧
      ∀ i u, 3 / 4 * VR i ≤ reset.r i u + 0 := by
  refine ⟨⟨fun i j => continuous_of_discreteTopology, fun i => continuous_of_discreteTopology,
    fun v i j => ⟨_, reach_reset v i 0 j⟩, fun v i => ⟨i + 1, fun k hk => ?_⟩, fun B => ?_⟩,
    reset_cost, fun i => ?_, fun i u => ?_⟩
  · have := reach_reset v i (k - i - 1) i
    rwa [show 1 + (k - i - 1) + i = k by omega] at this
  · obtain ⟨m, hm⟩ := exists_nat_ge B
    refine ⟨m, fun i hi u => hm.trans ?_⟩
    show (m : ℝ≥0) ≤ (i : ℝ≥0)
    exact_mod_cast hi
  · rw [ciInf_unique]
    show ((i : ℝ≥0) : ℝ≥0∞) + EE (reset.P i ()) (fun j => VR j) = _
    rw [EE_VR, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
    unfold VR; push_cast; ring
  · rw [add_zero]
    show 3 / 4 * VR i ≤ (i : ℝ≥0)
    rw [← NNReal.coe_le_coe]; unfold VR; push_cast; linarith

end RVI
