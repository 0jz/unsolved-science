import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rademacher counterexample to Shaikhet (2025), Hypothesis 1

The counterexample uses an infinite product of fair Boolean coins, realized as
real-valued innovations taking the values `1` and `-1`. The event of leaving a
fixed radius at some integer time has probability one for positive initial
values arbitrarily close to zero.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace PHYS20911.Section33

noncomputable section

private def half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def coin : Measure Bool := bernoulliMeasure true false half

private instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

/-- The probability space of a sequence of independent fair coins. -/
abbrev CoinPath := ℕ → Bool

noncomputable def law : Measure CoinPath := Measure.infinitePi (fun _ : ℕ => coin)

instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

private lemma evalLaw (n : ℕ) : HasLaw (fun ω : CoinPath => ω n) coin law := by
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ => coin) n
  exact ⟨h.measurable.aemeasurable, h.map_eq⟩

private lemma liftIndep (f : Bool → ℝ) :
    iIndepFun (fun (n : ℕ) (ω : CoinPath) => f (ω n)) law := by
  exact iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ => f)
    (fun _ => Measurable.of_discrete)

private lemma liftIdentDistrib (f : Bool → ℝ) (n : ℕ) :
    IdentDistrib (fun ω : CoinPath => f (ω n)) (fun ω : CoinPath => f (ω 0)) law law := by
  have hf : HasLaw f (coin.map f) coin := ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  exact (hf.fun_comp (evalLaw n)).identDistrib (hf.fun_comp (evalLaw 0))

private lemma integralCoinEval (f : Bool → ℝ) (n : ℕ) :
    ∫ ω : CoinPath, f (ω n) ∂law = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  calc
    _ = ∫ s, f s ∂coin :=
      (evalLaw n).integral_comp (Measurable.of_discrete : Measurable f).aestronglyMeasurable
    _ = _ := by
      unfold coin
      rw [integral_bernoulliMeasure]
      change (1 / 2 : ℝ) * f true + (1 - 1 / 2 : ℝ) * f false = _
      ring

private def sign : Bool → ℝ
  | true => 1
  | false => -1

def innovation (n : ℕ) (ω : CoinPath) : ℝ := sign (ω n)

noncomputable def solution (x : ℝ) : ℕ → CoinPath → ℝ
  | 0 => fun _ => x
  | n + 1 => fun ω => (2 + (3 / 2) * innovation n ω) * solution x n ω

def StableInProbability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℝ → ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| < δ → μ {ω | ∃ n, ε < |X x n ω|} < η

private def multiplier (s : Bool) : ℝ := 2 + (3 / 2) * sign s

private lemma multiplier_pos (s : Bool) : 0 < multiplier s := by
  cases s <;> norm_num [multiplier, sign]

private noncomputable def logMultiplier (s : Bool) : ℝ := Real.log (multiplier s)

private noncomputable def logStep (n : ℕ) (ω : CoinPath) : ℝ := logMultiplier (ω n)

private noncomputable def logMean : ℝ := ∫ ω, logStep 0 ω ∂law

private lemma logMean_pos : 0 < logMean := by
  unfold logMean logStep
  rw [integralCoinEval]
  have hlog : Real.log (7 / 2 : ℝ) + Real.log (1 / 2 : ℝ) = Real.log (7 / 4 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  change 0 < (1 / 2 : ℝ) * Real.log (2 + (3 / 2) * 1) +
    (1 / 2 : ℝ) * Real.log (2 + (3 / 2) * (-1))
  have h₁ : (2 : ℝ) + (3 / 2) * 1 = 7 / 2 := by norm_num
  have h₂ : (2 : ℝ) + (3 / 2) * (-1) = 1 / 2 := by norm_num
  rw [h₁, h₂]
  linarith [Real.log_pos (show (1 : ℝ) < 7 / 4 by norm_num)]

private lemma strongLawLog : ∀ᵐ ω ∂law,
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, logStep i ω) / n) atTop (𝓝 logMean) := by
  exact strong_law_ae_real logStep
    ((evalLaw 0).integrable_comp (integrable_bernoulliMeasure true false half logMultiplier))
    (fun _ _ hij => (liftIndep logMultiplier).indepFun hij) (liftIdentDistrib logMultiplier)

private lemma solution_pos {x : ℝ} (hx : 0 < x) (ω : CoinPath) (n : ℕ) :
    0 < solution x n ω := by
  induction n with
  | zero => exact hx
  | succ n ih => exact mul_pos (multiplier_pos (ω n)) ih

private lemma logSolution {x : ℝ} (hx : 0 < x) (ω : CoinPath) (n : ℕ) :
    Real.log (solution x n ω) = Real.log x + ∑ i ∈ Finset.range n, logStep i ω := by
  induction n with
  | zero => simp [solution]
  | succ n ih =>
      change Real.log (multiplier (ω n) * solution x n ω) =
        Real.log x + ∑ i ∈ Finset.range (n + 1), logStep i ω
      rw [Real.log_mul (multiplier_pos (ω n)).ne' (solution_pos hx ω n).ne',
        ih, Finset.sum_range_succ]
      change logStep n ω + (Real.log x + ∑ i ∈ Finset.range n, logStep i ω) = _
      abel

theorem escapesAlmostSurely {x : ℝ} (hx : 0 < x) :
    ∀ᵐ ω ∂law, ∃ n, 1 < |solution x n ω| := by
  filter_upwards [strongLawLog] with ω hω
  have hhalf : 0 < logMean / 2 := by linarith [logMean_pos]
  have havg : ∀ᶠ n : ℕ in atTop,
      logMean / 2 < (∑ i ∈ Finset.range n, logStep i ω) / n :=
    hω.eventually (lt_mem_nhds (show logMean / 2 < logMean by linarith [logMean_pos]))
  obtain ⟨N, hN⟩ := exists_nat_gt (-Real.log x / (logMean / 2))
  have hevent : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ N ≤ n ∧
      logMean / 2 < (∑ i ∈ Finset.range n, logStep i ω) / n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop N, havg] with n hn hNn hm
    exact ⟨hn, hNn, hm⟩
  obtain ⟨n, hn, hNn, hm⟩ := hevent.exists
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsum := (lt_div_iff₀ hnpos).mp hm
  have hstart := (div_lt_iff₀ hhalf).mp hN
  have horder := mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ n by exact_mod_cast hNn) hhalf.le
  have hpositive : 0 < Real.log (solution x n ω) := by
    rw [logSolution hx]
    linarith
  refine ⟨n, ?_⟩
  rw [abs_of_pos (solution_pos hx ω n)]
  by_contra! hle
  exact (not_lt_of_ge (Real.log_nonpos (solution_pos hx ω n).le hle)) hpositive

private lemma notStable : ¬ StableInProbability law solution := by
  intro hs
  obtain ⟨δ, hδ, hsmall⟩ := hs 1 (by norm_num) (1 / 2) (by norm_num)
  have hx : 0 < δ / 2 := by positivity
  have hlt : |δ / 2| < δ := by rw [abs_of_pos hx]; linarith
  let escape : Set CoinPath := {ω | ∃ n, 1 < |solution (δ / 2) n ω|}
  have hnull : law escapeᶜ = 0 := ae_iff.mp (escapesAlmostSurely hx)
  have hfull : 1 ≤ law escape := by
    calc
      1 = law (escape ∪ escapeᶜ) := by simp
      _ ≤ law escape + law escapeᶜ := measure_union_le _ _
      _ = law escape := by rw [hnull, add_zero]
  have hbad : law escape < 1 / 2 := hsmall (δ / 2) hlt
  have : (1 : ℝ≥0∞) < 1 / 2 := hfull.trans_lt hbad
  norm_num at this

/-- The sufficient inequality in Hypothesis 1 holds for an explicit iid centered, unit-variance
sequence, while the actual recurrence fails whole-path stability in probability. -/
theorem shaikhetHypothesis1Counterexample :
    0 < 2 * ((2 : ℝ) - 1) ∧ 2 * ((2 : ℝ) - 1) < (3 / 2 : ℝ)^2 ∧
    iIndepFun innovation law ∧
    (∀ n, Measurable (innovation n)) ∧
    (∀ n, IdentDistrib (innovation n) (innovation 0) law law) ∧
    (∀ n, (∫ ω, innovation n ω ∂law) = 0 ∧ (∫ ω, (innovation n ω)^2 ∂law) = 1) ∧
    (∀ x ω, solution x 0 ω = x) ∧
    (∀ x n ω, solution x (n + 1) ω = (2 + (3 / 2) * innovation n ω) * solution x n ω) ∧
    ¬ StableInProbability law solution := by
  refine ⟨by norm_num, by norm_num, liftIndep sign, ?_, liftIdentDistrib sign,
    ?_, fun _ _ => rfl, fun _ _ _ => rfl, notStable⟩
  · intro n
    exact (Measurable.of_discrete : Measurable sign).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ => coin) n).measurable
  · intro n
    constructor
    · change ∫ ω : CoinPath, sign (ω n) ∂law = 0
      rw [integralCoinEval]
      norm_num [sign]
    · change ∫ ω : CoinPath, (fun s => (sign s)^2) (ω n) ∂law = 1
      rw [integralCoinEval (fun s : Bool => (sign s)^2) n]
      norm_num [sign]

end

end PHYS20911.Section33
