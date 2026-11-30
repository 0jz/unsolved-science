import Std

/-!
# FORM-20812 Anti-Loophole & Causal Non-Identification Witnesses

Core-only Lean 4.36.0 machine-checked proofs accompanying the FORM-20812
specification audit (`unbowedgod-spec-audit-cost-policy-endogeneity.json`).

These theorems formalize why naive scoring of closed-loop predictor-corrector
and AI-assisted software cost estimation metrics fails even when pre-decision
temporal ordering is respected, and why the controls discussed in Srinivasa
Gopal's ISBSG ITConf26 presentation (*Software Cost Estimation: Open Problems
and Research Opportunities*, 25 slides) must be enforced as explicit protocol
requirements rather than left to an unspecified `tier1_formal` /
`exact_numeric_verifier` entry:

1. Performative target-chasing (`targetChasingGivesZeroError`,
   `targetChasingHidesAnyError`, `targetChasingHidesTrueError`).
2. Non-identification of finite-world total rework and total-cost effects from
   four-field factual logs — even when augmented with a shared strictly ordered
   `(forecastAt < decisionAt < outcomeAt)` schedule and identical observed
   contrasts (`observedLogsDoNotIdentifyReworkChange`,
   `observedLogsDoNotIdentifyCostChange`, `timedLogsDoNotIdentifyChanges`,
   `exactObservedContrasts`).
3. Concrete forecast-accuracy vs realized-cost ranking reversal pair
   (`forecastVsCostRankingReversal`).
4. Constructive existence of LOC-inflation defect-density reversals
   (`existsLocDensityReversal`, `defectDensityReversal`).
5. Phase-shifting and serial active-effort vs elapsed-time reversal
   (`effortRankReversal`).
6. Observational pooling / Simpson's paradox across capability/complexity
   strata (`adoptionMixReversesComparison`).
7. Selected WBS, PERT and analogy arithmetic (Slides 7-8, 10) including exact
   nearest-unit rounding checks (`selectedWbsPertAnalogyArithmetic`,
   `illustrativeRounding`); fractional-exponent Basic COCOMO sits outside this
   exact integer fragment.
-/

namespace CostPolicyWitnesses

-- ============================================================================
-- 1. Performative Target-Chasing (Forecast Writes Its Own Label)
-- ============================================================================

/-- Recorded effort when a manager stops at `forecast` if `forecast < fullCost`
    (omitting unfinished scope) and pads effort to `forecast` if `forecast > fullCost`. -/
def recordedEffort (fullCost forecast : Nat) : Nat :=
  min fullCost forecast + (forecast - fullCost)

def absoluteError (forecast outcome : Nat) : Nat :=
  (Int.ofNat forecast - Int.ofNat outcome).natAbs

theorem recordedEffort_eq_forecast (fullCost forecast : Nat) :
    recordedEffort fullCost forecast = forecast := by
  by_cases fits : fullCost ≤ forecast
  · rw [recordedEffort, Nat.min_eq_left fits]
    omega
  · have stops : forecast ≤ fullCost := by omega
    rw [recordedEffort, Nat.min_eq_right stops]
    omega

theorem targetChasingGivesZeroError (fullCost forecast : Nat) :
    absoluteError forecast (recordedEffort fullCost forecast) = 0 := by
  rw [recordedEffort_eq_forecast]
  simp [absoluteError]

theorem targetChasingHidesAnyError (fullCost gap : Nat) :
    ∃ f, absoluteError f (recordedEffort fullCost f) = 0 ∧
      absoluteError f fullCost = gap := by
  refine ⟨fullCost + gap, targetChasingGivesZeroError _ _, ?_⟩
  change ((↑(fullCost + gap) : Int) - (fullCost : Int)).natAbs = gap
  rw [Int.natCast_add, Int.add_comm (fullCost : Int) (gap : Int), Int.add_sub_cancel]
  rfl

theorem targetChasingHidesTrueError :
    absoluteError 6 (recordedEffort 10 6) = 0 ∧
    absoluteError 14 (recordedEffort 10 14) = 0 ∧
    absoluteError 6 10 = 4 ∧
    absoluteError 14 10 = 4 := by
  refine ⟨targetChasingGivesZeroError 10 6, targetChasingGivesZeroError 10 14, ?_, ?_⟩
  · decide
  · decide

-- ============================================================================
-- 2. Closed-Loop Observational Non-Identification Under Ordered Schedules
-- ============================================================================

structure Project where
  forecast : Nat
  acted : Bool
  withoutAction : Nat
  withAction : Nat

structure Observation where
  forecast : Nat
  acted : Bool
  realizedRework : Nat
  realizedCost : Nat
  deriving DecidableEq

/-- Potential total cost in a single declared effort-unit scale under binary
    action `a`: fixed base 10, intervention cost 2 when `a = true`, plus
    potential rework under `a`. -/
def Project.costUnder (p : Project) (a : Bool) : Nat :=
  let rework := if a then p.withAction else p.withoutAction
  let actionCost := if a then 2 else 0
  10 + actionCost + rework

def Project.observe (p : Project) : Observation :=
  let rework := if p.acted then p.withAction else p.withoutAction
  ⟨p.forecast, p.acted, rework, p.costUnder p.acted⟩

def observedLog (world : List Project) : List Observation :=
  world.map Project.observe

def totalForecastError (world : List Project) : Nat :=
  ((observedLog world).map fun o => absoluteError o.forecast o.realizedCost).sum

def totalReworkChange (world : List Project) : Int :=
  (world.map fun p => Int.ofNat p.withAction - Int.ofNat p.withoutAction).sum

def totalCostChange (world : List Project) : Int :=
  (world.map fun p => Int.ofNat (p.costUnder true) - Int.ofNat (p.costUnder false)).sum

def signedForecastErrors (log : List Observation) : List Int :=
  log.map (fun o => Int.ofNat o.forecast - Int.ofNat o.realizedCost)

def naiveDifference (metric : Observation → Nat) (control treated : Observation) : Int :=
  Int.ofNat (metric treated) - Int.ofNat (metric control)

/-- Two-project world where intervention reduces rework by 5 on each project
    (total rework change = -10, total cost change = -6). -/
def helpful : List Project :=
  [⟨26, false, 20, 15⟩, ⟨26, true, 15, 10⟩]

/-- Two-project world where intervention increases rework by 5 on each project
    (total rework change = +10, total cost change = +14). -/
def harmful : List Project :=
  [⟨26, false, 20, 25⟩, ⟨26, true, 5, 10⟩]

theorem sameObservedLog : observedLog helpful = observedLog harmful := by
  rfl

theorem exactWitnessValues :
    totalForecastError helpful = 8 ∧
    totalForecastError harmful = 8 ∧
    totalReworkChange helpful = -10 ∧
    totalReworkChange harmful = 10 ∧
    totalCostChange helpful = -6 ∧
    totalCostChange harmful = 14 := by
  decide

theorem exactObservedContrasts :
    ∃ control treated : Observation,
      control.acted = false ∧ treated.acted = true ∧
      observedLog helpful = [control, treated] ∧ observedLog harmful = [control, treated] ∧
      signedForecastErrors [control, treated] = [-4, 4] ∧
      naiveDifference Observation.realizedRework control treated = -10 ∧
      naiveDifference Observation.realizedCost control treated = -8 := by
  refine ⟨⟨26, false, 20, 30⟩, ⟨26, true, 10, 22⟩, ?_⟩
  decide

theorem observedLogsDoNotIdentifyReworkChange :
    ¬ ∃ estimate : List Observation → Int,
      ∀ world : List Project, estimate (observedLog world) = totalReworkChange world := by
  rintro ⟨estimate, correct⟩
  have equal : totalReworkChange helpful = totalReworkChange harmful :=
    (correct helpful).symm.trans ((congrArg estimate sameObservedLog).trans (correct harmful))
  obtain ⟨_, _, helpfulChange, harmfulChange, _, _⟩ := exactWitnessValues
  rw [helpfulChange, harmfulChange] at equal
  omega

theorem observedLogsDoNotIdentifyCostChange :
    ¬ ∃ estimate : List Observation → Int,
      ∀ world : List Project, estimate (observedLog world) = totalCostChange world := by
  rintro ⟨estimate, correct⟩
  have equal : totalCostChange helpful = totalCostChange harmful :=
    (correct helpful).symm.trans ((congrArg estimate sameObservedLog).trans (correct harmful))
  obtain ⟨_, _, _, _, helpfulCost, harmfulCost⟩ := exactWitnessValues
  rw [helpfulCost, harmfulCost] at equal
  omega

/-- Shared strictly ordered schedule: forecast precedes decision, which precedes outcome. -/
structure Schedule where
  forecastAt : Nat
  decisionAt : Nat
  outcomeAt : Nat
  beforeDecision : forecastAt < decisionAt
  beforeOutcome : decisionAt < outcomeAt

def exampleSchedule : Schedule := ⟨0, 1, 2, by decide, by decide⟩

def timedLog (s : Schedule) (world : List Project) :
    List (Nat × Nat × Nat × Observation) :=
  (observedLog world).map fun o => (s.forecastAt, s.decisionAt, s.outcomeAt, o)

theorem timedLogsDoNotIdentifyChanges (s : Schedule) :
    (¬ ∃ estimate : List (Nat × Nat × Nat × Observation) → Int,
      ∀ world, estimate (timedLog s world) = totalReworkChange world) ∧
    (¬ ∃ estimate : List (Nat × Nat × Nat × Observation) → Int,
      ∀ world, estimate (timedLog s world) = totalCostChange world) := by
  constructor
  · rintro ⟨estimate, correct⟩
    exact observedLogsDoNotIdentifyReworkChange
      ⟨fun log => estimate (log.map fun o => (s.forecastAt, s.decisionAt, s.outcomeAt, o)),
       correct⟩
  · rintro ⟨estimate, correct⟩
    exact observedLogsDoNotIdentifyCostChange
      ⟨fun log => estimate (log.map fun o => (s.forecastAt, s.decisionAt, s.outcomeAt, o)),
       correct⟩

-- ============================================================================
-- 3. Concrete Forecast-Accuracy vs Realized-Cost Ranking Reversal Pair
-- ============================================================================

/-- Concrete pair of fixed-scope intervention scenarios starting from usual-practice
    cost 100. Factual errors are scored against each arm's own realized cost
    (against the original policy, the trigger forecast 120 has error 20):
    - Passive exact forecast `f = 100` gives factual error 0 and cost 100.
    - Trigger forecast `f = 120` under a helpful correction (saves 30, costs 5)
      gives controlled cost 75 (< 100) and factual error 45 (> 0), reversing the ranking.
    - The same trigger forecast under a wasteful correction (saves 0, costs 15)
      gives controlled cost 115 (> 100) and factual error 5 (> 0). -/
theorem forecastVsCostRankingReversal :
    let passiveCost : Nat := 100
    let passiveForecast : Nat := 100
    let triggerForecast : Nat := 120
    let helpfulControlledCost : Nat := 100 - 30 + 5
    let wastefulControlledCost : Nat := 100 + 15
    absoluteError triggerForecast passiveCost = 20 ∧
    absoluteError passiveForecast passiveCost < absoluteError triggerForecast helpfulControlledCost ∧
    helpfulControlledCost < passiveCost ∧
    absoluteError passiveForecast passiveCost < absoluteError triggerForecast wastefulControlledCost ∧
    passiveCost < wastefulControlledCost := by
  decide

-- ============================================================================
-- 4. AI-Assisted Coding: LOC Inflation Reverses Defects/KLOC vs Defects/FP
-- ============================================================================

structure DefectSample where
  defects : Nat
  loc : Nat
  fp : Nat

/-- Constructive existence theorem: for any positive baseline defects `d0`,
    strictly larger defects `d1 > d0`, positive baseline LOC `l0`, and positive
    functional size `fp`, there exists a strictly larger positive LOC `l1 > l0`
    making Defects/LOC strictly lower (`d1/l1 < d0/l0`) while Defects/FP is
    strictly higher (`d0/fp < d1/fp`). -/
theorem existsLocDensityReversal (d0 d1 l0 fp : Nat)
    (hd0 : 0 < d0) (hdef : d0 < d1) (hloc : 0 < l0) (hfp : 0 < fp) :
    ∃ l1 : Nat, 0 < l1 ∧ l0 < l1 ∧
      d1 * l0 < d0 * l1 ∧ d0 * fp < d1 * fp := by
  let l1 := d1 * l0 + 1
  have base_le : l0 ≤ d1 * l0 := by
    simpa using Nat.mul_le_mul_right l0 (show 1 ≤ d1 by omega)
  have scaled_le : l1 ≤ d0 * l1 := by
    simpa using Nat.mul_le_mul_right l1 (show 1 ≤ d0 by omega)
  have strict_cross : d1 * l0 < l1 := Nat.lt_succ_self _
  have inflated : l0 < l1 := Nat.lt_of_le_of_lt base_le strict_cross
  exact ⟨l1, Nat.lt_trans hloc inflated, inflated,
    Nat.lt_of_lt_of_le strict_cross scaled_le, Nat.mul_lt_mul_of_pos_right hdef hfp⟩

def manualDefects : DefectSample := ⟨10, 1000, 100⟩
def aiDefects : DefectSample := ⟨15, 2000, 100⟩

theorem defectDensityReversal :
    manualDefects.loc > 0 ∧ aiDefects.loc > 0 ∧
    manualDefects.fp = aiDefects.fp ∧ manualDefects.fp > 0 ∧
    manualDefects.defects < aiDefects.defects ∧
    aiDefects.defects * manualDefects.loc < manualDefects.defects * aiDefects.loc ∧
    manualDefects.defects * aiDefects.fp < aiDefects.defects * manualDefects.fp := by
  decide

-- ============================================================================
-- 5. Phase-Shifting and Serial Active Effort vs Calendar Waiting Time Reversal
-- ============================================================================

structure Effort where
  coding : Nat
  review : Nat
  testing : Nat
  rework : Nat
  waiting : Nat

def Effort.active (phase : Effort) : Nat :=
  phase.coding + phase.review + phase.testing + phase.rework

/-- Serial single-worker elapsed time (`active + waiting`). In concurrent teams
    staff-hours and calendar elapsed time must be tracked separately. -/
def Effort.elapsedSerial (phase : Effort) : Nat :=
  phase.active + phase.waiting

def manualEffort : Effort := ⟨8, 1, 1, 1, 5⟩
def aiEffort : Effort := ⟨4, 3, 3, 3, 1⟩

theorem effortRankReversal :
    aiEffort.coding < manualEffort.coding ∧
    manualEffort.review < aiEffort.review ∧
    manualEffort.testing < aiEffort.testing ∧
    manualEffort.rework < aiEffort.rework ∧
    manualEffort.active < aiEffort.active ∧
    aiEffort.elapsedSerial < manualEffort.elapsedSerial := by
  decide

-- ============================================================================
-- 6. Observational Pooling (Simpson's Paradox Across Capability/Complexity Strata)
-- ============================================================================

structure StratumArm where
  tasks : Nat
  hoursPerTask : Nat

def StratumArm.hours (s : StratumArm) : Nat :=
  s.tasks * s.hoursPerTask

def manualEasy : StratumArm := ⟨1, 1⟩
def manualHard : StratumArm := ⟨9, 9⟩
def aiEasy : StratumArm := ⟨9, 2⟩
def aiHard : StratumArm := ⟨1, 10⟩

theorem adoptionMixReversesComparison :
    manualEasy.hoursPerTask < aiEasy.hoursPerTask ∧
    manualHard.hoursPerTask < aiHard.hoursPerTask ∧
    manualEasy.hoursPerTask + manualHard.hoursPerTask <
      aiEasy.hoursPerTask + aiHard.hoursPerTask ∧
    manualEasy.tasks + manualHard.tasks = 10 ∧
    aiEasy.tasks + aiHard.tasks = 10 ∧
    aiEasy.hours + aiHard.hours < manualEasy.hours + manualHard.hours := by
  decide

-- ============================================================================
-- 7. Selected WBS, PERT and Analogy Arithmetic (Slides 7-8, 10)
-- ============================================================================

def roundsNearest (numerator denominator rounded : Int) : Prop :=
  0 < denominator ∧
  (2 * rounded - 1) * denominator < 2 * numerator ∧
  2 * numerator < (2 * rounded + 1) * denominator

/-- Exact integer checks for selected WBS, PERT, phase-breakdown (p. 10) and
    ISBSG-analogy (p. 8) arithmetic. Basic COCOMO (`2.4 * 0.9^1.05 * 160`) uses
    a fractional exponent and is intentionally left outside this exact integer
    fragment. Exact arithmetic consistency does not reconcile transferring a
    COSMIC rate (ISBSG row 52982) onto an IFPUG-style count without conversion. -/
theorem selectedWbsPertAnalogyArithmetic :
    40 + 56 + 120 + 64 = 280 ∧
    52 + 64 + 158 + 86 = 360 ∧
    360 - 280 = 80 ∧
    80 * 7 = 2 * 280 ∧
    280 + 4 * 320 + 400 = 1960 ∧
    1960 = 2 * 980 ∧
    4 * 4 + 3 * 5 + 2 * 4 + 1 * 10 + 1 * 7 = 56 ∧
    56 * 95 = 266 * 20 ∧
    2752 * 211 = 1376 * 422 ∧
    266 * 1376 = 366016 ∧
    5 * 211 = 1055 := by
  decide

/-- Exact strict half-unit rounding checks for the displayed percentages and
    totals on Slides 7-8 under both the unrounded peer ratio (`1376/211`) and
    the displayed rounded ratio (`6.52 = 163/25`). -/
theorem illustrativeRounding :
    roundsNearest (1000 * 80) 280 286 ∧
    (280 + 4 * 320 + 400) * 3 = 980 * 6 ∧
    roundsNearest (10 * 1960) 6 3267 ∧
    roundsNearest 1960 6 327 ∧
    roundsNearest (100 * 2752) 422 652 ∧
    366016 * 27 = 9882432 ∧
    1055 * 25 = 26375 ∧
    roundsNearest 366016 1055 347 ∧
    roundsNearest 9882432 26375 375 ∧
    266 * 163 = 43358 ∧ 5 * 25 = 125 ∧
    43358 * 27 = 1170666 ∧ 125 * 25 = 3125 ∧
    roundsNearest 43358 125 347 ∧
    roundsNearest 1170666 3125 375 := by
  simp only [roundsNearest]
  decide

end CostPolicyWitnesses
