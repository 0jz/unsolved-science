import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace FossQueue

noncomputable section

abbrev Circle := AddCircle (1 : ℝ)
abbrev State := Bool × Circle
abbrev Workload := ℝ × ℝ

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def angle : Circle := (Real.sqrt 2 : ℝ)
def rotate (x : Circle) := x + angle

theorem rotate_ergodic : Ergodic rotate (volume : Measure Circle) := by
  apply AddCircle.ergodic_add_right.mpr
  apply AddCircle.denseRange_zsmul_iff.mp
  exact AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two)

def phase (b : Bool) (x : Circle) : State := (b, x)

def μ : Measure State :=
  (2⁻¹ : ℝ≥0∞) • (volume.map (phase false) + volume.map (phase true))

theorem volume_circle_univ : (volume : Measure Circle) univ = 1 := by
  rw [AddCircle.measure_univ]
  norm_num

theorem measurable_phase (b : Bool) : Measurable (phase b) :=
  measurable_const.prodMk measurable_id

theorem μ_apply {S : Set State} (hS : MeasurableSet S) :
    μ S = (2⁻¹ : ℝ≥0∞) *
      (volume (phase false ⁻¹' S) + volume (phase true ⁻¹' S)) := by
  rw [μ, smul_apply, add_apply, Measure.map_apply (measurable_phase false) hS,
    Measure.map_apply (measurable_phase true) hS, smul_eq_mul]

instance : IsProbabilityMeasure μ where
  measure_univ := by
    rw [μ_apply MeasurableSet.univ]
    simp only [preimage_univ, volume_circle_univ]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel] <;> norm_num

def advance (s : State) : State :=
  if s.1 then phase false (rotate s.2) else phase true s.2

theorem measurable_advance : Measurable advance := by
  apply Measurable.ite _ ((measurable_phase false).comp
    (rotate_ergodic.measurable.comp measurable_snd)) ((measurable_phase true).comp measurable_snd)
  exact measurable_fst (measurableSet_singleton true)

@[simp] theorem advance_false (x : Circle) : advance (phase false x) = phase true x := rfl
@[simp] theorem advance_true (x : Circle) : advance (phase true x) = phase false (rotate x) := rfl

theorem advance_preserving : MeasurePreserving advance μ μ := by
  refine ⟨measurable_advance, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply measurable_advance hS, μ_apply (measurable_advance hS), μ_apply hS]
  change (2⁻¹ : ℝ≥0∞) * (volume (phase true ⁻¹' S) +
    volume (rotate ⁻¹' (phase false ⁻¹' S))) = _
  rw [rotate_ergodic.measure_preimage ((measurable_phase false) hS).nullMeasurableSet, add_comm]

theorem advance_ergodic : Ergodic advance μ := by
  refine Ergodic.of_preimage_eq advance_preserving fun S hS hinv => ?_
  have hFalse : phase false ⁻¹' S = phase true ⁻¹' S := by
    conv_lhs => rw [← hinv]
    rfl
  have hTrue : phase true ⁻¹' S = rotate ⁻¹' (phase false ⁻¹' S) := by
    conv_lhs => rw [← hinv]
    rfl
  have hz := rotate_ergodic.toPreErgodic.measure_self_or_compl_eq_zero
    (((measurable_phase false) hS).nullMeasurableSet)
    (Filter.Eventually.of_forall fun x => by rw [hTrue.symm, hFalse])
  rw [eventuallyEmptyOrUniv_iff']
  rcases hz with h | h
  · left
    have hm : μ S = 0 := by rw [μ_apply hS, ← hFalse, h]; simp
    simpa using hm
  · right
    have hm : μ Sᶜ = 0 := by
      rw [μ_apply hS.compl, preimage_compl, preimage_compl, ← hFalse, h]
      simp
    simpa using hm

/-- Half-open circle representative, shifted so all interarrival times are strictly positive. -/
def parameter (x : Circle) : ℝ :=
  (1 + ((AddCircle.measurableEquivIco (1 : ℝ) 0 x).1)) / 2

theorem parameter_bounds (x : Circle) : (1 : ℝ) / 2 ≤ parameter x ∧ parameter x < 1 := by
  have h := (AddCircle.measurableEquivIco (1 : ℝ) 0 x).2
  exact ⟨by unfold parameter; linarith [h.1], by unfold parameter; linarith [h.2]⟩

theorem measurable_parameter : Measurable parameter :=
  (measurable_const.add (measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)).div_const _

def service (s : State) : ℝ := parameter s.2 + if s.1 then 3 else 2
def interarrival (s : State) : ℝ := if s.1 then 3 else parameter s.2

theorem measurable_service : Measurable service := by
  apply (measurable_parameter.comp measurable_snd).add
  exact Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const measurable_const

theorem measurable_interarrival : Measurable interarrival :=
  Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_const
    (measurable_parameter.comp measurable_snd)

abbrev InputPath := ℕ → ℝ × ℝ

def inputPath (s : State) : InputPath := fun n =>
  let state := advance^[n] s
  (service state, interarrival state)

def shift (path : InputPath) : InputPath := fun n => path (n + 1)

/-- The observed sequence of pairs (service, interarrival) is stationary and ergodic. -/
theorem input_ergodic : Ergodic shift (μ.map inputPath) := by
  have hpath : Measurable inputPath :=
    measurable_pi_iff.mpr fun n => (measurable_service.prodMk measurable_interarrival).comp
      (measurable_advance.iterate n)
  have hshift : Measurable shift := measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)
  apply (show MeasurePreserving inputPath μ (μ.map inputPath) from ⟨hpath, rfl⟩)
    |>.ergodic_of_ergodic_semiconj advance_ergodic hshift
  intro s
  funext n
  simp only [inputPath, shift, iterate_succ_apply]

theorem positive_times (s : State) : 0 < service s ∧ 0 < interarrival s := by
  have h := (parameter_bounds s.2).1
  rcases s with ⟨b, x⟩
  cases b <;> constructor <;> simp [service, interarrival] <;> linarith

theorem times_bounded (s : State) : service s ≤ 4 ∧ interarrival s ≤ 3 := by
  have h := (parameter_bounds s.2).2
  rcases s with ⟨b, x⟩
  cases b <;> constructor <;> simp [service, interarrival] <;> linarith

theorem integrable_times {ν : Measure State} [IsFiniteMeasure ν] :
    Integrable service ν ∧ Integrable interarrival ν := by
  constructor
  · exact ⟨measurable_service.aestronglyMeasurable, .of_bounded (C := 4)
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (positive_times s).1.le]
        exact (times_bounded s).1)⟩
  · exact ⟨measurable_interarrival.aestronglyMeasurable, .of_bounded (C := 3)
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (positive_times s).2.le]
        exact (times_bounded s).2)⟩

/-- Mean load is strictly below two units of capacity per unit of interarrival time. -/
theorem strict_load :
    (∫ s, service s ∂μ) < 2 * (∫ s, interarrival s ∂μ) := by
  let net : State → ℝ := fun s => service s - 2 * interarrival s
  have hm : Measurable net := measurable_service.sub (measurable_const.mul measurable_interarrival)
  have hν (b : Bool) : Integrable net ((volume : Measure Circle).map (phase b)) :=
    integrable_times.1.sub (integrable_times.2.const_mul 2)
  have hp (b : Bool) : Integrable (fun x => net (phase b x)) (volume : Measure Circle) :=
    (hν b).comp_measurable (measurable_phase b)
  have hsum : ∫ x, (net (phase false x) + net (phase true x)) ∂(volume : Measure Circle) =
      -(1 : ℝ) := by
    have heq (x : Circle) : net (phase false x) + net (phase true x) = -1 := by
      simp [net, service, interarrival, phase]
      ring
    simp_rw [heq]
    rw [integral_const, Measure.real, volume_circle_univ]
    norm_num
  have hnet : ∫ s, net s ∂μ = -(1 : ℝ) / 2 := by
    rw [μ, integral_smul_measure, integral_add_measure (hν false) (hν true),
      integral_map (measurable_phase false).aemeasurable hm.aestronglyMeasurable,
      integral_map (measurable_phase true).aemeasurable hm.aestronglyMeasurable,
      ← integral_add (hp false) (hp true), hsum]
    norm_num
  change (∫ s, service s - 2 * interarrival s ∂μ) = -(1 : ℝ) / 2 at hnet
  rw [integral_sub integrable_times.1 (integrable_times.2.const_mul 2), integral_const_mul] at hnet
  linarith

/-- Sorted Kiefer-Wolfowitz update for two identical servers. -/
def update (σ t : ℝ) (w : Workload) : Workload :=
  let a := max 0 (w.1 + σ - t)
  let b := max 0 (w.2 - t)
  (min a b, max a b)

theorem measurable_update : Measurable (fun p : ℝ × ℝ × Workload => update p.1 p.2.1 p.2.2) := by
  unfold update
  fun_prop

def step (s : State) (w : Workload) : Workload := update (service s) (interarrival s) w

theorem phase_A_step {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    update (a + 2) a (0, b) = (max 0 (b - a), 2) := by
  have h : max 0 (b - a) ≤ 2 := max_le (by norm_num) (by linarith)
  simp [update, min_eq_right h, max_eq_left h]

theorem phase_B_step {a b : ℝ} (ha : 0 ≤ a) :
    update (a + 3) 3 (max 0 (b - a), 2) = (0, max a b) := by
  have hmax : max 0 (b - a) + a = max a b := by
    by_cases h : a ≤ b
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right h]
      ring
    · have h' : b ≤ a := le_of_not_ge h
      rw [max_eq_left (sub_nonpos.mpr h'), max_eq_left h', zero_add]
  have hpos : 0 ≤ max a b := ha.trans (le_max_left ..)
  simp only [update]
  rw [show max 0 (b - a) + (a + 3) - 3 = max a b by linarith,
    show (2 : ℝ) - 3 = -1 by norm_num, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0),
    max_eq_right hpos, min_eq_right hpos, max_eq_left hpos]

theorem phase_B_empty {a : ℝ} (ha : 0 ≤ a) :
    update (a + 3) 3 (0, 0) = (0, a) := by
  simp [update, max_eq_right ha, min_eq_right ha, max_eq_left ha]

def stationary (s : State) : Workload :=
  if s.1 then (1 - parameter s.2, 2) else (0, 1)

theorem measurable_stationary : Measurable stationary := by
  apply Measurable.ite (measurable_fst (measurableSet_singleton true)) _ measurable_const
  exact (measurable_const.sub (measurable_parameter.comp measurable_snd)).prodMk measurable_const

theorem stationary_step (s : State) : step s (stationary s) = stationary (advance s) := by
  rcases s with ⟨b, x⟩
  have h := parameter_bounds x
  have hp : 0 ≤ parameter x := by linarith [h.1]
  have hq : 0 ≤ 1 - parameter x := by linarith [h.2]
  cases b
  · change update (parameter x + 2) (parameter x) (0, 1) = (1 - parameter x, 2)
    rw [phase_A_step hp le_rfl, max_eq_right hq]
  · change update (parameter x + 3) 3 (1 - parameter x, 2) = (0, 1)
    rw [← max_eq_right hq, phase_B_step hp, max_eq_right h.2.le]

/-- Forward solution, starting at the empty workload vector at time zero. -/
def transient : ℕ → State → Workload
  | 0, _ => (0, 0)
  | n + 1, s => step (advance^[n] s) (transient n s)

theorem measurable_transient (n : ℕ) : Measurable (transient n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_update.comp (((measurable_service.comp (measurable_advance.iterate n))).prodMk
      ((measurable_interarrival.comp (measurable_advance.iterate n)).prodMk ih))

def FiniteState (s : State) (w : Workload) : Prop :=
  if s.1 then w = (0, 0) ∨ ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ w = (max 0 (b - parameter s.2), 2)
  else ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ w = (0, b)

theorem finite_empty (s : State) : FiniteState s (0, 0) := by
  rcases s with ⟨b, x⟩
  cases b
  · exact ⟨0, le_rfl, zero_lt_one, rfl⟩
  · exact Or.inl rfl

theorem finite_step (s : State) (w : Workload) (h : FiniteState s w) :
    FiniteState (advance s) (step s w) := by
  rcases s with ⟨b, x⟩
  have ha := parameter_bounds x
  have hp : 0 ≤ parameter x := by linarith [ha.1]
  cases b
  · obtain ⟨b, hb₀, hb₁, rfl⟩ := h
    exact Or.inr ⟨b, hb₀, hb₁, phase_A_step hp hb₁.le⟩
  · rcases h with rfl | ⟨b, _, hb, rfl⟩
    · exact ⟨parameter x, hp, ha.2, phase_B_empty hp⟩
    · exact ⟨max (parameter x) b, hp.trans (le_max_left ..),
        max_lt ha.2 hb, phase_B_step hp⟩

theorem finite_avoid (s : State) (w : Workload) (h : FiniteState s w) : w ≠ (0, 1) := by
  rcases s with ⟨b, x⟩
  cases b
  · obtain ⟨b, _, hb, rfl⟩ := h
    exact fun e => hb.ne (congrArg Prod.snd e)
  · rcases h with rfl | ⟨b, _, _, rfl⟩
    · exact fun e => zero_ne_one (congrArg Prod.snd e)
    · exact fun e => (by norm_num : (2 : ℝ) ≠ 1) (congrArg Prod.snd e)

theorem transient_finite (n : ℕ) (s : State) : FiniteState (advance^[n] s) (transient n s) := by
  induction n with
  | zero => exact finite_empty s
  | succ n ih =>
    rw [iterate_succ_apply']
    exact finite_step _ _ ih

theorem step_mono (s : State) : Monotone (step s) := by
  intro w v h
  have ha : max 0 (w.1 + service s - interarrival s) ≤
      max 0 (v.1 + service s - interarrival s) :=
    max_le_max le_rfl (by linarith [h.1])
  have hb : max 0 (w.2 - interarrival s) ≤ max 0 (v.2 - interarrival s) :=
    max_le_max le_rfl (sub_le_sub_right h.2 _)
  exact ⟨min_le_min ha hb, max_le_max ha hb⟩

theorem block_floor (x : Circle) {b : ℝ} (hb : b ≤ 1) :
    step (phase true x) (step (phase false x) (0, b)) = (0, max (parameter x) b) := by
  have ha : 0 ≤ parameter x := by linarith [(parameter_bounds x).1]
  change update (parameter x + 3) 3 (update (parameter x + 2) (parameter x) (0, b)) = _
  rw [phase_A_step ha hb, phase_B_step ha]

/-- Every negative half-orbit meets the arc where the parameter exceeds any fixed c < 1. -/
theorem past_parameters (x : Circle) {c : ℝ} (hc : c < 1) :
    ∃ n : ℕ, c < parameter ((n + 1) • (-angle) + x) := by
  have hd : DenseRange (fun n : ℕ => n • (-angle) : ℕ → Circle) := by
    apply denseRange_zsmul_iff_nsmul.mp
    apply AddCircle.denseRange_zsmul_iff.mpr
    rw [addOrderOf_neg]
    exact AddCircle.ergodic_add_right.mp rotate_ergodic
  have hd' : DenseRange (fun n : ℕ => (n + 1) • (-angle) + x : ℕ → Circle) := by
    have hsurj : Surjective (fun y : Circle => y + (-angle + x)) := fun y =>
      ⟨y - (-angle + x), sub_add_cancel _ _⟩
    have hcont : Continuous (fun y : Circle => y + (-angle + x)) := continuous_id.add continuous_const
    convert hsurj.denseRange.comp hd hcont using 1
    funext n
    change (n + 1) • (-angle) + x = n • (-angle) + (-angle + x)
    rw [succ_nsmul]
    abel
  let arc : Set Circle := ((↑) : ℝ → Circle) '' Ioo (max 0 (2 * c - 1)) 1
  have ho : IsOpen arc := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hn : arc.Nonempty := (nonempty_Ioo.mpr (max_lt zero_lt_one (by linarith))).image _
  have hd'' : Dense (range fun n : ℕ => (n + 1) • (-angle) + x) := hd'
  obtain ⟨_, ⟨v, hv, heq⟩, ⟨n, rfl⟩⟩ := hd''.inter_open_nonempty _ ho hn
  have hiv : v ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨le_trans (le_max_left ..) hv.1.le, by simpa using hv.2⟩
  refine ⟨n, ?_⟩
  change (v : Circle) = (n + 1) • (-angle) + x at heq
  rw [← heq]
  change c < (1 + ((AddCircle.equivIco (1 : ℝ) 0 (v : Circle)).1)) / 2
  rw [AddCircle.equivIco_coe_eq hiv]
  have := lt_of_le_of_lt (le_max_right 0 (2 * c - 1)) hv.1
  linarith

/-- The stationary workload is the least nonnegative solution of the backward recurrence. -/
theorem stationary_minimal (v : State → Workload) (hv : ∀ s, (0, 0) ≤ v s)
    (hsolve : ∀ s, step s (v s) = v (advance s)) (s : State) : stationary s ≤ v s := by
  have hblock (x : Circle) (b : ℝ) (hb : b ≤ 1) (hle : (0, b) ≤ v (phase false x)) :
      (0, max (parameter x) b) ≤ v (phase false (rotate x)) := by
    rw [← block_floor x hb]
    have h := step_mono (phase true x) (step_mono (phase false x) hle)
    simpa only [hsolve, advance_false, advance_true] using h
  have hback (n : ℕ) (x : Circle) :
      (0, parameter ((n + 1) • (-angle) + x)) ≤ v (phase false x) := by
    have hr (y : Circle) : rotate (-angle + y) = y := by unfold rotate; abel
    induction n generalizing x with
    | zero =>
      have h := hblock (-angle + x) 0 zero_le_one (hv _)
      rw [hr, max_eq_left (by linarith [(parameter_bounds (-angle + x)).1])] at h
      simpa using h
    | succ n ih =>
      let z := (n + 1) • (-angle) + (-angle + x)
      have h := hblock (-angle + x) (parameter z) (parameter_bounds z).2.le (ih (-angle + x))
      rw [hr] at h
      have hp : (0, parameter z) ≤ v (phase false x) :=
        ⟨h.1, (le_max_right _ _).trans h.2⟩
      change (0, parameter (((n + 1) + 1) • (-angle) + x)) ≤ v (phase false x)
      rw [succ_nsmul (-angle)]
      simpa only [z, add_assoc] using hp
  have hA (x : Circle) : stationary (phase false x) ≤ v (phase false x) := by
    refine ⟨(hv _).1, ?_⟩
    change 1 ≤ (v (phase false x)).2
    by_contra! h
    obtain ⟨n, hn⟩ := past_parameters x h
    exact (not_lt_of_ge (hback n x).2) hn
  rcases s with ⟨b, x⟩
  cases b
  · exact hA x
  · have h := step_mono (phase false x) (hA x)
    rw [stationary_step, hsolve, advance_false] at h
    exact ⟨h.1, h.2⟩

theorem stationary_mass :
    (μ.map stationary) ({(0, 1)} : Set Workload) = (2⁻¹ : ℝ≥0∞) := by
  rw [Measure.map_apply measurable_stationary (measurableSet_singleton _),
    μ_apply (measurable_stationary (measurableSet_singleton _))]
  have hFalse : phase false ⁻¹' (stationary ⁻¹' ({(0, 1)} : Set Workload)) = univ := by
    ext x
    simp [stationary, phase]
  have hTrue : phase true ⁻¹' (stationary ⁻¹' ({(0, 1)} : Set Workload)) = ∅ := by
    ext x
    norm_num [stationary, phase]
  rw [hFalse, hTrue, volume_circle_univ, measure_empty, add_zero, mul_one]

theorem transient_mass (n : ℕ) :
    (μ.map (transient n)) ({(0, 1)} : Set Workload) = 0 := by
  rw [Measure.map_apply (measurable_transient n) (measurableSet_singleton _)]
  have h : transient n ⁻¹' ({(0, 1)} : Set Workload) = ∅ := by
    ext s
    simp [finite_avoid _ _ (transient_finite n s)]
  rw [h, measure_empty]

/-- The queue started at this stationary workload has the same marginal law at every arrival. -/
theorem stationary_law (n : ℕ) :
    μ.map (stationary ∘ advance^[n]) = μ.map stationary := by
  rw [← Measure.map_map measurable_stationary (measurable_advance.iterate n),
    (advance_preserving.iterate n).map_eq]

/-- A single Borel event witnesses a uniform total-variation gap. -/
theorem event_gap (n : ℕ) :
    |((μ.map (transient n)) ({(0, 1)} : Set Workload)).toReal -
      ((μ.map stationary) ({(0, 1)} : Set Workload)).toReal| = (1 : ℝ) / 2 := by
  rw [transient_mass, stationary_mass]
  norm_num

theorem no_total_variation_convergence :
    ¬ ∀ A : Set Workload, MeasurableSet A →
      Tendsto (fun n => |((μ.map (transient n)) A).toReal - ((μ.map stationary) A).toReal|)
        atTop (𝓝 0) := by
  intro h
  have he := h {(0, 1)} (measurableSet_singleton _)
  simp_rw [event_gap, tendsto_const_nhds_iff] at he
  norm_num at he

end

end FossQueue
