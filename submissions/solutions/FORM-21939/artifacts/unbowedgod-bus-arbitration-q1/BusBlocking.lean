import Mathlib

/-!
# Bus blocking for 3-phase tasks: the FCFS analysis does not carry over to other arbiters

J. Arora, C. Maia, S. A. Rashid, *Open questions for the bus-blocking problem in the 3-phase task model
under partitioned scheduling*, CISTER-TR-210503 (2021) (FORM-21939), question Q1: "The bus-blocking
analysis of [2] assumes the bus arbitration policy is First-Come First-Served (FCFS). It is not known
whether such an analysis can be directly applied to other bus arbitration policies, such as round-robin,
TDMA, processor-priority, fixed-task priority, etc."

[2] is J. Arora, C. Maia, S. A. Rashid, G. Nelissen, E. Tovar, *Bus-contention aware schedulability analysis
for the 3-phase task model with partitioned scheduling*, RTNS 2021 (EasyChair preprint 5200).

Answer: no, for each of the named policies, and the reason is partly in the analysis itself.

* `no_policy_sound`: for *every* work-conserving arbitration policy (round-robin, processor priority,
  fixed-task priority, and FCFS as well) some task set passes the test of [2] and misses a deadline. Lemma 4.2
  of [2] counts the remote jobs *released* in a window and forgets the job that is carried in.
* `priority_unsound_without_carry_in`: for processor priority and fixed-task priority the test fails even
  when all jobs are released at the same instant, so that there is no carried-in job at all.
* `tdma_unsound`: TDMA delays a task even if no other core has any task.
* What survives: a request waits for each other core at most once under round-robin
  (`round_robin_once`), and the number of remote jobs in a window is at most `⌈(W + D) / T⌉` per task
  (`active_jobs_le`), which repairs Lemma 4.2.
-/

namespace BusBlocking

/-! ### Tasks, jobs, schedules (Section 2 of [2]) -/

/-- A sporadic 3-phase task: core, priority (0 is the highest), phase lengths, period, deadline. -/
structure Task where
  core : ℕ
  prio : ℕ
  A : ℕ
  E : ℕ
  R : ℕ
  T : ℕ
  D : ℕ
  deriving DecidableEq

def Task.C (t : Task) : ℕ := t.A + t.E + t.R

/-- A job in a schedule: index of its task, release time, start of the A-phase, start of the R-phase. -/
structure Job where
  task : ℕ
  rel : ℕ
  aS : ℕ
  rS : ℕ
  deriving DecidableEq

section Schedules
variable (ts : List Task) (run : List Job)

def tk (j : Job) : Task := ts.getD j.task ⟨0, 0, 0, 0, 0, 1, 0⟩
/-- End of the A-phase. -/
def aEnd (j : Job) : ℕ := j.aS + (tk ts j).A
/-- End of the E-phase, when the bus is requested for the R-phase. -/
def eEnd (j : Job) : ℕ := aEnd ts j + (tk ts j).E
/-- End of the R-phase, when the job is complete. -/
def rEnd (j : Job) : ℕ := j.rS + (tk ts j).R
def coreOf (j : Job) : ℕ := (tk ts j).core

/-- The memory phases: core, start and end. -/
def phases : List (ℕ × ℕ × ℕ) :=
  run.flatMap fun j => [(coreOf ts j, j.aS, aEnd ts j), (coreOf ts j, j.rS, rEnd ts j)]

/-- The rules of [2] that do not concern arbitration. -/
structure BasicLegal : Prop where
  /-- sporadic releases -/
  sporadic : run.Pairwise fun j k => j.task = k.task → j.rel + (tk ts j).T ≤ k.rel ∨ k.rel + (tk ts j).T ≤ j.rel
  /-- A, E, R in this order, not before the release; E follows A immediately -/
  order : ∀ j ∈ run, j.task < ts.length ∧ j.rel ≤ j.aS ∧ eEnd ts j ≤ j.rS
  /-- a core runs its jobs one at a time and without preemption -/
  core : run.Pairwise fun j k => coreOf ts j = coreOf ts k → rEnd ts j ≤ k.aS ∨ rEnd ts k ≤ j.aS
  /-- the bus serves one memory phase at a time, without preemption -/
  bus : (phases ts run).Pairwise fun p q => p.2.2 ≤ q.2.1 ∨ q.2.2 ≤ p.2.1
  /-- a core starts the ready job of highest priority -/
  priority : ∀ j ∈ run, ∀ k ∈ run, coreOf ts j = coreOf ts k → k.rel ≤ j.aS → j.aS < k.aS →
    (tk ts j).prio ≤ (tk ts k).prio
  /-- when an R-phase ends and a job of the same core is ready, an A-phase of the core follows at once -/
  backToBack : ∀ j ∈ run, ∀ k ∈ run, coreOf ts j = coreOf ts k → k.rel ≤ rEnd ts j → rEnd ts j < k.aS →
    ∃ i ∈ run, coreOf ts i = coreOf ts j ∧ i.aS = rEnd ts j

/-- No job of core `c` is in progress at time `t`. -/
def idle (c t : ℕ) : Bool := run.all fun m => !(coreOf ts m == c && decide (m.aS < t) && decide (t < rEnd ts m))

/-- Job `j` is waiting for the bus at time `t`: for its R-phase, or for its A-phase if the core is idle. -/
def waiting (j : Job) (t : ℕ) : Bool :=
  (decide (eEnd ts j ≤ t) && decide (t ≤ j.rS)) ||
    (decide (j.rel ≤ t) && decide (t ≤ j.aS) && idle ts run (coreOf ts j) t)

/-- Cores that request the bus at time `t`. -/
def requests (m t : ℕ) : List ℕ :=
  (List.range m).filter fun c => run.any fun j => coreOf ts j == c && waiting ts run j t

/-- The bus is free at time `t` (no phase continues through `t`). -/
def busFree (t : ℕ) : Bool := (phases ts run).all fun p => !(decide (p.2.1 < t) && decide (t < p.2.2))

/-- An A-phase that starts at `t` right after another job of the core needs no arbitration. -/
def continues (c t : ℕ) : Bool := run.any fun i => coreOf ts i == c && rEnd ts i == t

/-- The bus is never left free while some core requests it. -/
def WorkConserving (m H : ℕ) : Prop :=
  ∀ t < H, busFree ts run t = true → requests ts run m t ≠ [] → ∃ p ∈ phases ts run, p.2.1 = t

/-- An arbitration policy chooses one of the requesting cores. (It may depend on the time and on anything
that has happened before: for a fixed schedule this is a function of the time.) -/
def IsPolicy (pol : ℕ → List ℕ → ℕ) : Prop := ∀ t l, l ≠ [] → pol t l ∈ l

/-- Every phase that needs arbitration was chosen by the policy. -/
def Follows (m : ℕ) (pol : ℕ → List ℕ → ℕ) : Prop :=
  ∀ p ∈ phases ts run, continues ts run p.1 p.2.1 = false → pol p.2.1 (requests ts run m p.2.1) = p.1

/-- Legal schedule of `ts` on `m` cores under the policy, up to time `H`. -/
structure Legal (m H : ℕ) (pol : ℕ → List ℕ → ℕ) : Prop where
  basic : BasicLegal ts run
  cores : ∀ t ∈ ts, t.core < m
  wc : WorkConserving ts run m H
  arb : Follows ts run m pol

/-- Some job completes after its deadline. -/
def Misses : Prop := ∃ j ∈ run, j.rel + (tk ts j).D < rEnd ts j

end Schedules

/-! ### The analysis of [2] -/

/-- `η⁺(Δ)`: maximum number of releases in an interval of length `Δ`. -/
def eta (t : Task) (x : ℕ) : ℕ := (x + t.T - 1) / t.T

section Analysis
variable (ts : List Task)

/-- Tasks of the same core with higher or equal priority (`hep`, contains the task itself). -/
def hep (i : Task) : List Task := ts.filter fun h => h.core == i.core && decide (h.prio ≤ i.prio)

/-- Equation (1): the longest lower-priority job of the same core. -/
def Clp (i : Task) : ℕ :=
  ((ts.filter fun h => h.core == i.core && decide (i.prio < h.prio)).map Task.C).foldr max 0

/-- Equation (8). -/
def Nl (i : Task) (W : ℕ) : ℕ := ((hep ts i).map fun h => eta h W).sum + 1

/-- A- or R-phases of all jobs released on core `r` in a window of length `W`, in decreasing order. -/
def phaseList (len : Task → ℕ) (r W : ℕ) : List ℕ :=
  ((ts.filter fun u => u.core == r).flatMap fun u => List.replicate (eta u W) (len u)).insertionSort (· ≥ ·)

/-- Equations (10), (11), (12): blocking by core `r`. The number `N_r` of equation (9) is the length of the
list. If `N_l < N_r` the value of Lemma 4.5 is used; the value of Lemma 4.6 is never larger, so a task set
that passes with this value passes the test of [2]. -/
def busFrom (i : Task) (W r : ℕ) : ℕ :=
  let MA := phaseList ts Task.A r W
  let MR := phaseList ts Task.R r W
  if MA.length < Nl ts i W then MA.sum + MR.sum
  else if MA.length = Nl ts i W then MA.sum + MR.sum - min (MA.getLastD 0) (MR.getLastD 0)
  else (MA.take (Nl ts i W)).sum + (MR.take (Nl ts i W)).sum

/-- Equation (14). -/
def bus (m : ℕ) (i : Task) (W : ℕ) : ℕ :=
  (((List.range m).filter fun r => r != i.core).map (busFrom ts i W)).sum

/-- Right-hand side of equation (7). -/
def stepW (m : ℕ) (i : Task) (W : ℕ) : ℕ :=
  Clp ts i + bus ts m i W + ((hep ts i).map fun h => eta h W * h.C).sum

/-- Right-hand side of equation (15) for the job number `k + 1`. -/
def stepS (m : ℕ) (i : Task) (k s : ℕ) : ℕ :=
  Clp ts i + (((hep ts i).filter (· ≠ i)).map fun h => eta h (s - (i.A + i.E)) * h.C).sum +
    bus ts m i s + k * i.C + (i.A + i.E)

/-- Fixed-point iteration from `x`. -/
def iter (F : ℕ → ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | n + 1, x => if F x = x then some x else iter F n (F x)

/-- The response time bound of job `k + 1` (equations (15), (16)). -/
def respBound (m : ℕ) (i : Task) (k : ℕ) : Option ℕ :=
  (iter (stepS ts m i k) 50
    (i.A + i.E + Clp ts i + (((hep ts i).filter (· ≠ i)).map Task.C).sum + k * i.C)).map (· + i.R)

/-- The schedulability test of Section 5.1: the bounds of all jobs of the busy window (equations (3), (7), (17))
are at most the deadline. -/
def accepts (m : ℕ) : Bool :=
  ts.all fun i =>
    match iter (stepW ts m i) 50 (Clp ts i + ((hep ts i).map Task.C).sum) with
    | none => false
    | some W => (List.range (eta i W)).all fun k =>
        match respBound ts m i k with
        | none => false
        | some r => decide (r ≤ i.D)

end Analysis

/-- The test is sound for a set of schedules: accepted task sets never miss a deadline. -/
def Sound (Rule : List Task → ℕ → List Job → Prop) : Prop :=
  ∀ ts m run, accepts ts m = true → Rule ts m run → ¬ Misses ts run

/-! ### 1. Every work-conserving policy, FCFS included -/

/-- Core 0: `h` (period 44), `i` (period 45). Core 1: `u` (period 100), `v` (period 1000). Rate-monotonic
priorities, deadlines equal to periods. -/
def sys₁ : List Task :=
  [⟨0, 0, 1, 9, 1, 44, 44⟩, ⟨0, 1, 1, 9, 1, 45, 45⟩, ⟨1, 0, 10, 10, 10, 100, 100⟩, ⟨1, 1, 1, 60, 1, 1000, 1000⟩]

/-- `v` delays the first job of `u`; its R-phase blocks `h`, and both phases of the second job of `u`, released
at 101, block again: three long phases, while the analysis counts two. -/
def run₁ : List Job :=
  [⟨3, 0, 0, 61⟩, ⟨2, 1, 62, 82⟩, ⟨0, 83, 92, 111⟩, ⟨1, 83, 112, 131⟩, ⟨2, 101, 101, 121⟩]

theorem sys₁_accepted : accepts sys₁ 2 = true := by decide +kernel

/-- The bound of [2] for `i` is 44; in the schedule its response time is 49. -/
theorem sys₁_bound : respBound sys₁ 2 ⟨0, 1, 1, 9, 1, 45, 45⟩ 0 = some 44 := by decide +kernel

theorem run₁_basic : BasicLegal sys₁ run₁ where
  sporadic := by decide +kernel
  order := by decide +kernel
  core := by decide +kernel
  bus := by decide +kernel
  priority := by decide +kernel
  backToBack := by decide +kernel

/-- There is never a choice: whenever the arbiter decides, exactly one core requests the bus. -/
lemma run₁_no_contention : ∀ p ∈ phases sys₁ run₁, continues sys₁ run₁ p.1 p.2.1 = false →
    requests sys₁ run₁ 2 p.2.1 = [p.1] := by decide +kernel

theorem run₁_legal (pol : ℕ → List ℕ → ℕ) (h : IsPolicy pol) : Legal sys₁ run₁ 2 140 pol where
  basic := run₁_basic
  cores := by decide
  wc := by unfold WorkConserving; decide +kernel
  arb := by
    intro p hp hc
    rw [run₁_no_contention p hp hc]
    have := h p.2.1 [p.1] (List.cons_ne_nil _ _)
    exact List.mem_singleton.1 this

theorem run₁_misses : Misses sys₁ run₁ := by unfold Misses; decide +kernel

/-- **The test of [2] is not sound under any work-conserving arbitration policy**, whether round-robin,
processor-priority, fixed-task-priority or FCFS. -/
theorem no_policy_sound (pol : ℕ → List ℕ → ℕ) (h : IsPolicy pol) :
    ¬ Sound fun ts m run => ∃ H, Legal ts run m H pol := fun hs =>
  hs sys₁ 2 run₁ sys₁_accepted ⟨140, run₁_legal pol h⟩ run₁_misses

/-! ### 2. Priority-based arbitration, without carried-in jobs -/

/-- Processor priority: the requesting core with the largest number wins. -/
def processorPriority (_ : ℕ) (l : List ℕ) : ℕ := l.foldr max 0

lemma processorPriority_isPolicy : IsPolicy processorPriority := by
  intro t l hl
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
      unfold processorPriority at ih ⊢
      rw [List.foldr_cons]
      by_cases hl' : l = []
      · subst hl'; simp
      · rcases le_total a (l.foldr max 0) with h | h
        · rw [max_eq_right h]; exact List.mem_cons_of_mem _ (ih hl')
        · rw [max_eq_left h]; exact List.mem_cons_self

/-- Fixed-task priority: a phase that needs arbitration belongs to a job whose priority is at least that of
every job that is waiting for the bus. -/
def FixedTaskPriority (ts : List Task) (run : List Job) : Prop :=
  ∀ j ∈ run, ∀ t, (t = j.aS ∧ continues ts run (coreOf ts j) t = false) ∨ t = j.rS →
    ∀ k ∈ run, waiting ts run k t = true → (tk ts j).prio ≤ (tk ts k).prio

/-- One task on core 0 with deadline 60; four tasks on each of the cores 1 and 2. Priorities are rate
monotonic and unique over all cores. -/
def sys₂ : List Task :=
  [⟨0, 8, 1, 1, 1, 2000, 60⟩,
   ⟨1, 4, 5, 5, 5, 1000, 1000⟩, ⟨1, 5, 5, 5, 5, 1000, 1000⟩, ⟨1, 6, 5, 5, 5, 1000, 1000⟩, ⟨1, 7, 5, 5, 5, 1000, 1000⟩,
   ⟨2, 0, 5, 5, 5, 1000, 1000⟩, ⟨2, 1, 5, 5, 5, 1000, 1000⟩, ⟨2, 2, 5, 5, 5, 1000, 1000⟩, ⟨2, 3, 5, 5, 5, 1000, 1000⟩]

/-- All jobs are released at time 0. Cores 1 and 2 alternate on the bus and core 0 waits until time 80. -/
def run₂ : List Job :=
  [⟨0, 0, 80, 82⟩, ⟨1, 0, 5, 20⟩, ⟨2, 0, 25, 40⟩, ⟨3, 0, 45, 60⟩, ⟨4, 0, 65, 75⟩,
   ⟨5, 0, 0, 10⟩, ⟨6, 0, 15, 30⟩, ⟨7, 0, 35, 50⟩, ⟨8, 0, 55, 70⟩]

theorem sys₂_accepted : accepts sys₂ 3 = true := by decide +kernel

theorem run₂_legal : Legal sys₂ run₂ 3 90 processorPriority where
  basic :=
    { sporadic := by decide +kernel
      order := by decide +kernel
      core := by decide +kernel
      bus := by decide +kernel
      priority := by decide +kernel
      backToBack := by decide +kernel }
  cores := by decide
  wc := by unfold WorkConserving; decide +kernel
  arb := by unfold Follows; decide +kernel

theorem run₂_fixedTaskPriority : FixedTaskPriority sys₂ run₂ := by
  have h : ∀ j ∈ run₂, ∀ k ∈ run₂,
      (continues sys₂ run₂ (coreOf sys₂ j) j.aS = false → waiting sys₂ run₂ k j.aS = true →
        (tk sys₂ j).prio ≤ (tk sys₂ k).prio) ∧
      (waiting sys₂ run₂ k j.rS = true → (tk sys₂ j).prio ≤ (tk sys₂ k).prio) := by decide +kernel
  rintro j hj t (⟨rfl, hc⟩ | rfl) k hk hw
  · exact (h j hj k hk).1 hc hw
  · exact (h j hj k hk).2 hw

theorem run₂_misses : Misses sys₂ run₂ := by unfold Misses; decide +kernel

/-- **Processor priority and fixed-task priority: the test fails even if all jobs are released at the same
instant**, so the failure has nothing to do with carried-in jobs. A single request waits for five accesses
of each of two cores; [2] charges two accesses of each core to both requests together. -/
theorem priority_unsound_without_carry_in :
    ∃ ts m run, accepts ts m = true ∧ (∀ j ∈ run, j.rel = 0) ∧
      (∃ H, Legal ts run m H processorPriority) ∧ FixedTaskPriority ts run ∧ Misses ts run :=
  ⟨sys₂, 3, run₂, sys₂_accepted, by decide, ⟨90, run₂_legal⟩, run₂_fixedTaskPriority, run₂_misses⟩

/-! ### 3. TDMA -/

/-- A phase of length `len` of core `c` started at `t` fits in a slot of that core. -/
def fits (σ m c t len : ℕ) : Prop := t / σ % m = c ∧ (t + len - 1) / σ = t / σ

instance (σ m c t len : ℕ) : Decidable (fits σ m c t len) := by unfold fits; infer_instance

/-- TDMA with `m` cores and slots of length `σ`: phases lie in slots of their core, and start at the first
moment at which they can. -/
structure Tdma (σ : ℕ) (ts : List Task) (m : ℕ) (run : List Job) : Prop where
  basic : BasicLegal ts run
  cores : ∀ t ∈ ts, t.core < m
  slotA : ∀ j ∈ run, fits σ m (coreOf ts j) j.aS (tk ts j).A
  slotR : ∀ j ∈ run, fits σ m (coreOf ts j) j.rS (tk ts j).R
  eagerA : ∀ j ∈ run, ∀ t < j.aS, j.rel ≤ t → idle ts run (coreOf ts j) t = true →
    ¬ fits σ m (coreOf ts j) t (tk ts j).A
  eagerR : ∀ j ∈ run, ∀ t < j.rS, eEnd ts j ≤ t → ¬ fits σ m (coreOf ts j) t (tk ts j).R

/-- **TDMA: the test is not sound for any slot length `σ ≥ 3`**, even if the second core has no task. -/
theorem tdma_unsound (σ : ℕ) (hσ : 3 ≤ σ) : ¬ Sound (Tdma σ) := by
  intro hs
  -- one task on core 0, released at the start of the slot of core 1
  have hacc : accepts [⟨0, 0, 1, 1, 1, 100, 3⟩] 2 = true := by decide +kernel
  have hj0 : tk [⟨0, 0, 1, 1, 1, 100, 3⟩] ⟨0, σ, 2 * σ, 2 * σ + 2⟩ = ⟨0, 0, 1, 1, 1, 100, 3⟩ := rfl
  refine hs [⟨0, 0, 1, 1, 1, 100, 3⟩] 2 [⟨0, σ, 2 * σ, 2 * σ + 2⟩] hacc ?_ ?_
  · have h2 : 2 * σ / σ = 2 := Nat.mul_div_cancel _ (by omega)
    have h3 : (2 * σ + 2) / σ = 2 := by
      rw [Nat.div_eq_iff (by omega)]; omega
    refine ⟨⟨List.pairwise_singleton _ _, ?_, List.pairwise_singleton _ _, ?_, ?_, ?_⟩, by decide, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [List.mem_singleton] at hj
      subst hj
      simp [eEnd, aEnd, hj0]; omega
    · simp [phases, aEnd, rEnd, hj0]
    · intro j hj k hk _ _ h
      rw [List.mem_singleton] at hj hk
      subst hj hk
      exact absurd h (lt_irrefl _)
    · intro j hj k hk _ h1 h2
      rw [List.mem_singleton] at hj hk
      subst hj hk
      simp only [rEnd] at h2
      omega
    · intro j hj
      rw [List.mem_singleton] at hj
      subst hj
      simp [fits, coreOf, hj0, h2]
    · intro j hj
      rw [List.mem_singleton] at hj
      subst hj
      simp [fits, coreOf, hj0, h3]
    · intro j hj t ht hrel _
      rw [List.mem_singleton] at hj
      subst hj
      simp only at ht hrel
      have h1 : t / σ = 1 := by
        rw [Nat.div_eq_iff (by omega)]; omega
      simp [fits, coreOf, hj0, h1]
    · intro j hj t ht hrel
      rw [List.mem_singleton] at hj
      subst hj
      simp only [eEnd, aEnd, hj0] at ht hrel
      omega
  · refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [rEnd, hj0]
    omega

/-! ### 4. What survives -/

/-- Number of steps from core `x` to core `c` in the cyclic order of `m` cores (0: `c` is next after `x`). -/
def rrDist (m x c : ℕ) : ℕ := if x < c then c - x - 1 else c + m - x - 1

/-- **Round-robin keeps the per-access bound (Property 2 of [2]).** While core `l` is waiting, the arbiter
always grants the requesting core that comes first in cyclic order after the last one. Then every other
core is granted at most once before `l`. -/
theorem round_robin_once (m l n : ℕ) (hl : l < m) (g : ℕ → ℕ) (hg : ∀ k, g k < m)
    (hwait : ∀ k, k < n → g (k + 1) ≠ l)
    (hrr : ∀ k, k < n → rrDist m (g k) (g (k + 1)) ≤ rrDist m (g k) l) :
    ∀ i j, 1 ≤ i → i < j → j ≤ n → g i ≠ g j := by
  have hdec : ∀ k, k < n → rrDist m (g (k + 1)) l < rrDist m (g k) l := by
    intro k hk
    have h1 := hg k
    have h2 := hg (k + 1)
    have h3 := hwait k hk
    have h4 := hrr k hk
    unfold rrDist at h4 ⊢
    split_ifs at h4 ⊢ <;> omega
  have hanti : ∀ i d, i + d + 1 ≤ n → rrDist m (g (i + d + 1)) l < rrDist m (g i) l := by
    intro i d
    induction d with
    | zero => exact fun h => hdec i (by omega)
    | succ d ih =>
        intro h
        exact (hdec (i + d + 1) (by omega)).trans (ih (by omega))
  intro i j _ hij hj h
  have h2 := hanti i (j - i - 1) (by omega)
  rw [show i + (j - i - 1) + 1 = j by omega, h] at h2
  exact lt_irrefl _ h2

/-- Releases at distance at least `T` in an interval of length `L`: at most `⌈L / T⌉`. -/
lemma releases_le {T L t₀ : ℕ} (hT : 0 < T) (S : Finset ℕ) (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + T ≤ b)
    (hwin : ∀ a ∈ S, t₀ ≤ a ∧ a < t₀ + L) : S.card ≤ (L + T - 1) / T := by
  have hmap : ∀ a ∈ S, (a - t₀) / T ∈ Finset.range ((L + T - 1) / T) := by
    intro a ha
    obtain ⟨h1, h2⟩ := hwin a ha
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hT]
    have h3 : L ≤ (L + T - 1) / T * T := by
      have := Nat.lt_div_mul_add (a := L + T - 1) hT
      omega
    omega
  have hinj : Set.InjOn (fun a => (a - t₀) / T) (S : Set ℕ) := by
    intro a ha b hb h
    simp only at h
    by_contra hne
    have key : ∀ a ∈ S, ∀ b ∈ S, a < b → (a - t₀) / T ≠ (b - t₀) / T := by
      intro a ha b hb hab
      have h1 := hsep a ha b hb hab
      have h2 := hwin a ha
      have h3 : (a - t₀) / T + 1 ≤ (b - t₀) / T := by
        rw [← Nat.add_div_right _ hT]
        exact Nat.div_le_div_right (by omega)
      omega
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact key a ha b hb h' h
    · exact key b hb a ha h' h.symm
  simpa using Finset.card_le_card_of_injOn _ hmap hinj

/-- **Repair of Lemma 4.2.** If the jobs of a task (period `T`, deadline `D`) meet their deadlines, then at most
`⌈(W + D) / T⌉` of them are active at some time of the window `[t, t + W)`. Lemma 4.2 uses `⌈W / T⌉`. -/
theorem active_jobs_le {T D W t : ℕ} (hT : 0 < T) (S : Finset ℕ)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + T ≤ b) (hact : ∀ a ∈ S, a < t + W ∧ t < a + D) :
    S.card ≤ (W + D + T - 1) / T := by
  refine releases_le (t₀ := t - D) hT S hsep fun a ha => ?_
  obtain ⟨h1, h2⟩ := hact a ha
  omega

/-- In the first example the window of `i` (length 44) really contains two jobs of `u`, the number given by the
repaired count, whereas Lemma 4.2 counts one. -/
theorem example_counts : eta ⟨1, 0, 10, 10, 10, 100, 100⟩ 44 = 1 ∧ (44 + 100 + 100 - 1) / 100 = 2 := by decide

end BusBlocking

