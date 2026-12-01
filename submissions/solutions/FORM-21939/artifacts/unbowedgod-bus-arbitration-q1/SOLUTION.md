# Q1 of the bus-blocking paper: the analysis cannot be applied directly to any of the named arbiters

## Target

FORM-21939 is J. Arora, C. Maia, S. A. Rashid, *Open Questions for the Bus-Blocking Problem in the 3-Phase Task Model
under Partitioned Scheduling*, CISTER-TR-210503 (June 2021). It poses two questions about the analysis [2] = Arora,
Maia, Rashid, Nelissen, Tovar, *Bus-contention aware schedulability analysis for the 3-phase task model with
partitioned scheduling*, RTNS 2021 (EasyChair preprint 5200, the version cited). The first, verbatim:

> Q1: The bus-blocking analysis of [2] assumes the bus arbitration policy is First-Come First-Served (FCFS). It is not
> known whether such an analysis can be directly applied to other bus arbitration policies, such as round-robin, TDMA,
> processor-priority, fixed-task priority, etc.

## Answer (all in `BusBlocking.lean`): no, for each of the named policies

The Lean file states the model of Section 2 of [2] (sporadic tasks, phases A, E, R, partitioned fixed-priority
non-preemptive scheduling, non-preemptive bus, back-to-back R and A phases) and its schedulability test (equations
(1)–(17)). Two choices favour the test: where N_l < N_r the larger value of Lemma 4.5 is used, and all priorities are
rate monotonic.

1. **`no_policy_sound`.** For *every* work-conserving policy there is a task set that passes the test and misses a deadline.
   This covers round-robin, processor priority and fixed-task priority, **and FCFS itself**. Two cores, (A, E, R, T = D):

   | core 0 | core 1 |
   |---|---|
   | h (1, 9, 1, 44), i (1, 9, 1, 45) | u (10, 10, 10, 100), v (1, 60, 1, 1000) |

   The bounds of [2] are 43, 44, 96, 98, so the set is accepted. Release v at 0, u at 1 and 101, h and i at 83. Then v
   delays u, the R-phase of u's first job blocks h, and both phases of u's second job block again. The response time of i
   is 49 > 45. Whenever the arbiter decides, exactly one core requests the bus, so *all* policies produce this schedule.
   *Reason.* Lemma 4.2 of [2] bounds the remote jobs that can block in a window of length W by the number *released* in
   it, `⌈W/T⌉`. The first job of u is released before the window and executes in it (carry-in). [2] counts one
   job of u, two phases of length 10; three such phases block. The final RTNS version has the same Lemma 4.2. We
   found no erratum.
2. **`priority_unsound_without_carry_in`.** For processor priority and fixed-task priority the failure is not only due to
   the carry-in: in a second task set *all* jobs are released at time 0. Core 0 has one task (1, 1, 1), deadline 60;
   cores 1 and 2 have four tasks (5, 5, 5) each. The test accepts (bound 43). Cores 1 and 2 alternate on the bus, one
   request of core 0 waits for five accesses of each, and its response time is 83. (Under FCFS the same releases
   give 22.) Here Property 2 of [2], one access of each remote core per request, fails.
3. **`tdma_unsound`.** For TDMA with two cores and any slot length σ ≥ 3 the test is unsound even if the second core has
   no task: the test predicts no blocking, but a request at the start of the foreign slot waits σ.

**What survives.** Under round-robin a waiting request is passed at most once by each other core (`round_robin_once`),
so Property 2 carries over and only the count has to be repaired. If the jobs of a task meet their deadlines, at most
`⌈(W + D)/T⌉` of them are active in a window of length W (`active_jobs_le`); using this number in place of
`⌈W/T⌉` in equation (9) repairs Lemma 4.2, for FCFS as well.

## Scope

- Q1 asks whether the analysis applies *directly*. It does not ask for the best analysis of each policy. For
  round-robin the authors later published a separate analysis (J. Syst. Archit. 122 (2022)); priority-based arbitration
  is future work there. The full repaired response-time analysis is not proved here, only the two lemmas it needs.
- Q2 (no back-to-back execution of R- and A-phases) is not addressed; the same group treats it as the "fair" memory
  access model in J. Syst. Archit. 131 (2022).
- Time is discrete. The task sets are small integers; multiplying all times by a constant gives the same for other
  units. The 2021 paper conjectures informally that priority policies need a new analysis; that part is confirmed
  here with proof, while the failure for round-robin and FCFS is not mentioned there.

## Reproduce

`python tools/lean_check.py <path>/BusBlocking.lean` and, independently of Lean, `python check.py` (recomputes the
bounds of [2] and simulates the bus for FCFS, processor priority and fixed-task priority).
