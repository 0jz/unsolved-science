# An information gap in many-server scheduling with multiplicative estimates

Down's 2019 paper poses two problems. For the preemptive single-server problem with independent size and error, the labeled-job Gittins theorem gives the optimal policy for mean response time. For the second problem, the conjectured convergence to perfect-information SRPT fails along a joint limit permitted by the statement. The counterexample uses bounded service requirements and a positive, unbiased, finite-variance error multiplier. Its lower bound covers every scheduler with the stipulated observations.

## Model and result

There are k identical unit-speed servers, Poisson input of rate λ, preemptive-resume service with free migration, and at most one server per job. Each job independently brings S=1 or 2 with equal probabilities and an independent label multiplier X. The scheduler observes Z=SX at arrival, elapsed service and completions, other observable system history, and independent randomization. The performance measure is stationary mean response time T. Assume ordinary event-based SRPT with consistent arrival-order ties for the perfect comparator.

Let J have probability (4/5)(1/5)^j at each integer j≥0. Set X=(3/4)2^J. Its mean is 1 and its second moment is 9/4, by summing geometric series. Take k≥2, ρ=1−k⁻² and λ=2kρ/3. Then

    liminf E[T_estimated]/E[T_perfect SRPT] ≥ 12/11.

The additive difference of the means also tends to infinity. These are statements about a particular stable heavy-traffic sequence. The result does not characterize other regimes such as Halfin–Whitt scaling.

## The information bound

For a label Z=(3/4)2^n with n≥1 the likelihoods of that label given S=1 and S=2 are in the ratio 1:5. The posterior mean is (1+5·2)/6=11/6. At n=0 the job has size 1. While attained service a<1 both possible sizes would still be present, so the expected remaining work conditional on the full observable history is at most 11/6−a. This conditioning remains valid under adaptive allocations. One can couple the two possible sizes, conditional on the same label, using the same other jobs and scheduler coins. Their observable paths agree until the job reaches age 1. At age a≥1, an unfinished job has residual at most 1. This deals with past preemptions, scheduling selection and information gained at age 1.

Thus, summing over present jobs gives E[W_estimated] ≤ (11/6)E[N_estimated], where W denotes actual remaining workload and N the number present. Tonelli's theorem also allows an infinite right-hand side. Couple a single pooled workload V of processing rate k to the same arriving true sizes. Its work drains at rate k whenever positive; the actual system cannot clear work faster. Therefore V≤W_estimated and

    E[N_estimated] ≥ 6 E[V]/11.

This argument includes predicted-remaining-time disciplines under any rule for late jobs, provided allocation uses only the allowed observations.

## A bound for perfect SRPT

Start empty and use the same arrivals for the compared processes. Write W for total remaining work under exact SRPT. The process obeys V≤W≤V+2k. Indeed, W can exceed 2k only when all k servers are occupied. On an excursion above 2k, W drains at rate k between common arrivals, while V drains no faster. An arrival that begins such an excursion adds the same amount to both. This proves the upper inequality, including the initial jump case.

Let H sum the residual sizes of all jobs whose residual is at most 1. Let U be a second rate-k pooled workload receiving only the original size-1 arrivals. Then H≤k+U. When H>k there are more than k jobs in this class, all servers process them and no larger job can enter the class by receiving service. A job whose residual crosses 1 can only do so while receiving service. Just before such a crossing all pre-existing jobs at or below 1 must be served in preference to the crossing job. Even if several jobs cross 1 simultaneously, their combined entry and the pre-existing work in the class sum to at most k, since each of those at most k jobs then has residual at most 1. An outside arrival of size 1 increases both H and U by 1. These observations give the bound by the same excursion argument. The Poisson clock almost surely avoids coincidences with pre-existing service thresholds; an arbitrary consistent event ordering also suffices.

For each original size s in {1,2}, at most k jobs of that size can be partially served and unfinished. When a fresh size-s job starts, all previously partially served size-s jobs have strictly smaller residual and must themselves be in service. Simultaneous starts share the same k available positions. Between such starts the number of unfinished partially served jobs of that original size can only decrease.

Write N−W/2 as the sum of 1−r/2 over residuals r. Untouched size-2 jobs contribute zero, and untouched size-1 jobs contribute one half each. Their number is at most H. The at most 2k partly served jobs each contribute at most one. Hence

    N_perfect ≤ W/2 + H/2 + 2k ≤ V/2 + 7k/2 + U/2.

The comparisons extend to steady state. For example, joint empty-state regeneration of perfect SRPT and the pools can be obtained from the pooled process: at its successive busy-period endings W≤2k and a following interarrival gap longer than 2k empties the perfect SRPT system, since it serves at aggregate rate at least one whenever nonempty. The gap event has positive probability for each fixed k. The pooled process has finite-mean regenerative cycles in the subcritical bounded-size case; the cycles up to and including a successful gap have finite expected length by independence of successive pooled cycles and geometric summation. This gives a joint stationary coupling. A policy with infinite mean response provides no exception to the lower bound. For any stationary estimated-size policy the lower workload bound follows directly from the supremum over past input minus available capacity.

## Exact constants and the joint limit

For a rate-k pooled workload with Poisson input of rate b and iid jumps Y, the Pollaczek–Khinchine formula in work units gives b E[Y²] / (2(k−b E[Y])). One can also derive this by applying stationary rate balance to the square of the workload; in our two bounded-input pools the subcritical workloads have finite second moments. For the whole input E[S]=3/2 and E[S²]=5/2. Independent thinning gives rate λ/2 and unit jumps for the short-only pool. Therefore

    E[V] = 5ρ/[6(1−ρ)] = 5(k²−1)/6,
    E[U] = ρ/[2(3−ρ)] ≤ 1/4.

Little's law cancels the common λ in the ratio of mean response times. Consequently the ratio is at least

    (6E[V]/11) / (E[V]/2 + 7k/2 + 1/8).

Dividing numerator and denominator by k² gives 12/11 in the limit. The additive response-time gap is bounded below by (E[V]/22−7k/2−1/8)/λ, which tends to infinity and has leading coefficient 5/88 times k. The same additive gap holds for total waiting time defined as response minus actual service. If one asks for nonpreemptive delay to the first service rather than total waiting, this proof does not compare that metric.

## The source's single-server question and prior work

Given independent S and X with laws B and G, disintegrate the product law of (S,X) over Z=SX to obtain the service law conditional on the observed label. At age a for a job still present, give it the greatest-index priority, with index

    sup over d>0 of P(S−a≤d | Z=z,S>a) / E[min(S−a,d) | Z=z,S>a].

Equivalently use the reciprocal rank and take the least rank, with the usual Gittins conventions for boundaries and ties. The state is the immutable label and attained age; independent jobs with these states meet the assumptions of the standard labeled-job Gittins theorem. Akbari-Moghaddam and Down explicitly apply this construction to multiplicative error in section 3.2 of their SEH paper. This is prior work. The counterexample above addresses the separate many-server conjecture and applies even if a scheduler knows B and G exactly.

Down poses the joint limit without specifying a rate of approach. Grosof, Scully and Harchol-Balter prove heavy-traffic optimality against other schedulers for the perfect-size system. Dong and Ibrahim study noisy estimates in nonpreemptive SJF with overloaded many-server abandonment. Neither comparison is the two-information-regime experiment above. The exact checker verifies the constants and comparison-polynomial identities, and exercises the two pathwise upper bounds on deterministic traces. The stochastic arguments for the unbounded family of arrival paths are given in the proof above.

- [Down, 2019, problem statement](https://doi.org/10.1287/stsy.2019.0041)
- [Akbari-Moghaddam and Down, SEH, section 3.2](https://doi.org/10.1145/3580491)
- [Scully, labeled jobs and the Gittins rule, sections 6 and 10](https://ziv.codes/scully_new_2022/scully_new_2022.pdf)
- [Grosof, Scully and Harchol-Balter, 2018, perfect-information SRPT](https://arxiv.org/abs/1805.07686)
- [Dong and Ibrahim, Shortest-Job-First Scheduling in Many-Server Queues](https://www.columbia.edu/~jd2736/publication/SJF_with_error.pdf)
