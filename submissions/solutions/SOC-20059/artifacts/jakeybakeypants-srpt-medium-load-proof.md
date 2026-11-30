# A finite-horizon characterization of the M/G/k/SRPT medium-load threshold

This reduction gives an integral-limit characterization and a pointwise error estimate for the stationary mean. The written argument covers arbitrary finite-mean service laws. The companion rational checker verifies finite-horizon examples and one symbolic burn-in certificate.

## Question and conventions

Fix integer k ≥ 1 and a service law S ≥ 0 with 0 < m = E[S] < ∞. Each server works at unit speed, a job uses at most one server, and at each instant the k smallest positive residuals receive service, with resumable preemption and a fixed nonchattering tie-breaking rule. Arrivals form an independent rate-λ Poisson process, 0 < λ < k/m. Put ρ = λm/k. Grosof asks for the supremum of the loads with mean stationary sojourn time at most (1+ε)m, especially for 0.1 ≤ ε ≤ 1. The characterization below is distribution-specific and covers atomic and unbounded service laws. Zero-size arrivals leave immediately. [Grosof 2019](https://doi.org/10.1287/stsy.2019.0042)

## Exact finite-horizon quantities

Let F_H(λ) be the expected number at time H from empty at time zero. Conditional on j arrivals, take j independent uniform epochs on [0,H], order them, attach independent marks from S and run SRPT. Denote the resulting expected count by b_j(H). Then

    F_H(λ) = exp(−λH) Σ_{j≥0} (λH)^j b_j(H)/j!,     0 ≤ b_j(H) ≤ j.

Each b_j is an integral under a specified finite product measure. Marks and epochs are the only inputs. The remainder after j=J is at most λH P(Poisson(λH) ≥ J). The series is continuous in λ, locally uniformly. An arbitrary abstract law defines exact integrals. A numerical procedure needs certified access to the law, including a mean-tail bound. Noncomputable laws cannot have a uniform numerical algorithm given only their existence.

For fixed H and j, a general law can also be approximated inside these integrals. Discard the event that any mark exceeds B and allow a worst-case error j² P(S>B) in b_j by the union bound and the maximum possible count j. On the retained event, round every mark down and up to increasingly fine grid points, keeping zero fixed. The ordered-state lemma below brackets the exact answer by the resulting two finite-law integrals on this event. For each fixed finite sample, the sorted no-arrival and insertion flows are continuous. Arrival spacings have a density, so an arrival coincides with a preceding positive-size completion with probability zero. The horizon also almost surely avoids all positive-size completions, by the common shift argument below. In particular, the finite count at H eventually agrees for the rounded trajectories: within each no-arrival interval, completion times are continuous and the boundary is separated from positive-size completions. Increasing B and refining the grid give convergent brackets. Bin probabilities, including any atoms at grid endpoints, must be supplied exactly or with certified bounds for a numerical implementation. The stationary tail estimate additionally uses E[S 1{S>B}].

## Ordered states

Represent the finite residual vector in descending order and pad it with zeros. The SRPT flow is isotone for coordinatewise order. Between arrivals and completions the positive coordinates with indices greater than N−k decrease at rate one. The shorter coordinate vector has no more positive entries. At coincident positive coordinates, if the larger vector decreases a coordinate, the smaller one decreases it as well. Tied coordinates are ordered with the decreasing entries last. Hence each piecewise-linear flow preserves order. Inserting a common mark and sorting preserves coordinatewise order by the order statistics, as does adding a mark to the larger configuration alone. Zero-arrival flows are continuous in residuals for a fixed finite padded dimension. To see this, schedule the jobs in ascending order on the earliest available server, repeatedly sorting server availability times. Min, max, subtraction, and sorting are continuous, including at ties and completions. An extra zero-duration job does not affect any residual.

## A uniform bound for tagged jobs

At threshold x, let R_x be total remaining work of jobs with remaining size ≤ x. Couple it to the stationary workload Q_x of a single fluid server of speed k driven only by the initial sizes S ≤ x. From an empty SRPT start, at every time R_x ≤ kx+Q_x. A crossing of the threshold from above can only occur while the crossing jobs are in service and the number of smaller jobs together with the crossing jobs is at most k. Immediately after such a crossing R_x ≤ kx. Outside crossings both processes receive the same small arrival jumps, and whenever R_x > kx the k servers all serve this relevant work. The reflected workload then bounds the excess. This applies also when several crossings occur together.

Consider an arrival of size x. A job whose residual is strictly larger than the tagged residual cannot overtake it. Whenever that job receives service the tagged job also receives service. Thus any job that blocks the tag was initially of residual ≤ x or entered with size ≤ x. Up to each time u before tagged completion, at most x of calendar time was spent serving the tag. All k servers worked on potential blockers whenever the tag waited. Consequently ku ≤ kx + R_x(0−) + A_x(u), where A_x is post-arrival compound Poisson input of sizes ≤ x. The inequality is strict before completion if needed, since the tag has received strictly less than x service by such a time. Thus T(x) is bounded by D_x, the time for a speed-k busy period started with Z_x=2kx+Q_x to empty under A_x. At a Palm arrival, the past workload is independent of future input. These bounds apply also to a tag in a finite-start system, using stationary Q_x as a dominating past workload. The busy-period family is stochastically increasing in x under a common input coupling.

Write d_x=k−λE[S 1{S≤x}], v_x=λE[S² 1{S≤x}], w_x=λE[S³ 1{S≤x}] and d=k−λm. For x>0 all expressions are finite. The pooled workload has

    E[Q_x] = v_x/(2 d_x),    E[Q_x²] = v_x²/(2 d_x²) + w_x/(3 d_x).

For completeness these identities follow from the stationary reflected-workload transform d_x s / (ks−λ E[(1−exp(−sS))1{S≤x}]) by expanding at zero. The transform follows by applying the stationary workload generator to exp(−sQ) and using P(Q=0)=d_x/k by work conservation. For deterministic initial z, the busy-period Laplace transform is exp(−z θ(u)) where kθ−λ E[(1−exp(−θS))1{S≤x}]=u. Stop the exponential martingale at the hitting time or time t. The term for survival to t is at most exp(−ut), and the process has no downward jumps. Differentiation at zero yields the first two moments z/d_x and z²/d_x²+v_x z/d_x³. Therefore

    E[D_x] ≤ C x,       C = 2k/d + λm/(2 d²),
    V_a = E[D_a²] = E[Z_a²]/d_a² + v_a E[Z_a]/d_a³.

Here v_x ≤ λmx. These bounds are loose deliberately. The tagged-work argument is related to the earlier pooled-work analysis of Grosof, Scully and Harchol-Balter. [SRPT for Multiserver Systems](https://arxiv.org/abs/1805.07686)

## Stationary construction and tail control

Drive empty starts from time −H with common arrivals. At time zero their states increase coordinatewise. The tagged busy-period domination and the Poisson arrival integration formula give E[N] ≤ λ E[D_S] ≤ λCm uniformly over all empty-start horizons. Indeed integrate the probability of survival of a tagged job over all possible ages up to the horizon, then extend the integral to infinity. In the same way the expected count of survivors with original size > M is at most λ C E[S 1{S>M}]. This also bounds the probability the maximum residual exceeds M. The increasing limit therefore has finitely many jobs and finite residuals almost surely. Since the integer counts are eventually constant and bounded along each such sequence, finite-dimensional continuity of the flow shows that this limit evolves as an SRPT system. Shifting the input gives stationarity. There is almost surely an empty epoch at finite distance in the past. To see this without assigning birth labels to the limiting state, apply the good-block argument below on [−H,0] using only the finiteness of the stationary state: the probability p of exceeding n jobs or residual M tends to zero when both cutoffs grow, and for fixed cutoffs the geometric term tends to zero with H. Thus the probability of no empty epoch in the entire past is zero. From such an empty epoch all present jobs have finite arrival labels, the pooled-work inequality holds under a common stationary past, and the stationary tagged-job domination and the stated Palm bounds follow. The same good-block argument couples any other finite-state stationary version to the empty start, giving uniqueness. Little's identity (or Palm integration of stationary survival probabilities) gives E[N]=λE[T].

For any event B of probability at most δ, bound the number at a stationary time by the number of arrivals in the preceding t time units and the number of older survivors. By Cauchy–Schwarz the first count restricted to B has expectation at most sqrt(((λt)²+λt)δ). Dropping B for the older survivors bounds their expected number by λE[(T−t)^+]. Split by original size a. Using (D_a−t)^+ ≤ D_a²/t for the small jobs gives

    E[N 1_B] ≤ U(δ;a,t)
              = sqrt(((λt)²+λt)δ) + λ V_a/t + λ C E[S 1{S>a}].

## Two-sided finite certificate

Choose integers n≥1, J≥2 and M>0. Split H=JnM into J blocks of length nM. A block start is good if it has at most n stationary jobs and maximum residual ≤M. Its bad-state probability is at most

    p = λ C m/n + λ C E[S 1{S>M}].

The probability at least half the starts are bad is ≤2p by Markov's inequality. A good start clears both stationary and coupled empty-start systems if the following block has no arrivals, since the total initial work is ≤nM and at least one server works whenever work remains. This conditional probability is q=exp(−λ nM). Good starts depend only on the past at the block boundary. Sequentially conditioning at successive good starts bounds the probability of failing at the first r good opportunities, provided they occur, by (1−q)^r. One may equivalently define the nonnegative martingale that pays a factor 1/(1−q) at a failed good opportunity, becomes zero on a successful one, and retains its value at a bad start. Markov's inequality proves the same bound at fixed J. Thus failure to couple by time H has probability at most

    δ = min(1, 2p + (1−q)^floor(J/2)).

Order, equality after coupling, and the previous event bound imply the certificate

    F_H(λ) ≤ λE[T] ≤ F_H(λ) + U(δ;a,t).

For any desired additive tolerance choose a large enough to reduce the tail, then t large enough for λV_a/t, then n and M large enough to make p small, then J large enough for the geometric term. These choices can use a compact interval's largest stable λ by coupling input and bounding moments and constants monotonically. Thus the ordered F_H converge uniformly to E[N] on compact stable load intervals as H increases. The argument proves existence of a finite certificate at every positive tolerance, and does not promise practical running time.

## Extracting the rightmost acceptable load, including tangencies

Put c=(1+ε)m and use the convention sup ∅=−∞. For any compact I⊂(0,k/m), let H=j, j=1,2,…, and set

    A_j(I) = {λ∈I : F_j(λ) ≤ cλ},
    h(I) = inf_j sup A_j(I).

The continuous finite-horizon functions yield decreasing compact A_j. Their intersection is exactly the feasible set in I, since F_j increases to λE[T]. For nested nonempty compact sets their right endpoints converge to the maximum of the intersection. An empty intersection entails a finite empty A_j. Therefore the requested supremum is exactly

    ρ_H(ε) = (m/k) sup_{r≥3} h( [ k/(mr), (k/m)(1−1/r) ] ).

If the set were empty on all intervals, the formula would report emptiness. Nonempty feasible positive loads follow alternatively from elementary light traffic: as λ↓0, the stationary probability of a nonempty queue is ≤λ C m, and under Palm conditioning the probability of any arrival during the tagged service is ≤E[1−exp(−λ S)]→0. If initially empty and no arrival during its service, T=S. On sizes ≤a the uniform second-moment bound V_a and Cauchy–Schwarz give E[(T−S)1{S≤a}]→0. On sizes >a, the uniform bound C E[S1{S>a}] can be made arbitrarily small. Thus E[T]→m. The endpoint formula uses sublevel sets and does not assume that mean sojourn time increases with load. It yields a limit of upper endpoints on each compact. A finite-width certificate for the threshold itself also requires a sufficiently close certified feasible point, or additional quantitative information about the crossing. A tangential contact can prevent that type of certificate from following from a general uniform function enclosure.

## Scope and verification

The result answers a mathematical characterization question with an integral-limit formula and an explicit error bound on mean response at every fixed stable load. It does not give a closed form, fast algorithm, a formally checked proof, or a numerical knee for Grosof's hyperexponential example. A two-phase hyperexponential law generally requires an additional parameter beyond its mean and squared coefficient of variation. The 2025 comparative policy result addresses a different performance question. [Grosof and Hurtado-Lange](https://arxiv.org/abs/2510.25963)

The checker in this directory uses rational arithmetic to enclose finite-horizon Poisson coefficients for finite rational service laws. Its interval slotted dynamics bound every arrival ordering within a cell. Cells with no arrivals use the exact no-arrival SRPT flow. In an occupied cell the upper process skips all service and the lower process gives every old job and new arrival the entire cell's service on its own server. Both inequalities follow from at most one unit of service per job per unit time and sorted union preserving order. With fixed j and a refining grid, the total length of occupied cells is ≤j times the cell width. On almost every finite marked sample the bounding flows converge, by continuity of sorting and the no-arrival flow and by distinct epochs. At a deterministic positive horizon there is almost surely no positive-size departure exactly at the endpoint: conditional on the spacings of finitely many epochs and on the marks, a common shift of all epochs has a continuous distribution and shifts every departure equally. Count convergence also requires that any job finishing strictly before H is eventually absent in the upper system. After the last earlier arrival, the no-arrival list schedule has completion times continuous in the incoming state; more generally an interval without arrivals containing each strict completion yields the same conclusion, or use the continuity of each list-scheduled completion with the finitely many isolated arrival boundaries. Since j bounds every count, dominated convergence applies. The rational checker is an illustrative, finite verification of these operations.

For bounded rational discrete laws, the checker also computes conservative stationary burn-in parameters by exact arithmetic. For S equally likely to be 1 or 3, k=2 and λ=3/4 (ρ=3/4), it verifies that the explicit bound gives E[N]−F_H(λ) ≤ 1/100 at the symbolic horizon H=1168600073874028223125500000000000 × 2^360767006844750000. It does not evaluate F_H at that horizon. This example quantifies the practical weakness of the regeneration estimate.
