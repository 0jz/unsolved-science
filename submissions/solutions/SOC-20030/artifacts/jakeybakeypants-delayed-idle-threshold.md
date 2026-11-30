# When can delayed idle messages give vanishing waiting probability?

## Problem and result

A Poisson stream of rate λN enters N parallel single-server queues, with independent unit-rate exponential service, infinite buffers, and work-conserving FCFS service. Each job must immediately and irrevocably join one server. Service requirements are hidden from the dispatcher. All information from a server arrives with deterministic lag d>0. The dispatcher may use the complete queue histories through t−d, arrival and routing history through t, and independent randomization. No routing travel time is present. A stable policy here admits a stationary system with finite queues almost surely. Let p_N be the Palm probability that an arriving job finds its chosen server busy. Assume 0<λ<1.

**Theorem.** Stable policies with p_N→0 exist if and only if λ≤1/(1+d). For every stable policy and every N,

    p_N ≥ exp(−d) max(0, 1 − (1−λ)/(λd)).                      (1)

A policy using only delayed idle notifications attains the zero-wait-probability region, including its boundary. The sharpness statement concerns the threshold.

## Converse

Realize services by one independent rate-one Poisson clock per server. A ring serves the oldest job if present. Call an assignment certified when its chosen server was empty at t−d and has received no intervening assignments before t. This is measurable from the dispatcher's maximal information. At an arrival epoch in stationarity the hidden clock increments on (t−d,t) are independent of the revealed information, including the choice of destination. To see this, place a tagged arrival at t=0 by the Poisson Palm construction. Reveal all primitives through −d, all external arrivals through 0 and independent routing randomness. For each decision between −d and 0 its server reports concern times no later than −d, so the intervening decisions can be reconstructed from the revealed data. Future clock increments remain independent. The same argument applies to policies using a subset of this information. Ties of event times have probability zero.

For an uncertified assignment to server i, either i had a job at −d or it received a job in (−d,0). If its clock never rang in this interval it is busy. The conditional probability of this event is exp(−d). Hence p_N is at least exp(−d) times the uncertified fraction.

Each certified assignment consumes an interval of length d of actual idleness immediately preceding it. Such intervals are disjoint on each server since their right endpoints are assignment times. In a stationary unit of time their expected coverage summed over servers equals d times the certified assignment rate, by integration over interval endpoints. The expected total idle capacity is N(1−λ). Indeed, stationarity equates aggregate departure and arrival rates, while the clock compensators equate departure rate to expected busy capacity. For rate conservation without assuming finite mean queue length, apply stationary level crossing to each individual queue across each integer level and sum the resulting equalities by monotone convergence. Thus the certified fraction is at most (1−λ)/(λd). This proves (1).

## Construction at and below the boundary

Choose C=(1+λ)/(2λ), so 1<C<1/λ. Let k be the smallest integer with k⁴≥N³, and put m=N−k. For all sufficiently large N, Ck/N<1 and m>0. Independently send each arrival directly to a reserve of k servers with probability Ck/N. Offer the other arrivals to a pool of m primary servers. Each idle primary sends one token exactly when its service finishes. It becomes eligible when that token arrives d units later. Consume the token immediately on assignment. An available token guarantees that no job is present. If all primary servers lack tokens, send this arrival to the reserve. Choose reserve destinations independently and uniformly. The reserve gives no feedback. For the finitely many small N where the construction or its stability estimate does not apply, independent uniform routing makes each queue an ordinary stationary M/M/1.

The primary stream is Poisson of rate λ(N−Ck). An accepted primary occupies its token slot for a holding time with distribution Exp(1)+d. These holding times are independent. Thus the primary slot process is exactly the classical M/G/m/m loss system. The overflow is routed into ordinary infinite buffers. No job departs unserved. The stationary probability of overflow for a primary offer is the Erlang loss formula

    B = P(X=m)/P(X≤m),   X ~ Poisson(a),   a=λ(N−Ck)(1+d).

This follows from Erlang loss insensitivity and Poisson arrivals seeing time averages. The stationary primary process and its overflow process are ergodic (the loss system regenerates at the empty state). [Erlang loss insensitivity](https://doi.org/10.1287/mnsc.41.6.1107)

Suppose λ(1+d)≤1. Then a≤N−Ck and m−a≥(C−1)k. Chebyshev gives P(X≥m)≤h with h=N/((C−1)²k²). For large N, h≤1/2, so B≤h/(1−h)≤2h. The arrival rate into each reserve queue is

    r = Cλ + λ(N−Ck)B/k ≤ Cλ + 2λ N²/((C−1)² k³).

Since k≥N^(3/4), the excess above Cλ is at most a constant times N^(−1/4), and Cλ<1. This verifies reserve stability even at λ(1+d)=1. More explicitly, the incoming work of each reserve server is a stationary ergodic marked point process with mean rate r<1. The supremum over s≥0 of incoming work in (−s,0] minus s is finite almost surely by the ergodic theorem and local finiteness. This backward workload construction gives simultaneous finite stationary workloads for all k servers, without assuming independent or Poisson overflow. The underlying marked arrivals are locally finite with positive unit-mean service times, and negative long-run workload drift gives finite busy periods into the past, hence finite queue lengths.

Only reserve assignments can wait, so p_N≤Ck/N+(1−Ck/N)B→0. This proves achievability for all sufficiently large integers N.

## Heterogeneous deterministic delays

For a fixed finite collection of types j, let type j have n_j servers, reporting delay d_j>0, and exponential service rate μ_j>0. Assume n_j/N→α_j>0. Define c_j=μ_j/(1+μ_j d_j) and the aggregate certified capacity K_N=Σ_j n_j c_j. Feed the system at rate Λ_N=θ K_N for a fixed θ>0 below physical capacity (Λ_N<Σ_j n_j μ_j). The sharp criterion for vanishing stationary waiting probability is θ≤1.

For the converse, let r_i and u_i be the total and uncertified assignment rates at server i of type j. Its idle fraction is 1−r_i/μ_j, so d_j(r_i−u_i)≤1−r_i/μ_j. Consequently r_i≤c_j+b_j u_i with b_j=μ_j d_j/(1+μ_j d_j). At a tagged arrival, reveal all other service clocks, service clock i through −d_j, external arrivals, and routing randomness. Reinstate the routed system through the tagged arrival from this information. The dispatcher receives no information about server i after −d_j, so all of its decisions can be reconstructed without the hidden increments at i. Other servers' queue lengths are generated by their revealed clocks and these past decisions. Thus Λ_N p_N≥Σ_i exp(−μ_j d_j)u_i. Summing yields

    p_N ≥ max(0, 1−1/θ) / max_j [b_j exp(μ_j d_j)].

For θ≤1, independently split the input among types with probabilities n_j c_j/K_N. Each type receives an independent Poisson stream of rate θ n_j c_j. In time units of its mean service duration this type has normalized load λ_j=θ/(1+μ_j d_j)<1 and delay μ_j d_j. Apply the homogeneous construction separately and sum the type-specific waiting probabilities with their arrival weights. Every type grows and their number stays fixed, so the combined probability vanishes. In these units the limiting capacity per server is Σ_j α_j c_j.

## Attribution, scope and verification

Lipshutz lists four directions. This result answers a precise stationary waiting-probability question within directions (i), (iii), and the deterministic heterogeneity part of (iv). It uses immediate dispatch, hidden exponential job sizes and deterministic observation delays. Separate questions concern heavy-traffic diffusion limits, performance for random or state-dependent delays, and convergence of the *mean duration* of waiting. [Original open problems, p. 306](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0045)

Litvak and Yechiali studied a central waiting room with delayed completion reports and compared its performance with static routing. Their enlarged service-time construction anticipates the service-plus-delay calculation for the primary pool. Van der Boor, Zubeldia and Borst studied zero waiting under a constraint on message frequency. Zhou, Shroff and Wierman studied the fixed-server heavy-traffic limit using local estimates. Anselmi and Doncel used an Erlang loss pool and helper resources for jobs that require multiple servers simultaneously. These are antecedents to ingredients of the construction. The converse above bounds every immediate, nonanticipating dispatch rule under a hard time lag, even with unlimited memory and message rate. [Litvak and Yechiali](https://doi.org/10.1023/A:1021812816979) · [Van der Boor et al.](https://www.sciencedirect.com/science/article/pii/S0167637720300547) · [Zhou et al.](https://arxiv.org/abs/2002.08908) · [Anselmi and Doncel](https://arxiv.org/abs/2409.18557)

The companion script checks finite rational certificates, including two independent evaluations of Erlang blocking and the boundary estimates. The stochastic and asymptotic arguments are given in the proof above.
