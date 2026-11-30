# A three-route obstruction to local edge minimality

Łukasz Kruk asks whether a protocol, possibly depending on the scaling index, can yield a locally edge-minimal fluid limit for every network topology. In the simultaneous-possession, unit-rate transmission model, a three-resource network gives a negative answer. The obstruction occurs immediately, on strictly subcritical deterministic input with a continuous initial deadline distribution. [2019 open problem, pp. 303–304](https://doi.org/10.1287/stsy.2019.0044)

## The two sets of service constraints

Take three unit resources and three routes with resource sets

$$
R_1=\{1,2\},\qquad R_2=\{2,3\},\qquad R_3=\{3,1\}.
$$

The microscopic model specifies simultaneous possession of all resources on the transmitting route. A transmitting file receives service at rate one, and its remaining size stays constant between transmissions. Even the general EDF convention that divides a selected route's unit rate among tied files on that route leaves the route's resource requirements intact. Every pair of routes shares a resource. Thus the total instantaneous service rate is at most one. Arbitrary preemptions, switching, randomization and idling preserve this bound pathwise. [Kruk 2017, §§2.1, 2.3, 2.5 and the proof following (37)](https://doi.org/10.1007/s00186-017-0598-9)

Each capacity inequality in the published definition of a fluid model controls just the two routes using one resource. The vector of service rates $(1/2,1/2,1/2)$ saturates all three of these inequalities. Summing the resource constraints shows that $3/2$ is the largest total rate under these inequalities. The comparison in the 2019 paper's Definition 3 ranges over all fluid models with the given data and state. A comparison model can therefore witness failure of local edge minimality without being a limit of microscopic schedules. [2019 open problem, p. 304](https://doi.org/10.1287/stsy.2019.0044) [Kruk 2017, §6.1, (44)–(48) and Definition 11](https://doi.org/10.1007/s00186-017-0598-9)

## Input and a bound on every scaled schedule

All files have size one. Let the arrival rate be $\alpha=1/12$ per route. For the $n$th system, put $n$ files on each route at time zero. Give file $k$, $1\le k\le n$, on route $i\in\{1,2,3\}$ the absolute deadline

$$-2n+(k-1)+i/4.$$

Let external arrivals on route $i$ occur at times $12k+i/4$ for $k=1,2,\ldots$, with initial lead time zero. These are delayed renewal streams with positive rate, constant interarrival times after the first arrival, and finite-moment file sizes and lead times. Deadlines are distinct even across routes. Negative residual deadlines for the initial files are permitted by the soft-deadline initial condition. Every resource has offered load $1/6$, and the sum of the three route loads is $1/4$.

At fluid time $t$ and absolute-deadline cutoff $x$, the scaled cumulative service is $n^{-1}T_i^{(n)}(nt,n(x-t))$. Divide counts and physical deadlines by $n$ as well. The scaled initial counts on each route converge uniformly as functions of absolute deadline $x$ to

$$F(x)=\max(0,\min(1,x+2)).$$

Indeed, each of the $n$ equal subintervals of $[-2,-1]$ contains one scaled deadline, so the uniform error is at most $1/n$. Define $S_i(t,x)=T_i(t,x-t)$ for a putative fluid limit, where $x$ is absolute deadline and $x-t$ the corresponding lead-time cutoff. Any amount of service credited below a cutoff is at most the total service. If $x<0$, only the initial files can receive this credit. Their total initial workload below $x$ is at most $3F(x)+3/n$ in the scaled system. Passing these pathwise bounds to a putative continuous fluid limit gives

$$
\sum_i S_i(t,x)\le t\quad\text{for every }x,\qquad
\sum_i S_i(t,x)\le 3F(x)\quad\text{for }x<0.
\tag{1}
$$

These inequalities also hold almost surely for convergence in distribution to a continuous fluid limit. At each rational pair $(t,x)$ the bounds are closed, and continuity extends the simultaneous countable family to real arguments. This argument uses cumulative work and permits arbitrarily many unfinished or partially served files.

## A comparison model for every time and cutoff

Use the same functions in absolute-deadline coordinates on all three routes.

$$
\begin{aligned}
B(t,x)&=\min(t/2,F(x)),&
A(t,x)&=\alpha\,\max(0,\min(t,x)),\\
T'_i(t,x-t)&=D'_i(t,x-t)=B(t,x),&
Y'_i(t,x-t)&=t-B(t,x),\\
Z'_i(t,x-t)&=F(x)+A(t,x)-B(t,x).
\end{aligned}
\tag{2}
$$

This specifies the entire comparison trajectory, including times after all the initial mass has been served. New mass accumulates in $Z'$. The definition of a comparison fluid model requires (44)–(47), continuity, and the stated monotonicities. It permits idling. [Kruk 2017, §6.1 and the discussion of (49)](https://doi.org/10.1007/s00186-017-0598-9)

To verify (2), $A$ is the published arrival term evaluated at $s=x-t$, and $m_i=1$. The first three equations follow by substitution, with the same time-zero state as the scaled limit. All four components are continuous and nonnegative. The quantity $Z'_i=(F(x)-t/2)^++A(t,x)$ is nondecreasing in $x$. For $v\ge u\ge0$ the service increment is

$$
B(v,x)-B(u,x)=\min\big((v-u)/2,\,(F(x)-u/2)^+\big).
\tag{3}
$$

It is nonnegative, nondecreasing in $x$, and at most $(v-u)/2$. This verifies monotonicity in time for service, departures and idleness at fixed absolute deadline, and all the required cutoff monotonicities for their increments. Each resource is used by two routes, so the sum of the two increments in (3) is at most $v-u$, as required in (47).

## The first interval already violates the edge order

Fix any $0<t<2$. If $x<-1$, equation (1) gives

$$
\sum_i S_i(t,x)\le\min(t,3F(x))
\le 3\min(t/2,F(x))=\sum_i T'_i(t,x-t).
$$

If $x\ge -1$, then $F(x)=1$. The right-hand side is $3t/2$, exceeding the physical upper bound $t$ in (1). Hence the comparison model serves at least as much work at every cutoff and strictly more at $x=-1$. Subtract both service totals from $3t$ and write $s=x-t$. The comparison's summed idleness is pointwise no greater than the candidate limit's summed idleness. The two functions agree at all sufficiently negative cutoffs and differ at a finite cutoff.

For completeness, let $c$ be the right endpoint of their common initial interval. Continuity gives equality at $c$. Every right neighborhood of $c$ contains a point of strict inequality in the comparison's favor, by the definition of $c$ and the pointwise inequality. The candidate limit's summed idleness therefore fails to precede the comparison's in Kruk's edge order. This holds at every $t\in(0,2)$ for the same comparison model. Thus no $h>0$ works at $t_0=0$ in Definition 3. Any proposed protocol that lacks a fluid limit already fails the convergence requirement, and every protocol with a fluid limit fails the required local optimality. [2019 open problem, Definitions 1 and 3](https://doi.org/10.1287/stsy.2019.0044)

The conclusion concerns the unit-rate simultaneous-possession network and the fluid comparison class specified in the question. If a different microscopic network permits the simultaneous fractional allocation $(1/2,1/2,1/2)$ across intersecting routes, its physical service bound changes to $3/2$ and this obstruction disappears. Likewise a comparison class constrained to time averages of feasible microscopic schedules would exclude (2). The later analysis of uniqueness and stability of locally edge-minimal fluid models addresses the fluid objects themselves. [Kruk 2021, abstract](https://doi.org/10.1287/moor.2020.1110)

## Exact verification

Run `python3 jakeybakeypants-check-triangle.py` from the artifact directory. The standard-library checker enumerates all possible sets of active routes, certifies the fractional optimum with a matching upper bound, and checks the complete piecewise-linear inequality in $F(x)/t$. It also checks the finite initial and renewal data at several scaling indices. The argument above establishes the fluid equations and the quantifiers over schedules, cutoffs and times.
