# A stable two-server queue without total-variation convergence

**ARXM-30039 · unbowedgod**

This counterexample answers the conjecture in §1.1 of [*Some Open Problems Related to Stability*](https://arxiv.org/abs/0909.0462v1). In a two-server FCFS queue with positive, bounded, stationary ergodic input and strictly subcritical load, the workload vectors started empty stay at total-variation distance at least $1/2$ from the minimal stationary law at every finite arrival.

## Stationary ergodic input

Let $x$ have Haar probability on $\mathbb R/\mathbb Z$, and let the initial phase be uniform on $\{A,B\}$ independently of $x$. Set $\theta=\sqrt 2\bmod 1$ and $a(x)=(1+\{x\})/2$, where $\{x\}$ is the representative in $[0,1)$. Drive the arrivals by the invertible map

$$
T(A,x)=(B,x),\qquad T(B,x)=(A,x+\theta).
$$

The map preserves the product law. An invariant measurable set has identical phase sections because of the first transition, and the common section is invariant under the irrational rotation because of the second transition. By ergodicity of the rotation it has measure zero or one. Hence $T$ is ergodic, and the observed sequence of service times and following interarrival times is stationary and ergodic.

From the current phase and circle coordinate, take

$$
(\sigma,t)=
\begin{cases}
(a(x)+2,\ a(x)), & (A,x),\\
(a(x)+3,\ 3), & (B,x).
\end{cases}
$$

The times are positive and bounded since $1/2\le a(x)<1$. For each $x$, over its $A,B$ pair of arrivals, total service is $2a(x)+5$ and twice the total interarrival time is $2a(x)+6$. The equal phase weights give $\mathbb E[\sigma]-2\mathbb E[t]=-1/2$, satisfying the load condition in §1.1.

## Queue evolution and its minimal stationary law

Use the sorted Kiefer–Wolfowitz update

$$
K_{\sigma,t}(w_1,w_2)=\operatorname{sort}
\big(\max(0,w_1+\sigma-t),\ \max(0,w_2-t)\big).
$$

From a phase $A$ workload $(0,b)$ with $0\le b\le 1$, the two updates at coordinate $x$ are

$$
(0,b)\ \longmapsto\ ((b-a(x))_+,2)\
\longmapsto\ (0,\max(b,a(x))).
$$

In the first update the new workload $2$ is larger than $b-a(x)$. In the next update its remaining workload is zero because the interarrival time is $3$. The other coordinate becomes $(b-a(x))_++a(x)=\max(b,a(x))$.

This yields a stationary solution $V$ given by

$$
V(A,x)=(0,1),\qquad V(B,x)=(1-a(x),2).
$$

Applying the update at a state $s$ to $V(s)$ gives $V(Ts)$, so its law $\pi$ is stationary. To see minimality, fix an endpoint $(A,x)$. Start empty $k$ full blocks earlier at $(A,x-k\theta)$. The workload at the endpoint is

$$
\left(0,\ \max_{1\le j\le k}a(x-j\theta)\right).
$$

The backward orbit is dense, so for every $c<1$ some $a(x-j\theta)>c$. These finite backward workloads tend to $(0,1)$, and an extra phase $A$ update gives the limit $(1-a(x),2)$ at an endpoint in phase $B$. Each update is coordinatewise monotone. Thus the backward workloads from empty increase with the horizon and are bounded above by $V$. The full-block subsequences reach the bound in the limit, so $V$ is the backward limit and $\pi=\pi_{\min}$.

## Total-variation gap

Use the Borel event $E=\{(0,1)\}$. Under $\pi_{\min}$ its probability is $1/2$ because it occurs exactly in phase $A$. In every finite run from empty, each phase $A$ workload has second coordinate strictly below $1$. Every complete block takes a maximum of two numbers strictly below $1$, and a run started empty in phase $B$ first enters phase $A$ at $(0,a(x))$. In phase $B$ the second coordinate is $2$ after an update from phase $A$, or $0$ at an empty start. Consequently $\Pr(W_n\in E)=0$ for every $n$, whereas $\pi_{\min}(E)=1/2$. This one event gives the asserted lower bound for the supremum in the conjecture.

## Verification and literature

Solution.lean checks ergodicity of the observed input shift, positivity and integrability of both times, strict load, the sorted recursion from the empty state, minimality among nonnegative stationary solutions, and the probability gap. The Python verifier checks block updates and both initial phases in $\mathbb Q(\sqrt 2)$ using exact arithmetic. Run from the directory containing unsolved-science/ and work/.

~~~sh
python3.14 unsolved-science/tools/lean_check.py work/ARXM-30039/Solution.lean
python3.14 work/ARXM-30039/verify.py
~~~

The counterexample uses the hypotheses of the 2009 statement. The related 2022 paper *Convergence in the total variation norm in multiserver queues* was located by DOI, and its full text was unavailable for comparison. Priority is therefore undetermined. [2022 paper](https://doi.org/10.1007/s11134-022-09807-1)
