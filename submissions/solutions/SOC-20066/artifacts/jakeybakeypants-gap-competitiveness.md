# Constant-gap SRPT has unbounded mean-response-time ratio

## Question and model

Scully asks whether shortest remaining processing time (SRPT) with a constant preemption gap is competitive with the optimal policy for known job sizes. We give a negative answer for a uniform multiplicative comparison of stationary mean response times. The scheduler can optimize the gap separately for every input law and arrival rate. [Scully (2019), p. 311](https://ziv.codes/scully_open_2019/scully_open_2019.pdf)

Consider one unit-speed server, Poisson arrivals, exact sizes known on arrival, and preempt-resume service. Interrupting an unfinished job costs one time unit during which useful service stops. Dispatch after completion is free. Gap-SRPT chooses a job of least remaining size at each dispatch. It immediately interrupts the running job when an alternative has remaining size smaller by strictly more than the fixed gap $p>1$. Ties may be broken arbitrarily. Write $M_p(B)$ for the stationary mean response time, assigning value infinity in the absence of a finite stationary mean. Write $M_*(B)$ for the infimum over nonanticipating policies with the same information and overhead.

The interruption charge is paid on pause, with free resumption. Ramakrishna, Peng and Scully explicitly identify this as Görg's convention. In the 2019 note, Scully likewise writes the capacity condition using the preemption rate times mean preemption time. [Ramakrishna, Peng and Scully (2026), section 1.3.1](https://arxiv.org/html/2605.01522v1#S1.SS3.SSS1) · [Scully (2019), p. 312](https://ziv.codes/scully_open_2019/scully_open_2019.pdf)

**Theorem.** For a positive integer $B$, take two independent Poisson streams.

| Class | Arrival rate | Intrinsic service |
| --- | ---: | ---: |
| Short | $4$ | $s=1/32$ |
| Long | $\lambda_L=1/(4B)$ | $B$ |

Their superposition gives an M/G/1 with a two-point size law and intrinsic load $3/8$. For every $B$,

$$
 \inf_{p>1} M_p(B)\ \ge\ 9B/544,\qquad
 M_*(B)<3,\qquad
 \inf_{p>1} M_p(B)/M_*(B)\ \ge\ 3B/544 .
$$

The ratio can therefore exceed any prescribed constant at the same intrinsic load. Every family member admits a stable gap policy, for example $p=B+1$.

## 1. Necessary overhead and blocking under a constant gap

Fix $B,p$ and suppose the gap policy has finite stationary mean response time. Set $h=\min(B,p+s)$. Each completed long job spends exactly $B-h$ units of useful service above remaining size $h$, possibly in pieces. The stationary fraction of time spent doing such work is $\lambda_L(B-h)$. This is the stationary occupation formula obtained by assigning the service intervals to their arriving job and integrating their lengths. Finite mean response ensures eventual completion and finite mean population. The same occupation calculation for all intrinsic work gives intrinsic busy fraction $3/8$.

Poisson arrivals see time averages (PASTA), so short arrivals during such useful service have rate $4\lambda_L(B-h)$. Each forces a distinct interruption with one full unit of overhead. These overhead intervals and useful service occupy disjoint server time. Consequently,

$$
 3/8+4\lambda_L(B-h)\le1,\qquad h\ge 3B/8 .
$$

There is at most one unfinished long job that has received any service. To prove this invariant from the empty state, consider a long job after any positive service. Its remaining size is strictly below $B$, so a fresh long arrival cannot interrupt it. At a dispatch any partially served long job ranks ahead of every untouched long job. Thus an untouched long job cannot start until its partially served predecessor finishes. Starting from empty is the usual stable M/G/1 construction. Equivalently, the suffix argument also follows directly from shortest-remaining-size dispatch and the fact that a waiting job's gap relative to a running job can only shrink.

Once a long job is serving its last $h$ units, it runs to completion. Long arrivals cannot interrupt it and every short arrival has size $s$, so the strict gap test fails. A queued short already present cannot newly pass the test as the long job shrinks. These observations also cover the case $B=h$.

A short arrival during this uninterrupted suffix must wait at least its residual length. The time integral of the residual length in each suffix is $h^2/2$. The stationary occupation formula and PASTA therefore give

$$
 \mathbb E[T_s]\ge\lambda_L h^2/2\ge 9B/512 .
$$

Shorts account for $4/(4+1/(4B))\ge16/17$ of all arrivals. Thus $M_p(B)\ge9B/544$. This bound holds also when $M_p(B)$ is infinite.

## 2. An admissible policy with bounded mean

Serve shorts exhaustively in arrival order. When the short queue is empty, serve the oldest unfinished long job. Divide each long job into $B$ consecutive units of intrinsic service. During such a unit, let arriving shorts queue. At the end of the unit, interrupt an unfinished long job if shorts are waiting, paying one unit of overhead. If the long job has completed, dispatch freely. When the short queue drains, the oldest long job starts or resumes immediately. This rule is causal and work-conserving outside charged overhead.

**Stability and long response.** Couple the system from empty to an ordinary work-conserving M/G/1 on the same arrivals with service requirements $s$ and $2B$. Credit each arriving long job with $B$ units of potential overhead, one per unit of intrinsic service. At each service unit boundary, discard the corresponding credit if no interruption occurs. Otherwise spend it over the interruption. Define total potential to be outstanding intrinsic work plus unspent credits, including the balance of an active interruption. In both systems, work jumps by the same amount at each arrival. While positive the potential decreases at unit speed, with extra downward jumps when credits expire. It stays at most the ordinary reflected workload and is zero whenever that workload is zero. The ordinary queue has load $\rho'=1/8+1/2=5/8$. Its empty epochs give finite-mean regeneration cycles for the coupled process and a stationary construction.

The Pollaczek–Khinchine workload formula gives the ordinary queue's mean stationary pre-arrival workload,

$$
 \mathbb E[V]=\frac{4s^2+\lambda_L(2B)^2}{2(1-\rho')}
             =\frac43(B+1/256).
$$

The tagged long job departs by the next time the ordinary system empties. Given the workload $V+2B$ immediately after its arrival, the expected time to empty is $(V+2B)/(1-\rho')$. Indeed, an initial $x$ units of work directly generates new work of mean $\rho'x$. Summing the subsequent generations gives $x\sum_{k\ge0}(\rho')^k=x/(1-\rho')$. Future independent Poisson increments permit this calculation at the tagged arrival. By PASTA for the long stream,

$$
 \mathbb E[T_L]\le 80B/9+1/72 .
$$

**Short response.** Index shorts by arrival order, with arrival times $a_i$. For tagged short $n$, let $i$ be the first short in its current period of positive short population, counting those waiting or in service. This period has a beginning by the preceding regeneration argument. After $a_i$, short service can initially be blocked for at most two units, one unfinished long service unit and one interruption. Short service then proceeds without interruption until the short population empties. Consequently the departure time $D_n$ satisfies

$$
 D_n\le 2+a_i+(n-i+1)s
     \le 2+\sup_{j\le n}\bigl(a_j+(n-j+1)s\bigr)=2+D_n^0 .
$$

Here $D_n^0$ is the departure time in an isolated FCFS short-only queue on the same short arrivals, by the FCFS completion recursion. Subtracting $a_n$ and applying the workload formula to the short-only queue gives

$$
 \mathbb E[T_s]\le 2+s+\frac{4s^2}{2(1-4s)}=911/448 .
$$

Weight the two class means by their arrival rates. The policy's overall mean satisfies

$$
 \frac{4\mathbb E[T_s]+\lambda_L\mathbb E[T_L]}{4+\lambda_L}
 \le \frac{911}{448}+\frac59+\frac{1}{1152B}<3\qquad(B\ge1).
$$

This gives the claimed bound for the optimum and finishes the proof.

## Prior work and verification

Görg analyzed overhead-aware SRPT, including the choice of gap. Scully and Harchol-Balter later analyzed service checkpoints as a scheduling mechanism. Ramakrishna, Peng and Scully derive response transforms for class-based preemptive priority. The theorem here establishes divergence of the response-time ratio for optimized constant gaps under a fixed intrinsic load. It resolves the known-size competitiveness question in the 2019 note. The overarching optimal-policy characterization and the note's unknown-size questions are separate open problems. [Görg (1986)](https://doi.org/10.1109/TCOM.1986.1096548) · [Scully and Harchol-Balter (2021), section 5](https://arxiv.org/abs/2110.11579) · [Ramakrishna, Peng and Scully (2026)](https://arxiv.org/abs/2605.01522)

The companion Python checker verifies the exact coefficient inequalities for all positive integers $B$ and constructs a witness size for any requested positive integral ratio. The occupation, coupling and busy-period arguments above give the probabilistic proof. [M/G/1 workload formula](https://web.stanford.edu/class/ee384x/EE384X/handouts/H10.pdf)
