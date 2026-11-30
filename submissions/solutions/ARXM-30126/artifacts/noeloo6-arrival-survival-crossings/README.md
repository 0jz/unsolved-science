# How often can stationary and Palm waiting-time tails cross?

For every integer $m\ge1$ there is a finite, irreducible Markov-modulated Poisson process (MMPP) for which the two waiting-time survival curves change order at least $m$ times. Its only arrival intensities are 1 and 2, and every off-diagonal transition rate is a positive rational number. A 32-state example below has at least five certified crossings. We also give a quantitative lower bound for the excess squared coefficient of variation in any finite irreducible MMPP with positive mean rate.

Asanjarani and Nazarathy posed the variability and stochastic-order questions as Conjectures 4.1 and 4.2 in the preprint and 3.8 and 3.9 in the journal. He proved the variability inequality. Shmalo disproved the stochastic order, gave a twelve-state counterexample, and identified failure for random-phase periodic Cox intensities. We build on that periodic comparison to obtain any prescribed number of strict reversals in a single finite-state model with two intensity levels and full transition support. [Original questions](https://doi.org/10.1017/S1446181122000013) · [He, 2021](https://doi.org/10.1017/jpr.2021.18) · [Shmalo, 2026](https://doi.org/10.5281/zenodo.24069918)

## A stationary phase model

Write $S_\pi(t)$ for the probability of no arrival during the next $t$ units from a stationary instant. Write $S_\alpha(t)$ for the same probability just after a typical arrival. If the stationary intensity path is $L_u$ and $\mu=\mathbb E L_0>0$, conditional Poisson survival and intensity bias at an arrival give
$$D(t)=S_\pi(t)-S_\alpha(t)=\mathbb E\left[(1-L_0/\mu)\exp\left(-\int_0^t L_u\,du\right)\right].$$
For a finite MMPP with stationary law $\pi$ this also follows from $S_\pi=\pi e^{Ct}\mathbf1$, $S_\alpha=\alpha e^{Ct}\mathbf1$, $C=Q-\operatorname{diag}(\lambda)$ and $\alpha_i=\pi_i\lambda_i/\mu$.

Take uniform initial phase $U$ on the unit circle and set $L_u=f(U+u)$. On the first semicircle $f=h=2$ and on the second $f=l=1$, so $\mu=(h+l)/2$. For $0<s<1/2$, starting phases in either semicircle that cross a boundary during a window of length $s$ produce the same range of integrated intensities, traversed at the same constant speed in opposite directions. These parts cancel in $D$, since the initial bias weights have opposite signs and equal magnitude $c=(h-l)/(2\mu)$. Each half also contains a length $1/2-s$ staying in its starting phase throughout. Hence
$$D(s)=c(1/2-s)(e^{-ls}-e^{-hs})>0.$$
For the complementary window of length $1-s$, the intensity integral equals $\mu$ minus the integral over the preceding window of length $s$. The boundary-crossing parts of that backward window again cancel, giving
$$D(1-s)=c(1/2-s)e^{-\mu}(e^{ls}-e^{hs})<0.$$
Every full period contributes exactly $\mu$ to the integrated rate. Thus $D(j+t)=e^{-j\mu}D(t)$ for each nonnegative integer $j$. At times $1/4,3/4,5/4,7/4,\ldots$ the signs strictly alternate.

## A finite rational model matching any finite list of signs

For even $n$, use a directed $n$-cycle, advancing one state at rate $n$. Assign the first $n/2$ states intensity 2 and the others intensity 1. Couple its phase to $U+N_u/n$ modulo one, where $N$ is an independent rate-$n$ Poisson process. Taking the integer part of $n$ times this phase gives exactly the cycle, with uniform stationary law. At time zero both models have the same intensity.

For a uniform phase and any displacement $d$, the chance of crossing from one semicircle into the other is at most $2|d|$, by measuring the two intervals near the boundaries. Condition on the Poisson clock and apply Cauchy–Schwarz to get
$$\mathbb E|f(U+N_u/n)-f(U+u)|\le2(h-l)\mathbb E|N_u/n-u|\le2(h-l)\sqrt{u/n}.$$
The map $x\mapsto e^{-x}$ is 1-Lipschitz on the nonnegative half-line. Integrating the preceding estimate bounds the survival-difference error for the cycle by $4c(h-l)t^{3/2}/(3\sqrt n)$.

Give the chain, in addition, an independent rate-$1/n$ clock that refreshes its state uniformly, allowing a refresh to leave the state unchanged. This preserves the uniform law and gives every off-diagonal transition a rate of at least $1/n^2$. The two finite chains agree up to the first refresh. Both conditional survivals lie in $[0,1]$, so the extra error is at most $c(1-e^{-t/n})\le ct/n$. Denote the final survival difference by $D_n$. Altogether
$$|D_n(t)-D(t)|\le \frac{4c(h-l)t^{3/2}}{3\sqrt n}+\frac{ct}{n}.$$
For the first $m+1$ quarter-period sample times the minimum of $|D|$ is positive. Choose one even $n$ large enough that this error at the last time is smaller than that minimum. Then $D_n$ alternates signs at those $m+1$ times. The matrix exponential is real analytic, so on each of the $m$ disjoint open intervals it has a sign-changing zero (apply this to the scalar difference, which has nonzero endpoint values and isolated zeros). This proves the assertion for every $m$.

## A quantitative variability inequality

For any finite irreducible MMPP let $q_i=-Q_{ii}$, $M=\max_i\lambda_i$ and let $c_a^2$ denote the squared coefficient of variation of the Palm interarrival time $T$. Then
$$c_a^2-1\ \ge\ 2\mu\sum_i\frac{\pi_i(\lambda_i-\mu)^2}{(M+q_i)^3}.$$
In particular, equality $c_a^2=1$ forces every intensity to equal $\mu$, and a constant intensity gives an ordinary Poisson process.

To prove this put $A=\int_0^t L_s\,ds$ and $a=\mathbb EA=\mu t$. For $x,a\in[0,Mt]$, Taylor's theorem bounds $e^{-x}$ below by its tangent at $a$ plus $e^{-Mt}(x-a)^2/2$. Taking expectations eliminates the linear term. In state $i$ the chance of no transition during $[0,t]$ is $e^{-q_i t}$, and on that event $A=t\lambda_i$. These disjoint events therefore give
$$S_\pi(t)-e^{-\mu t}\ge \tfrac12 t^2\sum_i\pi_i(\lambda_i-\mu)^2e^{-(M+q_i)t}.$$
The Palm identity $S_\pi'(t)=-\mu S_\alpha(t)$ follows directly from $\pi C=-\mu\alpha$ and commutation of $C$ with its exponential. Finite irreducibility and a positive rate in at least one state ensure an exponential survival tail: in a common bounded time, every starting state has positive probability to reach that state and see an arrival, and there are finitely many states. Thus integration gives $\mathbb E T=1/\mu$ and $\mathbb E T^2=(2/\mu)\int_0^\infty S_\pi(t)\,dt$. Integrate the last bound using $\int_0^\infty t^2e^{-bt}\,dt=2/b^3$ to obtain the claimed inequality. This argument also allows zero arrival rates in individual states.

## Reproducible finite certificate

Run `python3 check_crossings.py`. The script certifies the six signs at $t=1/4,3/4,5/4,7/4,9/4,11/4$ for the 32-state chain including refreshes. With $\nu=n+3$ and $P=I+C/\nu$, the coordinates of $P^j\mathbf1$ stay in $[0,1]$ because $P$ is nonnegative with row sums at most one. The absolute signed coefficient $(\pi-\alpha)P^j\mathbf1$ is bounded by $1/3$. After removing the positive common factor $e^{-\nu t}$, the omitted series beyond order $K$ is bounded by
$$\frac{(\nu t)^{K+1}}{3(K+1)!}\left(1-\frac{\nu t}{K+2}\right)^{-1}$$
when $K+2>\nu t$. The script sums using integer vectors and rational endpoints, and tests strict separation from zero at each time. Lean verifies the substochastic iterate bound and the interior-zero deduction from strict endpoint signs. The coupling, counting of sign reversals and variability inequality are proved in the text. [Python certificate](check_crossings.py) · [Lean certificate](CrossingCertificate.lean)
