# An inverse transform for the age-dependent unreliable-machine model

Remark 1 in Gupur's paper asks for the inverse time-Laplace transforms of (3.13) and (3.14) for general rates. Both inverses are translated renewal measures. Comparing them with (3.6)–(3.11) reveals a missing initial-atom term in (3.14). The formulas below give both the literal inverses and the solution of the transport equations with the two unit inputs counted in the source. They apply to arbitrary nonnegative locally integrable age-dependent rates. [Gupur, Remark 1 and equations (1.1)–(1.5), (3.6)–(3.14)](https://arxiv.org/pdf/2405.11510)

## Kernels for one operating and repair cycle

Let $\lambda$ be the failure rate during processing, $\mu$ the completion rate during processing, and $\eta$ the repair rate. Define the survival functions and transition densities for age $x\ge0$ by
$$L(x)=\exp\left(-\int_0^x(\lambda+\mu)\right),\quad E(x)=\exp\left(-\int_0^x\eta\right),\quad a(x)=\lambda(x)L(x),\quad b(x)=\eta(x)E(x).$$
Regard $a,b$ as measures with the indicated Lebesgue densities. Write $*$ for causal convolution, $K=a*b$, $K^{*0}=\delta_0$, and
$$U=\sum_{j=0}^\infty K^{*j}.$$
Here $K$ describes a failure followed by a repair, and the $j$th term describes $j$ completed cycles. For a measure $V$, let $T_xV$ be its translation by $x$ into $[x,\infty)$.

**Convergence and error.** Each of $a,b$ has total mass at most one, by integration of the survival derivative. Neither has an atom at zero. For every real $s>0$ it follows that $r_s=\widehat a(s)\widehat b(s)<1$. Consequently the series converges in the measure norm $\|V\|_s=\int e^{-st}|V|(dt)$. On $[0,T]$, truncation after $j=N$ has total variation error at most $e^{sT}r_s^{N+1}/(1-r_s)$. The argument also covers rates that vanish on intervals and gives a way to choose a finite truncation for a prescribed accuracy. No transform inversion integral is required.

## Inverses at each positive age

For $x>0$, write the time variable as a measure to retain the characteristic atom at $t=x$. Under the unit-mass convention for the endpoint Dirac integral used in (3.8), the literal inverses of the printed equations are
$$p_1^{\rm print}(x,dt)=2E(x)\,T_x(a*U)(dt),\qquad
p_0^{\rm print}(x,dt)=L(x)\,T_x(2U-\delta_0)(dt).$$
For the transport equations with the initial unit atom and the additional boundary unit pulse counted separately, the result is
$$p_1(x,dt)=2E(x)\,T_x(a*U)(dt),\qquad p_0(x,dt)=2L(x)\,T_xU(dt).$$
The discrepancy in state 0 is exactly $L(x)\delta_x(dt)$. The factor of two agrees with the coefficient of the traveling atom in the paper's constant-rate derivation (page 10). For a single newly started machine with its initial atom specified just once, replace the common coefficient two in the transport solution with one.

**Derivation.** Put $A=\widehat a(s)$ and $B=\widehat b(s)$. At positive age the inner integral against $\delta_0$ in (3.6) equals one. If $u,v$ are the effective entries to the operating and repair states, the characteristic factors in the transforms are $L(x)e^{-sx}u$ and $E(x)e^{-sx}v$. The balance equations are $u=2+Bv$ and $v=Au$. The two in the first equality is the sum of the initial characteristic and the boundary impulse. Thus $u=2/(1-AB)$, $v=2A/(1-AB)$. Expanding the geometric series and translating gives the transport solution. Equation (3.13) has precisely coefficient $v$. Direct simplification of (3.14) gives $1+Bv$ as its coefficient, whereas (3.10) includes the additional initial-characteristic term. Since $1+Bv=2/(1-AB)-1$, the two displayed literal inverses follow. Weighted measure convergence justifies every transform operation, and injectivity on causal measures finite in that norm gives uniqueness. [Lean check of the algebra](BoundarySystem.lean)

## Fixed-time solution and boundary conditions

For any bounded continuous age test function $\phi$, with total corner injection $M$, the solution at time $t>0$ is
$$\int\phi(x)\,p_0(dx,t)=M\int_{[0,t]}\phi(t-y)L(t-y)\,U(dy),$$
$$\int\phi(x)\,p_1(dx,t)=M\int_{[0,t]}\phi(t-y)E(t-y)\,(a*U)(dy).$$
In particular there is an atom $ML(t)$ at age $t$ in state 0. These are age measures even when $U$ has an atom, so the moving Dirac mass is part of the state space throughout.

To check the weak equations, follow one cohort injected at time $y$ along $(x,t)=(t-y,t)$. Differentiating a smooth compactly supported test function along the cohort gives $\partial_t+\partial_x$. The absolutely continuous multiplier contributes $L'=-(\lambda+\mu)L$ or $E'=-\eta E$ almost everywhere, and integration by parts produces the entry value of the test function at age zero. Summing over the entry measures gives operating outflow to repairs $M a*U$ and repair outflow back to operations $M b*a*U=M(U-\delta_0)$. The residual injection is $M\delta_0$. Fubini applies by the local finiteness above and the integrated hazard bounds. With initial unit and boundary unit prescribed separately, the two corner terms add to $M=2$ in the weak form. In this convention the right-hand initial trace after injection has mass two. A probability law for one machine uses $M=1$. Conversely the characteristic formula for a given entry measure follows by integrating the transport equation along each age ray, and the resulting scalar renewal equation has unique solution since convolution by $K$ has norm at most $r_s<1$ in the weighted space. The same uniqueness holds locally on any finite horizon by weighting and truncation.

## Independent check with nonconstant hazards

Fix $0<q<1$ and set $h(x)=x/(1+x)$, $\lambda=qh$, $\mu=(1-q)h$, $\eta=h$. The operating and repair lifetimes before an event both have unit-rate Erlang shape two. Here $L=E=e^{-x}(1+x)$, $a=qx e^{-x}$, and $b=xe^{-x}$. Each return contributes a factor $q$ and four exponential phases. Integrating the age measures shows that, after multiplication by $e^t/M$, the two transient masses are
$$\sum_{j\ge0}q^j\left(\frac{t^{4j}}{(4j)!}+\frac{t^{4j+1}}{(4j+1)!}\right),\qquad
\sum_{j\ge0}q^{j+1}\left(\frac{t^{4j+2}}{(4j+2)!}+\frac{t^{4j+3}}{(4j+3)!}\right).$$
For instance the convolution of $e^{-x}(1+x)$ with the Erlang shape $d$ density gives $e^{-t}(t^d/d!+t^{d+1}/(d+1)!)$. An independent four-state continuous-time Markov generator, with absorption on completion, gives the same derivatives of both untilted masses through order 40 for three rational $q$ values and both injection conventions. Run `python3 phase_check.py` to reproduce all 492 exact comparisons. The arbitrary-rate result follows from the measure argument above. [Independent phase check](phase_check.py)
