# The value of each prediction bit in a nonpreemptive M/G/1 queue

Mitzenmacher and Shahout ask how to choose prediction targets for priority queues, how performance varies with the number of bits, and how to use costly predictions for only a subset of jobs. For nonpreemptive priorities with FIFO service within each class, the right score is the posterior **mean service time**. The optimal k-bit delay penalty has an explicit leading constant times $4^{-k}$ under the smoothness conditions below. There is also an exact algorithm for thresholds on a finite grid and a selective-prediction example in which querying only part of the queue beats both querying everyone and querying nobody. [Source, §§2.2 and 2.4](https://arxiv.org/pdf/2503.07545)

## Exact objective and optimal order

Jobs arrive as a Poisson process of rate λ>0 with iid marks (S,Z), independent of arrivals. Service S is nonnegative with finite second moment, Z is available for classification, and $\rho=\lambda\mathbb E S<1$. A fixed encoder outputs at most K priority labels using Z and independent randomness. The queue is stationary, work-conserving and nonpreemptive, with FIFO within each class. Let $M=\mathbb E[S\mid Z]$, Q its nondecreasing quantile, and $r(u)=1-\lambda\int_0^u Q(v)\,dv$. Write $W_0=\lambda\mathbb E[S^2]/2$.

For ordered quantile cuts $0=u_0\le\cdots\le u_K=1$, the exact mean response is
$$T_K(u)=\mathbb E S+W_0\sum_{j=1}^K\frac{u_j-u_{j-1}}{r(u_{j-1})r(u_j)}.$$
The minimum over these cuts equals the infimum over **all** encoders in the stated class. Compactness gives attainment. Ties in M can be subdivided by an independent uniform variate. For atomless M the encoder is deterministic.

For arbitrary classes with probabilities $p_j$ and loads $l_j=\lambda\mathbb E[S\mathbf1_j]$, use successive spare capacities $r_j=1-\sum_{h\le j}l_h$. The mean waiting time of class j is $W_0/(r_{j-1}r_j)$. To see it, an arrival sees mean residual work $W_0$ by Poisson sampling and the residual-service formula. It waits behind already waiting jobs of classes through j, and higher-priority arrivals during its wait. Thus $r_{j-1}W_j=W_0+\sum_{h\le j}l_h W_h$. A waiting job's own size is independent of its wait conditional on its class. Subtract the class-j term and induct, using $l_h/(r_{h-1}r_h)=1/r_h-1/r_{h-1}$. For fixed class masses, choosing the smallest M for the first cumulative mass, and so on, simultaneously minimizes every cumulative load by quantile rearrangement. Each term of the waiting objective increases with these loads. This proves optimality.

There is a direct value for a new class boundary. If consecutive groups of masses u,v have mean sizes a,b and successive spare capacities r,s,t, the mean response saved by separating them, against merging them, is
$$W_0\frac{\lambda uv(b-a)}{rst}.$$
This is exact in the presence of other classes; all other terms cancel. It also evaluates the benefit of the best single bit by one-dimensional optimization.

## Sharp bit law

Assume $Q\in C^1[0,1]$, $Q\ge q_0>0$, and $0<c\le Q'\le C<\infty$. Noise in S conditional on Z is allowed. Define $T_\infty=\mathbb E S+W_0\int_0^1r(u)^{-2}du$, the continuous-score response (also the limit of refinements). Write $T_K^*=\min_uT_K(u)$. Then
$$\lim_{K\to\infty} K^2(T_K^*-T_\infty)
=\frac{\lambda W_0}{6}\left(\int_0^1\frac{Q'(u)^{1/3}}{r(u)}\,du\right)^3.$$
Asymptotically optimal cuts give equal mass to the density proportional to $Q'(u)^{1/3}/r(u)$. For K equal to $2^k$, each additional prediction bit asymptotically divides the remaining delay penalty by four, at fixed load.

For a bin I=[a,b] of width h, let U be uniform on I and $g(u)=r(u)^{-2}$. The excess in this bin is exactly $W_0 h\,\operatorname{Cov}(Q(U),g(U))/\mathbb E Q(U)$. Indeed, the workload-weighted average of g on I is $1/[r(a)r(b)]$ by integration of the reciprocal derivative, while the continuous-score contribution uses its ordinary average. The covariance equals half the expectation of $[Q(U)-Q(V)][g(U)-g(V)]$ for an independent copy V. Since $g'=2\lambda Q/r^3$, uniform continuity of the derivatives and $\operatorname{Var}(U)=h^2/12$ give the uniform local expansion
$$\text{excess}(I)=h^3[A(a)+o(1)],\qquad A=\lambda W_0 Q'/(6r^3).$$
The same increment identity and the positive upper and lower derivative bounds sandwich every bin's excess between fixed positive multiples of $h^3$. Equal-width bins therefore give total $O(K^{-2})$, and the largest bin in a minimizing partition tends to zero. On any such fine partition the excess is $(1+o(1))\sum_I(\int_I A^{1/3})^3$, because A is continuous and bounded away from zero. Convexity bounds the sum below by $(\int_0^1 A^{1/3})^3/K^2$, with equality for the proposed equal-integral cuts. This proves both directions.

## Exact threshold planning on a grid

On a candidate grid, the interval cost (after dropping the constant terms) is $D(a,b)=(b-a)/[r(a)r(b)]$. The standard segmentation recurrence minimizes the sum of these costs. It has the Monge property, allowing $O(KN\log N)$ comparisons and arithmetic operations for N grid intervals. Write $F=1/r$. Its mixed derivative is
$$D_{ab}=F'(a)F'(b)\big[(b+F(b)/F'(b))-(a+F(a)/F'(a))\big].$$
The function $u+F/F'=u+r/(\lambda Q)$ is nonincreasing: its derivative at smooth points is $-rQ'/(\lambda Q^2)$. For positive piecewise-constant Q it is constant on each piece and drops at each upward jump. Thus $D_{ab}\le0$ on full-measure rectangles for the implemented grid, with the integrated four-point inequality extending to boundary grid points by continuity. The inequality orders the least minimizing split indices monotonically in the right endpoint: crossing minimizers could be exchanged without increasing the two costs, contradicting the choice of the least index. Recursively evaluating the midpoint's optimal split and restricting the two remaining searches gives the stated bound. At λ=0 all partitions have identical waiting cost. The implementation optimizes over the specified grid; an atomic score can be supplied on a finer grid to permit splitting ties.

## Selective paid prediction

With independent query probability p, let queried jobs reveal a posterior score M and give all unqueried jobs the same default score $\mathbb E S$. Then the score law is $(1-p)\delta_{\mathbb ES}+p\mathcal L(M)$; the unqueried jobs share one FIFO class (ties at that score can be pooled). The exact formula applies directly. For finite score support, using one class per distinct available score, cumulative masses and loads are affine in p. Adding an external query cost $cp$ gives a univariate rational objective on [0,1], with denominators bounded away from zero by stability. Its global minimum can be found by checking endpoints and the real zeros of the cleared derivative, or any point if the objective is constant. This cost is external and does not consume server time.

For equally likely service sizes 1 and 3, a perfect paid query, λ=1/4 and c=1/10, the exact mean response at coverage 0, 1/2 and 1 is respectively $13/4$, $205/66$ and $43/14$. At half coverage the total objective is $205/66+1/20$, strictly below both endpoint costs. In fact write $D=32+20p-3p^2$. The normalized waiting cost is $(64+16p+4p^2)/D$, with derivative $128(p-1)(p+6)/D^2$. It is strictly convex on [0,1]: the numerator is nonpositive and strictly increasing there, and D is positive and increasing. After multiplication by $W_0=5/8$, the marginal savings fall from $15/32$ to zero. For any $0<c<15/32$ the optimizer is uniquely interior, for $c=0$ it is one, and for $c\ge15/32$ it is zero. At $c=1/10$ the unique solution is the root in (0,1) of $D^2+800(p-1)(p+6)=0$.

## Reproduction

Run `python plan.py` to compare the optimized cuts against exhaustive threshold partitions and 415 unrestricted small deterministic assignments and to check the selective example. Pass a JSON file with fields `mean_probability` (pairs of posterior means and masses), `arrival_rate`, `second_moment` and `classes` to plan thresholds. Use integer or rational-string inputs. The classical priority waiting formula and earlier finite-priority guarantees are background. The exact bit-loss constant and its thresholds concern this nonpreemptive noisy-score model. The Lean certificate checks the exact split gain and the covariance algebra. [Planner](plan.py) · [Lean certificate](PriorityGain.lean) · [Earlier finite-class bounds](https://users.cms.caltech.edu/~adamw/papers/smarteps.pdf)
