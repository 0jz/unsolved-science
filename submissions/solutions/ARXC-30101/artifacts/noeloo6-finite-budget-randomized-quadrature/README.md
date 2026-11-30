# A finite-budget comparison of two randomized quadrature rules in one dimension

Novak's §3 asks for a closer comparison of a randomly shifted grid with random size and a Chebyshev interpolation rule with a Monte Carlo residual. For the grid we compute its exact periodic Sobolev mean-square error and the optimal distribution of grid sizes, both with and without an expected-cost constraint. For the interpolation rule the logarithmic loss in the survey's bound disappears in mean square on its nonperiodic smoothness classes. Two examples give opposite rankings even at the same maximum cost. [Novak, §§2–3](https://arxiv.org/pdf/2307.06787)

## Periodic input: exact grid-size optimization

Fix an integer m≥1 and real s≥1. Let the periodic Sobolev seminorm squared be the sum of $(2\pi |j|)^{2s}|\hat f(j)|^2$ over nonzero integer frequencies j. Choose N in {m,…,2m} with probabilities pₙ, and shift its equispaced grid uniformly and independently on the circle. A midpoint offset can be absorbed into the shift. The cost is N function evaluations. Let t be the worst-case squared RMS error on the unit seminorm ball multiplied by $(2\pi)^{2s}$. Then

$$t(p)=\sup_{\ell\ge1}\frac{1}{\ell^{2s}}\sum_{n\mid\ell}p_n.$$

Indeed, a grid kills every nonmultiple of N in the Fourier expansion and a uniform shift makes distinct retained frequencies orthogonal in mean square. The Fourier series is absolutely convergent by Cauchy–Schwarz for s≥1. The upper bound is attained at a maximizing frequency by a normalized real cosine; a maximum exists because the displayed ratios tend to zero. The expectation is unbiased for every size. This uses the classical random-shift Fourier analysis of lattice rules. [Kritzer, Kuo, Nuyens and Ullrich](https://arxiv.org/abs/1706.04502)

For the survey's uniform distribution the exact value is $t=1/[(m+1)m^{2s}]$. There are at most ⌊ℓ/m⌋ eligible divisors: their complementary divisors are distinct positive integers no larger than ℓ/m. This gives the upper bound for ℓ≥m, and equality holds at ℓ=m.

**Finite minimax theorem.** Write $d=2s$, $Z=\sum_{n=m+1}^{2m}n^d$. With an expected evaluation budget $m\le B\le2m$, the minimum of t over all these size distributions is

$$t_*(B)=\max\left\{\frac1Z,\ \max_{r=m+1,\dots,2m}
 \frac{r-B}{\sum_{i=m}^{r-1}(r-i)i^d}\right\}.$$

In particular $B=3m/2$ compares against the uniform rule at its own expected cost. Without an extra mean constraint the optimum is $1/Z$, attained by setting $p_m=0$ and $p_i=i^d/Z$ for m<i≤2m. This optimization is within the specified family of shifted grids.

To prove the formula, a candidate bound t is equivalent to the following finite conditions on a probability vector:

$$p_n\le t n^d\quad(m\le n<2m),\qquad p_m+p_{2m}\le t(2m)^d.$$

Necessity follows by testing frequencies n and 2m. For sufficiency, these tests cover all frequencies up to 2m. Above 2m every complementary divisor j is at least two and the alias sum divided by ℓᵈ is bounded by $t\sum_{j\ge2}j^{-d}\le t\sum_{j\ge2}1/[j(j-1)]=t$. Summing the interior and paired endpoint constraints gives $1\le tZ$.

For fixed t≥1/Z, fill the size probabilities from smallest size upward, using cap $t i^d$ for i<2m until total mass one is reached. Place any remainder on 2m. Feasibility of that last placement follows from $tZ\ge1$: when a remainder exists, all earlier caps were saturated and the remaining mass plus $p_m$ is at most $t(2m)^d$. This vector simultaneously maximizes all initial cumulative probabilities and therefore minimizes expected cost. With $A_j=\sum_{i=m}^{j}i^d$, the resulting minimum is

$$m+\sum_{j=m}^{2m-1}(1-t A_j)_+
 =\max_{r=m,\dots,2m}\left[r-t\sum_{i=m}^{r-1}(r-i)i^d\right].$$

The equality holds because the positive summands form a prefix. Requiring this cost to be at most B gives the stated formula and a constructive optimizer. For example, when m=2, s=1 and B=3, the uniform law has t=1/12. The optimizer has probabilities (4,9,4)/17 at sizes (2,3,4), the same mean of three, and t=1/17.

For Novak's expected **absolute** error, RMS supplies an upper bound. A real function supplying a complementary lower bound for every size law is the sum of cosines at frequencies m+1,…,2m with common amplitude $\sqrt{2}/[(2\pi)^s\sqrt Z]$. This has unit seminorm. Every grid size in the window detects exactly one of these frequencies, including size m, which detects 2m. Its expected absolute error is $2\sqrt{2}/[\pi(2\pi)^s\sqrt Z]$ for every distribution. Thus the optimum without a mean constraint is bracketed to a factor $\pi/(2\sqrt2)$ for real inputs. On the complex ball, use positive-frequency exponentials of equal amplitude $1/[(2\pi)^s\sqrt Z]$; their error magnitude is constant for every shift and size, giving the exact absolute-error minimax value under the peak budget.

## Nonperiodic input: the residual estimator without a logarithm

Take the m roots of the shifted Chebyshev polynomial of the first kind and interpolate f there by a polynomial P of degree less than m. Return the exact integral of P plus the empirical mean of f−P at m independent uniform points. The total cost is 2m, and the squared RMS error for any f is exactly $[\|f-P\|_2^2-(\int(f-P))^2]/m$ in Lebesgue measure. In particular the estimator is unbiased.

Let ν be normalized arcsine measure on [0,1]. Lebesgue measure is bounded by $(\pi/2)\nu$. For the interpolation operator $I_m$, Gaussian quadrature at these Chebyshev roots integrates $|I_m h|^2$ exactly in ν. Consequently $\|I_m h\|_{L^2(dx)}^2\le(\pi/2)m^{-1}\sum_i |h(x_i)|^2$. This gives
$$\|f-I_m f\|_{L^2(dx)}\le(1+\sqrt{\pi/2})\inf_{\deg P<m}\|f-P\|_\infty.$$
Jackson's polynomial approximation bound would now give the rate. Here is a direct proof needing only Fourier orthogonality.

Put $g(\theta)=f((1+\cos\theta)/2)$, and expand g in a cosine series. With the normalized circle measure, Parseval and the derivative bound give $\sum_{\ell\ge1}\ell^{2k}|a_\ell|^2=2\|g^{(k)}\|_2^2\le C_k$ for every f in Novak's $F_1^k$, k≥1. The chain rule bounds the derivative norm because all derivatives of f through order k are bounded by one. This also gives absolute convergence of the cosine series. Truncation below m leaves a tail with $L^2$ norm $O_k(m^{-k})$.

At the root angles $(2j-1)\pi/(2m)$, each tail cosine is either zero (residue m modulo 2m) or equals a signed cosine of a unique order b<m, with its frequency congruent to ±b modulo 2m. Each interval $[hm,(h+1)m)$ for h≥1 contains at most two members of any one alias class. Thus in each class $\sum_{\ell\ge m}\ell^{-2k}\le 2m^{-2k}\sum_{h\ge1}h^{-2k}$. Cauchy–Schwarz bounds the square of the folded coefficient by this factor times its class's sum of $\ell^{2k}|a_\ell|^2$. The low cosines are orthogonal in ν; summing the squared folded errors gives an $O_k(m^{-2k})$ bound for the squared norm of the interpolated tail. Together with the truncation bound and the domination of dx by ν this proves $\|f-I_m f\|_{L^2(dx)}=O_k(m^{-k})$.

The resulting RMS error and expected absolute error are both $O_k(m^{-k-1/2})$. This matches the classical randomized lower rate for the source's $F_1^k$ and removes the logarithmic loss for this sampling estimator. The deterministic supremum over random draws is treated below. [Novak, §2, randomized Bakhvalov bound, and §3](https://arxiv.org/pdf/2307.06787)

## Worst realization of the random choices

For a fixed grid size n the deterministic worst error on the same periodic ball is $\sqrt{2\zeta(2s)}/(2\pi n)^s$, at every shift. Cauchy–Schwarz on the nonzero frequencies divisible by n gives the bound. Choosing their Fourier coefficients proportional to $(2\pi|j|)^{-2s}$ with phases cancelling the shift attains it, with conjugate symmetry for a real integrand. For a random size law, use its smallest supported n.

For the nonperiodic residual rule the supremum over realizations on $F_1^k$ is of order $m^{-k}\log(m+1)$, despite the log-free RMS bound. For the upper bound, the error in every realization is at most twice the sup norm of the interpolation residual. The Chebyshev-root Lebesgue constant is $O(\log(m+1))$, and the Jackson bound for best uniform approximation on this class is $O_k(m^{-k})$. The latter also follows by applying the periodic Jackson theorem to the even function g above and expressing an even trigonometric polynomial as a polynomial in the cosine. [Jackson](https://www.jstor.org/stable/1988583) · [Chebyshev interpolation and Lebesgue constants](https://people.maths.ox.ac.uk/trefethen/ATAP/)

For a matching lower bound pick $\theta_*=j\pi/m$ nearest $\pi/2$, $x_*=(1+\cos\theta_*)/2$. For the nodes with $\pi/3\le\theta_i\le2\pi/3$, the cardinal polynomial $L_i$ satisfies
$$|L_i(x_*)|=\frac{\sin\theta_i}{m|\cos\theta_*-\cos\theta_i|}
 \ge\frac{\sqrt3}{2m|\theta_*-\theta_i|}.$$
This follows by writing the cardinal polynomial as the quotient of the Chebyshev polynomial by its linear factor and its derivative at the root. Summing over these nodes gives at least a constant times log m. They are separated in x by at least c/m and lie at least c/m from $x_*$ and from all other nodes, for some absolute c>0 and all large m.

Put disjoint smooth bumps of width less than c/(2m) at the chosen nodes, of common height $c_k m^{-k}$ and signs $\operatorname{sgn} L_i(x_*)$. Start with one fixed smooth compactly supported bump of value one at its center, and choose the constant $c_k$ so that all derivatives up to order k of the sum have magnitude at most one. This f vanishes at $x_*$ and at the other nodes. Its interpolant at $x_*$ is at least a constant times $m^{-k}\log m$. Meanwhile $|\int(f-I_m f)|=O_k(m^{-k})$ by the squared-quadrature estimate applied to the bounded nodal data and the sup norm bound for f. If all m residual samples fall sufficiently close to $x_*$, the estimator therefore incurs error of order $m^{-k}\log m$. Continuity gives a positive-probability neighborhood of such realizations for each m. This proves the lower bound even for the essential supremum.

## A comparison on the same inputs

For m≥3, every allowed grid integrates $\cos(2\pi x)$ exactly. The Chebyshev residual has strictly positive variance because this cosine differs from its interpolating polynomial by a nonconstant function. For $f(x)=x(1-x)$, interpolation is exact, while every randomly shifted grid has strictly positive variance: its Fourier coefficient at nonzero integer ℓ is $-1/(2\pi^2\ell^2)$. Both functions belong to the periodic first-order Sobolev space and are smooth on the closed interval. Thus neither rule dominates the other pointwise.

[Lean certificate for the finite lower bound and the complementary-divisor tail](GridMinimax.lean) · [Exact rational checks of 27 uniform laws and 567 expected-budget optima](check_grids.py)
