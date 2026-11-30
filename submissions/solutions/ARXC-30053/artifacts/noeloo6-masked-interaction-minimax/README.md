# Exact minimax learning of interaction probabilities from partial records

Cabannes asks for classes of variational objectives on probability measures that can be learned from random approximations, with rates and examples involving coarse observations. Consider estimating agreement between two annotators who only sometimes label the same item. More generally, the targets can be several binary interactions. For disjoint blocks of attributes, we give a variational learner, its exact finite-sample minimax excess risk over **all** latent distributions, and a test of which other linear features are identifiable. The sampling design may hide entire interactions or correlate the masks across attributes and records. [Cabannes, §§II.C, III.C and IV.D](https://arxiv.org/pdf/2306.11928)

## Statistical model and estimator

Let X take values in the binary cube, with arbitrary unknown probability measure P. The m latent records are iid. A known random design independent of the entire latent sample reveals a subset of the bits of each record and reports which bits it revealed. Fix disjoint, nonempty blocks of attributes $B_1,\ldots,B_J$. Let $\theta_j(P)$ be the chance that the sum of the bits on block j is even. Given positive weights $\lambda_j$, the population objective is
$$E_P(\mu)=\sum_j\lambda_j[\theta_j(\mu)-\theta_j(P)]^2.$$
Its infimum over measures is zero. Every target vector in the unit cube is feasible: take independent blocks, drawing uniformly from the even or odd strings with the specified probabilities. Bits outside the blocks may be fair and independent.

Let N be the number of records revealing a whole target block, K the number of these with even parity, and $g_n=\Pr(N=n)$ its known design probabilities. Calibrate a nonnegative pseudo-count t separately for each block. Write $G=g_0-\sum_{n>0}g_n/n$.

* If $G\ge0$, set $t=0$. Estimate $z=K/N$ on $N>0$ and $z=1/2$ on $N=0$. The exact scalar minimax risk is $R(g)=g_0/4$.
* If $G<0$, t is the unique positive root of $g_0+\sum_{n>0}g_n(t^2-n)/(n+t)^2=0$. Estimate $z=(K+t/2)/(N+t)$. The exact risk is $R(g)=\sum_{n>0}g_n n/[4(n+t)^2]$.

For the measure-valued estimate minimize $E_m(\mu)=\sum_j\lambda_j[\theta_j(\mu)-z_j]^2$, returning the explicit independent-block measure above if a single output is wanted. Each target value minimizes a squared-error fit to observed parities with penalty $t(u-1/2)^2$, with the stated empty-data convention. The minimax expected excess risk among **all** estimators using the full partially observed data is $\sum_j\lambda_j R(g_j)$. The returned measure estimates the specified interactions. Full joint distribution recovery requires stronger observations.

## Proof of the exact risk

Conditional on the design, $K\mid N\sim\mathrm{Binomial}(N,p)$ for a block with true even-parity probability p. When $n+t>0$, the conditional mean squared error is
$$\frac{n/4+(t^2-n)(p-1/2)^2}{(n+t)^2}.$$
For n=0 the error is $(p-1/2)^2$. A positive t equalizes the integrated-over-design risk exactly when the displayed root equation holds. For n>0 its summand without $g_n$ has derivative $2n(t+1)/(n+t)^3>0$. The left side increases from G to 1 whenever $G<0$. At the root the risk is its value at $p=1/2$, as claimed.

With $p\sim\operatorname{Beta}(t/2,t/2)$ the estimator is the posterior mean, so the constant risk equals its Bayes risk. In the zero-pseudo-count regime its risk is $\sum_{n>0}g_n/(4n)+G(p-1/2)^2$. Its maximum is $g_0/4$, attained at the endpoints. A prior assigning equal mass to zero and one gives Bayes risk $g_0/4$: a single visible parity then identifies p, while an empty sample preserves the prior.

It remains to justify the lower bound against estimators exploiting **all** bits. Use the independent-block family constructed above. Conditional on parity, a block is uniform within its parity class. Any proper subset of the block is uniform independently of its parity, because toggling an unobserved bit bijects the two types of completions. If the whole block is observed, its parity is sufficient and the remaining pattern conveys no parameter information. Conditional on all masks the likelihood thus factors by block, with parameter factors $p_j^{K_j}(1-p_j)^{N_j-K_j}$. Taking the product of the indicated least-favorable priors gives posterior Bayes risk equal to the sum of the scalar bounds, even for correlated or repeated mask designs. For arbitrary dependent P the marginal risk calculation still applies blockwise, giving the matching upper bound.

## Rates, consistency and missing interactions

Let $v=\mathbb E N$. For every count design,
$$\frac{1}{4(1+\sqrt v)^2}\le R(g)\le\mathbb E\frac{1}{4(1+\sqrt N)^2}.$$
For the upper bound use the fixed-count equalizer with $t=\sqrt n$ after observing n, using one half at zero. For the lower bound, the symmetric beta prior with strength s>0 has Bayes risk $[s/(4(s+1))]\mathbb E[1/(N+s)]$. This follows by integrating the conditional risk, using $\mathbb E(p-1/2)^2=1/[4(s+1)]$ and $\mathbb E[p(1-p)]=s/[4(s+1)]$. Jensen's inequality and $s=\sqrt v$ give the bound for v>0. For v=0 both sides equal one quarter. In particular balanced fixed coverage attains the lower bound when v is an integer.

If each record covers the block independently with probability $\pi$, then $N\sim\mathrm{Binomial}(m,\pi)$. As $v=m\pi\to\infty$, $R(g)\sim1/(4v)$, including for varying coverage probabilities. For any fixed $0<\epsilon<1$, a binomial lower-tail bound gives $\Pr[N<(1-\epsilon)v]\le e^{-\epsilon^2v/2}$. Split the upper expectation there and then send ε to zero. For independent bit retention at probability b, a k-bit interaction has $\pi=b^k$, quantifying the price of measuring higher-order agreement. For independent record masks, uniform consistency for a given block is equivalent to $m\pi\to\infty$. With arbitrary correlated masks, a growing mean count alone is insufficient: a design which hides all records together with probability one half has risk at least $1/8$, by the endpoint prior.

For any fixed finite cube, a linear feature $\mathbb E_P f(X)$ is identifiable from the population law of one masked record exactly when each nonzero Walsh coefficient of f is supported on a set contained in at least one positive-probability mask. In fact the law of a masked observation specifies precisely the marginal laws on its allowed masks. Such a marginal determines exactly the Fourier–Walsh coefficients of P with support inside the mask. Sufficiency follows by the finite Walsh expansion. For necessity take two densities $1\pm\epsilon\chi_S$ relative to the uniform law, where $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$ is an uncovered character appearing in f and $0<\epsilon\le1$. Their observable marginals coincide by the missing-bit cancellation, while their feature expectations differ by twice ε times the Walsh coefficient. For a multi-record exogenous design use the union of possible masks, since records are independent conditional on that design.

## Extension to random linear measurements

Each record may instead reveal a known random binary linear map $AX$ over $\mathbb F_2$. A single target parity v is visible exactly when $v\in\mathrm{row}(A)$. Otherwise there exists a vector in $\ker A$ that flips v, giving the same cancellation proof. The scalar result, including its exact finite-sample risk, holds for arbitrary such designs.

For linearly independent target parities $v_1,\ldots,v_J$ the additive formula still holds if, for every possible row space R, its intersection with their span is spanned by the individual $v_j$ belonging to R. To see this, draw the target parity bits independently with the desired probabilities and make the latent point uniform on their common affine fiber. Conditional on the target vector the observations are uniform on its image under A. The constraints on this image are precisely the linear combinations of rows of A lying in the target span: a linear functional is constant on the image exactly if it annihilates the image of the kernel of the target map. The intersection hypothesis makes these constraints equivalent to the individually visible target bits. The same product-prior lower bound follows. Disjoint blocks with ordinary coordinate masks always satisfy the hypothesis.

## Reproduction and comparison

For one agreement audit with co-coverage probability $3/4$, the optimal pseudo-count is $1/2$ and the risk is exactly $1/12$. At co-coverage $1/4$, the endpoint prior is least favorable and the risk is $3/16$. Run `python estimate.py --samples 1 --coverage 3/4 --seen 1 --positive 1` for a certified estimate and `python estimate.py --self-test` for direct outcome enumeration. The implementation brackets all algebraic roots and reported risks using rational arithmetic. Lean checks the risk decomposition, strict monotonicity after clearing denominators, and prior-bound algebra. The least-favorable experiment and identifiability arguments are in the proof above. [Estimator and tests](estimate.py) · [Lean certificate](MaskedRisk.lean)

The fixed-n binomial equalizer is classical. Population recovery studies missing bits with an objective of estimating all cell probabilities. Here the specified variational loss, the general mask design, and the least-favorable interaction family determine the exact risk and both calibration regimes. [Binomial minimax derivation](https://www2.stat.duke.edu/~pdh10/Teaching/732/Notes/OldNotes/minimax.pdf) · [Polyanskiy, Suresh and Wu on population recovery](https://proceedings.mlr.press/v65/polyanskiy17a.html)
