# Forward KL risk of the full Gaussian conjugate MAP

Let $X_1,\ldots,X_n$ be independent $d$-dimensional Gaussians, with both population mean and positive-definite covariance unknown. For the moment-averaging conjugate MAP of Le Priol et al., we bound the expected **truth-to-estimate** KL divergence at every $n\ge1$, including $n\le d$. The bound is $O(1/n)$ for fixed dimension, truth and prior. In one dimension an integral below gives the exact risk at every sample size. The same estimates apply to their last stochastic mirror-descent iterate with steps $1/(a+j)$.

This answers the Gaussian case singled out in the source, including simultaneous estimation of all covariance entries. Le Priol et al. bounded the known-mean scalar variance case. Hendrikx, Theorem 4.3, established a complementary guarantee for the opposite orientation of the divergence in the scalar Gaussian case and identified the forward direction as a remaining question. [Le Priol et al., Problems 1–2 and Eq. 11](https://arxiv.org/pdf/2111.06826) · [Hendrikx, §4.2](https://openreview.net/pdf?id=cCOpatbXFU)

## Explicit all-sample bound

Affine invariance lets us whiten the true law to $N(0,I_d)$. In these coordinates write $b$ for the prior mean and $C\succ0$ for its covariance. The prior sufficient-statistic vector is $(b,C+bb^\top)$ with weight $a>0$. Put $N=n+a$, $c=a\lambda_{\min}(C)$, and define
$$q=\frac{nd+a^2\|b\|^2}{N^2},\qquad
L=\frac{(n-1+a/N)I_d+aC+(na/N)bb^\top}{N},\qquad
k=\frac{1}{c+\max(0,n-d-2)}.$$
For the fitted Gaussian $N(\hat m,\hat V)$ the risk satisfies
$$\boxed{\quad 2\,\mathbb E\,\mathrm{KL}\big(N(0,I_d)\,\|\,N(\hat m,\hat V)\big)
\ \le\ Nk(d+q)-d+\log\det L.\quad}$$
One may replace $\log\det L$ by $\operatorname{tr}L-d$ for a bound involving only arithmetic and the prior's smallest eigenvalue. Both bounds are finite for every $n\ge1$. At fixed parameters, $Nk=1+O(1/n)$, $q=O(1/n)$ and $L=I_d+O(1/n)$. The constant $d$ cancels and the rate is $O(1/n)$.

**Proof.** Write $x=\bar X$, $W=\sum_i(X_i-x)(X_i-x)^\top$. Moment averaging gives
$$\hat m=(nx+ab)/N,\qquad N\hat V=W+aC+(na/N)(x-b)(x-b)^\top.$$
This follows by subtracting the fitted mean outer product from the weighted second moment. In particular $N\hat V\succeq W+cI$. An orthogonal change of coordinates on the $n$ observation rows separates their constant direction from its orthogonal complement. Thus $\sqrt n\,x\sim N(0,I_d)$ is independent of $W=G^\top G$, where $G$ has $n-1$ independent standard normal rows. It follows directly that $\mathbb E\|\hat m\|^2=q$ and $\mathbb E\hat V=L$.

We claim $\mathbb E(W+cI)^{-1}\preceq kI$. The bound $I/c$ holds for all $n$. For $n>d+2$, sign and rotation invariance make the expected inverse of $W$ a scalar matrix. Its first diagonal entry is the inverse squared norm of the first column of $G$ projected orthogonally off the other $d-1$ columns (Schur complement). Conditional on these columns the squared norm is chi-square with $n-d$ degrees of freedom, so its reciprocal mean is $1/(n-d-2)$ by the gamma integral. Now select an eigenvalue of $W$ uniformly, counting multiplicities, and let $Y$ be its reciprocal. Then $\mathbb EY=1/(n-d-2)$. Orthogonal invariance gives
$$\mathbb E(W+cI)^{-1}=I\,\mathbb E\frac{Y}{1+cY}
\preceq I\frac{\mathbb EY}{1+c\mathbb EY}=kI,$$
using concavity on the nonnegative half-line. This proves the claim in all sample regimes.

Twice the forward KL is $\operatorname{tr}(\hat V^{-1})+\hat m^\top\hat V^{-1}\hat m-d+\log\det\hat V$. Inversion reverses positive-definite matrix order. Replacing $\hat V^{-1}$ by $N(W+cI)^{-1}$ in its two positive terms and using independence of $W$ and $\hat m$ bounds their expected sum by $Nk(d+q)$. Concavity of log determinant gives $\mathbb E\log\det\hat V\le\log\det L$. This proves the displayed estimate. The expectations are finite since $\hat V\succeq(c/N)I$ and the data have a finite second moment.

For the mirror-descent interpretation, the sufficient-statistic update is $u_j=(1-1/(a+j))u_{j-1}+T(X_j)/(a+j)$. Induction gives $u_n=(au_0+\sum_jT(X_j))/N$, exactly the estimator analyzed here.

## Unregularized MLE and its threshold

With $a=0$ the fit is $(x,W/n)$. For $n\le d$ the fitted covariance is almost surely singular, giving infinite forward KL in the extended sense. For $n=d+1,d+2$ the covariance is invertible almost surely, but the preceding inverse chi-square moment diverges. The expected absolute log determinant is finite in those two cases, as follows from the factorization below. Hence the risk is infinite there as well.

For $n>d+2$, with $\psi$ the digamma function, the exact MLE risk is
$$2R_{\rm MLE}=\frac{(n+1)d}{n-d-2}-d+d\log(2/n)
+\sum_{j=1}^d\psi((n-j)/2).$$
Independence gives the first term from $\mathbb E W^{-1}=I/(n-d-2)$ and $\mathbb E xx^\top=I/n$. Gram–Schmidt on the columns of $G$ factors $\det W$ into squared residual lengths of degrees $n-1,n-2,\ldots,n-d$. A chi-square variable of degree $s>0$ has expected log $\log 2+\psi(s/2)$ by differentiating the gamma integral.

## Exact one-dimensional MAP risk

For $d=1$ write $C=v>0$, $r=a/N$ and $B=\sqrt n\,b$. Let $Z=\sqrt n\,x$. Then $U=N\hat V=W+av+r(Z-B)^2$ with $W\sim\chi^2_{n-1}$ independent of $Z\sim N(0,1)$ (at $n=1$, $W=0$). For $s\ge0$ define
$$h(s)=1+2rs,\quad F(s)=\frac{\exp[-avs-rsB^2/h(s)]}{(1+2s)^{(n-1)/2}\sqrt{h(s)}},\quad
H(s)=1+\frac{n}{N^2h(s)}+b^2\left(1-\frac{n}{Nh(s)}\right)^2.$$
An exact expression free of data expectations is
$$2R=N\int_0^\infty F(s)H(s)\,ds-1-\log N
+\int_0^\infty \frac{e^{-s}-F(s)}s\,ds.$$
Completing the square gives $F(s)=\mathbb Ee^{-sU}$. Under this tilt the Gaussian $Z$ has mean $2rsB/h(s)$ and variance $1/h(s)$, so $F(s)H(s)=\mathbb E[(1+\hat m^2)e^{-sU}]$. Integrating yields the inverse term by Tonelli. Frullani's identity gives the logarithm: near zero $|e^{-s}-e^{-sU}|/s\le|1-U|$, which is integrable in expectation, and beyond one $U\ge av$ gives an exponentially integrable bound. The formula also handles a biased prior mean.

The Lean file verifies the pooled scatter identity in each scalar projection, the scalar forward-KL majorant, and the supporting tangent for the reciprocal-moment bound. The distributional arguments and integral formula are proved above. [Lean certificate](GaussianPooling.lean)

At $n=1$, a standard normal prior of weight one gives risk approximately 0.19784458 and an upper bound of 0.60615896. A prior of weight two with $b=1.5$ and $v=0.75$ gives 0.82614109 and an upper bound of 1.71144646. A standard-library script evaluates both the direct Gaussian integral and the Laplace formula for these examples. [Numerical cross-check](check_quadrature.py)
