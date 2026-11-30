# A counterexample to the proposed sharp constant for Dirichlet series

Skaskiv and Zadorozhna's Conjecture 2 predicts that the eventual estimate in their Corollary 1 holds with $c=\tau+\varepsilon$ for every $\varepsilon>0$, where $\tau$ is determined by their frequency counting function. An explicit Dirichlet series satisfying their hypotheses has $\tau=1$ and fails the estimate at $c=5/4$. Its exact threshold is $3/2$, with strict inequality required. [Original article, (3), (5)–(8), Corollary 1 and Conjecture 2](https://matstud.org.ua/texts/2012/38_1/106-112.pdf)

## Parameters and hypotheses

Take $\rho>0$ and set, for $n\ge0$,

$$s_n=\frac{\log(n+1)}{\rho},\qquad \lambda_n=s_n^2,\qquad a_n=e^{s_n-1}.$$

Use $\psi(v)=1+\sqrt v$ and $h(u)=e^{\rho u}$. Let $F(z)=\sum_{n\ge0}a_n e^{z\lambda_n}$. The counterexample will use $\rho=4$.

The frequencies begin at zero and strictly increase to infinity. The function $\psi$ is nonnegative, continuous and strictly increasing to infinity. The ratio $v/\psi(v)=\sqrt v-1+(1+\sqrt v)^{-1}$ also strictly increases to infinity, so $\psi$ belongs to the paper's $L_1$. The function $h$ is in their class $L$ and has an inverse on $[1,\infty)$. Each coefficient satisfies (3), because

$$s_n-1\le \frac{s_n^2}{1+s_n}=\frac{\lambda_n}{\psi(\lambda_n)}.$$

The coefficients are unbounded, so (8) holds. For $\operatorname{Re}z=-u<0$, their absolute contributions are $e^{s_n-1-us_n^2}$. When $s_n$ is large, the exponent is at most $-2\rho s_n=-2\log(n+1)$, so absolute convergence follows from comparison with the inverse-square series. At $\operatorname{Re}z=0$ the absolute terms fail to tend to zero. Thus the abscissa of absolute convergence is zero.

Condition (5) holds for every pair $l_1,l_2$ in the indicated class. Eventually $l_2(n)\ge1$, and then

$$h(l_2(n)\psi(\lambda_n))\ge e^{\rho(1+s_n)}
=e^{\rho}(n+1)>n.$$

Condition (7) holds with limit $q=\rho$ and any finite $\theta>\rho$, since

$$\frac{\log n}{\lambda_n}\psi(\lambda_n)
=\rho\,\frac{\log n}{\log(n+1)}\left(1+\frac1{s_n}\right)\longrightarrow\rho.$$

The frequency count of (6) is $N(v)=\lfloor e^{\rho\sqrt v}\rfloor$ for $v\ge0$, because $\lambda_n\le v$ is equivalent to $n+1\le e^{\rho\sqrt v}$. Therefore

$$\tau=\lim_{v\to\infty}\frac{h^{-1}(N(v))}{\psi(v)}
=\lim_{v\to\infty}\frac{\log\lfloor e^{\rho\sqrt v}\rfloor}{\rho(1+\sqrt v)}
=1.$$

## Fixed counterexample with direct bounds

Take $\rho=4$ and write $x=-1/t$ with $t\ge1$. Then

$$a_n e^{x\lambda_n}=e^{s_n-1-s_n^2/t},\qquad
s-1-s^2/t=t/4-1-(s-t/2)^2/t.$$

Consequently the maximal term $\mu(x,F)$ is at most $e^{t/4-1}$. All the terms on the real axis are positive, so $M(x,F)=F(x)$ by the triangle inequality.

Put $k=\lceil e^{10t}\rceil$. For every integer $n$ with $k\le n<2k$, we have $e^{10t}\le n+1\le2k\le e^{10t+4}$. The last step follows from $e^{10t}\ge1$ and $e^4\ge4$. Hence $5t/2\le s_n\le5t/2+1$, and each such term is at least $\exp(-15t/4-7)$, since

$$s_n-1-s_n^2/t
\ge 5t/2-1-(5t/2+1)^2/t
=-15t/4-6-1/t.$$

There are $k\ge e^{10t}$ of these terms. It follows that

$$\frac{M(-1/t,F)}{\mu(-1/t,F)}
\ge \frac{e^{25t/4-7}}{e^{t/4-1}}
=e^{6t-6}.$$

The conjecture predicts an eventual upper bound $h((5/4)t)=e^{5t}$ for this ratio when $\varepsilon=1/4$. The reverse strict inequality holds for every $t>6$.

## Exact threshold for the family

The same family quantifies how the frequency density affects the bound. For fixed $\rho>0$, define

$$g_t(u)=\exp\left(\frac{\log u}{\rho}-1-\frac{(\log u)^2}{\rho^2t}\right),\qquad u\ge1.$$

This function increases to one maximum $e^{t/4-1}$ and then decreases to zero. Its sum over positive integers differs from its integral on $[1,\infty)$ by at most $2e^{t/4-1}$. Indeed, on each interval $[j,j+1]$ the discrepancy between $g_t(j)$ and the interval integral is at most its variation there, and the total variation is at most twice the maximum.

The substitution $u=e^{\rho s}$ gives

$$
\int_1^\infty g_t(u)\,du
=\rho e^{-1}e^{(1+\rho)^2t/4}\int_0^\infty
\exp\left(-\frac{(s-(1+\rho)t/2)^2}{t}\right)\,ds
\sim\rho e^{-1}\sqrt{\pi t}\,e^{(1+\rho)^2t/4}.
$$

The error from the sum–integral comparison is negligible because $\rho>0$. The maximal term is asymptotic to $e^{t/4-1}$, since the integer nearest $e^{\rho t/2}$ gives $s_n=t/2+o(1)$. Consequently

$$\frac{M(-1/t,F)}{\mu(-1/t,F)}
\sim \rho\sqrt{\pi t}\exp\left(\frac{\rho(\rho+2)}4t\right).$$

Thus the eventual upper bound with $h(ct)=e^{\rho ct}$ holds exactly for $c>(\rho+2)/4$. All these examples have the proposed $\tau=1$. Every $\rho>2$ supplies a counterexample with suitable positive $\varepsilon$.

## Relation to later estimates

Filevych and Hrybel's later global estimates express growth of the sum of term moduli through cumulative absolute coefficients and a Young-conjugate function. The counterexample above addresses the earlier concrete constant in Conjecture 2. It leaves the entire-series Conjecture 1 open. [Filevych and Hrybel, *Global estimates for sums of absolutely convergent Dirichlet series in a half-plane*](https://doi.org/10.30970/ms.59.1.60-67)

## Lean verification

`Counterexample.lean` checks the fixed counterexample with $\rho=4$. It formalizes the coefficient and frequency conditions, the frequency count, the limits $q=4$ and $\tau=1$, absolute convergence on the complex left half-plane, and failure of the conjectured eventual bound even on the real axis. The asymptotic threshold for the full family is proved above.

From the repository root with the pinned toolchain, run:

```bash
python tools/lean_check.py --require-compile submissions/solutions/FORM-20756/artifacts/aghilliotti-dirichlet-sharp-constant/Counterexample.lean
```
