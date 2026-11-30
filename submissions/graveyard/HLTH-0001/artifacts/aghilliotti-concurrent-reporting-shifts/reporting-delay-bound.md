# A causal nowcasting limit under concurrent reporting shifts

HLTH-0001 asks for calibrated probabilistic nowcasts and earlier surge alerts with a false-alarm rate below 5%. If the inputs consist only of aggregate report histories, a rise in mature counts and a concurrent fall in early reporting completeness can exactly cancel in every visible cell of the delay triangle. We give a finite-delay construction and quantify its consequences for both parts of the target.

## Model and indistinguishable histories

Let $X_{s,d}$ count reports for event week $s$ that first arrive $d$ weeks later. The observed history at the end of week $t$ is $\mathcal F_t=\sigma(X_{s,d}:s+d\le t)$. The target is the eventual reported total $Y_s=\sum_d X_{s,d}$. Consider independent Poisson cells with intensity $\mu_{s,d}=\lambda_s p_{s,d}$, where the delay probabilities sum to one. This is equivalent to Poisson event totals with reports independently allocated to delay categories. Every event in this model is eventually reported.

Fix an onset week $s_0$, any integer $L\ge1$, and any $r>1$. In world 0, the baseline intensity after onset is $\lambda_0$ with a fixed delay distribution $p_0$ supported through a finite lag $D\ge L$ and with positive mass at or after $L$. In world 1, the post-onset intensity is $r\lambda_0$ and early delays have probabilities $p_1(d)=p_0(d)/r$ for $d<L$. Distribute the remaining probability over lags $L,\ldots,D$. Use the same law in both worlds for all pre-onset cohorts, including late-arriving updates to those cohorts.

For every post-onset cell visible through week $s_0+L-1$, $d<L$, so $r\lambda_0p_1(d)=\lambda_0p_0(d)$. The observed joint distributions are exactly equal throughout this period. An explicit coupling samples a single common Poisson value for every visible cell, then samples the unobserved cells with each world's own rates. Additional countries can be coupled identically or generated independently with the same laws in both worlds. An independently randomized procedure can use the same random seed under the coupling.

## Early alarm power

Let $\tau$ be any stopping time derived from the observed history and optional independent randomization. Then for any $t$ from $s_0$ through $s_0+L-1$,

$$
\Pr_1(s_0\le\tau\le t)=\Pr_0(s_0\le\tau\le t).
$$

Thus an episode-level false-alarm probability below 5% implies a below-5% probability of detection by the matched deadline. For a guarantee stated per week, each week's power equals that week's false-alarm probability. With a 5% per-week ceiling, the probability of an alert at any time across the $L$ weeks is at most $\min(1,0.05L)$ by a union bound.

## A lower bound in the verifier's WIS units

The repository verifier divides $0.5|Y-q_{.5}| + 0.25IS_{.50} + 0.05IS_{.10}$ by $2.5$. [Verifier source](https://github.com/Okidoki9903/unsolved-science/blob/298a721273017a7867b4f2c5b44e4008976041d8/verifiers/hlth-0001-nowcasting/verify.py#L51).

For $\rho_u(z)=\max(uz,(u-1)z)$, each term $\tfrac{\alpha}{2}IS_\alpha$ equals $\rho_{\alpha/2}(Y-q_{\alpha/2})+\rho_{1-\alpha/2}(Y-q_{1-\alpha/2})$. The median term equals $\rho_{.5}(Y-q_{.5})$. Consequently

$$
WIS(Y,q)=\frac25 \sum_{u\in\{.05,.25,.5,.75,.95\}}\rho_u(Y-q_u).
$$

For a post-onset cohort scored before the end of the indistinguishability window, condition on the common observed triangle and on the forecaster's independent randomization. The two conditional means of $Y_s$ consist of the same observed row sum plus the two unobserved row means. Their gap is $\Delta=(r-1)\lambda_0$, since corresponding observed rates are equal. WIS is convex in $Y$, so by Jensen, the equal-weight average conditional WIS in the two worlds is bounded below by the score against a two-point distribution at those means. For level $u$, the best mean pinball loss against two equally weighted points separated by $\Delta$ is $\frac\Delta2\min(u,1-u)$. It is attained by a monotone quantile choice taking the lower point for $u<.5$, the upper point for $u>.5$, and either point or any intermediate value for $u=.5$. Therefore

$$
\max\left\{\mathbb E_0 WIS,\mathbb E_1 WIS\right\}
\;\ge\; \tfrac12 (\mathbb E_0 WIS + \mathbb E_1 WIS)
\;\ge\; \frac25\frac{\Delta}{2}(.05+.25+.50+.25+.05)
\;=\; 0.22\,\Delta.
$$

The argument also applies to a fixed average of scores on affected rows still within the matched window, replacing $\Delta$ by the average gap. A gap greater than $1250/11\approx113.64$ gives a worst-case expected WIS above 25. This is a population expectation over the specified reporting processes. The public six-week accuracy check uses a fixed sample and a different data-generating setup.

## Approximate cancellation

Write $P_0,P_1$ for the laws of the visible triangle at the deadline. Every alarm event has probability under world 1 at most its probability under world 0 plus $TV(P_0,P_1)$. For product Poisson observations the Bhattacharyya affinity is $A=\exp(-\tfrac12\sum_i(\sqrt{\mu_{0,i}}-\sqrt{\mu_{1,i}})^2)$. This follows by summing $\sum_x\sqrt{P_0(x)P_1(x)}$ for each cell and multiplying. Cauchy–Schwarz applied to $\tfrac12\sum_x|\sqrt{P_0(x)}-\sqrt{P_1(x)}|(\sqrt{P_0(x)}+\sqrt{P_1(x)})$ gives $TV\le\sqrt{1-A^2}$.

If the unobserved means in the target row have gap $\Delta_{\rm tail}$, the same conditional WIS argument applies at each shared history with weight $\min(P_0(x),P_1(x))$. Its total mass is $1-TV$, giving $\max_j\mathbb E_j WIS\ge0.22\,\Delta_{\rm tail}(1-TV)$. This is valid even if the two worlds have different visible cell rates.

## Numerical witness

Use mean report increments at lags 0 through 3 of `(60, 30, 15, 15)` and `(60, 30, 90, 90)`, respectively, for each post-onset cohort. These give means of 120 and 270 eventual reports. At onset and one week later the visible triangle distributions coincide, despite the gap of 150 mature reports. Early alarm power is at most 5% at size 5% and worst-case expected WIS is at least 33 at either deadline. If the surge instead has mean increments `(61, 30, 90, 89)`, power is at most 11.43% at onset and 14.08% one week later at size 5%. The corresponding worst-case expected WIS lower bounds are 30.67 and 29.80.

Run `python check_bound.py` to reproduce the numbers. The script verifies exact early-rate equality and computes the two-point WIS minimum with rational arithmetic. It uses the product-Poisson affinity bound for the perturbed example. The demonstration uses synthetic mean rates chosen to verify an analytic result. It estimates neither observed real-world power nor scores on the repository's deterministic benchmark.

## Scope

This is a dead end for uniform early performance guarantees over a model class that allows simultaneous unrestricted changes in reporting delays and incidence and supplies only the aggregate report triangle. Known delay stability, an independent completeness measurement, or another surveillance stream that distinguishes the worlds can remove the specific ambiguity. Real archived snapshots can measure how much a nowcaster improves over baselines in a given population. Prior work models the dependence of estimates on reporting-delay assumptions and discusses under-ascertainment separately. [Stoner and Economou, 2020](https://doi.org/10.1111/biom.13188), [Bracher et al., 2021](https://doi.org/10.1371/journal.pcbi.1008618).
