# Lagged noise moments for the distributed-delay stability question

Shaikhet's Eq. (1.2) states stationarity, adaptedness and two marginal noise moments. Appendix A.3 uses conditional orthogonality when proving (2.4) and hence the sufficient region (2.5). Adding the conditional moments below makes the displayed argument valid for the noise model in the repaired question. The stability question for that model remains the target of the catalog entry. [Primary source, pp. 396–399 and Appendix A.3](https://www.vmsta.org/journal/VMSTA/article/299/file/pdf)

## Proposed source specification

Fix a complete filtered probability space, extend the filtration to the initial-history times, and give the process and history the adaptedness and integrability needed for (1.1). For every \(t>-h\) impose
\[
\mathbb E[\xi(t+h)\mid\mathcal F_t]=0,
\qquad \mathbb E[\xi(t+h)^2\mid\mathcal F_t]=1.
\]
Then the older state and distributed-delay term in (A.1) are measurable with respect to the conditioning information. The mixed expectation vanishes and the newest square term factors. Lagged independence plus the two marginal moments is a sufficient alternative assumption. An example is the process of normalized two-sided Brownian increments over windows of length \(h\), adapted using the filtration of completed increments.

Specify the intended ranges of \(a_0,a_1,b,\sigma\) and \(h\). The opening of the 2024 formulation uses positivity language, while Figure 2 uses both signs, including \(a_1=-0.5\). Also specify whether a single noise law is fixed or the requested guarantee is uniform over all laws satisfying the conditional conditions. With that scope fixed, seek necessary and sufficient stability conditions for (1.1), or an enlarged sufficient region compared with (2.5).

The 2011 paper uses the same marginal-moment statement. The author's 2022 survey repeats it in Problem 6 for the continuous-time equation, including the preceding distributed-delay case with no second discrete lag. In nearby Problem 5 the survey explicitly uses mutually independent noise for its different discrete-time equation. The author's 2004 continuous-time difference setup explicitly allows an initial history measurable with respect to the initial filtration. In a related paper about fading additive noise, the lagged independence condition is stated explicitly. [Shaikhet, 2011, p. 441](https://www.math.cmu.edu/users/math/shaikhet/leonid/_docs/JDEA2011.pdf) [Shaikhet, 2022 survey, Problems 5 and 6](https://doi.org/10.3390/math10030474) [Shaikhet, 2004, §1](https://doi.org/10.1155/S1687183904308022) [Shaikhet, 2022, §1](https://doi.org/10.3934/dcdsb.2021043)

## Stationary noise and explicit solutions

Fix \(h>0\), \(\sigma\ne0\), and real \(a_0,a_1,b\). Choose \(r\ge1\) so large that
\[
e^{rh}> |a_0|+|a_1|+|b|+1.
\]
Then the numerator in
\[
A=\frac{e^{rh}-a_0-a_1e^{-rh}-b(1-e^{-rh})/r}{\sigma}
\]
is positive, since \(0<e^{-rh}<1\) and \(0<(1-e^{-rh})/r\le1\). In particular \(A\ne0\).

On a two-point probability space take \(Z=A\) with probability \(p=1/(1+A^2)\) and \(Z=-1/A\) with probability \(1-p\). The process \(\xi(t)=Z\) is strictly stationary and is adapted to the constant full filtration. Its moments are \(\mathbb E Z=0\) and \(\mathbb E Z^2=1\).

For any \(c>0\) define \(x(t)=c e^{rt}\) on \(\{Z=A\}\) and \(x(t)=0\) on the other sample. Use the restriction of this process to \([-2h,0]\) as the initial history. It is adapted and continuous in time. The printed Definition 1.1 controls the initial history by the supremum of its mean square and places no independence condition on it. On the first sample,
\[
\int_{t-h}^t x(s)\,ds=ce^{rt}(1-e^{-rh})/r.
\]
Substitution into (1.1) gives \(x(t+h)=ce^{rt}\bigl(a_0+a_1e^{-rh}+b(1-e^{-rh})/r+\sigma A\bigr)=ce^{r(t+h)}\). On the other sample every term is zero. Thus (1.1) holds for all \(t>-h\), with the distributed term and both discrete delays.

The history satisfies \(\sup_{-2h\le t\le0}\mathbb E|x(t)|^2=pc^2\). For every positive proposed stability radius, scaling \(c\) puts it strictly below the radius. Meanwhile \(\mathbb E|x(t)|^2=pc^2e^{2rt}\) tends to infinity. This disproves even mean-square stability in Definition 1.1 for the chosen noise law, which is independent of the scaling.

## Deterministic-history example inside (2.5)

Take \(h=1\), \(a_0=1/4\), \(a_1=1/16\), \(b=1/8\), and \(\sigma=1/8\). The left side of (2.5) is \(53/256<1\). Let the noise be constant in time and equal to 8 with probability \(1/65\) and to \(-1/8\) otherwise. Its two marginal moments are zero and one. Start both paths from the same positive constant history, scaled as small as desired.

On the two atoms all delay coefficients remain positive. The method of steps defines each path successively on intervals of length one from locally bounded earlier values. On the atom with noise 8, the coefficient of \(x(t)\) in (1.1) is \(5/4\). Hence \(x(t+1)\ge(5/4)x(t)\) on this atom, and the squared mean diverges along the nonnegative integers. This instance is independent of any assumption about whether the initial history may be correlated with the noise.

## Verification

The Lean theorem `LiteralNoise.literal_noise_counterexample` constructs a probability measure on the two-point space, a time-constant measurable process, and exact expectations matching (1.2). For each positive history tolerance it exhibits a measurable process with continuous paths, verifies the exact interval integral and (1.1), gives a uniform initial mean-square bound of half the tolerance, and proves that its mean square tends to positive infinity. All coefficients are arbitrary with \(h>0\) and \(\sigma\ne0\).
