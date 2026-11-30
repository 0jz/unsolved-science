# ECON-0001 — asymptotic sketch for `lim_imputed_1hop`

This is a structured derivation sketch, not a machine-checked proof.

## Setup

- Units \(i=1,\ldots,n\) on a \(k\)-regular undirected graph \(G=(V,E)\).
- Treatment \(Z_i \stackrel{\mathrm{iid}}{\sim}\mathrm{Bernoulli}(p)\), \(p\) known.
- Covariates \(X_i\) pre-treatment.
- True 1-hop neighbor mean \(M_i = k^{-1}\sum_{j\in N(i)} Z_j\).
- Potential outcomes (1-hop LIM + covariate-linear HTE):
  \[
  Y_i(Z) = \alpha + \beta X_i + (\tau + \tau_x X_i) Z_i + \gamma_1 M_i(Z) + \varepsilon_i,
  \]
  with \(\varepsilon_i\) iid, mean zero, independent of \((Z,X,G)\).
- Target: total treatment effect
  \(\mathrm{TTE} = \mathbb{E}[Y_i(\mathbf{1})-Y_i(\mathbf{0})] = \tau + \tau_x\mathbb{E}[X_i] + \gamma_1\).

## Partial observation (MCAR)

Each true edge is retained independently with probability \(p_{\mathrm{obs}}\) (unknown to the estimator is allowed if \(k\) is known). Let \(N^{\mathrm{obs}}(i)\) be the observed neighborhood, \(d_i=|N^{\mathrm{obs}}(i)|\), \(M_i^{\mathrm{obs}}=d_i^{-1}\sum_{j\in N^{\mathrm{obs}}(i)} Z_j\) (undefined if \(d_i=0\); use \(p\) then).

**Imputation.** With known \(k\),
\[
\widehat M_i = \frac{d_i M_i^{\mathrm{obs}} + (k-d_i)p}{k}.
\]
Because retained edges are independent of \(Z\) under MCAR and \(Z_j\) are iid Bernoulli(\(p\)),
\[
\mathbb{E}[\widehat M_i \mid N(i), N^{\mathrm{obs}}(i), Z_{N^{\mathrm{obs}}(i)}]
= \mathbb{E}[M_i \mid N(i), N^{\mathrm{obs}}(i), Z_{N^{\mathrm{obs}}(i)}].
\]
Thus \(\widehat M_i\) is the correct conditional mean of \(M_i\) given the observed treatments on retained edges.

## Estimation

OLS of \(Y\) on \((1,X,Z,ZX,\widehat M,\widehat M X)\) yields coefficients \((\hat\tau,\hat\tau_x,\hat\gamma_1,\hat\gamma_{1x})\). The plug-in contrast
\[
\widehat{\mathrm{TTE}} = \hat\tau + \hat\tau_x \bar X + \hat\gamma_1 + \hat\gamma_{1x}\bar X
\]
is consistent for TTE under the 1-hop LIM + MCAR + known-\(k\) conditions above (standard M-estimation / OLS arguments with uniformly bounded degree).

## Inference

Scores \(s_i = X_i^{\mathrm{design}}\hat e_i\) are dependent across units that share observed 1-hop or 2-hop paths. The sandwich estimator aggregates \(s_i s_j^\top\) over the observed distance-2 neighborhood and applies HC1 inflation \(n/(n-p)\). This is a standard network-robust variance; we do **not** claim uniform asymptotic exactness for arbitrary growing-degree graph sequences.

## Where the argument fails (dead-end)

1. **Multi-hop spillover.** If the true DGP includes \(\gamma_2 M_i^{(2)}\) with \(\gamma_2\neq 0\) and the regression omits a correctly measured 2-hop mean, \(\widehat{\mathrm{TTE}}\) is biased by order \(\gamma_2\). Under 50% MCAR edge retention, observed length-2 paths are not the true 2-hop neighborhood, so a plug-in observed 2-hop mean does not restore consistency. Monte Carlo (10,000 draws, \(n=300\)): bias \(\approx -1.24\), 95% CI coverage \(\approx 1.5\%\).

2. **Post-treatment nomination MNAR.** If edge observation depends on \(Z\) (e.g. “name alters who also enrolled”), \(M^{\mathrm{obs}}\) is a treatment-selected subsample and \(\widehat M\) is biased for \(M\). Monte Carlo: bias \(\approx -0.31\), coverage \(\approx 48.6\%\).

3. **Unknown \(k\).** Without a consistent estimator of degree (or of \(p_{\mathrm{obs}}\) jointly with \(k\)), the imputation target is unidentified from the observed subgraph alone under arbitrary missingness.

Therefore this estimator class does **not** deliver valid asymptotic 95% CIs under partially observed networks without strong restrictions on interference depth and the observation mechanism — i.e. it does not solve ECON-0001 as stated.
