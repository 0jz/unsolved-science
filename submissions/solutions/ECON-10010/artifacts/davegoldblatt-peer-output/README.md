# How much of the international consumption–output correlation gap is shared with other economies?

The Backus–Kehoe–Kydland puzzle compares how strongly output and consumption move together across countries. In the 2008–2024 G7 sample, output growth had the stronger mean cross-country correlation by 0.045659. That small difference combines two larger quantities of opposite signs. Projection onto the output growth of the five G7 countries outside each pair contributes +0.153467. The remaining covariance contributes −0.107808. The projection contribution was positive in all 21 pairs. The residual contribution was negative in 18. The original paper concerns international business cycles and uses different data and frequencies. This calculation follows the catalog’s annual per-capita benchmark. [Backus, Kehoe and Kydland, 1992](https://doi.org/10.1086/261838) · [Benchmark and source of the panel design, PR 77](https://github.com/Okidoki9903/unsolved-science/pull/77)

## Empirical reduction

For one country pair and one series (output or consumption), let $X$ and $Y$ be the two centered growth-rate vectors. Let $F$ be the centered, equal-weight average of annual GDP-per-capita log growth in the donor countries. Fit each series on that same index, with $b_X=(X\cdot F)/(F\cdot F)$ and $e_X=X-b_XF$. Define $b_Y,e_Y$ in the same way. Orthogonality gives

$$
\mathrm{corr}(X,Y)=\frac{b_X b_Y(F\cdot F)}{\lVert X\rVert\lVert Y\rVert}
+\frac{e_X\cdot e_Y}{\lVert X\rVert\lVert Y\rVert}.
$$

Subtract the consumption identity from the output identity for each pair, then average across pairs equally. The two resulting terms separate the gap associated with observed peer output from the gap left in residual covariance. Both terms use the original series' standard deviations. A partial correlation uses residual standard deviations and answers a different question. A model that matches the small total in the late G7 period can still miss the signs and magnitudes of both terms. The two components give separate empirical targets for a model evaluated on this panel.

## An implication for a one-factor model

Suppose that within each series, each centered country's outcome has the form $X_i=\lambda_i H+u_i$. The latent factor $H$ is common to both series. Assume $u_i$ is orthogonal to $H$ and the proxy $F$, and that $u_i,u_j$ are orthogonal across distinct countries within the same series. Assume $H$ and $F$ have positive variance. Then $\operatorname{cov}(X_i,X_j)=\lambda_i\lambda_j\operatorname{var}(H)$. The fitted covariance is $\lambda_i\lambda_j\operatorname{cov}(H,F)^2/\operatorname{var}(F)$. Dividing each by the original outcome standard deviations shows that the fitted correlation equals the raw correlation times $R=\operatorname{corr}(H,F)^2\in[0,1]$. This also holds for the output-minus-consumption difference. With one common disjoint-panel proxy, $R$ is the same for all pairs, so the equality carries through averaging.

For the late G7, the disjoint-panel projected gap is +0.226560 and the raw gap is +0.045659. No such model matches these two sample targets simultaneously. In fact at least one of its two target errors must exceed **0.09045** in absolute correlation units. If its projected gap is nonpositive, its error on the projected gap alone is at least 0.22655. Otherwise its projected gap cannot exceed its raw gap, so at least half the observed excess must appear as error in one target. The directly enclosed residual of −0.180901 (rounded) equals the negative of the excess. Its enclosure certifies that half the excess exceeds 0.09045. This is a calibration bound for the measured moments. A finite sample from a population satisfying the restriction can deviate from its population moments.

A noisy proxy can leave substantial residual covariance even when the true idiosyncratic cross-covariance is exactly zero. In the verifier's eight-observation example, orthogonal factor and noise vectors have equal variance. The ratio $R$ is $1/2$. The raw gap is 0.50 and the fitted and residual gaps are each 0.25. Thus interpreting every residual as country-specific risk would misread even data constructed to satisfy the model. Kose, Otrok and Whiteman estimate a richer dynamic model with world, regional and country factors. The one-factor calculation here isolates a specific moment restriction. [Kose, Otrok and Whiteman, 2003](https://doi.org/10.1257/000282803769206278)

## Results

The G7 comprises Canada, France, Germany, Italy, Japan, the UK and the US. The second panel comprises Australia, Denmark, New Zealand, Norway, Sweden and Switzerland. The first proxy averages the five or four remaining countries in the same panel. The second uses every member of the other panel. Neither proxy includes either country whose correlation is being measured. The outcome remains household and nonprofit institutions serving households (NPISH) consumption per capita throughout.

| Countries and growth years | Raw gap | Projected, same panel | Residual, same panel | Projected, other panel | Residual, other panel |
| --- | ---: | ---: | ---: | ---: | ---: |
| G7, 1991–2007 | +0.149627 | +0.111176 | +0.038450 | +0.130394 | +0.019233 |
| G7, 2008–2024 | +0.045659 | +0.153467 | −0.107808 | +0.226560 | −0.180901 |
| G7, 2008–2024, excluding 2020–2021 | +0.224001 | +0.378708 | −0.154707 | +0.350822 | −0.126821 |
| Second panel, 1991–2007 | +0.044508 | +0.083876 | −0.039368 | +0.138596 | −0.094088 |
| Second panel, 2008–2024 | +0.129941 | +0.166056 | −0.036115 | +0.150810 | −0.020869 |
| Second panel, 2008–2024, excluding 2020–2021 | +0.213159 | +0.180782 | +0.032376 | +0.278303 | −0.065144 |

Each G7 mean covers 21 pairs, each second-panel mean 15. Components are rounded independently. Deletions drop observations dated by the ending year of a growth rate. All other rates retain their original one-year base. The means and regressions are recalculated on retained dates.

For the later G7 period, deleting any one of its 17 years leaves the residual gap negative. The range is −0.126848 to −0.028922 with the within-panel proxy and −0.213978 to −0.050229 with the other panel. The second panel gives a useful limit on generalization. Removing both pandemic growth years there changes the residual sign under the within-panel proxy, while the other-panel proxy still gives a negative residual.

These calculations describe selected countries and observed periods. Countries share shocks, country pairs share members, and annual observations may be serially correlated. The sign counts and time omissions measure sensitivity. They do not supply a population confidence interval. Projection on international output captures association, which can include common shocks, trade links, measurement error and other channels. It does not establish the effect of changing any one channel or the extent of consumption insurance.

## Reproduction and data

Run the following from this directory using Python 3.10 or later. The default run uses the archived CSV, without network access or external packages.

```sh
python3 verify.py
python3 verify.py --show
python3 verify.py --refetch
```

The first command checks the snapshot hash, panel coverage, all 12 result cells, all 34 single-year omissions, and controls for purely projected, purely residual and opposite-sign correlations. It also checks the noisy one-factor example and rejects a constant proxy. The second prints every result. The third compares the current WDI extract with the archived vintage and reports any revision.

The World Bank API supplied 910 decimal observations for 1990–2024, with the release stamp 2026-11-11. The CSV preserves the source decimal levels for both series. Its SHA-256 is `0d19560656e2d6443caec8220061c9543b083c72a00e9482e692b20876480474`. Both series use constant 2015 US dollars per capita. Data attribution is World Bank, World Development Indicators, CC BY 4.0, based on the national accounts sources listed on the indicator pages. The CSV reorganizes the source observations by country and year. [GDP per capita](https://data.worldbank.org/indicator/NY.GDP.PCAP.KD) · [Households and NPISH consumption per capita](https://data.worldbank.org/indicator/NE.CON.PRVT.PC.KD) · [License](https://creativecommons.org/licenses/by/4.0/) · [World Bank API extract](https://api.worldbank.org/v2/country/AUS;CAN;CHE;DEU;DNK;FRA;GBR;ITA;JPN;NOR;NZL;SWE;USA/indicator/NY.GDP.PCAP.KD;NE.CON.PRVT.PC.KD?source=2&date=1990:2024&format=json&per_page=2000)

The verifier computes a rational enclosure for every annual log growth using the first 20 terms of the atanh series. For $z=(p_t-p_{t-1})/(p_t+p_{t-1})$, the omitted tail of $2\,\mathrm{atanh}(z)$ has absolute value at most $2|z|^{41}/[41(1-z^2)]$. Each later operation uses integer intervals with outward rounding, including square roots. Both endpoints must agree at six decimal places for every reported mean, and every reported pair sign must exclude zero. This certifies rounding on the archived data. Sampling and measurement uncertainty remain separate.
