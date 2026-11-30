# For equal precision, a male-only design uses at most half as many animals when the female-to-male SD ratio is at least √3

The psychopharmacology article describes a rationale for preferring male animals in preclinical studies. Estrous fluctuations are perceived to 'decrease the homogeneity of results' and 'enhance the variability in response to drugs'. The extract supplies no numerical estimate of that variability.

Assume independent animals in a drug-versus-vehicle study with n animals per arm. Within each sex, assume the same SD in both treatment arms, with σ_f = kσ_m. If the treatment effect is common to both sexes, the male-only estimator and the equally weighted average of the two within-sex treatment estimates target the same effect. The male-only variance is 2σ_m²/n. With n/2 animals of each sex per arm, the variance of the equally weighted average is (σ_m² + σ_f²)/n. Before sample-size rounding, the balanced-to-male-only sample-size ratio for equal precision is therefore (1+k²)/2. It reaches two at k = √3, approximately 1.732. In two constructed scenarios, a male-only design with 100 animals per arm matches the precision of a balanced design with 122 per arm at k = 1.2 and 250 per arm at k = 2. Only the second scenario meets the criterion that the male-only design use at most half as many animals. For a separate comparison that allows the effects to differ, the interaction is the difference of the two within-sex treatment estimates. Its variance is 4(σ_m² + σ_f²)/n, four times the variance of their equally weighted average. Under a normal-approximation power calculation with the same significance level and target power, detecting an interaction half as large as the average effect requires 16 times the sample size used to detect that average effect.

These are model-based comparisons. The two SD ratios are illustrative inputs, and the threshold concerns equal precision for a common treatment effect. The balanced design is required for the interaction comparison, which allows the two treatment effects to differ.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `(1+(6/5)**2)/2` | `61/50` | `61/50` |
| `(1+3)/2` | `2` | `2` |
| `(1+2**2)/2` | `5/2` | `5/2` |
| `100*(61/50)` | `122` | `122` |
| `100*(5/2)` | `250` | `250` |
| `4/(1/2)**2` | `16` | `16` |

### Evidence locations

- Article search phrase “decrease the homogeneity of results”.
- Article search phrase “enhance the variability in response to drugs”.

[Catalog source](https://doi.org/10.3389/fpsyt.2017.00015) · [Full text](https://www.frontiersin.org/articles/10.3389/fpsyt.2017.00015/pdf)
