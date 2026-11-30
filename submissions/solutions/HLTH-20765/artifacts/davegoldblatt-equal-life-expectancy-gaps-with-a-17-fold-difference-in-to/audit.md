# Equal life-expectancy gaps with a 17-fold difference in total lifespan variance: the group-gap metric cannot score lifespan inequality

Construct two populations with two equally weighted groups each. In Population 1, everyone in group A dies at 80 and everyone in group B at 70. The gap is 10 years, the overall mean is 75 years, both within-group variances are zero, and the between-group and total variances are both 25 years squared. In Population 2, group A splits evenly between 60 and 100 and group B between 50 and 90. The group means and overall mean are unchanged. Each within-group variance is 400 years squared, and total variance is 425 years squared. The between-group shares are 1 and 25/425 = 1/17, respectively.

A score based only on the gap gives both populations the same result even though Population 2 has 17 times the total variance. In Population 2, predicting each person's lifespan by their group mean accounts for 1/17 of total variance. Within either group, a fair random draw of a 20-year upward or downward deviation and an unobserved fixed trait with two equally prevalent states yielding those same deviations produce the same group-specific age-at-death distributions. Those distributions alone cannot distinguish the two explanations.

Locator: abstract, second open question. The ages and weights are constructed, and the numerical comparison is specific to variance.

## Proposed acceptance rule

For the same population and period, report group weights, group life expectancies, the between-group gap, within-group lifespan variances, and total lifespan variance. Report the between-group share when total variance is positive. For this variance-based benchmark, score predictions against the specified variance targets. For any attribution to nature, nurture, or chance, state the model, data structure, and assumptions, and show which observables distinguish competing attributions.

## Exact checks

- `(80+70)/2 = 75`
- `((80-75)*(80-75)+(70-75)*(70-75))/2 = 25`
- `((60-80)*(60-80)+(100-80)*(100-80))/2 = 400`
- `((60-75)*(60-75)+(100-75)*(100-75)+(50-75)*(50-75)+(90-75)*(90-75))/4 = 425`
- `25/425 = 1/17`

[Publication](https://doi.org/10.1111/padr.12717)
