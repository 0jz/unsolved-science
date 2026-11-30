# At a one-in-a-thousand rate, 116,989 draws give a 95% chance of seeing 100 cases

The paper illustrates representative sampling for a phenomenon present in one person per thousand. It gives 100,000 respondents as the size for a relevant subset of 100.

For X distributed as Binomial(n,.001), evaluate P(X≤99) by starting at P(X=0)=.999^n and multiplying successive terms by (n−k+1)/(999k) for k from 1 to 99. At n=100,000 the sum is 0.48668126. At n=116,988 it is 0.0500012441 and at n=116,989 it is 0.0499919475. Adding one independent draw cannot decrease the number of cases. These two neighbouring evaluations locate the smallest sample attaining at least a .95 chance of 100 or more cases. It exceeds the expectation-based sample size by 16.989%.

This assumes independent draws at known, constant prevalence. Sampling without replacement from a small population, clustering, attrition or classification error needs a different calculation.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `100000*.001` | `100` | `100` |
| `100*(116989-100000)/100000` | `16.989` | `16989/1000` |

### Evidence locations

- Article search phrase “to gain a relevant subsample of only 100”.
- Article search phrase “achieve appropriate statistical power may represent”.

[Catalog source](https://doi.org/10.31234/osf.io/ua6nr) · [Full text](https://osf.io/ua6nr/download)
