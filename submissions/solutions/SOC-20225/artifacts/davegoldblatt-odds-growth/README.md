# Translating annual growth in convergence odds into changes in prevalence

The brain-science study defines Q=P(X)/(1−P(X)) in Model A, fits log odds against publication year, and discusses roughly 3% annual growth for cross-topic convergence. Converting an odds multiplier to changes in the share of papers requires a starting share.

Use annual odds multiplier 1.03 as a rounded calibration. After h years the new share is R p/(1−p+R p) with R=1.03^h. The maximum percentage-point increase over every initial share is 100(√R−1)/(√R+1), attained at p=1/(1+√R). The verifier compares three starting shares and checks the maximizer.

The calibration concerns the annual odds reading of Model A. It does not re-estimate a regression coefficient, attribute funding effects, or convert the separately reported citation premium.

Run `python3 verify.py` in this directory. The reproducible output is

```text
1 years; point changes at baseline 10/50/90%: [0.269, 0.739, 0.263] maximum: 0.739
5 years; point changes at baseline 10/50/90%: [1.411, 3.688, 1.254] maximum: 3.693
10 years; point changes at baseline 10/50/90%: [2.992, 7.336, 2.364] maximum: 7.376
```

[Source 1](https://www.nature.com/articles/s41599-021-00869-9.pdf) · [Source 2](https://doi.org/10.1057/s41599-021-00869-9)
