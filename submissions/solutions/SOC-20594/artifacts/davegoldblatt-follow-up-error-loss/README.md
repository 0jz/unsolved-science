# Cost of an incorrect detail needed to reverse the value of follow-up reporting

Kontogianni et al. report mean follow-up response accuracy of 60% in experiment 1 and 75% in experiment 2. Initial report accuracy was 83% and 87.5%, respectively. New details comprised 18–22% and 21–22% of total output across conditions.

Define a transparent utility per newly reported correct detail of +1 and a penalty per incorrect detail of c. For an equal-weight accuracy p the score per unit of reporting is p−c(1−p). Its sign switches at p/(1−p). Recompute this boundary for the initial and follow-up rates, and stress the follow-up comparison at c=2. This tests how the user’s loss function changes the value of extra information.

The chosen loss is a scenario. The reported response accuracy averages need not equal pooled accuracy per detail. The calculation assigns no legal value, effect of questioning, or decision weight to any actual statement.

Run `python3 verify.py` in this directory. The reproducible output is

```text
experiment 1 break-even follow-up / initial: 3/2 83/17 follow-up net at c=2: -1/5
experiment 2 break-even follow-up / initial: 3 7 follow-up net at c=2: 1/4
```

[Source 1](https://research.lancaster-university.uk/en/publications/tell-me-more-about-this-an-examination-of-the-efficacy-of-follow-/) · [Source 2](https://doi.org/10.1002/acp.3675)
