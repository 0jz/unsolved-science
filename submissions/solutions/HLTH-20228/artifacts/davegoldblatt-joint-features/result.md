# What do the reported clinical features tell us jointly about diagnostic delay?

Table 2 of Aparício Martins, Figueira Vilela and Cabete compares 142 people diagnosed with hidradenitis suppurativa within five years of symptom onset with 143 diagnosed later. Three rows have category counts that sum to the full group sizes. Each feature was more frequent in the late group. Do the published counts establish that people with at least two of the features were also more frequent in that group? [Study and Table 2](https://doi.org/10.1159/000534845)

| Feature | Early, out of 142 | Late, out of 143 |
| --- | ---: | ---: |
| Follicular phenotype (F) | 20 | 37 |
| BMI of at least 25 (B) | 76 | 96 |
| Mild disease in the reported IHS4 category (M) | 44 | 64 |

We use these three features because their complementary categories account for everyone in each group. The paper reports each separately. The combined profiles below are illustrative secondary analyses of this retrospective clinic sample.

## What follows from the published counts

The table gives sharp bounds for the number meeting each threshold and for the difference in percentages (late group minus early group). Each endpoint comes from a possible joint table with integer counts. Different rows can reach their endpoints in different tables.

| Number of features present | Possible early counts | Possible late counts | Difference, percentage points |
| --- | ---: | ---: | ---: |
| At least one | 76–140 | 96–143 | −31.46 to +46.48 |
| At least two | 0–64 | 27–98 | −26.19 to +68.53 |
| All three | 0–20 | 0–37 | −14.08 to +25.87 |

Even reporting every pair of features separately can leave the direction unresolved. The following two hypothetical reconstructions have identical counts for each individual feature and for every pair within each delay group. Each column sums to the actual group size.

| Features present | Early, case A | Late, case A | Early, case B | Late, case B |
| --- | ---: | ---: | ---: | ---: |
| None | 60 | 0 | 54 | 18 |
| F only | 0 | 18 | 6 | 0 |
| B only | 24 | 61 | 30 | 43 |
| F and B only | 14 | 0 | 8 | 18 |
| M only | 0 | 29 | 6 | 11 |
| F and M only | 6 | 0 | 0 | 18 |
| B and M only | 38 | 16 | 32 | 34 |
| All three | 0 | 19 | 6 | 1 |

In case A, 58 of 142 early patients and 35 of 143 late patients have at least two features (−16.37 percentage points). In case B, the counts are 46 and 71 (+17.26 points). The pairwise counts in these examples were constructed. The published study supplies only the individual margins used above.

**A small data request would settle this comparison.** Ask the authors for the count with at least two features in each delay group. With the known group sizes, those two integers determine the observed difference. If all three pairwise intersections are already available by group, the count with all three features in each group also suffices. The at-least-two count is the sum of the three pairwise intersections minus twice the triple intersection.

## Reproduction and scope

Run `python3 verify.py` with Python 3.10 or newer. The program enumerates all possible pairwise intersection counts. For each choice, nonnegativity of the eight joint cells gives an integer interval for the triple intersection. All three threshold counts are affine in that last integer, so testing both ends gives the exact extrema. The code independently checks this calculation against every three-person dataset and checks the published margins and pairwise agreements against both example reconstructions.

These are identification bounds imposed by missing cross-tabulations. They describe the 285 people in the source. Sampling uncertainty, recall of symptom onset, referral patterns, and changes in features between onset and assessment are separate issues. A joint table would settle this retrospective comparison. Predicting delay at an initial clinical visit would require features measured at that visit and separate validation.
