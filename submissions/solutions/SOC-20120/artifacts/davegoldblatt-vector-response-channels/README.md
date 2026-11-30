# Which WeBWorK prompt pairs account for the other-response category?

Table 9 classifies 76 vector items by prompt representation and expected response object. It distinguishes six single representations from six combinations of two representations.

Aggregate the Other column within each prompt group, then remove the five n-tuple-plus-endpoints items and repeat. Compare the dual-minus-single response rate with and without that particular representation pair; the size of the gap changes. Other includes verbal answers, equations and single points as defined by the authors.

The sensitivity result concerns the sampled repository items and this coding of prompts. It cannot be interpreted as a comparison of student performance.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Single, dual, dual without n-tuple+endpoints: 3/58 1/3 1/13
Difference dual minus single, all and leave-out (pp): 28.161 2.52
```

[Source 1](https://www.researchsquare.com/article/rs-2479116/latest.pdf) · [Source 2](https://doi.org/10.21203/rs.3.rs-2479116/v1)
