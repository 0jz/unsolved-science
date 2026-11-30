# Rank agreement of both error scores for all ten published spectral CT teams

Sidky and Pan describe 100 simulated cases and define s1 as the mean image RMSE and s2 from the worst region of interest. Reading all ten rows of Table 1 gives 45 strict pairwise agreements. The smallest separation in s1 occurs between Duke QIAL and BME NUC (0.00401 versus 0.00410), and s2 also puts Duke ahead (0.0521 versus 0.0718).

The first-place and second-place scores are especially sensitive to the choice of metric in magnitude. Their rank remains unchanged while the runner-up/winner ratio increases from 9.13 to 44.41. The two metrics reuse errors from the same data and the table was selected on the primary metric. The comparison concerns these ten published entries on this simulated challenge.

## Reproduce

Run with Python 3.

```python
from itertools import combinations

scores = [(6.80e-7, 2.20e-6), (6.21e-6, 9.77e-5), (1.87e-4, 6.81e-3), (2.52e-4, 2.44e-2), (4.08e-4, 2.54e-2), (1.34e-3, 4.60e-2), (4.01e-3, 5.21e-2), (4.10e-3, 7.18e-2), (7.73e-3, 8.24e-2), (1.04e-2, 1.09e-1)]
pairs = list(combinations(scores, 2))
print("concordant pairs:",sum((b-a)*(d-c)>0 for (a,c),(b,d) in pairs),"/",len(pairs))
print("runner-up/winner ratios:",*(round(scores[1][i]/scores[0][i],2) for i in (0,1)))
```

Output:

```text
concordant pairs: 45 / 45
runner-up/winner ratios: 9.13 44.41
```

[Report on the AAPM deep‐learning spectral CT Grand Challenge](https://doi.org/10.1002/mp.16363) · [Challenge report, Table 1](https://arxiv.org/pdf/2212.06718)
