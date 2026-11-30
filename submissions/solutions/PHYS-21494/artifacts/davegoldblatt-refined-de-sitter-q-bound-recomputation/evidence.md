# Which of four tabulated points limits the de Sitter exponent?

Write x=√(2ε). The proposed condition is x^q−aη≥1−a. At each of the four Table 2 rows, 0<x<1 and 0<1−a+aη<1 for a=0.286. Consequently q≤log(1−a+aη)/log(x); the inequality reverses on division by the negative denominator. The minimum comes from (x,η)=(0.875,−0.162).

The comparison recovers a numerical consequence of the proposed inequality for the authors’ tabulated examples. The decimal inputs are rounded and the admissible ceiling changes when a changes. This calculation provides no independent test of the underlying models or of the conjecture beyond these data.

## Reproduce

Run with Python 3.

```python
from math import log
rows=[(0.950,-0.077),(0.927,-0.151),(0.875,-0.162),(0.885,-0.318)]
for a in (0.286,0.5):
    ceilings=[log(1-a+a*eta)/log(x) for x,eta in rows]
    print(a,[round(q,3) for q in ceilings],"binding row",1+ceilings.index(min(ceilings)))
```

Output:

```text
0.286 [7.178, 5.267, 3.025, 3.873] binding row 3
0.5 [15.076, 11.304, 6.514, 8.807] binding row 3
```

[Further Refining the de Sitter Swampland Conjecture](https://doi.org/10.1002/prop.201800105) · [Full paper](https://arxiv.org/pdf/1811.08889)
