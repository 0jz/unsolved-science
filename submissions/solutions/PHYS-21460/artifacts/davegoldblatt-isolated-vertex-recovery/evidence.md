# Why positive detection overlap differs from exact recovery in the sparse block model

In a balanced two-block calculation at even n, the probability that a vertex has no incident edge is (1−a/n)^(n/2−1)(1−b/n)^(n/2). It has the same value for either label and tends to exp[−(a+b)/2]. For a=8,b=2 the threshold in the article is exceeded: s=(a−b)/2=3 and d=(a+b)/2=5. Thus positive overlap is compatible with a nonvanishing fraction of isolated vertices. Under a balanced prior, exchanging the unknown opposite labels of two isolated vertices leaves this graph likelihood unchanged. The illustration conditions on balance for the finite-n formula; the paper’s independent balanced-in-expectation labels give the same limit.

## Reproduce

Run with Python 3.

```python
from math import exp
for n in (100,1000,10000):
    iso=(1-8/n)**(n//2-1)*(1-2/n)**(n//2)
    print(n,"isolated probability",round(iso,6))
print("limit",round(exp(-5),6))
```

Output:

```text
100 isolated probability 0.006122
1000 isolated probability 0.006677
10000 isolated probability 0.006732
limit 0.006738
```

[A Proof of the Block Model Threshold Conjecture](https://doi.org/10.1007/s00493-016-3238-8) · [Full source](https://arxiv.org/pdf/1311.4115)
