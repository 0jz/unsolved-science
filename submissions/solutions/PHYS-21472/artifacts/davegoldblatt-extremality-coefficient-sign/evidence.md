# Which coefficient controls the extremality correction?

At the level of the written inequalities take α₁=α₂=1. With α₃=1, 2 or 3 the expression in Eq. (5) is 1, 0 or −1. These constructed coefficient tuples demonstrate that positivity of the first two entries by itself does not fix the sign. They make no assertion that the last tuple has a consistent UV completion. The role of the paper’s additional hypotheses is precisely to restrict which quartic and curvature couplings can arise together.

## Reproduce

Run with Python 3.

```python
for a3 in (1,2,3):
    print("alpha1=alpha2=1, alpha3=",a3,"combination:",2-a3)
```

Output:

```text
alpha1=alpha2=1, alpha3= 1 combination: 1
alpha1=alpha2=1, alpha3= 2 combination: 0
alpha1=alpha2=1, alpha3= 3 combination: -1
```

[Weak Gravity Conjecture from Unitarity and Causality](https://doi.org/10.1103/physrevlett.123.051601) · [Full source](https://arxiv.org/pdf/1810.03637)
