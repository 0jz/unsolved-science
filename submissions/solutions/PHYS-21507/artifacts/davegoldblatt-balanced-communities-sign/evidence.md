# Opposite community structures at the same expected degree and signal-to-noise ratio

For k balanced communities, write d=[a+(k−1)b]/k and Δ=a−b. Then a=d+(k−1)Δ/k and b=d−Δ/k. For k=4,d=8 and Δ=8 or −8 this gives (14,6) or (2,10). In each case the stated SNR equals Δ²/(k²d)=1/2. Within-community edges are more likely in the first case and less likely in the second. The pair tests whether a benchmark records the direction of community structure even when d and SNR agree. The article’s assertion that some subthreshold models permit detection does not by itself settle those two parameter points.

The audit by phase-shift-lab documents that Abbe and Sandon proved the Decelle et al. achievability conjectures and questions the use of a finite numerical test for that asymptotic result. The matched pair above addresses a benchmark-design question: which model parameters distinguish two opposite community structures when their mean degree and signal-to-noise ratio agree? [Related audit, PR #1907](https://github.com/Okidoki9903/unsolved-science/pull/1907)

## Reproduce

Run with Python 3.

```python
from fractions import Fraction as F
k,d = 4,8
for gap in (8,-8):
    a=d+F((k-1)*gap,k)
    b=d-F(gap,k)
    print("a,b:",a,b,"mean degree:",(a+(k-1)*b)/k,"SNR:",(a-b)**2/(k*(a+(k-1)*b)))
```

Output:

```text
a,b: 14 6 mean degree: 8 SNR: 1/2
a,b: 2 10 mean degree: 8 SNR: 1/2
```

[Detection in the stochastic block model with multiple clusters: proof of the achievability conjectures, acyclic BP, and the information-computation gap](https://doi.org/10.48550/arxiv.1512.09080) · [Full source](https://arxiv.org/pdf/1512.09080)
