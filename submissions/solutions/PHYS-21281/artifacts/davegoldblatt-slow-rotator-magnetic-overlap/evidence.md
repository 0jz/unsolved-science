# Bounding the overlap between slow rotation and magnetic-field detections

For a common population let S denote slow rotation and M a detected large-scale field. Since P(S∩M)≤P(M), the fraction of slow rotators without a detection is at least max(0,1−P(M)/P(S)). At S=30%,M=10% this gives 2/3; at S=M=10% it gives zero. The range quoted in the review thus permits different quantitative conclusions even before imperfect field sensitivity is considered. The endpoint combinations are conditional illustrations, not matched measurements from the source.

## Reproduce

Run with Python 3.

```python
for slow,magnetic in ((0.30,0.10),(0.10,0.10),(0.30,0.05)):
    print(slow,magnetic,"minimum fraction of slow stars without detected fields",round(max(0,1-magnetic/slow),3))
```

Output:

```text
0.3 0.1 minimum fraction of slow stars without detected fields 0.667
0.1 0.1 minimum fraction of slow stars without detected fields 0
0.3 0.05 minimum fraction of slow stars without detected fields 0.833
```

[Open questions in massive star research](https://doi.org/10.1017/s1743921322003088) · [Full source](https://arxiv.org/pdf/2209.04165)
