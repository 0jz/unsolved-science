# How much of a 50 nm particle was already present at 5 nm?

The atmospheric review pairs the example of growth from 5 to 50 nm with reported growth rates of order 1–10 nm/h. The added volume represents 99.9% of the final volume for a sphere. The elapsed time follows from the 45 nm diameter difference, not from the final diameter itself. For a hypothetical 10-hour residence interval, the constant-rate threshold is therefore 4.5 nm/h, which falls inside the reported range. A particle experiencing the slow end would not finish the interval in that time. This control does not estimate a field survival probability or assert a constant condensed-phase density.

## Reproduce

Run with Python 3.

```python
d0,d1=5,50
print("initial fraction of final volume:",(d0/d1)**3)
print("hours at 1 and 10 nm/h:",[(d1-d0)/g for g in (1,10)])
print("required growth rate for 10 h:",(d1-d0)/10)
```

Output:

```text
initial fraction of final volume: 0.0010000000000000002
hours at 1 and 10 nm/h: [45.0, 4.5]
required growth rate for 10 h: 4.5
```

[Open questions on atmospheric nanoparticle growth](https://doi.org/10.1038/s42004-020-00339-4) · [Full source](https://www.nature.com/articles/s42004-020-00339-4.pdf)
