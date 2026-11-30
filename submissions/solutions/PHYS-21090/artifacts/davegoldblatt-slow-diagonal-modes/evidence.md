# Finite-mode truncation can create a uniform decay rate absent from the full system

For x(0) in ℓ², xₙ(t)=exp(−t/n)xₙ(0). Dominated convergence applied to the square norm gives x(t)→0 for every fixed state. On the first N coordinates the norm of the evolution is exp(−t/N). Taking N to infinity first gives norm one at each finite t. At t=100 the truncations N=10 and N=1000 give norms exp(−10) and exp(−0.1). This example isolates the order of quantifiers in the survey’s discussion of infinite-dimensional stability. It already fails the uniform zero-input decay required for ISS without introducing an input operator.

## Reproduce

Run with Python 3.

```python
from math import exp
for modes in (10,100,1000,10000):
    print(modes,"operator norm at t=100:",round(exp(-100/modes),6))
```

Output:

```text
10 operator norm at t=100: 4.5e-05
100 operator norm at t=100: 0.367879
1000 operator norm at t=100: 0.904837
10000 operator norm at t=100: 0.99005
```

[Input-to-State Stability of Infinite-Dimensional Systems: Recent Results and Open Questions](https://doi.org/10.1137/19m1291248) · [Full source](https://arxiv.org/pdf/1910.01714)
