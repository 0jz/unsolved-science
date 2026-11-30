# An exact complete-mixability test on three equally spaced support points

Wang’s survey asks how to decide complete mixability from the marginal distribution. On a ternary lattice the general coupling problem reduces to one integer interval.

A tuple summing to s with k twos must contain s−2k ones and n−s+k zeros, so max(0,s−n)≤k≤floor(s/2). A coupling requires E[k]=np₂. Conversely choose a mixture of the two adjacent feasible integers around np₂ and permute each tuple uniformly. This gives the prescribed marginal for every coordinate. The lower bound follows from nonnegative p₀, p₂; the upper bound is automatic for even s, and equivalent to np₁≥1 for odd s. Affine transformations give the same test on any three equally spaced support points.

This handles discrete marginals and permits dependent coordinates. It does not classify arbitrary finite supports.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Exact ternary marginal checks: 6834
```

[Source 1](https://sas.uwaterloo.ca/~wang/papers/2015Wang-PS.pdf) · [Source 2](https://doi.org/10.1214/14-ps250)
