# Exact missed-crossing probability in a pinned Brownian path

The exact-SDE simulation card concerns what a finite simulation can certify. For a standard Brownian bridge on [0,1], test the distinction between sampling exact point values and deciding whether the continuous path has reached a barrier.

The reflection principle gives P(max≥b | endpoints 0,0)=φ(2b)/φ(0)=exp(−2b²) for b>0. The conditional midpoint is normal with mean zero and variance 1/4. Any midpoint hit implies a genuine path hit, so subtract its Gaussian tail from the exact crossing probability to find the missed probability after observing that single interior time.

This conditional Brownian control makes no claim about the general diffusion algorithms or adaptive stopping problems in the cited paper. It tests a continuous-path event rather than endpoint distribution fidelity.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Barrier 0.5 continuous, midpoint, missed mass: 0.6065307 0.1586553 0.4478754
Barrier 1 continuous, midpoint, missed mass: 0.1353353 0.0227501 0.1125852
Barrier 1.5 continuous, midpoint, missed mass: 0.011109 0.0013499 0.0097591
```

[Source 1](https://doi.org/10.1007/s11134-022-09835-x)
