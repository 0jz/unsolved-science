# Finite-horizon error at a fixed overflow threshold for Brownian fluid input

Dębicki and Mandjes discuss convergence to stationarity for Gaussian storage. Restrict input to standard Brownian motion with drift −c and variance rate σ². Starting the reflected buffer empty, its value at t has the same law as the maximum of that drifted path up to t by time reversal of stationary increments.

For b>0 the finite-time exceedance probability is Φ((−b−ct)/(σ√t)) + exp(−2cb/σ²)Φ((ct−b)/(σ√t)). This follows by reflecting paths at the barrier (the exponential term accounts for drift). The limit is exp(−2cb/σ²). For b=c=σ=1, differencing gives a pointwise convergence control at horizons 1, 4 and 16.

This Brownian special case is an explicit baseline. It does not provide the workload autocorrelation or settle convergence rates for general fractional Brownian input. Numeric output rounds the analytical expression.

Run `python3 verify.py` in this directory. The reproducible output is

```text
horizon 1 finite probability 0.09041777 relative missing stationary mass 0.331898
horizon 4 finite probability 0.13250358 relative missing stationary mass 0.02092364
horizon 16 finite probability 0.13533401 relative missing stationary mass 9.44e-06
```

[Source 1](https://pure.tue.nl/ws/portalfiles/portal/3711674/Metis254811.pdf) · [Source 2](https://doi.org/10.1007/s11134-011-9237-y)
