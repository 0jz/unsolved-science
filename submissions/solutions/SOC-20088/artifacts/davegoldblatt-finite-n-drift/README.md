# Finite-system departures from the proposed SQ(2) mean-field correction

The refined mean-field paper, Table 1, prints N times the simulated SQ(2) waiting-time discrepancy at N=10,20,30,50,100 and compares it with λ²/[2(1−λ)].

Subtract the proposed limit before rounding it. Locate every increase in the residual as N rises and quantify the relative discrepancy at N=100 for each traffic load. This checks the stronger hypothesis that finite-N estimates approach the limit monotonically; it is distinct from the asymptotic conjecture.

The table contains simulation estimates. Departures from monotonicity of the printed points do not reject the underlying limit or imply monotonicity fails for exact expectations.

Run `python3 verify.py` in this directory. The reproducible output is

```text
0.7 increasing N-steps: [(30, 50)] relative excess at N=100 (%): 8.061
0.9 increasing N-steps: [(30, 50)] relative excess at N=100 (%): 5.2
0.95 increasing N-steps: [] relative excess at N=100 (%): 4.194
```

[Source 1](https://repository.uantwerpen.be/docstore/d:irua:11611) · [Source 2](https://doi.org/10.1007/s11134-022-09756-9)
