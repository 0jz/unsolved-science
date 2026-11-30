# How closely can one response-to-survival rule fit all three NeoALTTO arms?

The primary NeoALTTO report gives breast pathologic complete response counts of 38/154 (lapatinib), 44/149 (trastuzumab) and 78/152 (combination). The follow-up gives arm-level three-year event-free survival estimates of 78%, 76% and 84%, respectively. Consider the specific model E(p)=(1−p)q₀+pq₁ with the same two conditional survival probabilities in all arms. It is a calibration restriction on these summaries.

The middle response fraction lies a proportion h of the way from the first to the last. Linear interpolation from the outer survival estimates predicts 79.0934% there, giving a 3.0934-point discrepancy. If every fitted value has error at most e, interpolation gives a discrepancy at most 2e. The minimum possible maximum error is about 1.55 points. Moving the endpoint line down by half the discrepancy attains equality, with both implied conditional probabilities in [0,1]. Whole-percentage rounding can shrink the discrepancy by at most one point, leaving a minimum achievable maximum error of at least 1.0467 points.

These are descriptive bounds on displayed estimates. Sampling error, missing or unobserved response, and the timing of progression relative to surgery affect a patient-level analysis. This calculation does not test a causal mediation hypothesis or validate a treatment surrogate.

## Reproduce the calculation

Run with Python 3 and its standard library.

```python
p0, p1, p2 = 38/154, 44/149, 78/152
h = (p1-p0)/(p2-p0)
gap = (1-h)*0.78 + h*0.84 - 0.76
slope = 0.06/(p2-p0)
q0 = 0.78 - slope*p0 - gap/2
assert 0 <= q0 <= q0+slope <= 1
print(100*gap/2, 100*(gap-0.01)/2)
```

## Sources

- https://pmc.ncbi.nlm.nih.gov/articles/PMC5705192/
- https://pubmed.ncbi.nlm.nih.gov/25130998/
- https://doi.org/10.1001/jamaoncol.2016.3947
