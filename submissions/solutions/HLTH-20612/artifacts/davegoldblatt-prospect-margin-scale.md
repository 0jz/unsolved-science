# What absolute DFS loss corresponds to PROSPECT's hazard-ratio margin?

PROSPECT compared a selective chemoradiotherapy strategy following FOLFOX with routine neoadjuvant chemoradiotherapy in eligible patients. Its primary analysis compared the upper confidence limit for the disease-free survival hazard ratio to 1.29. The control group's reported five-year DFS was 78.6%. Under constant proportional hazards with common time origin, cumulative hazards satisfy H₁(t)=rH₀(t), hence the survival at the margin is S₀(t)^r. The implied loss is S₀−S₀^1.29.

At the observed control estimate the loss is 5.30 percentage points. At hypothetical control survivals of 60%, 70%, 80% and 90%, it is respectively 8.26, 6.88, 5.01 and 2.71 points. Differentiating gives a maximum loss of 9.34 points at baseline survival 41.56%. These are translations of the design margin under one hazard model, not observed treatment harms, subgroup estimates or clinical recommendations. Without proportional hazards, a single reported HR does not determine a particular five-year difference.

## Reproduce the calculation

Run with Python 3 and its standard library.

```python
r = 1.29
peak = r**(-1/(r-1))
def loss(s):
    return 100*(s-s**r)
for s in (0.60, 0.70, 0.786, 0.80, 0.90, peak):
    print(s, loss(s))
assert round(loss(0.786), 2) == 5.30
```

## Sources

- https://doi.org/10.1056/NEJMoa2303269
- https://doi.org/10.1159/000522006
