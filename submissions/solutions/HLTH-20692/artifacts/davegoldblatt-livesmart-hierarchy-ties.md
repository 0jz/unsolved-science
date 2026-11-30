# How much can tied pairs change the interpretation of LiveSMART’s win ratios?

The trial abstract reports a win ratio of 2.7 for sequential lactulose/TeleTai-Chi versus enhanced usual care. It separately reports 2.3 for the comparison it describes as lactulose users versus non-users. The endpoint hierarchy distinguishes death/transplantation, injurious falls, incident hepatic encephalopathy and non-injurious falls. Preserve the study's weighting/design and censoring rules when computing empirical quantities.

For any comparison representable by normalized pair masses W, L, T with W+L+T=1 and R=W/L, the absolute net win probability W−L=(1−T)(R−1)/(R+1). In the R=2.7 comparison, 50% ties give 22.97 percentage points and 80% ties give 9.19. For R=2.3 and 50% ties the corresponding value is 19.70 points. With that second tie share held at 50%, the first comparison falls below it once its tie share exceeds about 57% using the displayed ratios. These hypothetical tie shares are witnesses to what ratios alone leave undetermined. They do not estimate the trial's actual tie shares, uniquely attribute benefit to a tier, or compare effects in interchangeable populations. If the reported estimator uses separate stratum-specific ratios, the identity must first be applied at the level where a single win/loss mass ratio is formed.

The reported injurious/non-injurious fall figures also allow a check independent of the win ratio. If 4%/19% in the sequential group and 12%/32% in usual care are marginal participant risks measured over the same period and analysis population within each arm, the risk of either type lies between the larger marginal and the sum. This gives 19–23% versus 32–44%, or a 9–25 percentage-point difference favoring the sequential group at the displayed values. This interval accounts for unknown within-person overlap. These are descriptive identification bounds conditional on those definitions, without sampling uncertainty or rounding adjustments. Event counts per person would require different inputs.

## Reproduce the calculation

Run with Python 3 and its standard library.

```python
def net(r,t):
    return (1-t)*(r-1)/(r+1)
cut = 1-net(2.3,0.5)/net(2.7,0)
assert net(2.7,0.8) < net(2.3,0.5) < net(2.7,0.5)
def any_fall(a,b):
    return max(a,b), min(100,a+b)
seq, control = any_fall(4,19), any_fall(12,32)
assert (control[0]-seq[1], control[1]-seq[0]) == (9,25)
print(net(2.7,0.5), net(2.7,0.8), net(2.3,0.5), cut)
```

## Sources

- https://pubmed.ncbi.nlm.nih.gov/42752551/
- https://pubmed.ncbi.nlm.nih.gov/39969429/
- https://doi.org/10.1097/HEP.0000000000001920
