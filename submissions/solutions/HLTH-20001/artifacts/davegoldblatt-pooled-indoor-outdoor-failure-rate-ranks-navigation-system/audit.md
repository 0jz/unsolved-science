# Pooled indoor/outdoor failure rate ranks navigation systems backwards under unequal scenario mix (Simpson reversal)

Constructed comparison with A as the submission and B as the baseline. A fails 32 of 80 indoor trials and 2 of 20 outdoor trials. B fails 9 of 20 indoor trials and 12 of 80 outdoor trials. A has lower failure rates indoors (2/5 versus 9/20) and outdoors (1/10 versus 3/20). Raw pooling nevertheless ranks B ahead, with 21 failures per 100 trials versus 34 for A.

Applying common weights of 1/2 to the same stratum rates gives A a score of 1/4 and B a score of 3/10, reversing the pooled verdict. This calculation illustrates the effect of the scoring weights on the synthetic data. The proposed benchmark would measure both systems on the same route trials. The abstract supplies the two settings, and the trial counts and relative difficulty are constructed.

## Proposed acceptance rule

Freeze the baseline version, indoor and outdoor route trials, trial-level failure definition, and stratum weights before scoring. Evaluate both systems on the same trials and report failures and total trials for each stratum. For this fixed benchmark, declare a win if the submission's observed failure rate is no higher in either stratum and its prespecified weighted failure rate is strictly lower. Use the same scoring weights for both systems.

## Exact checks

- `32/80-9/20 = -1/20`
- `2/20-12/80 = -1/20`
- `(32+2)/100-(9+12)/100 = 13/100`
- `(32/80+2/20)/2 = 1/4`
- `(9/20+12/80)/2 = 3/10`
- `1/4-3/10 = -1/20`

[Publication](https://doi.org/10.3390/s19153404)
