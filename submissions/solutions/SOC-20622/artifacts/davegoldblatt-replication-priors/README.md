# Changing the alternative model and changing the prior model odds

Kanai asked how a replication should use earlier findings. Boekel and colleagues report two Bayes factors for each of 17 effects in Table 1 of their reply. The planned analysis uses the confirmatory alternative. The exploratory analysis uses an alternative informed by the original study. Both factors compare the null with their respective alternative.

**Changing the alternative.** Fix equal prior model odds. Apply the same evidence rule to both factors and match the results by effect ID. A factor above 1 favors the null. At the stronger cutoff, put factors ≥3 in the null category, factors ≤1/3 in the alternative category, and all others in the middle.

| Evidence rule | Confirmatory totals | Exploratory totals | Matched transitions, confirmatory to exploratory |
|---|---|---|---|
| Direction (factor 1) | 16 null, 1 alternative | 11 null, 6 alternative | 11 stay null, 1 stays alternative, and effects 12–16 move from null to alternative |
| Factor of three | 8 null, 9 middle, 0 alternative | 9 null, 7 middle, 1 alternative | 8 stay null and 7 stay in the middle. Effect 7 moves from middle to alternative. Effect 11 moves from middle to null. |

The source table reports factors to two decimals. The nearest reported factors to the three boundaries are 0.27 (near 1/3), 1.06 (near 1), and 3.32 (near 3). Rounding to the nearest 0.01 preserves every classification.

**Changing the prior model odds.** Hold each published factor fixed. With prior alternative-to-null odds t, the posterior alternative-to-null odds equal t/BF. For t of 1/3, 1, and 3, the confirmatory counts favoring the alternative are 0, 1, and 9. The corresponding exploratory counts are 1, 6, and 8.

Run `python3 verify.py` to replay the counts from the 17 published pairs. Several effects share studies or participants, so the counts describe these effects without an independence assumption. [Kanai commentary](https://doi.org/10.1016/j.cortex.2015.02.020) · [Boekel et al. reply, Table 1](https://pure.uva.nl/ws/files/61950135/1_s2.0_S001094521500221X_main.pdf)
