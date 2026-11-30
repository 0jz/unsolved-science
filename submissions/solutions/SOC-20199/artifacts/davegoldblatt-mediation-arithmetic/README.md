# The printed direct, indirect and total effects in the SME PROCESS table

Table 4 of the emerging-market SME study lists the direct effect of agility on value creation as 0.20, the indirect effect through responsible collaborative innovation as 0.12, and the total effect as 0.20. Path coefficients into and out of the mediator are 0.41 and 0.29.

Under the common-scale linear additive mediation interpretation, multiply the two paths to check the indirect row. Bound direct plus indirect by allowing independent rounding to hundredths. Even the lowest feasible sum is above the largest feasible total. The diagnostic contrasts the two components printed in the same PROCESS table.

Different standardizations or conditioning would require a different decomposition. The check cannot select a replacement for the total or direct row without estimation details.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Path product rounding range: [0.115425, 0.122425] direct + indirect rounding range: [0.31, 0.33]
Smallest discrepancy relative to printed total: 0.105
```

[Source 1](https://openresearch.surrey.ac.uk/view/delivery/44SUR_INST/12172900680002346/13172900670002346) · [Source 2](https://doi.org/10.1111/jpim.12661)
