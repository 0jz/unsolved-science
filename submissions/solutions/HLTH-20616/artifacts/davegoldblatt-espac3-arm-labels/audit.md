# Two-year survival in the ESPAC-3 row

Table 1 of the pancreatic-cancer review lists gemcitabine then 5-FU. It gives median survivals of 23.6 and 23 months, followed by two-year survival entries of 49 and 28. In the Results section of the randomized ESPAC-3 report, the 24-month overall survival estimates are 49.1% for gemcitabine and 48.1% for fluorouracil plus folinic acid. The source arm names and time point determine the comparison. [Review, Table 1](https://doi.org/10.5114/wo.2016.60066) · [Primary trial, survival results](https://jamanetwork.com/journals/jama/fullarticle/186548)

The displayed difference between the two arms is 21 percentage points in the secondary table and 1.0 point in the trial. The gemcitabine entry agrees to whole-percentage precision. The other entry misses by 20.1 points and also falls below the primary estimate’s published 95% interval, 43.8% to 52.4%. Even allowing half a point of rounding in each secondary cell and 0.05 in each primary cell, the two arm-difference estimates differ by at least 18.9 points.

Run `python3 check.py` to reproduce the comparison. This audit checks the published point estimates against each other. Its arithmetic makes no constant-hazard assumption and gives no new test of treatment superiority. The parent review covers several other regimens, which require their own source checks.
