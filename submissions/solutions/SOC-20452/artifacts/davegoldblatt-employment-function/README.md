# Employment comparisons across single and overlapping functional difficulties

The disability, rehabilitation and inclusion article identifies barriers to participation in work and other environments. The US ACS allows an empirical check of how a broad disability category mixes different functional profiles.

For people aged 25–64, distinguish hearing without ambulatory difficulty, ambulatory without hearing difficulty, both, and neither. Compute civilian employment for each profile, retaining other disability domains in all groups. Compare the two single-domain groups with the overlap.

The four groups depend on two reported functional limitations. They do not rank severity, measure accommodations or identify an effect of rehabilitation. Results use the 2023 U.S. ACS one-year person file. PWGTP supplies the point weights; all 80 PWGTP replicates are used jointly for each contrast. The reported standard errors use (4/80) times the sum of squared replicate deviations before taking the square root. Download the linked national person ZIP and pass its path to `python3 rebuild.py` to reproduce cells.csv.

Run `python3 verify.py` in this directory. The reproducible output is

```text
both civilian employment (%) estimate 28.1303 replicate SE 0.6323
hearing civilian employment (%) estimate 67.1953 replicate SE 0.3569
ambulatory civilian employment (%) estimate 29.5794 replicate SE 0.2176
neither civilian employment (%) estimate 79.3498 replicate SE 0.0454
Hearing without ambulatory minus ambulatory without hearing (pp) estimate 37.6159 replicate SE 0.3968
```

[Source 1](https://www2.census.gov/programs-surveys/acs/data/pums/2023/1-Year/csv_pus.zip) · [Source 2](https://www2.census.gov/programs-surveys/acs/tech_docs/pums/data_dict/PUMS_Data_Dictionary_2023.pdf) · [Source 3](https://www2.census.gov/programs-surveys/acs/tech_docs/pums/accuracy/2023AccuracyPUMS.pdf) · [Source 4](https://doi.org/10.3389/fresc.2020.622575)
