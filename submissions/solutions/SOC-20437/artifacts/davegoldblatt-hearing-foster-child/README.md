# Hearing difficulty among children identified as foster children in the ACS

The Child and Youth Services Review article focuses on deaf children in the child welfare system. The ACS offers a narrower observable population: ages 5–17 living with a householder to whom they are recorded as a foster child, versus a biological child.

Cross RELSHIPP=35 or 25 with DEAR=1 (deafness or serious difficulty hearing) and compare survey-weighted shares and their difference. This gives a national descriptive contrast for a specified pair of household relationships.

The hearing item measures functional difficulty; the foster relationship to the householder excludes placements coded as relatives or group quarters. These estimates cannot count all deaf children or all child-welfare cases. Results use the 2023 U.S. ACS one-year person file. PWGTP supplies the point weights; all 80 PWGTP replicates are used jointly for each contrast. The reported standard errors use (4/80) times the sum of squared replicate deviations before taking the square root. Download the linked national person ZIP and pass its path to `python3 rebuild.py` to reproduce cells.csv.

Run `python3 verify.py` in this directory. The reproducible output is

```text
foster hearing difficulty (%) estimate 1.3874 replicate SE 0.4294
bio hearing difficulty (%) estimate 0.5613 replicate SE 0.016
foster minus biological child (pp) estimate 0.8261 replicate SE 0.4323
```

[Source 1](https://www2.census.gov/programs-surveys/acs/data/pums/2023/1-Year/csv_pus.zip) · [Source 2](https://www2.census.gov/programs-surveys/acs/tech_docs/pums/data_dict/PUMS_Data_Dictionary_2023.pdf) · [Source 3](https://www2.census.gov/programs-surveys/acs/tech_docs/pums/accuracy/2023AccuracyPUMS.pdf) · [Source 4](https://doi.org/10.1016/j.childyouth.2018.03.034)
