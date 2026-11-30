# How counting GEDs changes the Black–White educational attainment gap among US young adults

The 2016 social-work plenary cites high-school completion gaps between racial groups. A cross-sectional check asks what happens when an alternative credential counts as completion among 25–34-year-olds, using Black-alone and White-alone respondents of any Hispanic origin.

Contrast any high-school credential (SCHL≥16) with regular diploma or higher (SCHL=16 or SCHL≥18; GED/alternative SCHL=17 is excluded). The difference between the two racial gaps is exactly the difference in GED-only rates. Estimate it with person and replicate weights.

Adult educational attainment is a stock. It differs from the source’s student cohort completion outcome, and these two racial categories omit multiracial respondents. Results use the 2023 U.S. ACS one-year person file. PWGTP supplies the point weights; all 80 PWGTP replicates are used jointly for each contrast. The reported standard errors use (4/80) times the sum of squared replicate deviations before taking the square root. Download the linked national person ZIP and pass its path to `python3 rebuild.py` to reproduce cells.csv.

Run `python3 verify.py` in this directory. The reproducible output is

```text
White minus Black regular (pp) estimate 3.7635 replicate SE 0.2337
White minus Black regular,GED (pp) estimate 3.1039 replicate SE 0.1988
White minus Black GED (pp) estimate -0.6596 replicate SE 0.1327
```

[Source 1](https://www2.census.gov/programs-surveys/acs/data/pums/2023/1-Year/csv_pus.zip) · [Source 2](https://www2.census.gov/programs-surveys/acs/tech_docs/pums/data_dict/PUMS_Data_Dictionary_2023.pdf) · [Source 3](https://www2.census.gov/programs-surveys/acs/tech_docs/pums/accuracy/2023AccuracyPUMS.pdf) · [Source 4](https://doi.org/10.1086/686296)
