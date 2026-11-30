# Mexico-born self-employment in the US changes with business incorporation and degree status

The Baker Institute paper asks about migration of skilled Mexican entrepreneurs. For a separate 2023 benchmark, define skilled as a bachelor’s degree or higher and compare civilian employed Mexico-born people aged 25–64 across education groups.

Count incorporated and unincorporated self-employed workers separately (COW=7 and COW=6) and compare the share of employed people who are self-employed in each degree group. Calculate how restricting the definition to incorporated businesses changes the degree-group contrast.

Class of worker describes the current main job. It cannot identify firm founders, migration motives or entrepreneurs in a secondary job. Results use the 2023 U.S. ACS one-year person file. PWGTP supplies the point weights; all 80 PWGTP replicates are used jointly for each contrast. The reported standard errors use (4/80) times the sum of squared replicate deviations before taking the square root. Download the linked national person ZIP and pass its path to `python3 rebuild.py` to reproduce cells.csv.

Run `python3 verify.py` in this directory. The reproducible output is

```text
degree inc (%) estimate 3.3903 replicate SE 0.2999
degree uninc,inc (%) estimate 9.8051 replicate SE 0.443
other inc (%) estimate 3.6349 replicate SE 0.1097
other uninc,inc (%) estimate 14.785 replicate SE 0.2096
Change in degree minus nondegree gap when dropping unincorporated (pp) estimate 4.7352 replicate SE 0.4051
```

[Source 1](https://www2.census.gov/programs-surveys/acs/data/pums/2023/1-Year/csv_pus.zip) · [Source 2](https://www2.census.gov/programs-surveys/acs/tech_docs/pums/data_dict/PUMS_Data_Dictionary_2023.pdf) · [Source 3](https://www2.census.gov/programs-surveys/acs/tech_docs/pums/accuracy/2023AccuracyPUMS.pdf) · [Source 4](https://openalex.org/W2774278739)
