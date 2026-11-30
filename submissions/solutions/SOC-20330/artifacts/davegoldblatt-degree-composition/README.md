# Women's share of US environmental engineering bachelor's awards

Blaney et al. used the American Society for Engineering Education database to compare degrees awarded to women in 2008, 2012, and 2016. This analysis takes a separate 2022–23 cross-section from revised federal IPEDS Completions records. Differences in program coverage and classification limit comparisons over time across the two sources.

IPEDS counts 1,066 awards to women among 1,878 environmental engineering first-major bachelor's awards (56.763%). Other fields in engineering counted 29,375 of 117,232 (25.057%). These are award-level shares across the 50 states and DC.

**Does the mix of institutions explain the contrast?** At the 106 institutions awarding degrees in both categories, start from the 1,836 environmental awards, including 1,050 to women. Each school's weight is its environmental award count divided by 1,836. Apply those weights to the schools' shares of other engineering awards going to women. The standardized comparison is 26.351%, leaving a 30.839 percentage-point gap (57.190% minus 26.351%). The 42 environmental awards outside common support contribute only to the national comparison.

Run `python3 verify.py` here for the two comparisons. To reproduce each retained institution from the federal files, download both ZIPs below and run `python3 verify.py C2023_A.zip HD2023.zip`. The extract uses file C2023_a_RV.csv, filters first majors (MAJORNUM=1), bachelor’s (AWLEVEL=5), six-digit CIP 14 programs, and splits environmental/environmental health engineering (14.1401) from all other 14-series codes. Institutional location is based on HD2023 state FIPS. The CSV retains unit IDs with positive counts in either field.

IPEDS counts awards and uses its reported categories for women. This exercise holds institution composition fixed on common support. It cannot identify admissions, student choices, persistence, the effects of policies, or diversity along other dimensions.

[Original study](https://doi.org/10.1089/ees.2017.0337) · [NCES Completions ZIP](https://nces.ed.gov/ipeds/datacenter/data/C2023_A.zip) · [NCES directory ZIP](https://nces.ed.gov/ipeds/datacenter/data/HD2023.zip)
