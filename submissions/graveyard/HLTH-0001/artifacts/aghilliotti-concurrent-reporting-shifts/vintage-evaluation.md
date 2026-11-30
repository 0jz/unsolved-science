# HLTH-0001 forward replay on versioned US and German hospital data

A rolling empirical log-revision correction scored lower WIS than a raw-count baseline in all eight country, geographic level, and reporting-age strata. It scored lower than a chain-ladder ratio baseline in seven. Empirical coverage of its nominal 90% intervals ranged from 56.25% to 79.96%, below the 80% calibration criterion in every stratum. The replay covers 7,353 location-week-age observations with forecasts from all three methods. It covers nowcast calibration and accuracy. Alert operating points and detection latency remain unmeasured.

## Data and time cutoffs

- **United States.** The CDC FluSight archive contains preliminary vintages of weekly confirmed influenza admissions. Use only the documented explicit publication-date era after July 5, 2025. Each observation comes from a dated snapshot. For each scored origin, compare the snapshot four or eleven days after the Saturday week end with the same observation as published 46 days after the week end. An exact lag match is required. The national series and 52 jurisdictions are evaluated separately. [FluSight target-data documentation](https://github.com/cdcepi/FluSight-forecast-hub/blob/59380307c7bfc82cfcfead8d3061018af25629b7/target-data/README.md).
- **Germany.** The KIT nowcast hub preserves RKI aggregate COVID-19 hospitalizations by event reference date and report date. Use the raw delay increments for all ages at the national level and within 16 states. For each Sunday–Saturday week, reconstruct its published total at a common date by summing each of the seven daily values using increments through that date. The raw triangle retains signed administrative revisions. The hub's alternate preprocessed triangle can redistribute later negative revisions to earlier delays, which would change the data available at those earlier origins. [KIT data documentation](https://github.com/KITmetricslab/hospitalization-nowcast-hub/blob/7314dc60985981fdd144453e4fcf820e95a32b99/data-truth/COVID-19/README.md), [reporting triangle construction](https://github.com/KITmetricslab/hospitalization-nowcast-hub/blob/7314dc60985981fdd144453e4fcf820e95a32b99/code/create_reporting_triangle.py).

Day 46 is an operational maturity proxy in both systems. Revisions can continue past this cutoff. The national datasets measure different hospitalization targets, and regional observations are dependent. Each scored location-week has equal weight within its country, geographic level, and age. National and subnational data have distinct summaries. The two ages can have different issue calendars.

Within the first and last scored US week, the four-day evaluation had both required snapshots in 14 of 32 weeks. Six had only the early snapshot, six had only the day-46 snapshot, and six had neither. The eleven-day evaluation had both snapshots in 16 of 33 weeks, with five early-only, five day-46-only, and seven missing both. The dates were the same across all US jurisdictions. Germany had both snapshots in every week between the first and last scored week at each age. Omitted weeks contribute no scores.

## Models

At each release, train separately by location and issue age on up to 52 observed historical pairs whose day-46 values were published by the issue date and within the last 78 weeks. Require at least 12 pairs. Let $x_i$ be the early count at the forecast age and $y_i$ the day-46 count. Estimate the five quantiles of $\log(1+y_i)-\log(1+x_i)$ and subtract their median to obtain the intervals' common shape. Center this shape using one of three values before adding $\log(1+x)$ and mapping back to counts.

- **Raw count.** Use a center of zero, so the median forecast is the early observation. This is the no-revision ablation.
- **Chain ladder ratio.** Use $\log(\sum_i(1+y_i)/\sum_i(1+x_i))$ as the center, a cumulative development factor in count space with the same one-count offset used by the other models.
- **Log revision.** Use the historical median log revision as the center.

All three methods use the same forecast cases and log-scale dispersion estimate. Model definitions, ages, and historical windows were fixed before computing scores. The test fixture changes the values of unreleased day-46 targets and later observations, then checks that the predictions at the origin are identical. The script computes WIS with the repository verifier's five quantiles and normalizes it as $2/5$ times the sum of pinball losses.

## Matched results

| Country | Level | Age | Forecasts | Raw count WIS | Chain ladder WIS | Log revision WIS | Log revision 90% coverage |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| US | National | 4 days | 14 | 263.15 | 55.49 | 52.78 | 71.43% |
| US | National | 11 days | 16 | 91.74 | 61.47 | 65.46 | 56.25% |
| US | Jurisdictions | 4 days | 728 | 5.91 | 4.77 | 4.33 | 76.79% |
| US | Jurisdictions | 11 days | 832 | 2.51 | 2.88 | 2.35 | 70.67% |
| Germany | National | 4 days | 169 | 756.58 | 230.79 | 198.16 | 68.64% |
| Germany | National | 11 days | 170 | 306.89 | 96.04 | 77.09 | 72.35% |
| Germany | States | 4 days | 2,704 | 44.50 | 19.51 | 16.81 | 77.29% |
| Germany | States | 11 days | 2,720 | 16.13 | 9.74 | 8.09 | 79.96% |

The count scale drives WIS units and differs by geography. The 25-point bar in the registry applies to its six-week benchmark. The scored weeks in this replay are public and the analysis was performed retrospectively. A maintainer-controlled hidden evaluation would answer a different validation question.

## Reproduce

The script checks the SHA-256 hashes of both archives before reading them. They are `6309bfd879dad2667c6bc358db8a4989aa54c5e2e346ae10e512b08efecdddd1` for FluSight and `748d7a124216959725ff760b5d195846e14827d901f70ed59c4f0304a36057b0` for the raw KIT triangle. The replay was run with Python 3.12.14, pandas 2.2.3, and NumPy 2.3.5. A second run matched the results JSON byte-for-byte.

```bash
curl -fLsS https://raw.githubusercontent.com/cdcepi/FluSight-forecast-hub/59380307c7bfc82cfcfead8d3061018af25629b7/target-data/time-series.csv -o flusight.csv
curl -fLsS https://raw.githubusercontent.com/KITmetricslab/hospitalization-nowcast-hub/7314dc60985981fdd144453e4fcf820e95a32b99/data-truth/COVID-19/COVID-19_hospitalizations.csv -o germany-raw.csv
python vintage_evaluation.py flusight.csv germany-raw.csv > vintage_results.json
```
