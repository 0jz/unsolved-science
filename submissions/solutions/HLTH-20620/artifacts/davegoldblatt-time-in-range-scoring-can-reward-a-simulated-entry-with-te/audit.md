# Time-in-range scoring can reward a simulated entry with ten times as much below-range sensor time

All profiles are constructed. Each uses the same valid sensor-time denominator and states percentages in, above and below range, in that order. The illustrative baseline is 70/29/1. E1 at 70/20/10 ties the baseline on time in range and has ten times its below-range exposure. E2 at 75/15/10 gains 5 percentage points in range and also has ten times the below-range exposure. The proposed rule rejects E2 and accepts E3 at 75/24/1. All four profiles sum to 100%. The abstract supplies no numerical targets, benchmark baseline or event data.

## Proposed acceptance rule

For this proposed sensor-time benchmark, identify the public baseline and prespecify the range boundaries, fixed-seed scenarios, common valid sensor-time denominator and data-sufficiency rule. Report below-, in- and above-range percentages. Count an entry as an improvement under the proposed rule only when time in range increases and below-range time does not increase. A claim about acute complications requires a separately defined and evaluated event endpoint with its own denominator.

## Exact checks

- `70+29+1 = 100`
- `70+20+10 = 100`
- `75+15+10 = 100`
- `75+24+1 = 100`
- `70-70 = 0`
- `10/1 = 10`
- `75-70 = 5`
- `10-1 = 9`
- `1-1 = 0`

[Publication](https://doi.org/10.1177/19322968241267768) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC11571508/)
