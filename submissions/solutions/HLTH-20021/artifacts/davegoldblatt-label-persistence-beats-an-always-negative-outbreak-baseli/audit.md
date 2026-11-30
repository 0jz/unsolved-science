# Label persistence beats an always-negative outbreak baseline on weekly accuracy while missing the only onset

Constructed series with immediate availability of completed weekly labels. Weeks 53 through 60 are positive, the other 96 weeks are negative, and week 0 is negative. At the start of week t, persistence issues the label observed in week t−1. Always-negative is correct in 96/104 weeks, or 12/13 (92.3%), and detects 0/8 positive weeks. Persistence is positive in weeks 54 through 61. It misses week 53 and falsely labels week 61, giving accuracy 102/104 = 51/52 (98.1%), sensitivity 7/8 and specificity 95/96. Thus persistence strictly beats the specified always-negative comparator on weekly accuracy. If a warning must begin at least one week before onset, neither rule warns of the week-53 onset. The persistence alarm begins at week 54, with signed lead 53−54 = −1 week. These are constructed scores. The review supplies the early-detection motivation and reports no such benchmark result.

## Proposed acceptance rule

For an early-warning benchmark, publish the baseline rule, evaluation weeks and chronological split. At each forecast time, use only information available then, including any reporting delay. Prespecify when an alarm is issued, the eligible pre-onset warning window and how alarms are matched to onsets. Compare the fraction of onsets warned in that window at a common false-alarm budget, reporting the numerator, denominator and unmatched alarms for each rule. Include always-negative and persistence rules, plus a seasonal baseline where sufficient history exists. For a claim about adaptation, also identify the held-out condition change and report performance across it.

## Exact checks

- `104-8 = 96`
- `96/104 = 12/13`
- `104-2 = 102`
- `102/104 = 51/52`
- `8-1 = 7`
- `96-1 = 95`

[Publication](https://doi.org/10.37933/nipes/7.4.2025.si75)
