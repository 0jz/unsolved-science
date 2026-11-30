# A product score can reward worse temporal resolution in a joint neuroimaging benchmark

Consider a constructed calibration benchmark where smaller is better on both axes. Spatial resolution is the cube of the measured spatial response width for an isotropic response, expressed in mm³. Temporal resolution is the measured temporal response width, expressed in ms. The baseline has 27 mm³ and 2,000 ms, giving a product of 54,000 mm³·ms. Candidate X has 1 mm³ and 20,000 ms, giving 20,000 mm³·ms. Candidate Y has 8 mm³ and 1,500 ms, giving 12,000 mm³·ms.

A rule requiring a lower product passes both candidates. X has a temporal response ten times as wide as the baseline's, so the two-axis rule fails X. Y has smaller values on both axes and passes. The values are constructed and the result concerns improvement relative to a chosen baseline. The workshop excerpt establishes the challenge's name and supplies no measured performance for any modality.

## Proposed acceptance rule

For a benchmark designed to detect improvement without regression, prespecify a comparable public baseline, an effective spatial resolution measure, an effective temporal resolution measure, and a common measurement protocol. Estimate both measures from the same acquisition for each evaluated method under matched test conditions. For deterministic measurements, require the candidate to be no worse on either axis and strictly better on at least one. For noisy measurements, prespecify how uncertainty in the paired differences enters the decision. Report the two differences alongside any composite score.

## Exact checks

- `27 * 2000 = 54000`
- `1 * 20000 = 20000`
- `8 * 1500 = 12000`
- `1-27 = -26`
- `20000-2000 = 18000`
- `20000/2000 = 10`
- `8-27 = -19`
- `1500-2000 = -500`

[Publication](https://doi.org/10.1109/tbme.2013.2283970) · [Article record](https://pubmed.ncbi.nlm.nih.gov/24108705/)
