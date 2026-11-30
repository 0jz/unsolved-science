# A diurnal-profile benchmark can miss persistent pituitary-adrenal suppression

Two synthetic models give identical predictions at every scored point of an unperturbed 24-hour profile. During the same sustained cortisol-excess input, sample one normalized axis-activity readout at the same phase on each of four successive days. The unsuppressed reference at that phase is 1. Model A predicts [0.25, 1, 1, 1] and Model B predicts [0.25, 0.25, 0.25, 0.25]. A diurnal-only score ties them. Under an illustrative persistence rule that requires activity at or below 0.5 on all four sampled days, Model A passes on one day and fails the rule, while Model B passes on all four and meets it. This example addresses the prolonged suppression named in the final sentence of the abstract. The days, readouts, and cutoff are synthetic. The example establishes a scoring failure and supplies no reference trajectory for humans.

## Proposed acceptance rule

Require each benchmark submission to name the abstract's phenomenon it claims to explain and specify an observable, a comparison dataset, and a scoring rule for that phenomenon. Score prolonged suppression on time-resolved observations under the exposure conditions covered by the claim. Evaluate retained responsiveness during ACTH therapy separately when the claim covers it. Report diurnal fit, suppression duration, and retained responsiveness as separate results where applicable. Require quantitative claims about recovery after exposure ends to have their own observations and scoring rule.

[Publication](https://doi.org/10.1016/0960-0760(91)90037-6) · [Article record](https://pubmed.ncbi.nlm.nih.gov/1659447/)

Run `python3 check.py` to reproduce the worked example.
