# The same prevalence above two-thirds among older inpatients can conceal different per-assessment and retest probabilities

Construct two populations of older inpatients. In A, a fraction 175/256 has persistently positive results and the rest persistently negative results. One assessment classifies 175/256 as affected. In B, each patient has four independent assessments, each positive with probability 1/4. The probability of at least one positive is 1 − (3/4)^4 = 175/256. The patient-level probabilities coincide exactly, while per-assessment positivity is 175/256 in A and 1/4 in B.

Now select patients in each population immediately after a positive assessment and add one retest. Give the intervention zero effect by construction. The probability of a negative retest is zero in A and 3/4 in B. An observed positive-to-negative transition can therefore occur without an intervention effect. Persistence and independence are assumptions of the two examples. The excerpt supplies no evidence choosing between them.

## Proposed acceptance rule

For a prevalence benchmark, specify the eligible patient population, assessment schedule and rule for classifying a patient. Give separate patient and assessment denominators when comparing ever-positive prevalence with per-assessment positivity. For a claim of intervention-attributable resolution, estimate the retest outcome expected without the intervention under the same selection rule and schedule.

## Exact checks

- `1-(3/4)*(3/4)*(3/4)*(3/4) = 175/256`
- `175/256-2/3 = 13/768`

[Publication](https://doi.org/10.1016/j.clinme.2026.100674) · [Article record](https://pubmed.ncbi.nlm.nih.gov/43020334/)
