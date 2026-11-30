# Selective microscopy verification can bias sonography accuracy estimates in a gout benchmark

In a synthetic cohort of 1,000 patients evaluated for gout, assign 300 reference-positive and 700 reference-negative statuses and assume microscopy would recover those statuses. With sensitivity 0.80 and specificity 0.90, sonography yields 240 true positives, 60 false negatives, 70 false positives, and 630 true negatives. Verify all 310 sonography-positive patients and construct the verified negative sample to contain 6 of the 60 false negatives and 63 of the 630 true negatives. This fixture verifies exactly 10% of each reference-status group among sonography-negative patients. Verified-only sensitivity is 240/246 = 40/41, about 97.6%, and specificity is 63/133 = 9/19, about 47.4%. Giving verified sonography-negative records weight 10 and verified sonography-positive records weight 1 recovers sensitivity 240/300 = 80% and specificity 630/700 = 90%. The counts and exact recovery are properties of the constructed fixture. The excerpt provides no estimates for these quantities.

## Proposed acceptance rule

Report the enrolled and verified counts by sonography result. Compare the candidate and baseline on the same target cohort using the same reference and evaluation design. With incomplete verification, report verified-only estimates and use inverse-probability weighting for full-cohort point estimates only if every relevant stratum has a positive verification probability and verification is independent of reference status conditional on the recorded variables used for weighting. If those assumptions cannot be justified, report bounds under explicit assumptions.

## Exact checks

- `240/(240+6) = 40/41`
- `63/(63+70) = 9/19`
- `240/(240+6*10) = 4/5`
- `(63*10)/(63*10+70) = 9/10`

[Publication](https://doi.org/10.47360/1995-4484-2024-7-12)
