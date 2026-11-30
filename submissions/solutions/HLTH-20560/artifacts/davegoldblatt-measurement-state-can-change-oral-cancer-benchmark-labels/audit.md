# Measurement state can change oral cancer benchmark labels near a threshold

Use a synthetic fixture with 25% linear shrinkage and two toy rules: a margin is clear above 5 mm and close otherwise, and a size label is B above 20 mm and A otherwise. The same 6 mm in-situ margin yields 6 mm and clear in situ, then 6 × 3/4 = 4.5 mm and close after fixation. The same 22 mm in-situ dimension yields 22 mm and B in situ, then 22 × 3/4 = 16.5 mm and A after fixation. The fixture contains two paired examples and isolates measurement state. The excerpt reports no population estimates, and the toy rules make no claim about clinical staging.

## Proposed acceptance rule

For benchmarks that use measurement-derived labels, record the measurement state, measured value, and label rule. Compare methods on the same records and report agreement and record counts by measurement state. If the benchmark uses a common reference state, specify and validate any conversion before scoring.

## Exact checks

- `6 * 3/4 = 9/2`
- `22 * 3/4 = 33/2`
- `6 > 5 and 6 * 3/4 <= 5 = true`
- `22 > 20 and 22 * 3/4 <= 20 = true`

[Publication](https://doi.org/10.1007/s00405-015-3655-0) · [Article record](https://pubmed.ncbi.nlm.nih.gov/26003319/)
