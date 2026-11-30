# Different reference labels can yield different pediatric off-label rates for identical prescriptions

Use the same 100 synthetic pediatric prescription records under two fictional reference labels. Thirty records are for drug D prescribed to children aged 6 to 11. Label A permits that use from age 6 and label B from age 12. Of the other 70 records, 10 are off-label under both references and 60 are on-label under both. All 100 records are in the denominator under each reference.

The off-label rate is 10/100 = 10% under A and (10+30)/100 = 40% under B, a fourfold difference with identical records.

## Proposed acceptance rule

Specify the prescription denominator, reference jurisdiction and label version or date, and counting rules for off-label, unlicensed, and unclassifiable records. Use those definitions in both validation stages. For a comparison of prescribing against a common standard, apply the same reference labels and counting rules to all datasets. Identify any rates calculated under local rules as such.

## Exact checks

- `10/100 = 1/10`
- `(10+30)/100 = 2/5`
- `(2/5)/(1/10) = 4`

[Publication](https://doi.org/10.15690/pf.v12i3.1355)
