# No reference standard or metric for the proposed 24-hour pH-metry criteria, so rankings flip

In a synthetic cohort of 100 children with diabetes, an independent reference assigns 20 positive and 80 negative labels for the target condition. Rule A labels 18 reference positives and 20 reference negatives as positive. Rule B is stricter, with its 14 true positives and 4 false positives all drawn from the cases A calls positive. A has sensitivity 9/10, specificity 3/4, accuracy 39/50, and Youden's J of 13/20. B has sensitivity 7/10, specificity 19/20, accuracy 9/10, and Youden's J of 13/20. A wins on sensitivity, B wins on accuracy, and they tie on J.

For a separate scoring scenario on the same 100 children, replace the independent reference with A's own calls. The resulting labels contain 38 positives and 62 negatives. A then scores 1 on sensitivity and specificity by construction. B calls 18 of those 38 positives positive and all 62 negatives negative, yielding sensitivity 9/19 and specificity 1. Thus circular labels award A a sensitivity win over this baseline and permit a tie against another perfect scorer. The abstract supplies the proposed 24-hour pH-metry approach. The cohort, rules, and counts are synthetic.

## Proposed acceptance rule

Prespecify the pediatric evaluation population, sampling and eligibility rules, an independently determined reference standard for the target condition, an executable baseline decision rule, the primary metric, and how ties are scored. Keep the evaluated pH-metry result out of reference-label assignment. Report cohort size, the proportion classified as positive by the reference, and the four confusion-matrix counts for each rule. Deduplicate the source locators.

## Exact checks

- `18/20 = 9/10`
- `60/80 = 3/4`
- `14/20 = 7/10`
- `76/80 = 19/20`
- `9/10+3/4-1 = 13/20`
- `7/10+19/20-1 = 13/20`
- `(18+60)/100 = 39/50`
- `(14+76)/100 = 9/10`
- `18+20 = 38`
- `100-38 = 62`
- `(14+4)/38 = 9/19`
- `62/62 = 1`

[Publication](https://doi.org/10.21508/1027-4065-2016-61-3-114-123)
