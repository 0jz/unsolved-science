# Endpoint must be ccRCC versus all other masses, not malignant versus benign: identical reads score 1 or 4/5 and two readers swap rank

A constructed cohort has 100 indeterminate masses, comprising 60 clear cell RCC, 20 non-clear-cell RCC, and 20 benign masses. Reader A flags exactly the 60 clear cell RCC masses. Reader B flags all 80 malignant masses.

With clear cell RCC as the positive class, both readers have sensitivity 60/60. A has specificity 40/40 and accuracy 100/100. B has specificity 20/40 and accuracy 80/100. With all malignancies as the positive class, A has sensitivity 60/80, specificity 20/20, and accuracy 80/100. B has sensitivity 80/80, specificity 20/20, and accuracy 100/100.

With B as the baseline and strict improvement in accuracy as the constructed gate, A passes under the clear cell RCC label and fails under the malignancy label. For these stipulated reader behaviors, the strict ordering depends on having at least one non-clear-cell malignancy. All counts and scores are synthetic.

## Proposed acceptance rule

Prespecify a mass-level benchmark for clear cell RCC versus all other confirmed diagnoses, with non-clear-cell malignancies and benign lesions in the negative class. Declare how indeterminate status is determined before tracer interpretation. Declare the reference procedure, how unresolved diagnoses are handled, and the resulting scored population. If histopathology is required, report how many eligible masses lack that reference and how they are handled. Report counts for clear cell RCC, other malignancies, and benign lesions, along with sensitivity and specificity and their denominators. Prespecify the primary metric and score the candidate and baseline on identical masses with identical reference labels.

## Exact checks

- `60/60 = 1`
- `40/40 = 1`
- `(60+40)/100 = 1`
- `20/40 = 1/2`
- `(60+20)/100 = 4/5`
- `60/80 = 3/4`
- `20/20 = 1`
- `80/80 = 1`
- `(80+20)/100 = 1`

[Publication](https://doi.org/10.2214/ajr.14.12490) · [Article record](https://pubmed.ncbi.nlm.nih.gov/25055257/)
