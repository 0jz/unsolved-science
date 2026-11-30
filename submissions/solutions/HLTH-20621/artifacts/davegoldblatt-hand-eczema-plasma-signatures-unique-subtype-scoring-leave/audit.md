# Hand eczema plasma signatures: unique-subtype scoring leaves about 19 of 51 patients unlabelled, and healthy controls cannot separate aetiology from atopic background

Counts derived from the commentary. 37% of 51 is 18.87, so about 19 mixed-phenotype patients and at most 51 - 19 = 32 with a unique clinical subtype. Spread over the three named subtypes (vesicular, fissured, hyperkeratotic; the commentary lists these as examples, and any further subtype would only shrink the smallest group), at least one has 10 or fewer patients, so markers outnumber that subgroup by at least 266/10 = 26.6 to 1. 30% of 51 is 15.3; neither 15/51 (29.4%) nor 16/51 (31.4%) rounds to 30%, so that figure is approximate.

Constructed counterexample 1 (scoring). Classifier A calls a patient hyperkeratotic whenever any hyperkeratotic component is present. Classifier B does so only when the presentation is purely hyperkeratotic. On the unique-subtype set they give identical outputs and identical scores. On every mixed patient with a hyperkeratotic component they disagree; on mixed patients without one they agree. All of the roughly 19 mixed patients are unscored, and the commentary does not say how many have a hyperkeratotic component, so the benchmark cannot say which rule the reported type 1 signature supports.

Constructed counterexample 2 (comparator). Hypothesis H1: the type 2 part of the signature reflects allergic contact dermatitis of the hands. Hypothesis H2: it reflects the atopic background (asthma or rhinitis) that most of these patients carried. Both predict the same elevation against healthy controls. They differ only for an atopic person without hand eczema, or a contact-allergic patient without atopy, and the commentary describes neither as a comparison group.

Source locator: the commentary's paragraph summarising the cohort (51 patients, 40 controls, 266 markers, the 30% and 37% figures) and its paragraph on analyses limited to unique subtypes. Scope: subgroup sizes are bounds inferred from percentages in a commentary, not counts from the original study, and the classifiers and hypotheses are constructed illustrations.

## Proposed acceptance rule

Accept a subtype signature only if the protocol (a) defines labels for mixed and unclassified patients (multi-label or explicit abstention) and scores the whole enrolled cohort, (b) reports per-subgroup sample sizes and treats null contrasts from subgroups this small as inconclusive, and (c) for any aetiology-specific claim, includes a comparator matched on atopic comorbidity or stratifies by it. Accept an unsupervised molecular clustering only if cluster assignment is fixed before any comparison with clinical labels.

## Exact checks

- `51*37/100 = 1887/100`
- `51-19 = 32`
- `51*30/100 = 153/10`
- `266/10 = 133/5`

[Publication](https://doi.org/10.1111/jdv.20023) · [Article record](https://pubmed.ncbi.nlm.nih.gov/38794928/)
