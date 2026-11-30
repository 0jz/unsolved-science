# The reported stapler odds ratio of 3.61 is not the crude stapler-versus-all-other-closures contrast, which reconstructs to 2.45

Sources and inputs: abstract, Methods (283 patients who underwent distal pancreatectomy, January 2000 to May 2010) and Results (hand-sewn suture 44.5%, pancreaticojejunal anastomosis 24%, stapler 31.5%; surgical morbidity 50.2% of all cases and 65.2% in the stapling group, p=0.001; 'univariate and multivariate logistic analyses indicated that closure by stapler [OR=3.61; p<0.001] is a risk factor for surgical morbidity'). The unit is the patient. Only the abstract was available; no per-technique counts were checked against the full text.

Taking every percentage as a share of 283, 50.2% is uniquely 142 events and 44.5% is uniquely 126 hand-sewn closures. An anastomosis share of 24% allows 67 to 69, so the stapler group is 88 to 90, and only 89 patients with 58 events reproduces 65.2%. The non-stapler group is then 194 patients with 142 - 58 = 84 events (43.3%), and the crude odds ratio is (58 x 110)/(31 x 84) = 2.45, not 3.61. A search over all feasible splits of the 84 events between hand-sewn (126) and anastomosis (68) finds one split, 43 hand-sewn events, whose crude stapler-versus-hand-sewn odds ratio rounds to 3.61 (4814/1333 = 3.611); no split rounds to 3.61 with anastomosis as the reference. That split would mean hand-sewn morbidity of 43/126 = 34.1% and anastomosis morbidity of 41/68 = 60.3%.

The 89/58 and 194/84 counts are reconstructions from rounded percentages and hold only if closure technique and morbidity are complete for all 283 patients. They are unique under half-up rounding, but 89/283 is 31.45%, which displays as 31.4% against the printed 31.5%. The 43/41 split is a hypothetical, not an observation. A single rounded match found by search is weak evidence, and it would imply anastomosis morbidity far above hand-sewn, a difference the abstract does not mention. If 3.61 is a multivariable estimate, the per-technique rates stay unidentified. A gap between a crude pooled 2.45 and a model-based 3.61 does not show an error in the paper. All contrasts are crude associations in an observational series, not causal effects of closure technique.

## Reproduce the result

Run `python3 check.py` from this directory. Inputs are transcribed from the source cited below. The assertions exercise the stated numerical result.

[Source publication](https://doi.org/10.1007/s00268-011-1022-x) · [Source record](https://pubmed.ncbi.nlm.nih.gov/21387132/)
