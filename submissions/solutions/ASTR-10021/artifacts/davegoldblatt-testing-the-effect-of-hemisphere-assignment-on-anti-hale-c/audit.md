# Testing the effect of hemisphere assignment on anti-Hale classifications

Use a hypothetical cohort of 14,838 classifiable bipoles and set its pooled heliographic anti-Hale fraction to p = 367/14,838 = 2.47338%. Suppose the two references predict opposite leading polarities for 1% of the cohort, or 148.38 expected regions. A model with a constant violation rate p relative to the heliographic reference predicts 3.67 apparent violations in that subset under heliographic classification and 144.71 under magnetic classification. A model with a constant violation rate q relative to the magnetic reference gives p = 0.99q + 0.01(1 − q), so q = 10,931/727,062 = 1.50345%. It predicts 146.149 apparent violations in the same subset under heliographic classification and 2.231 under magnetic classification. The models have exactly the same pooled heliographic fraction. Their paired predictions differ because the assumed reference and constant conditional rate differ. The 1% share and the model predictions are hypothetical.

## Acceptance rule

Prespecify bipolar-region eligibility, polarity quality cuts, cycle assignment, and a magnetic-equator estimate with position uncertainty derived independently of the tested regions’ leading polarities. Classify each eligible region under both equators using the same assigned cycle and measured leading polarity. Publish the paired classification counts and denominators by cycle, signed latitude, and whether the two references predict opposite polarities. Propagate equator and polarity uncertainty. When testing an equator-misassignment model, compare conditional rates on shared support in cycle phase, absolute latitude, region flux, and measurement quality. Attribute the difference to misassignment only under an explicit model for intrinsic violations and classification errors. The paired counts directly measure sensitivity to the reference choice.

Run `python3 check.py` to reproduce the numerical example.

[Temporal and Latitudinal Distribution of anti-Hale Active Regions in the Synthetic Solar Cycle](https://doi.org/10.31401/ws.2022.proc.02)
