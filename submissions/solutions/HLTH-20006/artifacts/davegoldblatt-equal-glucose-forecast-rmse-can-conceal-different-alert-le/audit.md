# Equal glucose forecast RMSE can conceal different alert lead times and opposite rankings under two scoring rules

Use the constructed observations 120, 110, 100, 90, 80, 70, 60, 50 and 40 mg/dL at five-minute intervals from t = 0 through 40 minutes. Issue six 15-minute-ahead forecasts from t = 0 through 25. P outputs the current reading. Q outputs the current reading minus 60 mg/dL. Both use only the reading available at issuance. The target values are 90, 80, 70, 60, 50 and 40 mg/dL. P has six errors of +30 mg/dL and Q has six of -30 mg/dL, so both have RMSE 30 mg/dL.

Use 70 mg/dL or below as the toy definition of a positive target. The event starts at t = 25. Merge consecutive positive forecasts into one alert issued at the start of the run, and match alerts issued from t = 0 through onset to this event. P first alerts at t = 25 and Q at t = 0. Both match the one event and have zero unmatched alert runs, so an event score rewarding greater lead time favors Q by 25 minutes.

For target-time balanced accuracy, score all six forecasts individually at their target timestamps. There are four positive and two negative targets. P has one true positive, three false negatives, two true negatives and zero false positives, for balanced accuracy (1/4 + 2/2)/2 = 5/8. Q has four true positives, zero false negatives, zero true negatives and two false positives, for balanced accuracy (4/4 + 0/2)/2 = 1/2. This score favors P. The abstract supplies the distinction between prediction and alerting. All readings, alert rules and scores are constructed, and the example establishes no performance result for a patient or device.

## Proposed acceptance rule

For a benchmark claim about glucose forecast or alert timing, specify the forecast horizon and evaluate a persistence baseline that repeats the current reading at that horizon. For alert claims, specify the event definition, warning window, alert grouping and event matching rules before evaluation. Report event recall with its event denominator, lead time among matched events, and false alerts per monitored day. If using target-time classification, name the metric and report its confusion counts. For claims about forecast time gain, estimate delay on target-timestamped forecasts using a prespecified alignment method that accounts for constant bias. Report horizon minus delay and its uncertainty where delay is identifiable, and report it as unidentifiable where shifts and bias cannot be distinguished. Report RMSE alongside the measures relevant to the timing claim. For a filtering claim, measure any delay introduced by the filter.

## Exact checks

- `sqrt(6*30^2/6) = 30`
- `sqrt(6*(-30)^2/6) = 30`
- `25-25 = 0`
- `25-0 = 25`
- `(1/4+2/2)/2 = 5/8`
- `(4/4+0/2)/2 = 1/2`

[Publication](https://doi.org/10.2174/157339908785294361) · [Article record](https://pubmed.ncbi.nlm.nih.gov/18690899/)
