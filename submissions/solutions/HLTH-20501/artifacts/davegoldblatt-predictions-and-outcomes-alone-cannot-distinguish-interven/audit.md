# Predictions and outcomes alone cannot distinguish intervention feedback from a change in untreated risk

Construct two post-deployment cohorts of 100 flagged records, with a prediction of 2/5 for every record. In A, 40 records would have an event in the absence of intervention, and the simulated intervention prevents 20 of those events. In B, untreated risk has fallen to 1/5 and there is no intervention. Assign the same 20 realized event labels to the same records in both inputs. Both yield 20 observed events, 40 expected events, and an observed-to-expected ratio of 1/2. The untreated targets are 2/5 and 1/5, respectively. A deterministic monitor given only the paired predictions and realized outcomes must return the same answer for both inputs, so it cannot return the correct untreated risk in both. Both cohorts have the same realized risk of 1/5. Exposure data would distinguish this pair, but A contains no unexposed records from which to estimate its untreated risk directly.

The abstract motivates the monitoring question. All rates and cohort counts are constructed.

## Proposed acceptance rule

Declare whether each scored claim concerns realized risk under the deployed policy or risk in the absence of the model-triggered intervention. For attribution to untreated risk, publish the simulated ground truth or specify an identifying design and its assumptions. Include a paired case with identical permitted inputs and score an undetermined result as correct when those inputs leave attribution unresolved. For updating claims, replay predictions, available labels, and updates in chronological order. A fixed seed can make that replay reproducible.

## Exact checks

- `40/100 = 2/5`
- `(40-20)/100 = 1/5`
- `20/100 = 1/5`
- `20/(100*2/5) = 1/2`
- `2/5 == 1/5 = false`

[Publication](https://doi.org/10.3389/fdgth.2022.958284)
