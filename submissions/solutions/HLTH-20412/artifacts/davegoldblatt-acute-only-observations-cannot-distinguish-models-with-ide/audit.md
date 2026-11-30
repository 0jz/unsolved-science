# Acute-only observations cannot distinguish models with identical acute responses and different chronic responses

First use constructed models with the same population, outcome and follow-up. Both predict acute excess risk bD. Under a protracted schedule with the same total dose D, model A predicts bD and model B predicts bD/2. At D = 50 arbitrary dose units the acute predictions are both 50b, while the protracted predictions are 50b and 25b. Take b positive and sufficiently small for these to be valid excess risks. No acute observation distinguishes the models. A protracted outcome at the matched dose can discriminate between their predictions.

Separately, use arbitrary response units and stipulate two schedule-specific curves, acute Rₐ(D) = D + D²/2 and protracted Rₚ(D) = D. At D = 1 their responses are 3/2 and 1. At D = 2 they are 4 and 2. Fit each schedule by equally weighted least squares through the origin. Using only D = 1 gives an acute-to-protracted slope ratio of 3/2. Using both matched doses gives an acute slope of (1 × 3/2 + 2 × 4)/(1² + 2²) = 19/10 and a protracted slope of 1, hence a ratio of 19/10. The fixed-dose response ratios themselves are 3/2 and 2. The change in fitted ratio reflects how the fit weights those doses. All curves and factors here are constructed, and the commentary supplies no measured value for them.

## Proposed acceptance rule

Define the factor by specifying the outcome, target population, exposure schedules, total doses and comparison method. To evaluate an empirical dose-rate prediction, use evidence that distinguishes schedules at comparable total dose and accounts for population and follow-up differences. For a fitted slope ratio, report the fit, dose window and weighting. If changing the window changes the quantity being estimated, report the window-specific results. Acute-only fit cannot validate a parameter that enters only the protracted response.

## Exact checks

- `50/2 = 25`
- `1*1+1/2*1*1 = 3/2`
- `2*1+1/2*2*2 = 4`
- `(1*(3/2)+2*4)/(1*1+2*2) = 19/10`

[Publication](https://doi.org/10.15761/mri.1000139) · [Article record](https://www.oatext.com/pdf/MRI-2-139.pdf)
