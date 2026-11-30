# Greek-validation intercept alone can beat a cross-lingually informative model on cognitive-score RMSE

Construct a labeled Greek validation set with scores 20 and 28, giving a fixed constant prediction of 24. Four separate Greek test speakers have scores 18, 22, 26 and 30. The constant yields squared errors 36, 4, 4 and 36, hence MSE 20 and RMSE √20. An English-trained predictor returning 13, 17, 21 and 25 has MSE 25 and RMSE 5, despite perfect test ordering. Thus the constant wins the literal RMSE comparison. Its rank correlation is undefined, while the model's is 1 in this sample. To illustrate equal calibration access, suppose the same model predicted 15 and 23 on the validation speakers. Their mean residual is +5. Freezing that adjustment before testing gives test MSE 0 in this construction. No challenge score, label-release practice or cause of the offset is inferred.

## Proposed acceptance rule

Declare permitted target-language label access before evaluation. Report held-out RMSE for each predictor under the same access conditions. If labeled Greek validation scores are permitted, include their mean as a constant baseline and fit any model calibration on validation data before testing. For a separate claim about speaker ordering, report a prespecified rank measure with uncertainty across test speakers. Record a constant predictor's correlation as undefined. Award each claim on its own metric.

## Exact checks

- `((18-24)*(18-24)+(22-24)*(22-24)+(26-24)*(26-24)+(30-24)*(30-24))/4 = 20`
- `(5*5*4)/4 = 25`

[Publication](https://doi.org/10.1109/ojsp.2024.3378595) · [Article record](https://pubmed.ncbi.nlm.nih.gov/38957540/)
