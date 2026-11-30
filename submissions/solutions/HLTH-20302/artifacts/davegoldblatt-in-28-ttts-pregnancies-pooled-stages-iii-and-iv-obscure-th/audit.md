# In 28 TTTS pregnancies, pooled stages III and IV obscure the Doppler association, and no gestational-age cutoff perfectly predicts survival of both twins

In order of zero, one and two survivors through the first 28 days after delivery, the 9, 5 and 14 pregnancies divide into advanced-stage counts of 6, 4 and 2 and early-stage counts of 3, 1 and 12. Thus 10/12 advanced and 4/16 early pregnancies had fewer than two survivors. The adverse-outcome odds ratio is (10×12)/(2×4) = 15. Predicting both survive for early stage and fewer than two for advanced stage is correct in 12 + 10 = 22 of 28 pregnancies. The one-sided Fisher probability is 96,278/30,421,755, about 0.00316. The equal binary outcome margins give a two-sided probability of about 0.00633. Infant survival is (4 + 2×2)/24 = 8/24 in advanced stages and (1 + 2×12)/32 = 25/32 in early stages.

Keep these counts fixed. In completion A, all 12 advanced pregnancies are stage III with abnormal Doppler. Both survive in 2/12 pregnancies with abnormal Doppler and 12/16 with normal Doppler. In completion B, the 10 advanced pregnancies with fewer than two survivors have hydrops and normal Doppler, which the stated stage IV definition permits. The other two are stage III with abnormal Doppler. Both now survive in 2/2 pregnancies with abnormal Doppler and 12/26 with normal Doppler. The observed grouped table permits opposite directions of association.

For a threshold predicting both survive at later delivery ages, the pregnancy with no survivors at 29 weeks and the pregnancy with two survivors at 28 weeks cannot both be classified correctly. Reversing the threshold direction fails on the no-survivor pregnancy at 21 weeks and the two-survivor pregnancy at 39 weeks. This rules out perfect single-cutoff classification in this series and leaves the strength of probabilistic prediction open.

## Proposed acceptance rule

Declare the prediction time and score zero, one or two perinatal survivors per pregnancy. At diagnosis, exclude delivery-derived inputs. To assess the contribution of Doppler, retain the actual Doppler finding and hydrops status separately, including for stage IV, and compare predictions with and without Doppler on held-out pregnancies. For the secondary binary outcome of both twins surviving, apply the fixed rule 'predict both survive for stages I/II' to the same held-out pregnancies as the candidate and report paired performance with uncertainty. Its 22/28 accuracy in the source series is descriptive. Keep each pregnancy intact in validation and uncertainty calculations.

## Exact checks

- `9+5+14 = 28`
- `6+4+2 = 12`
- `(10*12)/(2*4) = 15`
- `10+12 = 22`
- `4*1+2*2 = 8`
- `1*1+12*2 = 25`
- `8/24 = 1/3`
- `1001*91+364*14+91 = 96278`

[Publication](https://doi.org/10.1055/s-2002-25193) · [Article record](https://pubmed.ncbi.nlm.nih.gov/11961724/)
