# An aging-associated sarcopenia benchmark needs separate phenotype and etiology labels

Constructed benchmark. Each dataset contains 100 phenotype-positive records and the same 100 phenotype-negative controls. The two etiologic groups within the positive records have identical age, strength, mass and performance distributions. One group is classified as age-associated and the other as having a competing cause. Detector A flags 90% of age-associated cases and 10% of competing-cause cases. Detector B, the fixed baseline, flags 10% and 90%, respectively. Both flag zero controls.

With 80 age-associated and 20 competing-cause positives, phenotype-only sensitivity is (72 + 2)/100 = 74% for A and (8 + 18)/100 = 26% for B. With 20 age-associated and 80 competing-cause positives, it is (18 + 8)/100 = 26% for A and (2 + 72)/100 = 74% for B. Specificity is 100% for both on the fixed controls. When sensitivity is calculated only among age-associated cases, A scores 90% and B scores 10% in both datasets.

The abstract's opening definition and final distinction from other atrophic diseases motivate the benchmark scope. The classifications and detector rates are fictional. The example tests a scoring rule and makes no claim about causal mechanisms.

## Proposed acceptance rule

For a benchmark explicitly scoped to aging-associated sarcopenia, record the phenotype and etiologic classification separately. Prespecify how records are classified as age-associated, attributed to a named competing cause, or mixed or uncertain. Freeze the classifications before scoring. Report sensitivity among cases classified as age-associated and specificity on a declared control set. Report outcomes and counts for competing-cause and mixed or uncertain groups separately. Treat the etiologic classification as a benchmark convention and document its evidentiary basis.

[Publication](https://doi.org/10.1016/j.arr.2020.101200) · [Article record](https://pubmed.ncbi.nlm.nih.gov/33130247/)
