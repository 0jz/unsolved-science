# Sharp maximum difference between item-weighted and subject-weighted MMLU accuracy

The psychometric review discusses how benchmark scoring and sampled tasks affect interpretation. The original MMLU release covers 57 subjects. A score pooled over test items weights each subject by its item count; a subject-average gives every subject equal weight.

For per-subject accuracy aᵢ in [0,1], the score difference is the dot product of a with nᵢ/N−1/57. The weights sum to zero. Summing their positive entries gives the maximal absolute gap. A hypothetical response sheet answering every item in precisely the overweight subjects correctly attains it. The opposite sheet attains the negative endpoint. The construction respects each subject’s integer question count.

This is a sharp design sensitivity based on observed test-set sizes. It does not describe any model’s measured accuracy. The snapshot uses only the 57 individual test configurations; the all configuration is a cross-check, never counted twice.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Overweight subjects: 16 of 57 ; test items: 14042
Attaining micro / macro / difference (pp): 55.7114 28.0702 27.6413
```

[Source 1](https://github.com/hendrycks/test) · [Source 2](https://datasets-server.huggingface.co/size?dataset=cais%2Fmmlu) · [Source 3](https://doi.org/10.1080/15366367.2026.2720515)
