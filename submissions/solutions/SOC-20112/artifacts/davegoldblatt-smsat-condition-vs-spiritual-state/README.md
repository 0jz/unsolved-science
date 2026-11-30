# Near-perfect SMSAT condition accuracy leaves spiritual-state accuracy undetermined

The related-work section attributes near-perfect classification of spiritual meditation, music, and silence from acoustic time series to Suleman et al. (2025). The authors connect that result to treating spiritual practice as a measurable signal. The supplied extracts report no independent spiritual-state outcome for the classified observations.

Constructed example using the three reported condition labels. Take 100 observations per condition. The classifier correctly labels all music and silence observations and labels 98 meditation observations correctly, assigning the other two to music. Condition accuracy is 298/300 in both cases. Use the same binary rule in both cases and predict that the state is present whenever the classifier predicts meditation. In Case A, split each actual-condition and predicted-condition group evenly between state present and state absent. The rule has sensitivity 49/150 and specificity 101/150, giving balanced accuracy of 0.50. In Case B, assign the state as present in all 100 meditation observations and absent in all 200 music and silence observations. The same rule has sensitivity 98/100 and specificity 200/200, giving balanced accuracy of 0.99. The rule clears chance on the constructed state outcome only in Case B, even though the condition predictions are identical.

The observations and state labels are constructed solely to test what condition accuracy implies. They make no claim about the actual SMSAT recording protocol, classifier inputs, or participants' states.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `298/300` | `149/150` | `149/150` |
| `(49/150 + 101/150)/2` | `0.50` | `1/2` |
| `(98/100 + 200/200)/2` | `0.99` | `99/100` |

### Evidence locations

- Article search phrase “differentiate between spiritual meditation, music, and silence”.
- Article search phrase “treating spiritual practice as a distinct signal”.

[Catalog source](https://doi.org/10.5281/zenodo.18444382) · [Full text](https://zenodo.org/records/18444383/files/The%20Entwined%20Metaverse%20of%20Mathematical%20Spiritualism-Thinking%20Mathematics%20Through%20The%20Lens%20of%20Spirituality,%20Open%20Problems,%20and%20Phenomenal%20Outlooks.pdf)
