# A sample-normalized intellectual-capital index can flip rankings when a firm is added

The abstract's Results name two baseline intellectual-capital indicators: the number of computers with access to global information networks and the cost of patents and licenses for inventions, industrial designs, and utility models. The authors report developing and evaluating integrated intellectual-capital indicators for Russian economic entities. The abstract leaves the inputs and aggregation rule for those integrated indicators unspecified.

Use constructed firm data to test the rule c/c_max + p/p_max, where c is the number of network-connected computers, p is patent and license cost, and the maxima are calculated over the firms included. Firm A has 100 computers and 10 million rubles in patent and license costs. Firm B has 50 computers and 30 million rubles in costs. With A and B alone, A scores 4/3 and B scores 3/2, so B ranks higher. Add firm C with 40 computers and 90 million rubles in costs. The computer maximum stays at 100 and the cost maximum rises from 30 to 90 million rubles. A now scores 10/9, B scores 5/6, and C scores 7/5. A now ranks above B even though both firms' inputs are unchanged. This reversal rules out the proposed rule when the ranking must preserve the order of unchanged firms as the comparison set expands.

The counterexample tests a proposed sample-maximum rule for the two named indicators. Holding both reference values fixed across comparisons eliminates this mechanism for rank reversal. The construction leaves comparability across regions or years as a separate question.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `100/100+10/30` | `4/3` | `4/3` |
| `50/100+30/30` | `3/2` | `3/2` |
| `100/100+10/90` | `10/9` | `10/9` |
| `50/100+30/90` | `5/6` | `5/6` |
| `40/100+90/90` | `7/5` | `7/5` |

### Evidence locations

- Author summary search phrase “number of computers with access to global”.
- Author summary search phrase “cost of patents and licenses for inventions”.

[Catalog source](https://doi.org/10.24891/ea.20.11.1994)
