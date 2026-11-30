# Can these episode predictions distinguish country as well as television format?

Taylor Arnold’s six production labels cover five countries because the U.K. main series and Junior series are distinct classes. His Table 1 reports results for six classes, and Figure 1 exposes enough cross-class counts to ask a second question. If we keep every predicted label and score only its country, how many errors survive? This applies to his 303 selected episodes on official YouTube channels, with partial seasons as described in §4. [Versioned paper, Table 1 and Figure 1](https://zenodo.org/records/24058855)

Figure 1 gives 36 main U.K. episodes assigned to Junior and one Junior episode assigned to the main show. These are the only six-class errors whose predicted and actual country agree. The six-format diagonal sums to 220. The five-country diagonal therefore sums to 257. This changes episode-weighted accuracy from 72.61% to 84.82%, a gain of 12.21 percentage points. Of the original 83 errors, 37 disappear and 46 remain. Australia–New Zealand confusions account for 33 of those 46 (11 in one direction and 22 in the other).

| Country | Episodes | Correct country | Recall |
|---|---:|---:|---:|
| Australia | 33 | 22 | 2/3 |
| New Zealand | 60 | 36 | 3/5 |
| United Kingdom | 190 | 180 | 18/19 |
| Sweden | 12 | 11 | 11/12 |
| Denmark | 8 | 8 | 1 |

Equal weighting of the five country recalls gives 4709/5700, or 82.61%. The episode-weighted result puts much more weight on the 190 U.K. episodes. Arnold’s discussion connects many of the U.K. main-to-Junior confusions with pandemic-era production conditions. Removing their error status from the country score leaves that stylistic observation intact. A model trained to predict five labels would require the original episode features. The calculation here answers only the question about the six-label model’s existing predictions.

Run `python3 recount.py` in this directory. The embedded six-by-six table transcribes Figure 1. The script checks the printed row sizes, the two diagonals and both denominators. An earlier submission discusses scope and reproducibility of Arnold’s original six-label estimator. [Earlier scope audit](https://github.com/Okidoki9903/unsolved-science/pull/1065)
