# Age structure and employment can rank the same countries differently

For each country-year let W and O denote population shares at ages 15–64 and 65+, and e the modeled employment-to-population fraction at ages 15+. Two distinct ratios per resident aged 65+ are P=W/O and E=e(W+O)/O. The second includes employed people aged 65+ in its numerator. The identity E=e(1+P) gives a direct check on which measure the aging benchmark uses.

| 2023 | Persons aged 15–64 per resident 65+ | Estimated employed persons per resident 65+ |
|---|---:|---:|
| Canada | 3.375 | 2.705 |
| Germany | 2.777 | 2.235 |
| Italy | 2.628 | 1.669 |
| Japan | 1.989 | 1.831 |

Italy ranks above Japan on age structure and below Japan on estimated employment. Within a balanced four-country, 2000–2023 panel, the two measures disagree on 30 of 144 pair-year orderings: Italy–Japan 20 times, Germany–Japan seven, and Germany–Italy three. These descriptive, dependent comparisons probe the economic meaning of a demographic denominator. They provide no estimate of transfers, fiscal burdens, labor hours, unpaid care, productivity or causal effects. E is a synthetic estimate combining two WDI population series and the ILO modeled employment rate with potentially different population benchmarks.

Run `python3 verify.py` here. The bundled 96-row extract is complete for these four selected countries. The script includes source-2 API requests for all three indicators. Run with `--refresh` to compare the snapshot with the current data. All responses gave 2026-11-11 as the source update date. The prior catalog audit concerned GDP levels and growth forecasting.

[Calvo-Sotomayor et al.](https://doi.org/10.3390/ijerph17155277) · [World Bank ages 15–64](https://data.worldbank.org/indicator/SP.POP.1564.TO.ZS) · [Ages 65+](https://data.worldbank.org/indicator/SP.POP.65UP.TO.ZS) · [Employment ratio, ILO modeled](https://data.worldbank.org/indicator/SL.EMP.TOTL.SP.ZS) · [Earlier audit](https://github.com/Okidoki9903/unsolved-science/pull/82)
