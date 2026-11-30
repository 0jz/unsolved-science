# Case and population denominators give different readings of the September 2020 UK–South Africa comparison

The essay cites Andrew Harding’s 2 September 2020 report for a roughly sevenfold comparison between the two countries. Use that date and 30 September. Retrieve Johns Hopkins CSSE cumulative case and death rows with blank province/state for each country, excluding separately enumerated UK territories, and World Bank 2020 population denominators. The accompanying JSON records the exact source cells.

Divide each nation’s cumulative reported deaths first by population, and then by confirmed cases. On 2 September the UK/South Africa ratios are 3.65 and 7.50, respectively. The second is much closer to seven. On 30 September the same procedure gives 3.19 and 5.23. Both the metric and calendar date therefore change whether the data resemble the quoted comparison.

These are retrospective source vintages and unadjusted cumulative ratios. Reported cases depend on testing. They do not identify the denominator Harding used, contemporaneous revisions, infection fatality, or a causal explanation.

Run `python3 verify.py` in this directory. The reproducible output is

```text
9/2/20 resident and reported-case ratios 3.6528 7.4951
9/30/20 resident and reported-case ratios 3.1877 5.2263
```

[Source 1](https://raw.githubusercontent.com/CSSEGISandData/COVID-19/master/csse_covid_19_data/csse_covid_19_time_series/time_series_covid19_confirmed_global.csv) · [Source 2](https://raw.githubusercontent.com/CSSEGISandData/COVID-19/master/csse_covid_19_data/csse_covid_19_time_series/time_series_covid19_deaths_global.csv) · [Source 3](https://api.worldbank.org/v2/country/ZAF;GBR/indicator/SP.POP.TOTL?format=json&date=2020) · [Source 4](https://www.bbc.co.uk/news/world-africa-53998374) · [Source 5](https://api.repository.cam.ac.uk/server/api/core/bitstreams/569ec891-2918-47b9-b36a-9a829df4b5f9/content) · [Source 6](https://doi.org/10.1111/joms.12647)
