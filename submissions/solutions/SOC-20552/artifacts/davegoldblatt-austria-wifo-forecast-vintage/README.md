# A quarterly reversal changes how the February 2012 Austrian outlook scores

WIFO’s February 2012 report judged Austrian GDP unlikely to grow in the first quarter. Its broader stagnation discussion also covered the euro area, a different reference economy. This comparison uses only Austrian seasonally and calendar-adjusted chain-volume GDP in Eurostat dataset namq_10_gdp, with percent change from the preceding quarter.

Eurostat’s 27 November 2026 vintage records +0.5% in Q1 and −0.3% in Q2. The quarter named in the outlook therefore showed positive growth. Compounding the rounded rates puts Q2 only 0.1985% above 2011 Q4. The first-half endpoint masks opposite movements in the two quarters. Against the later series the numerical growth rates WIFO cited for 2011 Q1 and Q3 also changed, from 0.9% and 0.3% to 0.8% and 0.5%.

One qualitative outlook can be checked against this vintage. A probabilistic forecast score, or an error relative to the first release, requires other inputs. The compounded change inherits rounding in Eurostat’s quarterly rates.

Run `python3 verify.py` in this directory. The reproducible output is

```text
2011 Q1 and Q3 0.8 0.5
2012 Q1 and Q2 0.5 -0.3 percent; two quarters compounded 0.198500
```

[Source 1](https://ec.europa.eu/eurostat/api/dissemination/statistics/1.0/data/namq_10_gdp?geo=AT&unit=CLV_PCH_PRE&s_adj=SCA&na_item=B1GQ&sinceTimePeriod=2011-Q1&untilTimePeriod=2012-Q4) · [Source 2](https://www.wifo.ac.at/wp-content/uploads/upload-8119/QU_2012_01_04_BUSINESS_CYCLE_REPORT_02_.pdf) · [Source 3](https://openalex.org/W1493266825)
