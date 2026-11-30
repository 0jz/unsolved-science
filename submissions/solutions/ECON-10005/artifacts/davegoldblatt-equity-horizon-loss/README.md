# When did a decade of US market returns fail to beat rolling Treasury bills?

Mehra and Prescott’s equity premium is a long-run return moment. For one implementable horizon compare the US equity market with reinvestment in one-month bills using the French monthly factors, calendar 1927–2025.

Recover each gross market return as 1+RF+(Mkt−RF), then chain its ratio to 1+RF. Compute every overlapping ten-year relative wealth multiple and the full-sample annualized arithmetic mean monthly excess. The risk-free leg in the denominator uses the same month as its paired market return.

These two nominal wealth series compare in the same currency: dividing both by a common price index leaves relative wealth unchanged. A ten-year loss frequency is descriptive and the overlapping windows are dependent. This is not a preference-model explanation of the premium. Monthly percentage returns come from Kenneth French’s data library (CRSP 202609 release). The input ZIP SHA-256 is b03d39e4bb253dda0f14893db3b78e64b40b8d6549a0fc0fd4111dae84c98618. To compare every included return against that vintage, pass the downloaded ZIP path to verify.py.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Arithmetic premium, 12 times mean monthly excess: 8.262 %
Ten-year windows ending below bill wealth: 146 of 1069
Worst ten-year start, end and equity/bill wealth: 192909 193908 0.53436
```

[Source 1](https://mba.tuck.dartmouth.edu/pages/faculty/ken.french/ftp/F-F_Research_Data_Factors_CSV.zip) · [Source 2](https://www.academicwebpages.com/preview/mehra/pdf/epp_retrospect.pdf) · [Source 3](https://github.com/Okidoki9903/unsolved-science/pull/70) · [Source 4](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_economics#Financial_economics)
