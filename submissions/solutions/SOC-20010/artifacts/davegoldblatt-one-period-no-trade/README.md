# Exact no-trade interval under two terminal returns and proportional costs

The transaction-cost survey considers the effect of frictions on optimal consumption and investment. In a single terminal-period special case, normalize initial marked wealth to one, let the initial stock holding be z, and keep the rest in cash earning gross return one.

At no trade the state wealth is W=1+z(R−1). The buy-side marginal log utility is E[(R−1−s)/W] and the sell-side derivative in the increasing-holding direction is E[(R−1+s)/W]. An interior no-trade point puts the first at most zero and the second at least zero. Concavity gives sufficiency. After multiplying by the two positive state wealths the numerators are affine in z, so their two zeroes can be found exactly. Long-only endpoint z=1 also permits only a sale in this cash-funded model.

This is an endpoint diagnostic for the stated one-period model. It does not solve the survey’s continuous-time consumption problem. The feasible holding is restricted by nonnegative cash and stock.

Run `python3 verify.py` in this directory. The reproducible output is

```text
Unconstrained derivative thresholds: 30/61 70/59
Feasible no-trade interval on [0,1]: 30/61 1
```

[Source 1](https://doi.org/10.1007/s001860050002)
