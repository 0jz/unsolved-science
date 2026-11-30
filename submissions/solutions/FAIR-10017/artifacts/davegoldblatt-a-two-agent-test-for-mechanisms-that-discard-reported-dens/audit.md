# A two-agent test for mechanisms that discard reported density information

With full allocation and envy-freeness, identical uniform reports force p = b = 1/2. When agent 1 reports B alone, envy-freeness forces d ≥ 1/4 because the two agents divide all of B. Taking l = 1/5 gives h = 9/5. Truthful value is 1/10, deviation value is at least 9/20, and the gain is at least 7/20. More generally the gain in this case is at least (2 − 3l)/4. For a positive-share example with the same initial halves and d = 1/100, the lower bound is positive for l < 2/51. At l = 1/51 it equals 1/100. At l = 3/51 it equals −1/100, leaving the actual sign undetermined because the deviating agent may also receive cake outside B. For an unequal-piece example with disposal, take p = 1/4, b = 1/3 and d = 1/30. Choosing l = 3/19 gives h = 51/19 and a gain of at least 1/20.

## Acceptance rule

Use the following paired-report test. Start with both agents reporting uniform value on [0,1]. Record agent 1’s piece X of length p and agent 2’s piece B of length b. Next let agent 1 report uniform value on B alone, keeping agent 2’s report fixed. Record the length d of B that agent 1 receives. Positive share on these two profiles gives p, b and d strictly positive, even with disposal. The finite-union assumption makes B an admissible report. Give agent 1 true density l outside B and h = (1 − (1 − b)l)/b on B, choosing 0 < l < min(1, d/(bp + (1 − b)d)). Evaluate both the truthful allocation and the allocation from reporting B alone at this same true density. A support-only mechanism returns X on the truthful report, giving value lp. Reporting B gives value at least hd. The chosen inequality makes hd − lp strictly positive. Reject a candidate for truthfulness whenever the observed deviation increases true value. Apply the positive-share test under free disposal only when positive share is required, since envy-freeness alone permits discarding the entire cake.

Run `python3 check.py` to reproduce the numerical example.

[↑ Bei, Xiaohui; Huzhang, Guangda; Suksompong, Warut (2020). "Truthful fair division without free disposal" . Social](https://arxiv.org/abs/1804.06923)
