# Reconstructing the experience denominator in OpenKBP Table 2

The source gives 195 registrants in its participation table and a research-area by prior-experience cross-tabulation in percentages to one decimal. Its text says about one third (33.3%) of machine-learning researchers had prior experience. Because a 0.1-point step is smaller than 1/195, each printed percentage fixes one integer count, and the reconstructed cells (33/65, 35/48, 4/5, 3/2) reproduce every row and column total. The conditional share is then 33/98 = 33.7%, and the printed 33.3% equals the joint share of registrants who are machine-learning researchers without experience.

The inference is limited to a one-decimal discrepancy in a quoted percentage; 'about one third' still holds. The bound from the printed percentages alone excludes 33.3% without assuming every registrant answered, so the finding does not depend on the response rate. The counts are a reconstruction, not published data, and describe registrants only, not the 73 active or 54 testing-phase participants. No sampling inference about differences between research areas is supported.

## Reproduce

Run with Python 3.

```python
N = 195  # Table 1 registrants; assumed denominator of Table 2
T = {  # Table 2 in tenths of a percent: (yes, no, total)
    'Machine Learning': (169, 333, 503),
    'Medical Physics': (179, 246, 426),
    'Optimization': (21, 26, 46),
    'Other': (15, 10, 26),
    'Total': (385, 615, 1000),
}
def counts(t, n=N):
    # integers k whose share k/n rounds to t tenths of a percent
    return [k for k in range(n + 1) if (2000 * k + n) // (2 * n) == t]
c = {}
for row, vals in T.items():
    s = [counts(t) for t in vals]
    assert all(len(x) == 1 for x in s), row
    c[row] = tuple(x[0] for x in s)
    print(row, 'reconstructed yes/no/total =', c[row])
areas = [r for r in T if r != 'Total']
assert all(c[r][0] + c[r][1] == c[r][2] for r in c)
assert all(sum(c[r][j] for r in areas) == c['Total'][j] for j in range(3))
print('all margins close exactly at N =', N)
y, n, t = c['Machine Learning']
print('ML conditional experienced share = %d/%d = %.1f%%' % (y, t, 100 * y / t))
print('ML no-experience joint cell = %d/%d = %.1f%%' % (n, N, 100 * n / N))
print('yes-counts out of %d that round to 33.3%%:' % t, [k for k in range(t + 1) if (2000 * k + t) // (2 * t) == 333])
lo = (169 - 0.5) / (503 + 0.5)
hi = (169 + 0.5) / (503 - 0.5)
print('denominator-free rounding bound on the conditional share: %.2f%% to %.2f%%' % (100 * lo, 100 * hi))
y2, n2, t2 = c['Medical Physics']
print('descriptive only, no sampling test: medical physics %d/%d = %.1f%%, gap %.1f points' % (y2, t2, 100 * y2 / t2, 100 * (y2 / t2 - y / t)))
```

Output:

```text
Machine Learning reconstructed yes/no/total = (33, 65, 98)
Medical Physics reconstructed yes/no/total = (35, 48, 83)
Optimization reconstructed yes/no/total = (4, 5, 9)
Other reconstructed yes/no/total = (3, 2, 5)
Total reconstructed yes/no/total = (75, 120, 195)
all margins close exactly at N = 195
ML conditional experienced share = 33/98 = 33.7%
ML no-experience joint cell = 65/195 = 33.3%
yes-counts out of 98 that round to 33.3%: []
denominator-free rounding bound on the conditional share: 33.47% to 33.73%
descriptive only, no sampling test: medical physics 35/83 = 42.2%, gap 8.5 points
```

[OpenKBP: The open‐access knowledge‐based planning grand challenge and dataset](https://doi.org/10.1002/mp.14845) · [Accessible full text](https://arxiv.org/pdf/2011.14076)
