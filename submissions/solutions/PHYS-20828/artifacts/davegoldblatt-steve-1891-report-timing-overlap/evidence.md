# Comparing the local times in the optical reports of 11 September 1891

The review's table of the 11 September 1891 event lists local times for a luminous band at several Irish and British locations, a magnetic disturbance window, and one entry without a numeric time. It is captioned as nearly simultaneous observations. Because the column is local time across separated sites and the entries are a mix of windows and single times, whether the reports admit a shared instant is a question specific to this table, answerable from its entries alone. The 70-minute optical envelope lies inside the 8–10 p.m. magnetic window.

The inference is narrow. The 30-minute shortfall equals the apparent granularity of the reported times, so a modest hypothetical timing tolerance removes it; that tolerance is a synthetic assumption, not a measured clock error. The reports were letters replying to the first one and concern a single night, so nothing follows about occurrence rates or independence. The Kildare time is assumed to share the adjacent Westmeath entry, and the untimed Nottingham entry is excluded.

## Reproduce

Run with Python 3.

```python
def m(h, mi):
    return h * 60 + mi
def hm(x):
    return '%d:%02d pm' % (x // 60, x % 60)
optical = [  # Table 1 timed optical rows, local time as printed; single times read as instants
    ('Westmeath/Kildare (Wilson)', m(8, 20), m(9, 30)),  # Kildare assumed to share this time
    ('Armagh (Dreyer)', m(8, 30), m(9, 0)),
    ('Woodford (Rix)', m(9, 0), m(9, 0)),
    ('Ryde (Levander)', m(9, 30), m(9, 30)),
]
mag = (m(8, 0), m(10, 0))  # Warwickshire magnetic disturbance (Tuckwell)
lo = max(a for _, a, b in optical)
hi = min(b for _, a, b in optical)
print('latest reported start %s, earliest reported end %s, gap %d min' % (hm(lo), hm(hi), lo - hi))
tally = {}
for i in range(4):
    for j in range(i + 1, 4):
        n1, a1, b1 = optical[i]
        n2, a2, b2 = optical[j]
        ov = min(b1, b2) - max(a1, a2)
        if ov > 0:
            kind = 'shared duration'
        elif ov < 0:
            kind = 'gap'
        else:
            t = max(a1, a2)
            inside = all(a == b or a < t < b for a, b in ((a1, b1), (a2, b2)))
            kind = 'instant inside a window' if inside else 'endpoint touch only'
        tally[kind] = tally.get(kind, 0) + 1
        print('%-24s %2d min: %s & %s' % (kind, abs(ov), n1, n2))
print('pair classes:', tally)
ts = range(mag[0], mag[1] + 1)
closed = max(sum(a <= t <= b for _, a, b in optical) for t in ts)
strict = max(sum(a == b == t or a < t < b for _, a, b in optical) for t in ts)
print('max simultaneous reports: %d with window endpoints included, %d with them excluded' % (closed, strict))
marks = [t for _, a, b in optical for t in sorted({a, b})]
print('optical clock values on half-hour marks: %d of %d' % (sum(t % 30 == 0 for t in marks), len(marks)))
print('SYNTHETIC per-report tolerance needed for a four-way common instant: +/- %.0f min' % (max(0, lo - hi) / 2))
env_a = min(a for _, a, b in optical)
env_b = max(b for _, a, b in optical)
print('optical envelope %s to %s = %d min; inside magnetic window: %s' % (hm(env_a), hm(env_b), env_b - env_a, mag[0] <= env_a and env_b <= mag[1]))
print('scope: reported times only; Nottingham has no numeric time and is excluded')
```

Output:

```text
latest reported start 9:30 pm, earliest reported end 9:00 pm, gap 30 min
shared duration          30 min: Westmeath/Kildare (Wilson) & Armagh (Dreyer)
instant inside a window   0 min: Westmeath/Kildare (Wilson) & Woodford (Rix)
endpoint touch only       0 min: Westmeath/Kildare (Wilson) & Ryde (Levander)
endpoint touch only       0 min: Armagh (Dreyer) & Woodford (Rix)
gap                      30 min: Armagh (Dreyer) & Ryde (Levander)
gap                      30 min: Woodford (Rix) & Ryde (Levander)
pair classes: {'shared duration': 1, 'instant inside a window': 1, 'endpoint touch only': 2, 'gap': 2}
max simultaneous reports: 3 with window endpoints included, 2 with them excluded
optical clock values on half-hour marks: 5 of 6
SYNTHETIC per-report tolerance needed for a four-way common instant: +/- 15 min
optical envelope 8:20 pm to 9:30 pm = 70 min; inside magnetic window: True
scope: reported times only; Nottingham has no numeric time and is excluded
```

[Unsolved problems in Strong Thermal Emission Velocity Enhancement (STEVE) and the picket fence](https://doi.org/10.3389/fspas.2023.1087974) · [Accessible full text](https://www.frontiersin.org/articles/10.3389/fspas.2023.1087974/pdf)
