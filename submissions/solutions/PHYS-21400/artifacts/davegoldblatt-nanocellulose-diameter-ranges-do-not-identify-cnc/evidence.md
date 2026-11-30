# Overlap of diameter ranges among three cellulose nanomaterial classes

Table 1 of the textile-conservation study lists average diameters of 5–70 nm for cellulose nanocrystals, 4–20 nm for nano-fibrillated cellulose and 20–100 nm for bacterial nanocellulose. Among those three classes, only nano-fibrillated cellulose occupies [4, 5) nm alone, and only bacterial nanocellulose occupies (70, 100] nm alone.

The nanocrystal and nano-fibrillated ranges overlap across 15 nm, or 93.75% of the 16 nm nano-fibrillated span. That percentage describes interval length. The table provides morphology and production route as additional class descriptors, while the diameter calculation yields neither classification probabilities for individual particles nor a measure of canvas consolidation.

## Reproduce

Run with Python 3.

```python
ranges = {'CNC': (5, 70), 'NFC': (4, 20), 'BNC': (20, 100)}  # average diameters, nm

def members(diameter):
    return [name for name, (lo, hi) in ranges.items() if lo <= diameter <= hi]

ends = sorted({x for interval in ranges.values() for x in interval})
exclusive = dict.fromkeys(ranges, 0)
for x in ends:
    print(f'{x} nm:', *members(x))
for lo, hi in zip(ends, ends[1:]):
    classes = members((lo + hi) / 2)  # membership is constant on each open segment
    print(f'({lo}, {hi}) nm:', *classes)
    if len(classes) == 1:
        exclusive[classes[0]] += hi - lo
print('Exclusive span in nm:', exclusive)
a, b = ranges['CNC'], ranges['NFC']
overlap = max(0, min(a[1], b[1]) - max(a[0], b[0]))
print(f'CNC overlap as percentage of NFC span: {100 * overlap / (b[1] - b[0]):.2f}%')
```

Output:

```text
4 nm: NFC
5 nm: CNC NFC
20 nm: CNC NFC BNC
70 nm: CNC BNC
100 nm: BNC
(4, 5) nm: NFC
(5, 20) nm: CNC NFC
(20, 70) nm: CNC BNC
(70, 100) nm: BNC
Exclusive span in nm: {'CNC': 0, 'NFC': 1, 'BNC': 30}
CNC overlap as percentage of NFC span: 93.75%
```

[The consolidation of depolymerized cellulosic textiles: observations and open questions on the use of cellulose nanocrystals as a consolidant](https://doi.org/10.14568/cp39287) · [Accessible full text](https://conservarpatrimonio.pt/article/download/39287/31319)
