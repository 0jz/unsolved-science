# What the close- and wide-companion detections imply jointly

Frank and colleagues list close and wide detections separately in item 5 of their observational inventory. If the same 100 targets had 11 in each category, a population with a one-system intersection would contain 21 distinct detected systems. An intersection of four would give 18. Both examples retain the two marginal counts and admit at least one system with multiple companions. These synthetic catalogues show why the stated percentages and existence of a triple do not determine which side of 20% the union falls on. The source draws the figures from different studies, making target matching and coverage essential before applying the count.

## Reproduce

Run with Python 3.

```python
for overlap in (1,4):
    print("overlap",overlap,"distinct detections in 100 targets:",11+11-overlap)
```

Output:

```text
overlap 1 distinct detections in 100 targets: 21
overlap 4 distinct detections in 100 targets: 18
```

[A Grand Challenge for Planetary Nebulae](https://doi.org/10.48550/arxiv.0712.2004) · [Full source](https://arxiv.org/pdf/0712.2004)
