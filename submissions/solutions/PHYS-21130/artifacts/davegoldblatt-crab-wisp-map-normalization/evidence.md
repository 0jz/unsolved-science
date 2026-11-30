# What a peak-normalized Crab radio map can measure

The pulsar-wind-nebula review contrasts injection of radio-emitting particles in the pulsar wind with a spatially distributed prescription. Its Figure 1 caption describes 1.4 GHz maps at roughly 1000 years and states the normalization. For example, two three-pixel images (1,2,4) and (3,6,12) have identical pixel/peak ratios after normalization. Their raw totals differ threefold. This does not assert that the authors’ different spatial models are rescalings of one another. It identifies exactly which evidence their normalized morphological comparison retains and which independent flux observable is needed.

## Reproduce

Run with Python 3.

```python
for image in ([1,2,4],[3,6,12]):
    print("normalized:",[v/max(image) for v in image],"sum before normalization:",sum(image))
```

Output:

```text
normalized: [0.25, 0.5, 1.0] sum before normalization: 7
normalized: [0.25, 0.5, 1.0] sum before normalization: 21
```

[Multi-D magnetohydrodynamic modelling of pulsar wind nebulae: recent progress and open questions](https://doi.org/10.1017/s0022377816000957) · [Full source](https://arxiv.org/pdf/1610.07956)
