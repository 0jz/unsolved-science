# Can a PET segmentation score reward missing four of six regions?

The simulation specifies volumes of 2,555, 2,275, 1,152, 493, 343 and 418 mm³ in Table 1. Compare two deliberately simple masks on the same six disjoint ground-truth regions. Mask A covers regions 1 and 2 exactly. Mask B covers precisely the other four. Neither includes background. With a common voxel volume, volume Jaccard equals the covered fraction of the 7,236 mm³ union. A scores 66.75%, B scores 33.25%. Their equally weighted mean regional sensitivities are 33.33% and 66.67%, respectively. Both rankings are defensible for different scientific questions. The example gives a reference case for testing a scorer.

This matters because the challenge reports that 13 of 14 groups found clusters in the two largest regions and only eight found a cluster in region 3. The test masks are constructed examples. Published volumes are rounded and do not reproduce a participant's image. A real implementation should compute both metrics on identical registered voxel masks, with out-of-region predictions counted separately. An empty prediction has zero sensitivity in all six regions.

## Reproduce the calculation

Run with Python 3 and its standard library.

```python
v = [2555, 2275, 1152, 493, 343, 418]
def metrics(selected):
    return sum(v[i] for i in selected)/sum(v), len(selected)/len(v)
left = metrics({0, 1})
right = metrics({2, 3, 4, 5})
assert left[0] > right[0] and left[1] < right[1]
print(left, right)
```

## Sources

- https://doi.org/10.1177/0271678X211015101
