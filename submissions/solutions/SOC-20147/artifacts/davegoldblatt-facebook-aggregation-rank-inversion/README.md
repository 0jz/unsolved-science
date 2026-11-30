# Two providers' 'Facebook counts' can rank the same papers in opposite orders

Data-quality section (passage near line 271): Haustein states that Lagotto aggregates Facebook shares, likes and comments, while Altmetric records only public posts. The heterogeneity section (near line 216) adds that recorded events and underlying acts need not correspond one-to-one.

Hypothetical witness built from the two stated rules, simplified: one share per public post, and the likes and comments on that post visible to Lagotto. Paper A: 1 public post that receives 20 likes and 0 comments. Lagotto = 1+20+0 = 21; Altmetric = 1. Paper B: 5 public posts with no likes or comments. Lagotto = 5; Altmetric = 5. Lagotto ranks A above B (21 > 5). Altmetric ranks B above A (1 < 5). Because the order reverses, no order-preserving (increasing) transform of one provider's counts reproduces the other's. Because the per-paper ratios differ (21 and 1), no scalar calibration factor does either. Consequence: when papers differ in engagement per post, a cross-provider 'Facebook' indicator is not one quantity. Comparisons, rankings or pooled benchmarks need the aggregation rule recorded per source. This differs from the prior submission, which addressed overlapping time windows within one provider; this case is about event-type definitions across providers.

The witness is analytical, not empirical. It simplifies both providers' rules as stated in the paper. Not computed: how often rank inversions occur in a real DOI sample. That needs paired Lagotto and Altmetric pulls for the same DOIs and date.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `1+20+0` | `21` | `21` |
| `21/1 - 5/5` | `20` | `20` |

### Evidence locations

- Article search phrase “Lagotto aggregates Facebook shares, likes and comments”.
- Article search phrase “not all acts result in a recorded event”.

[Catalog source](https://doi.org/10.1007/s11192-016-1910-9) · [Full text](https://arxiv.org/pdf/1603.04939)
