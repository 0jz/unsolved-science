# HUM-0001 · Public word lists can identify an opaque sign mapping

The [existing audit](https://github.com/Okidoki9903/unsolved-science/pull/60) calls for opaque symbol IDs to address exposure to public cognate datasets. This test measures how much information remains after that masking step. In the Linear B and Ugaritic word lists, a consistent relabeling preserves every word's pattern of repeated signs. A matcher with the public source word list can recover the original sign labels from those patterns alone.

## Result

Each of 20 seeded trials held out 20% of the source word types, then assigned fresh opaque integer IDs. The reference was the public, unpaired source vocabulary. In the 25% condition the matcher saw a masked version of 25% of the other 80% of word types, about 20% of the full list. An exact sign recovery is a correct original code point. A word counts only if every sign is recovered.

| Script | Masked training types provided | Mean sign recovery | Mean exact held-out word recovery |
| --- | ---: | ---: | ---: |
| Linear B | 184 of 736 | 91.07% of 70 | 96.94% of 183 |
| Linear B | 368 of 736 | 95.64% of 70 | 98.61% of 183 |
| Linear B | 736 of 736 | 99.14% of 70 | 99.62% of 183 |
| Ugaritic | 1,447 of 5,788 | 100% of 30 | 100% of 1,447 |
| Ugaritic | 2,894 of 5,788 | 100% of 30 | 100% of 1,447 |
| Ugaritic | 5,788 of 5,788 | 100% of 30 | 100% of 1,447 |

The lowest Linear B held-out word recovery in the 25% condition was 89.07%. In the same condition, Ugaritic recovery was complete in all 20 trials. These are reconstructed source labels and spellings. The matcher receives no target-language words, cognate pairs, phonetic values or gold mapping.

## Why the mask can be recovered

For example, the first-occurrence pattern of `A B A C` is `0 1 0 2`, regardless of the sign labels. If there is exactly one public word with a masked word's pattern, it fixes the assignments for all the distinct signs in that word. Once some assignments are known, a larger pattern group can shrink to one compatible choice. The matcher repeats this process to convergence and abstains on unmapped signs. If the public vocabulary contains the true source words and the encoding is a bijection, every unique compatible candidate gives a correct assignment by induction. The check of that claim uses the gold mask only after inference.

## Benchmark implication

Treat these public word lists as a development split. For a blind claim, freeze the model and use independently transcribed, unpublished evaluation inscriptions with source overlap and pattern reidentification checks. Retain the opaque labels, but audit the release against public source-vocabulary inventories before scoring. Publish how much the source-only matcher recovers, and report separate criteria for sign-to-sound inference and cognate retrieval. The test assumes an exact public reference superset and a fixed bijective mask. It does not establish recovery on independently transcribed data or evidence for a previously unknown reading. [Luo, Cao & Barzilay, 2019](https://aclanthology.org/P19-1303/) · [Pinned source word lists](https://github.com/j-luo93/NeuroDecipher/tree/480bad2487820e3737fecfdd108214efa769e34b/data)

## Reproduce

From the repository root with Python 3.9 or later, use a separate scratch directory for the data clone. The artifact verifies the input files against pinned SHA-256 checksums. The target-language column is discarded.

```bash
git clone https://github.com/j-luo93/NeuroDecipher.git /tmp/NeuroDecipher
git -C /tmp/NeuroDecipher checkout --detach 480bad2487820e3737fecfdd108214efa769e34b
artifacts=submissions/solutions/HUM-0001/artifacts
python3 "$artifacts/siddsg7-mask-identifiability.py" /tmp/NeuroDecipher/data > /tmp/hum-0001-mask-results.json
diff -u "$artifacts/siddsg7-mask-identifiability-results.json" /tmp/hum-0001-mask-results.json
```
