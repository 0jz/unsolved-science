# HUM-20004 · The proposed controls can reproduce a unique donor's readings

The [existing audit](https://github.com/Okidoki9903/unsolved-science/pull/103) proposes testing exact secondary-exemplar recovery on grafts with one compatible donor. The negative control edits the primary at the same sites as the graft, sampling one of the observed alternatives independently at each site. An exact donor within the graft mechanism can still be indistinguishable from an independent edit under this control.

## Results for the proposed assay

I enumerated every ordered primary–donor pair and tract start in the published evaluation slices. The rate in the fourth column is the fraction of scored positives for which the conditional positive and negative reading distributions are identical. The last two columns are lower bounds on the mean false-alarm rate needed to attain population F1 of 0.65. The last column uses negatives generated from the same latent stratum as the scored positives. The penultimate column uses all negatives, as in the current proposal.

| Collation | Tract width | Oracle-unique changed grafts | Identical under the paired control | Minimum false alarms, all negatives | Minimum false alarms, matched stratum |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fournival | 5 loci | 1,971 | 847 (42.97%) | 9.32% | 17.43% |
| Fournival | 13 loci | 3,150 | 428 (13.59%) | 4.19% | 4.77% |
| Parzival | 7 loci | 5,880 | 2,507 (42.64%) | 8.50% | 19.84% |
| Parzival | 18 loci | 9,780 | 1,908 (19.51%) | 6.11% | 8.14% |

The published all-negative cap is 10%. The lower bounds do not establish that this original cap is unattainable. They imply that the two short-tract cells cannot simultaneously meet 0.65 F1 and a 10% false-alarm cap on the directly matched stratum, even when a classifier receives the true primary and the recipient before extra edits. Reporting the matched stratum makes this tradeoff visible.

## Why these are lower bounds

Fix the earlier witnesses, primary, donor and interval. At a changed locus $i$, write $a_i$ for the number of observed alternatives to the primary reading. The control reproduces the graft before extra edits with probability $q = \prod_i 1/a_i$. When all changed loci are biallelic, $q = 1$. In those cases the pre-edit recipients are identical. The same post-edit noise kernel applied to both yields identical distributions, even if separate noise draws happen to yield different observed samples. Donor uniqueness is defined within the graft mechanism and does not rule out these independent edits.

For the tighter bound, give an oracle the true primary and clean recipient. The later noise is sampled independently of the copying mechanism given that recipient, so the oracle could simulate the ordinary input. Group all clean positive outcomes by what the oracle observes. For each observation, assert the donor with the largest positive mass, since the false-alarm cost is the same for any assertion. Write $t_i$ for correctly attributed positive mass, $m_i$ for all scored positive mass in the observation, and $n_i$ for its negative mass. An assertion with probability $x_i$ yields population F1 of $2\sum_i t_i x_i/(P + \sum_i m_i x_i)$, where $P$ is the total scored positive mass. To attain F1 $f$, minimize $\sum_i n_i x_i$ subject to $\sum_i (2t_i-fm_i)x_i \ge fP$ and $0\le x_i\le1$. Sorting by positive benefit per unit of negative mass solves this fractional allocation. The script counts negative mass exactly by grouping cells with the same true primary and exact changed-locus set. Post-edit inputs and unknown primary assignments can only make the problem harder.

## Proposed adjustment

Report false alarms stratified by the same graft observability and donor-uniqueness criteria used to score positives. Preserve observationally equivalent positive–negative pairs as a calibration and abstention challenge. Set exact-donor thresholds on cases supported by independent evidence or calibrate them against an oracle overlap bound for the chosen generator. The figures use real encoded collations with synthetic edge labels. They give a constraint on the proposed assay and do not estimate copying rates in historical manuscripts. [Hoenen, 2019](https://umanisticadigitale.unibo.it/article/view/8555) · [Camps–Cafiero source collations](https://zenodo.org/records/1098058)

## Reproduce

From the repository root with Python 3.9 or later, run the commands below. The script downloads the two archives from Zenodo and checks their hashes. For offline replay, pass `--archive-dir` pointing to the two downloaded TAR files.

```bash
artifacts=submissions/solutions/HUM-20004/artifacts
python3 "$artifacts/siddsg7-stemma-collision-bound.py" > /tmp/hum-20004-collision-results.json
diff -u "$artifacts/siddsg7-stemma-collision-bound-results.json" /tmp/hum-20004-collision-results.json
```
