# Three planar halving bounds and crossing-conjecture thresholds

For even \(n\), let \(h(P)\) count lines through two points of a general-position set \(P\) that leave \((n-2)/2\) points in each open half-plane. Let \(c(P)\) count crossing pairs of edges in the straight-line complete graph on \(P\).

| \(n\) | Verified \(h(P)\) | Verified \(c(P)\) | October 2026 planar bound | Aichholzer construction \(h\) | rcn-records construction \(h\) | Özdemir construction \(h\) | Pseudoline lower bound |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 72 | 223 | 381,332 | 216 | 211 | 219 | 220 | 229 |
| 84 | 272 | 717,574 | 266 | 264 | 269 | — | 282 |
| 96 | 323 | 1,242,478 | 315 | 308 | 311 | 316 | 345 |

The three witnesses exceed the October 2026 paper's lower bounds by seven, six and eight, respectively. They also exceed the halving counts of the public crossing-optimized constructions checked here. A separate 84-point set has 271 halving lines and 717,251 crossings, two fewer crossings than rcn-records and 25 fewer than the bound listed by Leaps in Bounds. [Leaps in Bounds 84-point entry](https://leapsinbounds.org/constants/rectilinear-crossing-84/)

- The published planar bounds and coordinate witnesses are in Table 1 and Appendix A2–A4 of Rodrigo, Lantarón and López. [Axioms 15(10), 771](https://doi.org/10.3390/axioms15100771)
- The Aichholzer coordinates are preserved by Leaps in Bounds at commit `b6fe21897d32d850bd845f30088614eb1cc083a8`. [72-point coordinates](https://github.com/daniel-munro/leaps-in-bounds/blob/b6fe21897d32d850bd845f30088614eb1cc083a8/certificates/rectilinear-crossing/rectilinear-crossing-72-upper-380925.yml) · [84-point coordinates](https://github.com/daniel-munro/leaps-in-bounds/blob/b6fe21897d32d850bd845f30088614eb1cc083a8/certificates/rectilinear-crossing/rectilinear-crossing-84-upper-717276.yml) · [96-point coordinates](https://github.com/daniel-munro/leaps-in-bounds/blob/b6fe21897d32d850bd845f30088614eb1cc083a8/certificates/rectilinear-crossing/rectilinear-crossing-96-upper-1238662.yml)
- The rcn-records sets are at commit `c711665081d6cb320af57da2b2bb9d769f5c05e3`. [72-point coordinates](https://github.com/rhyschappell/rcn-records/blob/c711665081d6cb320af57da2b2bb9d769f5c05e3/records/n072.asc) · [84-point coordinates](https://github.com/rhyschappell/rcn-records/blob/c711665081d6cb320af57da2b2bb9d769f5c05e3/records/n084.asc) · [96-point coordinates](https://github.com/rhyschappell/rcn-records/blob/c711665081d6cb320af57da2b2bb9d769f5c05e3/records/n096.asc)
- The pseudoline bounds in Bereg and Haghpanah's Table 1 apply to a broader class of arrangements. [New Algorithms and Bounds for Halving Pseudolines](https://par.nsf.gov/servlets/purl/10196126)
- Özdemir's version 2 archive contains a 72-point set with 380,907 crossings and 220 halving lines. Its `pointsets/n072.asc` has SHA-256 `58e5e7ede89b57b55b197a4e2dd7ecca84787229327882c8092ad3df7fe6d385`. [Pinned version 2 archive](https://doi.org/10.5281/zenodo.23673452)
- Özdemir's version 3 archive contains a 96-point set with 1,238,544 crossings and 316 halving lines, both verified exactly. The SHA-256 of its `pointsets/n096.asc` is `45d43e0c71682b9d112ecde189bc175f2f2dd02f651d91ae7d9190b9f68560e3`. [Pinned Zenodo archive](https://doi.org/10.5281/zenodo.23677013)

## Reduction

The catalog conjecture asserts that every crossing-minimizing set maximizes the number of halving lines. Let \(U_n\) be a certified upper bound on the minimum of \(c\), and let \(H_n\) be a certified lower bound on the maximum of \(h\). If the conjecture holds, some point set satisfies both \(c(P)\le U_n\) and \(h(P)\ge H_n\). Proving the two inequalities infeasible at even one size would refute the conjecture.

The three pairs \((U_n,H_n)\) certified by the supplied and linked witnesses are \((380902,223)\) at 72 points, \((717251,272)\) at 84 points and \((1238544,323)\) at 96 points. Each maximum-halving witness found by this search exceeds its corresponding crossing threshold. A subsequent exact construction attains both thresholds on a single point set at each of the three sizes. These three finite tests are therefore feasible. [Follow-up witnesses](https://github.com/aghilliotti/unsolved-science/tree/submit/math-10169-crossing-halving-witnesses/submissions/solutions/MATH-10169/artifacts/aghilliotti-crossing-halving-witnesses)

There is a separate sufficient criterion at 30 points. The exact crossing minimum is 9,726, and the pinned rcn-records set attains it with 69 halving lines. Any 30-point set with at least 70 halving lines would therefore refute the universal conjecture. [Proof of the crossing minimum](https://arxiv.org/abs/1009.4736) · [Public 30-point set](https://github.com/rhyschappell/rcn-records/blob/c711665081d6cb320af57da2b2bb9d769f5c05e3/records/n030.asc)

## Reproduction

Run `python3 verify.py` in this directory using Python 3.10 or later. The program rejects duplicate and collinear points. It checks halving counts both by determinants and by an independent rational sweep of dual lines. It checks crossing counts both by direct segment-intersection tests and by the identity
\[
c(P)=3\binom n4-\sum_{i<j} L_{ij}(n-2-L_{ij}),
\]
where \(L_{ij}\) is the number of points left of the directed pair \((p_i,p_j)\). Each convex four-set contributes two separating pairs to the sum, and each nonconvex four-set contributes three.

To audit the rcn-records and Özdemir counts used in the reduction, download the linked coordinate files, remove the first line containing the size, and run `python3 exact.py` on them. For the Leaps in Bounds certificates, extract the coordinate rows from the YAML literal block and replace each coordinate-separating comma with a space.

To reproduce the search from the rcn-records coordinates, compile `sweep.cpp` with `g++ -std=c++17 -O3 -Wall -Wextra sweep.cpp -o sweep`. For each \(n\), run `./sweep INPUT INTERMEDIATE SEED 6000 0.45` with seeds 2072, 2084 and 2096. Rerun `./sweep INTERMEDIATE OUTPUT SEED 20000 0.42` with seeds 4072, 4084 and 4096, respectively. The search moves one point along a sampled line and tests the open intervals separated by lines through fixed pairs. It uses floating point to propose coordinates, rounds the resulting witness to an integer grid, and relies on exact verification for the final counts. For the 84-point crossing witness, compile `frontier.cpp` with the same flags and run `./frontier INPUT OUTPUT 5484 8000 0.5 2` on the 84-point rcn-records input. This search maximizes twice the halving count minus the crossing count. Search trajectories can vary by compiler and standard library.
