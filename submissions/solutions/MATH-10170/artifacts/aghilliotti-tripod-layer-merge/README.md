# A packing of 95 tripods with centers in a 20-cube

The integer triples in `n20_f95.txt` give 95 pairwise interior-disjoint tripods whose centers lie in \(\{0,\ldots,19\}^3\). This proves \(f(20)\ge95\), improving the lower bound of 94 in Table 1 of Östergård and Pöllänen. The maximum \(f(20)\) and the asymptotic growth rate remain open here. [Original packing problem](https://doi.org/10.1109/TIT.1984.1056880) · [Östergård and Pöllänen, Table 1](https://doi.org/10.1007/s00454-018-0012-2)

## Construction

Start with the authors' 104-tripod packing of order 21 with symmetry group \(\langle r,op\rangle\). Work in 0-based coordinates. Merge levels 0 and 1 in the first coordinate, 3 and 4 in the second, and 15 and 16 in the third. For a merge with lower level \(a\), the coordinate map is \(x\mapsto x-\mathbf{1}[x>a]\). Omit the parent triples with 0-based row indices 2, 3, 4, 5, 12, 36, 66, 91 and 97. The parent rows are in the order read from the published matrix, with row and then column increasing.

The included `parent_n21_f104.txt` transcribes the \(21\times21\) matrix in the \(\langle r,op\rangle\) section of `matrices.txt`. It comes from Patric Östergård and Antti Pöllänen's *Dataset for New Results on Tripod Packings* under CC BY 4.0. The 95-point witness is a modified construction from that data. The source `matrices.txt` has SHA-256 `9fa26b9a1120afd6b4baa7d75a5c2dc9d001f2315027ab82d4ae7d5a4a8cc99a`. [Pinned dataset](https://doi.org/10.5281/zenodo.1230276) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Exact checks

Run these commands with Python 3.10 or later.

```bash
sha256sum -c SHA256SUMS
python3 verify.py 20 n20_f95.txt --expected 95
python3 verify.py 21 parent_n21_f104.txt --expected 104
python3 reproduce.py
```

The first packing check compares all unordered pairs of centers. Two distinct centers conflict precisely when they agree in at least two coordinates, or when they agree in one coordinate and the differences in the other two have opposite signs. The second check constructs the 58 occupied unit cells per tripod and checks that the 95 tripods occupy 5,510 distinct cells. Their cell interiors are disjoint. If two infinite arms collide, intersecting parallel arms first meet at the later center, and intersecting perpendicular arms meet at the corresponding center coordinate on each axis. These intersections occur within the finite arms of length 20 when center coordinates lie between 0 and 19. The finite check therefore also verifies the infinite-arm formulation.

For each of the \(20^3\) triples of adjacent merges, `reproduce.py` builds the graph whose vertices are the 104 parent centers and whose edges are collisions after the merges. Choosing which centers to omit is minimum vertex cover in this graph. A collision can arise from one equality created by a merge, or from two such equalities. The program precomputes the edge lists for both cases. Its exact branching either omits a chosen vertex or omits all its neighbors. Disjoint edges give a lower bound on the number of omissions. This also checks that 95 is the largest result obtainable by these operations from this particular 104-center parent. The search covers this family of descendants of the published packing.

The repository's current and historical submissions were checked for MATH-10170 and no matching contribution was found. The merged external Left to Solve PR #64794 proves existence of a maximum for a bounded finite set. Its own statement audit confirms that the proof supplies no new packing size. The July 2026 correction to OEIS A070214 distinguishes exact unrestricted packings from earlier bounds under a symmetry restriction. [External statement audit](https://lefttosolve.com/p/wp-tripod-packing) · [Merged external PR](https://github.com/lefttosolve2/open-math-agents/pull/64794) · [OEIS A070214](https://oeis.org/A070214) · [Asymptotic construction of Gowers and Long](https://arxiv.org/abs/1609.08688)
