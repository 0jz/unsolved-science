# Integer realizations of Eppstein's doubling construction

The 96-point witness with 323 halving lines yields an explicit integer 192-point witness with **742 halving lines**. The resulting halving graph is connected and cyclic, so another doubling gives 1,676 halving lines at 384 points. We use Eppstein's Lemma 1 and give a sufficient integer scale for the perturbation. Eppstein's Theorem 1 gives 672 and 1,536 for these two sizes from his six-point starting configuration. The 96-point Özdemir v3 configuration gives 728 and 1,648 using the same lift. These are comparisons to specified constructions. [Eppstein, *Sets of Points with Many Halving Lines*, 1992](https://www.ics.uci.edu/~eppstein/pubs/Epp-TR-92-86.pdf), [Özdemir v3](https://doi.org/10.5281/zenodo.23677013).

| Seed size | Seed halving lines | First lift | Second lift | Archived seed halving lines | First and second lifts of archived seed |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 72 | 223 | 518 at 144 | 1,180 at 288 | 220 | 512 and 1,168 |
| 84 | 273 | 630 at 168 | 1,428 at 336 | 269 | 622 and 1,412 |
| 96 | 323 | 742 at 192 | 1,676 at 384 | 316 | 728 and 1,648 |

The 72-point seed with 223 lines is the accompanying finite-threshold contribution's configuration with SHA-256 2f920cbdda64c79b72ec16b2ae1fe3fc62aa46048bd1da3f8cca3825065b466b. The 84- and 96-point seeds sit beside this directory as *n84_H273_C717249.txt* and *n96_H323_C1238528.txt*. The archived seed files are *n072.asc* in Özdemir v2, *n084.asc* in *rcn-records*, and *n096.asc* in Özdemir v3. The archived coordinate data were checked directly, including their halving graph components. [Özdemir v2 ZIP](https://zenodo.org/api/records/23673452/files/rectilinear-crossing-2026-10-26-v2.zip/content), [pinned RCN 84-point coordinates](https://raw.githubusercontent.com/rhyschappell/rcn-records/c711665081d6cb320af57da2b2bb9d769f5c05e3/records/n084.asc), [Özdemir v3 ZIP](https://zenodo.org/api/records/23677013/files/rectilinear-crossing-2026-10-26-v3.zip/content).

## Integer construction

Given a general-position, even-sized point set \(P\) with integer coordinates, orient a simple cycle of its connected halving graph. At each vertex off that cycle, choose an incident edge that decreases its graph distance to the cycle. Write \(f(i)\) for each vertex's chosen neighbor. The condition \(f(f(i))\ne i\) holds by construction. Set \(v_i=p_{f(i)}-p_i\) and replace \(p_i\) by \(M p_i \pm v_i\). In the code, a component that is a tree uses one sink, whose direction avoids every line through that vertex. Other vertices in that component choose edges toward the sink.

Let \(R\) be the largest absolute coordinate difference between two points of \(P\), let \(V=\max_i\lVert v_i\rVert_\infty\), and take \(M=1+8 R V+8 V^2\). A determinant involving three different clusters is \(M^2 A+MB+C\), where \(A\) is the corresponding original determinant, \(|B|\le8RV\), and \(|C|\le8V^2\). The integer \(A\) has magnitude at least one. This choice of \(M\) preserves its sign. For two points in cluster \(i\) and a point in cluster \(j\), the orientation sign is that of \(M\det(v_i,p_j-p_i)\pm\det(v_i,v_j)\), up to endpoint order. If \(j=f(i)\), the first term vanishes. The second is nonzero because aiming back is excluded, the original points are in general position, and sink directions avoid all original lines through the sink. Otherwise the first term is nonzero and dominates. This gives general position in the lifted set and ensures that the internal line in cluster \(i\) splits its chosen neighbor's cluster. As \(M>2V\), each pair of clusters is separated along some coordinate axis.

An original halving line has equal numbers of full clusters on each side. Its two endpoint clusters supply exactly two intercluster halving edges. For four points in convex position, the two clusters occupy opposite sides of the quadrilateral and the halving edges are its two diagonals. If one point is inside the triangle of the other three, its three incident edges halve the four-point set and exactly two join different clusters. An original line with unequal side counts has a difference of at least two original points, amplified to at least four lifted points, so its two leftover endpoints cannot balance it. Each cluster that chose an edge has exactly one additional halving line internally, since the original chosen edge was halving and its target cluster contributes one point to each side. A sink cluster gives no internal halving line because all other clusters stay whole and their two-point sizes give even side counts.

For a connected cyclic seed this gives exactly \(2H+n\). The two vertices within each cluster are joined by their internal halving edge. Intercluster halving edges connect all adjacent clusters of the connected seed. The new graph therefore remains connected and contains a cycle since it has at least \(3n\) edges on \(2n\) vertices. Induction gives \(2^jH+j\,2^{j-1}n\) halving lines after \(j\) doublings. This argument applies componentwise to a seed whose components each contain a cycle.

## Reproduce

From the parent artifact directory, run the generator and the standalone counting mode.

```bash
python doubling/double_halving.py n96_H323_C1238528.txt /tmp/halving-doubling --rounds 2
cmp /tmp/halving-doubling/n192_H742.txt doubling/n192_H742.txt
python doubling/double_halving.py --verify doubling/n192_H742.txt
python doubling/double_halving.py n84_H273_C717249.txt /tmp/halving-doubling --rounds 2
```

The first-round 192-point witness has SHA-256 356f252068130bba0e2d39d85f0cb794d3b274658de714600c0b17f5a867bca7. The counting mode gives 742 halving lines and 20,669,168 crossings. A second exact verifier checked all four-point crossing tests directly and agreed. The generator uses standard-library Python and arbitrary-precision integer determinants.
