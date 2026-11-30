# Minimum Euler Sombor index for given order and number of pendant vertices

Partial result for ARXM-30098 (Khanra-Das Problem 2, minimum side). Contribution type: **reduction**
(a rigorous partial case, following the precedent of the merged two-hub submission).

EUS(G) = sum over edges uv of f(d_u, d_v), with f(x,y) = sqrt(x^2 + y^2 + xy).

## 1. Result

Let G be a connected graph with n vertices, exactly p of which have degree 1.

**Theorem.**

* p = 0, n >= 3: EUS(G) >= 2 sqrt(3) n, with equality iff G = C_n.
* p = 1, n >= 5: EUS(G) >= 2 sqrt(3) (n-4) + 3 sqrt(19) + sqrt(7), with equality iff G is a cycle with one
  pendant path of length at least 2. (For n = 4 the only such graph is the triangle with a pendant vertex.)
* p = 2, n >= 3: EUS(G) >= 2 sqrt(3) (n-3) + 2 sqrt(7), with equality iff G = P_n.
* 3 <= p <= n-2: let q = n - p, d = 2 + floor((p-3)/q), h = d + 1, a = p - 2 - (d-2) q, b = q - a,
  c = (d-1) a + 2. Then 1 <= a <= q. **If d <= 14**, then EUS(G) >= M(n,p), where

      sub-regime A (b <= c):  M = (a-1) f(h,h) + b f(d,h) + (c-b) f(1,h) + (d-1) b f(1,d)
      sub-regime B (b >= c):  M = (a-1) f(h,h) + c f(d,h) + (b-c) f(d,d) + p f(1,d)

  with equality iff G is a tree whose non-pendant vertices all have degree d or h, whose degree-h
  vertices induce a subtree, and in which (A) no two degree-d vertices are adjacent, respectively
  (B) no pendant vertex is adjacent to a degree-h vertex. Such trees exist for every (n,p) of the range.

The condition d <= 14 is equivalent to p <= (13 n + 2)/14.

In words: the q non-pendant vertices take the two consecutive degrees d and d+1 forced by the degree sum,
the a vertices of degree d+1 form a subtree, and the degree-d vertices are attached to that subtree as
long as it has free places (sub-regime A); when it is full, the remaining degree-d vertices hang below
other degree-d vertices (sub-regime B).

**Level d = 2 (n >= 2p - 2) in closed form.** Write r3 = sqrt(3) and so on.

    n >= 3p - 2:        M = 2 r3 n + (r7 + r19 - 3 r3) p - 5 r3
    2p-2 <= n <= 3p-2:  M = (r19 + r7 - r13) n + (3 r13 + 3 r3 - 2 r19 - 2 r7) p - (9 r3 + 2 r13 - 2 r19 - 2 r7)

The extremal trees have maximum degree 3; their p - 2 vertices of degree 3 induce a subtree; for
n >= 3p - 2 every leaf hangs on a path of length at least 2, and for n <= 3p - 2 each leaf is adjacent
to a degree-3 vertex or is joined to one through exactly one degree-2 vertex.

**What is settled, counting other work.** p = n - 1 is the star. p = n - 2 (q = 2) is the merged two-hub
result (PR #950) for every n. With the theorem above, the minimum for fixed n and p is determined for
every n <= 44, and for every n whenever p <= (13n+2)/14. The first class not covered is n = 45, p = 42.

**The range d <= 14 is sharp for this formula.** At level 15 the formula M(n,p) is no longer the minimum.
The tree made of one vertex of degree 17 joined to 13 vertices of degree 16 and 4 vertices of degree 15,
with all remaining places filled by leaves, has n = 269, p = 251 (level d = 15) and

    EUS = 56 sqrt(241) + 195 sqrt(273) + 4 sqrt(769) + 13 sqrt(817)  <  M(269,251) = 224 sqrt(3) + 42 sqrt(241) + 209 sqrt(273) + 3 sqrt(721),

the difference being about 0.0081 (compared exactly by the script). The reason: a vertex with no leaf
neighbours can take a higher degree cheaply, so in leaf-dense graphs with enough non-pendant vertices
the non-pendant degrees are no longer two consecutive values. What the minimum is for d >= 15 is open.

**Not claimed.** Nothing is proved for d >= 15 beyond that counterexample. The proof below is a written
proof with computer-checked finite parts; it is not formalised in Lean.

## 2. Notation and three identities

m_ij is the number of edges whose end degrees are i <= j; n_i is the number of vertices of degree i;
m is the number of edges. For a connected graph with n >= 3 there is no (1,1) edge, and

    n = sum m_ij (1/i + 1/j),      m = sum m_ij,      p = sum_j m_1j.

(The first holds because a vertex of degree i lies on i edges and contributes 1/i for each.)

## 3. A structural inequality

**Lemma (S_d).** Let d >= 2, let G be connected, and let H be the set of vertices of degree at least d+1.
If H is not empty, then

    n_1 - sum_(i=3..d) (i-2) n_i  <=  e(G-H, H),

where e(G-H, H) is the number of edges between H and its complement. Equality holds iff every component
of G - H is a tree joined to H by exactly one edge.

*Proof.* Let C be a component of G - H with c_i vertices of degree i (all i <= d), e(C) edges inside, and
t_C edges to H. Since G is connected and H is not empty, t_C >= 1. Counting degrees,
sum_(v in C) deg(v) = 2 e(C) + t_C >= 2(|C| - 1) + t_C, so
-c_1 + sum_(i=3..d) (i-2) c_i >= t_C - 2, that is
c_1 - sum_(i=3..d) (i-2) c_i <= 2 - t_C <= t_C. Summing over the components gives the claim, because
all vertices of degree at most d lie in G - H. Equality needs e(C) = |C| - 1 and t_C = 1 for all C. QED

In edge-type form the lemma reads sum m_ij s_ij >= 0, where

    s_ij = [i <= d < j] - [i = 1] + g(i) + g(j),     g(e) = (e-2)/e for 3 <= e <= d, and 0 otherwise.

For d = 2 this is m_12 <= sum_(j>=3) m_2j: a leaf attached to a degree-2 vertex starts a path of
degree-2 vertices that must end at a vertex of degree at least 3.

## 4. Lower bounds from dual certificates

For constants (A, tau, mu, sigma) and a level d define the reduced cost

    r_ij = f(i,j) - A (1/i + 1/j) - tau - mu [i = 1] - sigma s_ij.

Multiplying by m_ij, summing, and using Section 2 gives the identity

    EUS(G) = A n + tau m + mu p + sigma * sum m_ij s_ij + sum m_ij r_ij.

**Proposition.** Suppose tau > 0, sigma >= 0 and r_ij >= 0 for all 1 <= i <= j with (i,j) != (1,1). Then
every connected graph G with maximum degree at least d+1 satisfies

    EUS(G) >= (A + tau) n + mu p - tau,

with equality iff G is a tree, Lemma (S_d) holds with equality (when sigma > 0), and r_ij = 0 for every
edge type that occurs in G.

*Proof.* In the identity, sum m_ij s_ij >= 0 by the Lemma, sum m_ij r_ij >= 0, and m >= n - 1. QED

**Certificates.** For each level d = 2, ..., 14 and each sub-regime, (A, tau, mu, sigma) is the unique
solution of the four linear equations r_ij = 0 on

    A:  (1,d), (1,h), (d,h), (h,h)          B:  (1,d), (d,d), (d,h), (h,h).

The verifier solves these systems in exact arithmetic (the constants are rational combinations of four
square roots) and checks tau > 0, sigma > 0, A < 0, mu > 0.

**Non-negativity of all reduced costs.** Because A < 0 and -1 <= s_ij < 3, the amount subtracted from
f(i,j) is less than tau + mu + 3 sigma when i = 1 and less than tau + 3 sigma when i >= 2. Also
f(1,j) > j + 1/2 and f(i,j) >= (sqrt(3)/2)(i + j). Hence r_ij > 0 whenever

    i = 1 and j >= J1,   where J1 + 1/2 >= tau + mu + 3 sigma,   or
    i >= 2 and j >= J2,  where (sqrt(3)/2)(2 + J2) >= tau + 3 sigma.

All remaining pairs (finitely many) are checked exactly: r_ij >= 0, with r_ij = 0 on exactly the four
defining types. The cut-offs and the number of pairs are in the table.

| d | sub | A | tau | mu | sigma | J1 / J2 | pairs checked exactly | smallest positive reduced cost |
|---|---|---|---|---|---|---|---|---|
| 2 | A | -5.391160 | 8.790259 | 2.003505 | 0.061273 | 11 / 9 | 46 | 0.065002 at (2,2) |
| 2 | B | -5.196152 | 8.660254 | 1.808497 | 0.028771 | 11 / 9 | 46 | 0.065002 at (1,3) |
| 3 | A | -11.197958 | 12.527182 | 6.052841 | 0.065791 | 19 / 13 | 96 | 0.090414 at (3,3) |
| 3 | B | -10.474643 | 12.165525 | 5.419940 | 0.020584 | 18 / 13 | 95 | 0.090414 at (1,4) |
| 4 | A | -19.027851 | 16.271394 | 12.129791 | 0.067592 | 29 / 18 | 181 | 0.103142 at (4,4) |
| 4 | B | -17.480718 | 15.652541 | 10.788942 | 0.016021 | 26 / 17 | 161 | 0.103142 at (1,5) |
| 5 | A | -28.869656 | 20.015523 | 20.223181 | 0.068380 | 40 / 22 | 270 | 0.110536 at (5,5) |
| 5 | B | -26.216788 | 19.131234 | 17.901921 | 0.013112 | 37 / 21 | 246 | 0.110536 at (1,6) |
| 6 | A | -40.718352 | 23.758170 | 30.326923 | 0.068733 | 54 / 26 | 378 | 0.115273 at (6,6) |
| 6 | B | -36.683794 | 22.605439 | 26.753458 | 0.011097 | 49 / 25 | 348 | 0.115273 at (1,7) |
| 7 | A | -54.571378 | 27.499251 | 42.437553 | 0.068881 | 70 / 30 | 504 | 0.116577 at (8,9) |
| 7 | B | -48.882180 | 26.076951 | 37.340980 | 0.009618 | 63 / 29 | 468 | 0.118524 at (1,8) |
| 8 | A | -70.427297 | 31.238967 | 56.552977 | 0.068925 | 88 / 35 | 682 | 0.091094 at (9,10) |
| 8 | B | -62.812181 | 29.546719 | 49.663109 | 0.008488 | 79 / 33 | 606 | 0.120874 at (1,9) |
| 9 | A | -88.285243 | 34.977556 | 72.671864 | 0.068915 | 108 / 39 | 848 | 0.070304 at (10,11) |
| 9 | B | -78.473933 | 33.015294 | 63.719044 | 0.007594 | 97 / 37 | 762 | 0.094738 at (1,8) |
| 10 | A | -108.144663 | 38.715224 | 90.793334 | 0.068877 | 130 / 43 | 1032 | 0.053022 at (11,12) |
| 10 | B | -95.867523 | 36.483017 | 79.508286 | 0.006871 | 116 / 41 | 935 | 0.069085 at (1,9) |
| 11 | A | -130.005189 | 42.452141 | 110.916777 | 0.068825 | 154 / 48 | 1281 | 0.038431 at (12,13) |
| 11 | B | -114.993006 | 39.950110 | 97.030508 | 0.006274 | 137 / 45 | 1126 | 0.048596 at (1,10) |
| 12 | A | -153.866564 | 46.188439 | 133.041763 | 0.068766 | 179 / 52 | 1504 | 0.025949 at (13,14) |
| 12 | B | -135.850419 | 43.416724 | 116.285488 | 0.005772 | 160 / 49 | 1335 | 0.031855 at (1,11) |
| 13 | A | -179.728606 | 49.924226 | 157.167976 | 0.068704 | 207 / 56 | 1746 | 0.015151 at (14,15) |
| 13 | B | -158.439789 | 46.882966 | 137.273070 | 0.005345 | 184 / 53 | 1561 | 0.017923 at (1,12) |
| 14 | A | -207.591182 | 53.659586 | 183.295183 | 0.068643 | 237 / 61 | 2066 | 0.002124 at (16,16) |
| 14 | B | -182.761135 | 50.348913 | 159.993139 | 0.004976 | 210 / 57 | 1805 | 0.006146 at (1,13) |

(Decimals are truncated and for display; exact values are in the results file.) In total 20,165 reduced
costs were evaluated exactly. The margin shrinks with d: at d = 14 the smallest positive reduced cost is
0.002124, and at d = 15 the same recipe gives r = -0.013935 at type (17,17), so it fails. This is not an artefact of the method: the formula itself fails at level 15
(Section 1).

## 5. Proof of the theorem for 3 <= p <= n-2

Let (n,p) have level d <= 14 and let G be a connected graph in the class.

*The maximum degree is at least d+1.* The degrees of the q non-pendant vertices sum to
2m - p >= 2(n-1) - p = d q + a > d q.

*Lower bound.* So the Proposition applies with both certificates of level d:
EUS(G) >= max(B_A(n,p), B_B(n,p)), where B(n,p) = (A + tau) n + mu p - tau.

*The bound is attained.* Put the a vertices of degree h on a path; this leaves c = (d-1)a + 2 free
places on them. If b <= c, attach the b vertices of degree d to free places and fill everything else
with leaves. If b >= c, attach c vertices of degree d to the free places, attach each further vertex
of degree d to a degree-d vertex that still has a free place, and fill the rest with leaves. The degree
sum shows that exactly p leaves are used. The result is a tree whose edge types are the four defining
types of the sub-regime and in which G - H consists of pieces joined to H by one edge each. By the
Proposition its index equals the bound, and counting its edges gives M(n,p). Hence B_A = M in
sub-regime A, B_B = M in sub-regime B, and M is the minimum.

*Equality.* By the Proposition, EUS(G) = M iff G is a tree, only the four defining edge types occur, and
every component of G - H is joined to H by one edge. In a tree the last condition says that H induces a
connected subgraph. "Only the types (1,d),(1,h),(d,h),(h,h)" says that non-pendant degrees are d or h and
no two degree-d vertices are adjacent; "only (1,d),(d,d),(d,h),(h,h)" says that non-pendant degrees are
d or h and no leaf is adjacent to a degree-h vertex. QED

## 6. The cases p <= 2

Certificate 0 is (A, tau, mu, sigma) = (-3 r3, 5 r3, r7 - r3/2, 0). All its reduced costs are
non-negative, with equality exactly on (1,2), (2,2), (3,3), and it needs no structural inequality, so
EUS(G) >= 2 r3 n + (r7 - r3/2) p - 5 r3 + 5 r3 (m - n + 1) for every connected graph.

* p = 2. The bound is 2 r3 (n-3) + 2 r7. Equality needs a tree with edge types among (1,2),(2,2),(3,3).
  A degree-3 vertex would force all its neighbours to have degree 3, hence the whole tree, which has
  leaves; so the maximum degree is 2 and G = P_n.
* p = 1. G is not a tree, so m >= n. If m = n, the degree sum gives exactly one vertex of degree 3 and
  all others of degree 2 apart from the leaf, so G is a cycle with a pendant path; length 1 gives
  2 r3 (n-3) + 2 r19 + r13, length >= 2 gives 2 r3 (n-4) + 3 r19 + r7, and the second is smaller because
  r13 + 2 r3 - r19 - r7 > 0. If m >= n+1, certificate 0 gives EUS >= 2 r3 n + 5 r3 + r7 - r3/2, which is
  larger than the claimed minimum.
* p = 0. All degrees are at least 2, so every term is at least f(2,2) = 2 r3 and m >= n.

## 7. Independent verification by exhaustive enumeration

File `eus_pendant_min_verifier.py` (standard library; every decision in exact arithmetic over
rational combinations of square roots of squarefree integers). Results of the largest run are in
`results_n9_u14_t20.json`.

Enumerated: all 274,668 graphs on 9 vertices and all smaller ones; all unicyclic graphs up to 14 vertices;
all trees up to 20 vertices (823,065 at n = 20). Counts agree with OEIS A000088 and A001349, with a
Burnside count for unicyclic graphs, and with Otter's formula for trees.

| Check | Size | Outcome |
|---|---|---|
| 26 certificates solved exactly; signs, tight sets, cut-off inequalities | 20,128 reduced costs | all valid |
| Lemma (S_d), computed from vertex degrees, for every d <= 14 with H non-empty | 5,053,127 graph-level pairs | 0 violations |
| edge-type form of the Lemma equals the direct count | same | 0 mismatches |
| identity EUS = A n + tau m + mu p + sigma sum m s + sum m r | 4,497,094 | 0 defects |
| EUS >= both bounds of every applicable level | 10,106,254 | 0 violations |
| EUS >= bound of certificate 0 | 1,679,868 graphs | 0 violations |
| explicit extremal tree built for every (n,p), n <= 120, d <= 14: correct n and p, equality conditions, EUS = M = bound | 6,450 classes | 0 failures |
| exact minimum of each enumerated class equals the theorem's value, and the minimisers are exactly the described trees | 177 classes | 0 failures |
| explicit tree with n = 269, p = 251 (level 15): EUS < M, exact | 1 tree | confirmed |
| edge-type and structural descriptions of the extremal families agree | 2,817,226 | 0 mismatches |

Classes compared, by level: p = 0: 12, p = 1: 11, p = 2: 18, d = 2: 80, d = 3: 26, d = 4: 12, d = 5: 7, d = 6: 5,
d = 7: 2, d = 8: 2, d = 9: 2. By scope: 35 classes over all connected graphs (n <= 9), 55 over trees and
unicyclic graphs (10 <= n <= 14), 87 over trees only (15 <= n <= 20). The last two scopes test the value
and the family among trees (and unicyclic graphs); the statement for all connected graphs rests on the
proof.

Negative controls (run during development, not part of the default run): raising sigma of one
certificate by 0.001 makes a reduced cost negative; adding 10^-6 to the claimed minimum, or 0.001 to
one mu, is detected.

Examples from the run:

| n | p | q | d | a | b | c | sub | minimum (exact) | approx | minimisers | scope |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 7 | 3 | 4 | 2 | 1 | 3 | 3 | A | `3*sqrt(7) + 3*sqrt(19)` | 21.013950763 | 1 | all connected graphs |
| 9 | 5 | 4 | 2 | 3 | 1 | 5 | A | `6*sqrt(3) + sqrt(7) + 4*sqrt(13) + sqrt(19)` | 31.819160201 | 2 | all connected graphs |
| 9 | 6 | 3 | 3 | 1 | 2 | 4 | A | `4*sqrt(13) + 2*sqrt(21) + 2*sqrt(37)` | 35.752881552 | 1 | all connected graphs |
| 12 | 8 | 4 | 3 | 2 | 2 | 6 | A | `4*sqrt(3) + 4*sqrt(13) + 4*sqrt(21) + 2*sqrt(37)` | 51.846236172 | 2 | trees and unicyclic graphs |
| 15 | 9 | 6 | 3 | 1 | 5 | 4 | B | `3*sqrt(3) + 9*sqrt(13) + 4*sqrt(37)` | 61.977164023 | 1 | trees only |
| 16 | 12 | 4 | 4 | 2 | 2 | 8 | A | `5*sqrt(3) + 6*sqrt(21) + 6*sqrt(31) + 2*sqrt(61)` | 85.182793736 | 2 | trees only |
| 20 | 9 | 11 | 2 | 7 | 4 | 9 | A | `18*sqrt(3) + 4*sqrt(7) + 5*sqrt(13) + 4*sqrt(19)` | 77.223271931 | 154 | trees only |
| 20 | 14 | 6 | 3 | 6 | 0 | 14 | A | `20*sqrt(3) + 14*sqrt(21)` | 98.797075880 | 5 | trees only |
| 20 | 17 | 3 | 6 | 3 | 0 | 17 | A | `14*sqrt(3) + 17*sqrt(57)` | 152.595896705 | 1 | trees only |

**Beyond d = 14.** The script compares the level-15 tree of Section 1 with M(269,251) exactly. For trees
with 2 or 3 non-pendant vertices the formula M does stay correct: the exact minimum over all leaf
distributions equals M(n,p) for every n <= 150 (291 classes, levels up to 74). During development a
heuristic float search over trees with up to 100 non-pendant vertices and non-pendant degrees in
{d-1, ..., d+2} found no tree below M at any level d <= 14 and found such trees at every level from 15
to 22; the smallest one found is the tree of Section 1. That search is not part of the script.

## 8. Relation to earlier work

* Khanra and Das, MATCH 94 (2025) 525-548, doi:10.46793/match.94-2.525K, posed the problem for
  connected graphs. Their second-smallest value over all trees, 3 r19 + 3 r7 - 14 r3 + 2 r3 n, equals
  M(n,3).
* Das and Bera, arXiv:2507.17246v1 (MATCH 95(3), 901-918, doi:10.46793/match.95-3.16625), solve the
  maximum and list this minimum as open.
* Zhang, Tchier, Hussain, Aslam, Zuo, J. Appl. Math. Comput. 71 (2025) 645-663,
  doi:10.1007/s12190-025-02506-z, give bounds for molecular trees with given order and number of
  pendant vertices. I did not see the full text; for trees of maximum degree at most 4 their minimum
  should coincide with levels d = 2, 3 here.
* Das, Mondal, Pal, "Extremal trees for Euler Sombor index with given parameters" (preprint,
  doi:10.2139/ssrn.5153080): possible overlap for trees; not seen.
* For the general Sombor index with exponent in (0,1), the minimising trees with p pendant vertices
  have the same shape as level d = 2, sub-regime B (MATCH 92 (2024) 225-248).
* PR #950 (merged) settles p = n - 2.

I found no statement of the minimum over all connected graphs. The method (edge-type counting with a
dual certificate) is standard for chemical graphs; what is added here is the inequality (S_d), which
makes the certificate tight for every level up to 14, and the treatment of unbounded degrees.

## 9. Reproduce

    python eus_pendant_min_verifier.py                                # about 70 s
    python eus_pendant_min_verifier.py --max-n 9 --max-uni 14 --max-tree 20 --grid-n 120 --small-q-n 150 --out results_n9_u14_t20.json   # 26 to 35 min

Python 3.10+, standard library only. Exit code 0 means every check in the `summary` block passed.

## 10. Limitations

* Levels d >= 15 (p > (13n+2)/14, with at least 3 non-pendant vertices) are open, and the formula M is
  not the answer there (Section 1). I do not have a conjecture for that range.
* The finite parts of the proof are computer-checked by my own exact-arithmetic code, not by a proof
  assistant. The enumeration is an independent check up to the stated orders only.
* The literature statements above rest on abstracts and search results from 2026-11-30.
