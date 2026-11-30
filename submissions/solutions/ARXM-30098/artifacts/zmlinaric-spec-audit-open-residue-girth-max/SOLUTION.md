# ARXM-30098 — what is still open, an exact verifier, and the maximum for girth 3 and 4

Contribution type: **spec audit** (second audit; it covers a different defect from the merged
`ARXM-30098/phase-shift-lab-spec-audit-arxm-30098`). One file of code, one results file, this note.

## 1. Scope: what is and is not claimed

* **Claimed:** (i) the merged audit's proposed fix points the record at a problem that is already
  solved in print, and omits the two parts that are still open; (ii) a precise replacement
  specification for those two parts, with exact ground-truth tables; (iii) a short proof that removes
  girth 3 and girth 4 from the open "maximum for given girth" problem; (iv) an independent, exhaustive,
  exact check of the published theorems on small orders.
* **Not claimed:** a solution of ARXM-30098, any result for girth >= 5, any closed form for the
  pendant-vertex minimum, or priority for the defects in Section 3.4 (they are in PRs #950 and #1128).
  The proof in Section 4 is a written proof, not a Lean proof; it is machine-checked only link by link
  on all graphs with n <= 9 (Section 5).

## 2. Status of each part of the source paper's problem list

Source: K. C. Das, J. Bera, *Resolving Open Problems on the Euler Sombor Index*, arXiv:2507.17246v1;
published version: MATCH Commun. Math. Comput. Chem. 95(3), 901-918, doi:10.46793/match.95-3.16625
(metadata confirmed in CrossRef; the volume is labelled 2026, CrossRef records 2025 as issue date). I
worked from the arXiv v1 TeX source and did not see the published text. It addresses three problems posed by
Khanra and Das, MATCH 94 (2025) 525-548 (doi:10.46793/match.94-2.525K). Theorem numbers below are the
ones produced by the arXiv v1 TeX source.

| Part | Status | Where |
|---|---|---|
| P1 min: connected graphs, order n, girth g | resolved | Das-Bera Thm 2.3 / 2.5. The unicyclic case overlaps Su and Tang, Axioms 14 (2025) 249 (doi:10.3390/axioms14040249), whose abstract reports both extremes for unicyclic graphs of given girth; I did not compare the statements line by line. |
| P1 max: connected graphs, order n, girth g | **open for g >= 5**; g = 3, 4 settled in Section 4 | named as open in the Conclusion of arXiv:2507.17246v1; no published resolution found on 2026-11-30 |
| P2 max: connected graphs, order n, p pendant vertices | resolved, with a correction at p = n-2 | Das-Bera Thm 2.7; correction in PR #950, reproduced here |
| P2 min: connected graphs, order n, p pendant vertices | **open** | named as open in the same Conclusion; no published resolution found on 2026-11-30 |
| P3 min: chemical unicyclic graphs | resolved | Khanra-Das (C_n) |
| P3 max: chemical unicyclic graphs | resolved | S. Ahmad, K. C. Das, Chaos Solitons Fractals 203 (2026) 117720 (doi:10.1016/j.chaos.2025.117720); Lean formalisation pending in PR #1128 |

"No published resolution found" is the result of a literature search, not a proof of absence.

## 3. Defects

1. **The merged fix targets a solved problem.** The merged audit states that the paper "leaves only a
   separate problem (chemical unicyclic graph maximization) open" and proposes rescoping the record to
   it. That part was settled by Ahmad and Das (2026).
2. **The parts that are still open are missing.** The paper's Conclusion lists three open items; the
   merged audit carries over one of them (the one since solved) and drops P1 max and P2 min.
3. **No fixtures, no verifier.** `verifiers/pending/arxm-30098` does not exist, so an
   `exact_numeric_verifier` claim has nothing exact to be compared with.
4. **Statement defects in arXiv v1** (already reported in PRs #1128 and #950; reproduced independently
   here, no priority claimed): Thm 2.5 is printed for "a graph" and is false without connectivity
   (C_3 plus an isolated vertex: EUS = 6*sqrt(3), below the stated bound for n = 4, g = 3); the
   equality case of Thm 2.7 fails at p = n-2, because K_(n,n-2) is the star S_n, which has n-1 pendant
   vertices. The bound itself stays valid there but is never attained:

| n | p = n-2 | printed bound | true maximum (double star S(n-3,1)) |
|---|---|---|---|
| 4 | 2 | `3*sqrt(13)` (10.816653826) | `2*sqrt(3) + 2*sqrt(7)` (8.755604237) |
| 5 | 3 | `4*sqrt(21)` (18.330302779) | `sqrt(7) + 2*sqrt(13) + sqrt(19)` (14.215752805) |
| 6 | 4 | `5*sqrt(31)` (27.838821814) | `3*sqrt(7) + 3*sqrt(21)` (21.684981018) |
| 7 | 5 | `6*sqrt(43)` (39.344631145) | `sqrt(7) + 4*sqrt(31) + sqrt(39)` (31.161806760) |
| 8 | 6 | `7*sqrt(57)` (52.848841046) | `sqrt(7) + 2*sqrt(13) + 5*sqrt(43)` (42.644046483) |
| 9 | 7 | `8*sqrt(73)` (68.352029962) | `sqrt(7) + 6*sqrt(57) + sqrt(67)` (56.130110694) |

   True maximum for p = n-2, n >= 4: `(n-3)*sqrt(n^2-3n+3) + sqrt(7) + sqrt(n^2-2n+4)`, unique maximiser
   S(n-3,1). Reason: the graphs are exactly the double stars S(a,b), a+b = n-2, a,b >= 1, and
   EUS = phi(a) + phi(b) + sqrt(n^2 - (a+1)(b+1)) with phi(t) = t*sqrt(t^2+3t+3) convex. Checked exactly
   over the whole family for 4 <= n <= 300.

## 4. Partial result on the open part: maximum EUS for girth 3 and 4

Notation: G has n vertices, m edges, degrees d_v; M2 = sum over edges uv of d_u d_v;
a(uv) = d_u^2 + d_v^2 + d_u d_v, so EUS(G) = sum over edges of sqrt(a(uv)).

**Girth 3.** Among connected graphs of order n >= 3 and girth 3 the unique maximiser is K_n, with
EUS(K_n) = sqrt(3) n (n-1)^2 / 2. Adding an edge strictly increases EUS (every term is strictly
increasing in both degrees, and a new positive term appears), K_n has girth 3, and every other graph of
the class is a proper spanning subgraph of K_n.

**Theorem (girth 4).** Let G be a triangle-free graph of order n >= 2, connected or not, and let
t = floor(n^2/4). Then

    EUS(G) <= t * sqrt(n^2 - t),

with equality if and only if G is the balanced complete bipartite graph K_(floor(n/2),ceil(n/2)).
Explicitly the bound is sqrt(3) n^3 / 8 for even n and (n^2-1) sqrt(3n^2+1) / 8 for odd n.

**Corollary.** For n >= 4, K_(floor(n/2),ceil(n/2)) is connected with girth 4, so it is the unique
maximiser of EUS among connected graphs of order n and girth 4.

*Proof.* Assume m >= 1.

(a) For an edge uv of a triangle-free graph, N(u) and N(v) are disjoint, so d_u + d_v <= n. Hence
a(uv) = (d_u + d_v)^2 - d_u d_v <= n^2 - d_u d_v.

(b) For every graph, M2 >= 4 m^3 / n^2. By AM-GM over the m edges,
M2/m >= (prod over edges of d_u d_v)^(1/m) = (prod over vertices of d_v^(d_v))^(1/m), because v lies on
d_v edges. By Jensen for the convex function x ln x (with 0 ln 0 = 0),
sum_v d_v ln d_v >= n (2m/n) ln(2m/n) = 2m ln(2m/n). So M2/m >= (2m/n)^2.

(c) By Cauchy-Schwarz, then (a), then (b):
EUS(G)^2 <= m * sum_e a(e) <= m (m n^2 - M2) <= m^2 n^2 - 4 m^4 / n^2 =: h(m).

(d) h'(m) = 2m (n^2 - 8 m^2 / n^2) > 0 for 0 < m < n^2 / (2 sqrt 2), and by Mantel's theorem
m <= t <= n^2/4 < n^2 / (2 sqrt 2). So h is increasing on the admissible range of m. Mantel's theorem
also gives uniqueness: a triangle-free graph with t edges is K_(floor(n/2),ceil(n/2)).

Even n. h(n^2/4) = (n^4/16)(n^2 - n^2/4) = (t sqrt(n^2 - t))^2. If m < t then EUS^2 <= h(m) < h(t); if
m = t then G = K_(n/2,n/2), where every edge has a = 3n^2/4 and equality holds.

Odd n = 2k+1, so t = k(k+1). If m = t then G = K_(k,k+1), every edge has a = n^2 - t, and
EUS = t sqrt(n^2 - t). If m <= t - 1 then EUS^2 <= h(t-1), and

    n^2 * ( t^2 (n^2 - t) - h(t-1) ) = 15k^6 + 45k^5 + 69k^4 + 63k^3 + 2k^2 - 22k + 3,

which after k = s + 1 becomes 15s^6 + 135s^5 + 519s^4 + 1089s^3 + 1280s^2 + 762s + 175 > 0 for s >= 0.
So EUS(G) < t sqrt(n^2 - t). QED

A by-product of (c): EUS(G) <= m sqrt(n^2 - 4m^2/n^2) for every triangle-free graph with m edges.

Novelty and prior work: S. Sekar, K. C. Das, S. Balachandran, S. Elumalai, *Open problems on Euler
(elliptic) Sombor index of graphs*, J. Comb. Optim. 52 (2026), doi:10.1007/s10878-026-01456-x,
characterise (per the abstract; I did not see the full text) the maximisers of EUS for a fixed
chromatic number, which covers bipartite graphs. Graphs of girth 4 need not be bipartite (they may
contain a 5-cycle), so that result does not by itself settle girth 4; the theorem above is for all
triangle-free graphs. I found no statement of the triangle-free or girth-4 maximum for the Euler
Sombor index. The ingredients are standard, so it may be regarded as folklore; it is included because
it narrows the open target.

## 5. Exact verification (file `eus_exact_verifier.py`, results in `results_n9_u16.json`)

Method. All 274,668 graphs on 9 vertices (and all smaller orders) are generated up to isomorphism by
minimum-degree vertex extension with a canonical form; counts agree with OEIS A000088 and A001349. All
unicyclic graphs up to order 16 (311,465 at n = 16) are generated by pendant extension; totals and the size of
every girth class agree with an independent Burnside count of cycles of rooted trees under the dihedral
group, and with OEIS A001429. Every EUS value and every closed form is an integer vector over
{sqrt(s) : s squarefree}; equality is vector equality and order is decided by integer interval
arithmetic (`math.isqrt`). No floating-point number takes part in any decision.

| Check | Range | Size | Outcome |
|---|---|---|---|
| Thm 2.3, unicyclic, girth g, minimum + unique minimiser | 3 <= n <= 16 | 105 (n,g) classes | holds |
| Thm 2.5, connected graphs, girth g, minimum + unique minimiser | 3 <= n <= 9 | 28 classes | holds (with "connected") |
| Lemma 2.4, EUS(G) < EUS(G+uv) | connected, n <= 9 | 4,802,415 non-edges | 0 violations |
| Thm 2.7, p pendant vertices, maximum + unique maximiser | 3 <= n <= 9 | 41 (n,p) classes | holds except the 6 classes with p = n-2 |
| corrected p = n-2 value | n <= 9 by enumeration; n <= 300 over double stars | | holds |
| girth-3 and girth-4 maximum (Section 4) | all graphs, 3 <= n <= 9 | 2,476 triangle-free graphs | holds, unique maximiser |
| proof link (a) | edges of triangle-free graphs | 24,911 edges | 0 violations |
| proof link (b) M2 n^2 >= 4 m^3 | all graphs | 288,263 graphs | 0 violations |
| proof link (c) chain of three inequalities | triangle-free graphs | 2,476 graphs | 0 violations |
| proof link (e) polynomial identity and positivity | exact polynomial arithmetic; direct re-evaluation for odd n <= 4001 | | holds |
| negative control: closed form of a different girth case | every (n,g) class | 207 wrong formulas | 207 rejected |

The smallest gap the negative control has to resolve is 2 sqrt(3) + sqrt(13) - sqrt(19) - sqrt(7), about 0.065.
Run time on one core: 909 s for this configuration (Python 3.11.16); the default configuration
(n <= 8, unicyclic n <= 12) takes about 20 s.

One correction made during the work: my first reference value for the number of unicyclic graphs on 15
vertices was typed from memory and was wrong (109,968); the enumeration gave 110,381. The Burnside count
was added to settle it without relying on memory and confirms 110,381.

## 6. Exact ground truth for the open residue (connected graphs, n <= 9)

Full tables with edge lists of every extremal graph are in `results_n9_u16.json` under
`open_problem_data`. Decimal values are truncated and for display only.

### 6.1 Maximum EUS for girth g >= 5 (classes with g <= n-2)

| n | g | graphs in class | max EUS (exact) | approx | maximisers | edges of maximiser / max edges in class | degrees of a maximiser |
|---|---|---|---|---|---|---|---|
| 7 | 5 | 5 | `4*sqrt(3) + 6*sqrt(19)` | 33.081596891 | 1 | 8 / 8 | 3 3 2 2 2 2 2 |
| 8 | 5 | 16 | `6*sqrt(3) + 8*sqrt(19)` | 45.263496393 | 1 | 10 / 10 | 3 3 3 3 2 2 2 2 |
| 8 | 6 | 6 | `6*sqrt(3) + 6*sqrt(19)` | 36.545698506 | 1 | 9 / 9 | 3 3 2 2 2 2 2 2 |
| 9 | 5 | 66 | `18*sqrt(3) + 6*sqrt(19)` | 57.330308197 | 1 | 12 / 12 | 3 3 3 3 3 3 2 2 2 |
| 9 | 6 | 17 | `6*sqrt(3) + 6*sqrt(7) + 3*sqrt(19) + sqrt(21)` | 43.926085237 | 1 | 10 / 10 | 4 3 2 2 2 2 2 2 1 |
| 9 | 7 | 5 | `10*sqrt(3) + 4*sqrt(7) + 2*sqrt(21)` | 37.068664709 | 1 | 9 / 9 | 4 2 2 2 2 2 2 1 1 |

Observation (data only, n <= 9): in all 15 classes with g >= 5 every maximiser has the largest number of
edges in its class. If that persists, a closed form for g = 5 would have to encode the extremal numbers
ex(n; {C3, C4}), which are known only for small n. This is why Section 7 does not ask for one formula
covering all (n, g).

### 6.2 Minimum EUS for p pendant vertices (classes with 2 <= p <= n-2, n >= 6)

| n | p | graphs in class | min EUS (exact) | approx | minimisers | degrees of a minimiser |
|---|---|---|---|---|---|---|
| 6 | 2 | 14 | `6*sqrt(3) + 2*sqrt(7)` | 15.683807467 | 1 | 2 2 2 2 1 1 |
| 6 | 3 | 5 | `2*sqrt(7) + sqrt(13) + 2*sqrt(19)` | 17.614851784 | 1 | 3 2 2 1 1 1 |
| 6 | 4 | 2 | `3*sqrt(3) + 4*sqrt(13)` | 19.618357524 | 1 | 3 3 1 1 1 1 |
| 7 | 2 | 86 | `8*sqrt(3) + 2*sqrt(7)` | 19.147909082 | 1 | 2 2 2 2 2 1 1 |
| 7 | 3 | 25 | `3*sqrt(7) + 3*sqrt(19)` | 21.013950763 | 1 | 3 2 2 2 1 1 1 |
| 7 | 4 | 8 | `3*sqrt(3) + sqrt(7) + 3*sqrt(13) + sqrt(19)` | 23.017456503 | 1 | 3 3 2 1 1 1 1 |
| 7 | 5 | 2 | `2*sqrt(13) + 3*sqrt(21) + sqrt(37)` | 27.041592166 | 1 | 4 3 1 1 1 1 1 |
| 8 | 2 | 762 | `10*sqrt(3) + 2*sqrt(7)` | 22.612010697 | 1 | 2 2 2 2 2 2 1 1 |
| 8 | 3 | 184 | `2*sqrt(3) + 3*sqrt(7) + 3*sqrt(19)` | 24.478052378 | 1 | 3 2 2 2 2 1 1 1 |
| 8 | 4 | 48 | `3*sqrt(3) + 2*sqrt(7) + 2*sqrt(13) + 2*sqrt(19)` | 26.416555482 | 2 | 3 3 2 2 1 1 1 1 |
| 8 | 5 | 11 | `6*sqrt(3) + 5*sqrt(13)` | 28.420061222 | 1 | 3 3 3 1 1 1 1 1 |
| 8 | 6 | 3 | `4*sqrt(3) + 6*sqrt(21)` | 34.423657400 | 1 | 4 4 1 1 1 1 1 1 |
| 9 | 2 | 10173 | `12*sqrt(3) + 2*sqrt(7)` | 26.076112312 | 1 | 2 2 2 2 2 2 2 1 1 |
| 9 | 3 | 1890 | `4*sqrt(3) + 3*sqrt(7) + 3*sqrt(19)` | 27.942153994 | 2 | 3 2 2 2 2 2 1 1 1 |
| 9 | 4 | 374 | `3*sqrt(3) + 3*sqrt(7) + sqrt(13) + 3*sqrt(19)` | 29.815654461 | 1 | 3 3 2 2 2 1 1 1 1 |
| 9 | 5 | 72 | `6*sqrt(3) + sqrt(7) + 4*sqrt(13) + sqrt(19)` | 31.819160201 | 2 | 3 3 3 2 1 1 1 1 1 |
| 9 | 6 | 16 | `4*sqrt(13) + 2*sqrt(21) + 2*sqrt(37)` | 35.752881552 | 1 | 4 3 3 1 1 1 1 1 1 |
| 9 | 7 | 3 | `3*sqrt(21) + 4*sqrt(31) + sqrt(61)` | 43.829034212 | 1 | 5 4 1 1 1 1 1 1 1 |

Observation (data only, n <= 9): for p = 0 the minimiser is C_n; for p = 1 the minimisers are the
lollipops C_(n,g) (all g <= n-2 give the same value); for p >= 2 every minimiser is a tree.

### 6.3 Maximum EUS over chemical unicyclic graphs (resolved; listed as an independent data point)

| n | max EUS (exact) | approx | maximisers |
|---|---|---|---|
| 3 | `6*sqrt(3)` | 10.392304845 | 1 |
| 4 | `2*sqrt(3) + sqrt(13) + 2*sqrt(19)` | 15.787450777 | 1 |
| 5 | `2*sqrt(3) + 4*sqrt(7) + 2*sqrt(21)` | 23.212258249 | 1 |
| 6 | `2*sqrt(7) + sqrt(13) + sqrt(19) + 2*sqrt(21) + sqrt(37)` | 28.503866761 | 1 |
| 7 | `4*sqrt(3) + 4*sqrt(7) + 4*sqrt(21)` | 35.841511254 | 1 |
| 8 | `4*sqrt(3) + sqrt(13) + 4*sqrt(21) + 2*sqrt(37)` | 41.029582346 | 1 |
| 9 | `12*sqrt(3) + 6*sqrt(21)` | 48.280063860 | 1 |
| 10 | `8*sqrt(3) + 4*sqrt(7) + 6*sqrt(21)` | 51.934865874 | 2 |
| 11 | `4*sqrt(3) + 7*sqrt(21) + 3*sqrt(37)` | 57.254520685 | 1 |
| 12 | `16*sqrt(3) + 8*sqrt(21)` | 64.373418480 | 2 |
| 13 | `12*sqrt(3) + 4*sqrt(7) + 8*sqrt(21)` | 68.028220494 | 7 |
| 14 | `8*sqrt(3) + 9*sqrt(21) + 3*sqrt(37)` | 73.347875306 | 3 |
| 15 | `20*sqrt(3) + 10*sqrt(21)` | 80.466773100 | 5 |
| 16 | `16*sqrt(3) + 4*sqrt(7) + 10*sqrt(21)` | 84.121575114 | 19 |

I did not have access to the full text of Ahmad and Das (2026), so these values are not asserted to
match their statement; they are what exhaustive enumeration gives.

## 7. Proposed replacement specification

Close ARXM-30098 as resolved in the literature (with the two statement corrections of Section 3.4) and
open two records.

**(A) Max-girth.** For integers n >= g >= 5, determine M(n,g) = max EUS(G) over connected graphs of
order n and girth exactly g, and all maximisers. Girth 3 and 4 are excluded (Section 4). Accept a proof
for an explicitly stated infinite family of pairs (n,g), or exact values beyond n = 9 with a certificate
of exhaustiveness.

**(B) Min-pendant.** For integers 0 <= p <= n-1, determine min EUS(G) over connected graphs of order n
with exactly p vertices of degree 1, and all minimisers.

**Verifier contract (exact_numeric_verifier).** A claim consists of a closed form written as an integer
combination of sqrt(k) and a description of the extremal family. It passes the numeric gate only if it
reproduces every entry of the tables above, compared as exact vectors. Passing the gate is necessary
and never sufficient: a claim for all n needs a Lean 4 proof or a proof reviewed by a maintainer.
Agreement with a finite table must not be scored as a solution.

## 8. Reproduce

    python eus_exact_verifier.py                                   # n <= 8, unicyclic n <= 12, ~20 s
    python eus_exact_verifier.py --max-n 9 --max-uni 16 --out results_n9_u16.json   # ~15 min

Python 3.10+, standard library only. Exit code 0 means every enumeration count matched and every
check had the outcome recorded in the `summary` block (including the expected failure of Thm 2.7 at
p = n-2).

## 9. Limitations

* The enumeration proves nothing beyond n = 9 (general graphs) and n = 16 (unicyclic graphs).
* Section 4 is a conventional proof. It has not been formalised.
* The status column of Section 2 rests on a literature search (web search and CrossRef) on 2026-11-30;
  abstracts were read, paywalled full texts were not.
* The canonical-form code is my own; its correctness is supported by the count cross-checks, not proved.
