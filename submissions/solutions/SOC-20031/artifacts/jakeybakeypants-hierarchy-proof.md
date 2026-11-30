# Which voter hierarchies can the Holler and Deegan–Packel indices realize?

## Result

Consider a finite voting game on n ≥ 1 labeled voters. Its minimal winning coalitions form a nonempty antichain of nonempty subsets. Every such antichain defines a monotone simple game by taking its upward closure. Both indices depend only on that antichain, so allowing additional nonmonotone winning families with the same minimal members gives the same classification whenever the indices are defined.

A hierarchy is written as an ordered composition of n. Its entries give the numbers of voters at each power level, starting with the most powerful. For example, (1,1,2) means that there are two distinct highest voters, followed by two tied voters. A joint realization is a single game where both indices give the same ordered classes on the same voters. Relabeling gives any prescribed assignment of these ranks.

**Theorem.** For n ≥ 6 every one of the 2^(n−1) hierarchies has a joint realization. For n ≥ 7 one can choose all the minimal winning coalitions to have a common size. For n ≥ 15 one can always choose that size to be six. The complete list of exceptions appears below. An empty entry means all hierarchies occur.

| Voters | Unattainable under Holler | Unattainable under Deegan–Packel | Unattainable jointly |
|---|---|---|---|
| 1, 2 | ∅ | ∅ | ∅ |
| 3 | (1,1,1) | (1,1,1) | (1,1,1) |
| 4 | (1,1,1,1), (1,1,2), (2,1,1) | (1,1,1,1), (2,1,1) | Same as Holler |
| 5 | (1,1,1,1,1), (1,1,1,2), (2,1,1,1) | (2,1,1,1) | Same as Holler |
| 6 and above | ∅ | ∅ | ∅ |

Section 6 of Bertini, Freixas, Gambarelli and Stach asks for achievable hierarchies given a power index. Section 7 mentions Holler and Deegan–Packel as indices that can violate desirability. This reduction resolves that qualitative inverse question for these two indices in unrestricted simple voting games. The survey also asks about quantitative power targets, weighted games, algorithms and other power indices. Those questions remain outside the theorem. [Source survey](https://doi.org/10.1142/S0219198913400057)

## Reduction to hypergraph degrees

Write F for the family of minimal winning coalitions. The unnormalized Holler score of voter i is the number of members of F containing i. The Deegan–Packel score, apart from its common factor 1/|F|, is the sum of 1/|S| over those members. When F consists of distinct k-subsets, these scores rank vertices by their degrees in the simple k-uniform hypergraph with edge set F. Normalizing either score preserves strict comparisons and ties. [Index definitions](https://comsoc-community.org/archive/comsoc-2008/Slides/Aziz.pdf)

**Degree transfer lemma.** Let x and d be nonincreasing nonnegative integer vectors of equal sum. Suppose every prefix sum of x is at least the corresponding prefix sum of d. If x is the degree vector of a simple k-uniform hypergraph, then so is d. This is a standard majorization property. [Klivans and Reiner, Proposition 4.1 and its proof](https://doi.org/10.37236/738)

For completeness, if x differs from d, let j be the first deficit, so x_j < d_j. Some earlier coordinate i has x_i > d_i, by the prefix inequalities. Thus x_i ≥ x_j+2. Pair each edge containing i but not j with the k-subset obtained by replacing i with j. There are strictly more edges incident only to i than edges incident only to j among this pair of vertices. At least one replacement therefore yields a new edge. Replacing that edge transfers one degree from i to j while preserving simplicity and uniformity. All prefixes from i through j−1 previously had surplus at least one because j was the first deficit. The new vector still dominates d after sorting, since sorting maximizes each prefix sum. The sum of absolute deviations from d falls by two before sorting and cannot increase on sorting: matching sorted coordinates minimizes the sum of absolute differences, by pairwise uncrossing. Repeating the operation terminates at d.

## Construction for every n ≥ 15

Given a hierarchy with t levels, assign a rank number r_i from t−1 for the highest class down to 0 for the lowest. Define

    m = n−2,    B = (n−2)(n−1)/2,    d_i = 6(B + r_i),
    E = (sum_i d_i)/6.

The degrees d have exactly the required ties and strict inequalities. Choose E distinct six-subsets of the first m vertices. There are enough, since

    E ≤ n(B+n−1) = n²(n−1)/2 ≤ binom(n−2,6).

The last inequality holds at n=15 since 1575 ≤ 1716. The ratio of the binomial coefficient to the proposed upper bound increases from n to n+1 because n(n−1)² − (n−7)(n+1)² = 3n²+14n+7 > 0.

The initial degree mass 6E is supported on at most m vertices. Its average over the first m vertices is at least 6nB/m = 6(B+n−1) ≥ max_i d_i. For every j ≤ m the largest j initial degrees thus sum to at least j max_i d_i. For j > m the initial prefix already contains the full mass. The initial sorted degrees dominate d, so the transfer lemma constructs a realization. Taking the upward closure of its edges proves the claim for all n ≥ 15, including hierarchies with null initial rank number (their final degree is positive).

## Finite cases

For n ≤ 5 the accompanying checker visits every nonempty antichain of nonempty subsets. It examines 1, 4, 18, 166 and 7,579 families for n=1 through 5 respectively. Comparison uses integer Holler scores and integer Deegan–Packel scores scaled by lcm(1,…,n). Equality of ordered classes on the same labels determines joint attainability. The three columns in the table are the complements of the three recorded sets of compositions.

For n=6 the checker supplies one explicit family for every composition, checks the antichain condition and verifies each voter's labeled rank under both indices. In particular, all 32 hierarchies occur. Existence of a witness for each hierarchy suffices at this order.

For 7 ≤ n ≤ 14 the checker tests all 16,320 compositions. For a composition it constructs a target with degrees b+s r_i, with b a nonnegative integer and s positive. It requires the total to be positive and divisible by a candidate edge size k. It then takes exactly that total divided by k initial k-subsets in colexicographic order, computes their sorted degrees, and checks every majorization inequality. This finite calculation returns a certificate for all 64, 128, 256, 512, 1,024, 2,048, 4,096 and 8,192 compositions, respectively. The transfer lemma applies to each positive certificate. No inference depends on a failed heuristic search. The code uses only integer arithmetic and the Python standard library.

## Prior work and scope

Freixas and Pons study attainable hierarchies for the Shapley–Shubik and Banzhaf indices. Freixas's later result for basic weighted games explicitly treats those indices and Johnston's. Their indices and voting domains differ from the two-index joint realization treated here. The degree transfer property itself is established combinatorics. The application here is the common realization for every ordering at n ≥ 6 and the complete finite exception table. A targeted literature search identified no earlier statement of this classification. [Freixas and Pons](https://doi.org/10.1007/s11238-008-9108-0) · [Freixas, Corollary 3.8](https://upcommons.upc.edu/server/api/core/bitstreams/1f5f3fe5-b3ce-4bcb-b61a-db89b3057bdd/content)

Run the companion checker with Python 3.9 or newer.

    python3 jakeybakeypants-check-hierarchies.py
