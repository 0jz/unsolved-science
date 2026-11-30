# Exact derivation lengths for oriented adjacent swaps

**ARXC-30100, arXiv:2608.19397v2, §5.14, Open Problem 43**

Open Problem 43 asks for tight derivation-length bounds for subclasses of finite
multi-rule length-preserving string-rewriting systems. The subclass here
consists of oriented adjacent swaps. The bound applies to every system in this
subclass, including cyclic rule sets, and gives the exact maximum for every
input length. Section 5.14 credits Bertrand with the earlier one-rule result.
[Source problem](https://arxiv.org/pdf/2608.19397v2) · [Bertrand's proof](https://www.sciencedirect.com/science/article/pii/0304397594900663)

## Statement

Let the alphabet be finite and nonempty, and let $R$ be an asymmetric
relation on its letters. The system has a rule $ab\to ba$ for each $R(a,b)$.
A step uses one such rule in any left and right contexts. Let $r$ be the
largest length of a list of letters $a_1,\ldots,a_r$ such that $R(a_i,a_j)$
for every $i<j$. Asymmetry forces the letters of such a list to be distinct.

For every $n\ge 0$, the maximum number of steps in a derivation from an
$n$-letter word is the Turán number $t_r(n)$, the edge count of the complete
$r$-partite graph with parts as equal in size as possible. Writing
$s = n\bmod r$, this count is

```text
t_r(n) = (n² − s²)(r − 1)/(2r) + s(s − 1)/2.
```

The quadratic term is $(r-1)n^2/(2r)$ for fixed $r$. In particular, the
three-rule system $01\to10$, $12\to21$, $20\to02$ has $r=2$, so its
exact maximum is $\lfloor n^2/4\rfloor$.
[Mathlib's Turán theorem and edge-count formula](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Extremal/Turan.html)

## Proof

Let $I(w)$ count pairs of positions $i<j$ in the word $w$ for which
$R(w_i,w_j)$. An adjacent swap changes the relative order of only the two
occurrences swapped. That pair contributes one before the swap and zero
after it by asymmetry. Thus every step decreases $I$ by exactly one.

On the positions of the initial word, put an undirected edge for every pair
counted by $I$. Reading any clique in position order gives a list of letters
pairwise related forward by $R$, so the graph is $K_{r+1}$-free. Turán's
theorem bounds $I$ by $t_r(n)$. Since $I$ is nonnegative, this bounds
every derivation.

For equality, use a list $a_1,\ldots,a_r$ of maximum length and take a word
with consecutive blocks of these letters in that order. Distribute the
$n$ positions among the $r$ blocks as evenly as possible. Every pair in
different blocks contributes to $I$, giving $I=t_r(n)$. Within this
subalphabet, a pair can swap exactly when its left index is strictly smaller
than its right index. Keep swapping such adjacent pairs. The decreasing
potential guarantees termination, and a word with no such adjacent pair
has nonincreasing indices throughout, hence potential zero. This produces
a derivation of exactly $t_r(n)$ steps.

## Lean verification

`OrientedSwaps.sharp_bound` proves the upper bound and exhibits an attaining
derivation for each $n$. `OrientedSwaps.exists_maximal_pattern` proves that a
rank satisfying the theorem's hypotheses exists for every finite nonempty
alphabet. `OrientedSwaps.cycle_sharp_bound` verifies the cyclic three-rule
example, including its exact integer-rounded bound.

From the repository root, with the proof in its submission path:

```sh
python3 tools/lean_check.py --require-compile \
  submissions/solutions/ARXC-30100/artifacts/oriented-adjacent-swaps/Solution.lean
```
