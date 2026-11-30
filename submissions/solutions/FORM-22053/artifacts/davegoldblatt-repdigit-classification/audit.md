# What the repdigit theorem already determines

The named paper proves Conjecture 1 as its Theorem 1. With k ≥ 2, take the initial value F₁ = 1, the k−1 preceding values zero, and Fₙ equal to the sum of its k predecessors for n ≥ 2. For digits 1 ≤ a ≤ 9 and lengths ℓ ≥ 2 the entire solution set of Fₙ = a(10^ℓ−1)/9 is (n,k,a,ℓ) = (10,2,5,2) and (8,3,4,2). The two terms are 55 and 44. This is an existing published classification. [Bravo and Luca, 2013, pp. 623–624, Theorem 1](https://doi.org/10.5486/pmd.2013.5390)

The conditions matter for a checker. Length one would admit F₁ = 1 for every order; including a zero leading digit would turn zero initial terms into arbitrary-length strings. The paper uses decimal notation and indexes the first positive term at 1.

The independent program checks all orders k ≥ 2 through index n = 600. For k = 2,…,599 it evaluates the exact recurrence, comparing integers against a table of decimal repdigits. For every remaining k the terms at indices 2 through 600 equal 2^(n−2): their recurrence still sums all earlier positive terms. This follows by doubling the sum after the second term and covers infinitely many orders without sampling. The program verifies these powers against the same table. This finite-index check corroborates the indices and conventions. The published theorem supplies completeness for larger indices.

Run `python check.py` with Python 3.10 or later.
