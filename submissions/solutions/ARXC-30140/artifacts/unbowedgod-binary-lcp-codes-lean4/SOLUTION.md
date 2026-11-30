# ARXC-30140 · Binary linear complementary pairs

**Submitted by:** `unbowedgod`

**Result.** This is a verified reconstruction of Theorems 3.4, 3.6, and 4.6 of Li, Shi, and Ling. The proof gives a transposition algorithm for the exact permutation criterion, resolves the padded permutation question, and derives the optimal-security gap criterion. The cited preprint already contains these results and the journal version appeared in 2025. [arXiv:2312.09482v1](https://arxiv.org/pdf/2312.09482v1), [journal version](https://doi.org/10.1109/TIT.2024.3443090)

## Statements

All vector spaces and matrix operations are over `GF(2)`. The Euclidean form is the coordinate dot product. Write `1` for the all-one word, `C^⊥` for the Euclidean dual, and `d(C)` for the least Hamming weight of a nonzero word of `C`. A linear complementary pair (LCP) `(C,D)` satisfies `C ⊕ D = GF(2)^n`. Its security parameter is `min(d(C), d(D^⊥))`.

- **Theorem 3.4.** For binary linear `[n,k]` codes `A,B` of positive length, a coordinate permutation `σ` with `A ⊕ σ(B)^⊥ = GF(2)^n` exists exactly when neither `A ∩ B^⊥` nor `B ∩ A^⊥` contains `1`.
- **Theorem 3.6, the open problem attributed to Carlet et al.** For any two binary linear `[n,k]` codes `A,B`, let `Â = {0} × A` and `B̂ = {0} × B`. There is a coordinate permutation `σ` of the `n+1` coordinates such that `Â ⊕ σ(B̂)^⊥ = GF(2)^(n+1)`. The same padded statement is also stated in the remarks following Theorem 2.4 of the 2017 Carlet et al. preprint. [Li et al., §3](https://arxiv.org/pdf/2312.09482v1#page=8), [Carlet et al., preprint p. 5](https://arxiv.org/pdf/1707.08789v1#page=5)
- **Theorem 4.6, the security characterization.** For `n > k ≥ 1`, write `d_L(n,k)` for the maximum minimum distance of a binary `[n,k]` code and `d_LCP(n,k)` for the maximum security of a binary `[n,k]` LCP. Then `d_LCP(n,k) = d_L(n,k) − 1` holds exactly when **every** optimal binary `[n,k]` code is even-like and contains `1`. Conjecture 4.5 of the preprint, attributed to Choi et al.'s Conjecture 10, instead uses the phrase “there exists a unique” optimal code with the property. Section “Uniqueness wording” below addresses the distinction. [Li et al., §4.1](https://arxiv.org/pdf/2312.09482v1#page=11), [Choi et al.](https://doi.org/10.1007/s12095-022-00612-4)

## Proof of the permutation criterion

For a current coordinate permutation of `B`, call the resulting code `E`. Define the left and right radicals of the pairing on `A × E` by `L = A ∩ E^⊥` and `R = E ∩ A^⊥`. If `G_A,G_E` are full-row-rank generators, the pairing matrix is `G_A G_E^T`. Its left and right nullities are both `k − rank(G_A G_E^T)`, so `dim L = dim R`. Also `dim E^⊥ = n−k`, since the ambient dot product is nondegenerate. Thus `L = {0}` implies `A ⊕ E^⊥ = GF(2)^n`.

Every coordinate permutation fixes `1` and transports the Euclidean dual. Hence either all-one obstruction in the statement persists under any permutation. If the obstruction lies in `R`, equal nullities force `L ≠ {0}` as well. This proves necessity.

Now assume neither obstruction occurs. If `L ≠ {0}`, choose nonzero `a ∈ L` and `b ∈ R`. Neither equals `1`, so both words are nonconstant. There are coordinates `i,j` where both differ. Indeed, choose `i,j` with `a_i ≠ a_j`. If `b_i = b_j`, choose `ℓ` with `b_ℓ ≠ b_i`. At least one of `a_i,a_j` differs from `a_ℓ`, giving the desired pair.

Let `τ` swap these coordinates. For all words `x,y`, expansion on the two affected coordinates gives

```text
<x, τy> = <x, y> + (x_i − x_j)(y_j − y_i).
```

If `x ∈ A ∩ τ(E)^⊥`, substitute `y = b`. The left side vanishes, as does `<x,b>`, so `x_i = x_j`. The same identity for all `y ∈ E` now gives `x ∈ L`. Conversely, each `x ∈ L` satisfying `x_i = x_j` is orthogonal to `τ(E)`. The new left radical is therefore exactly

```text
A ∩ τ(E)^⊥ = { x ∈ L : x_i = x_j }.
```

This is the kernel of a nonzero linear functional on `L`, since `a_i ≠ a_j`. Its dimension is exactly `dim L − 1`. The obstruction conditions persist, so repeating the step reaches dimension zero after exactly the initial nullity many swaps. Searching the coordinate pairs for any swap that increases the cross Gram rank implements the proof. The Lean argument chooses a permutation with minimum radical dimension and rules out positive dimension by the same strict decrease.

For the padded theorem, neither padded code can contain `1` because its new coordinate is always zero. Apply the criterion at length `n+1`. Padding and permutation both preserve Hamming weights, so the resulting LCP has security `min(d(A),d(B))` when `k>0`.

## Proof of the security characterization

First, `d_LCP(n,k) ≤ d_L(n,k)`, because the first code of any `[n,k]` LCP has dimension `k`. For the reverse bound within one, choose an optimal length-`n` code `C` of dimension `k`. Apply the padded theorem with `A=B=C`. Write `E = σ(Ĉ)`. Delete the new coordinate from both spaces in the pairing `Ĉ × E`, obtaining `C × E'`. For each `x ∈ C` and `y ∈ E`, the pairing `<(0,x),y>` equals `<x,y'>` because `(0,x)` vanishes in that coordinate. The original pairing has zero radicals. In particular, if `y'=0` then `y=0`, so puncturing `E` is injective and `dim E'=k`. The equality of pairings then gives `C ∩ (E')^⊥ = {0}`, hence `(C,(E')^⊥)` is an LCP. Deleting one coordinate lowers the weight of each word by at most one. Thus `d(E') ≥ d(C)−1` and `d_LCP(n,k) ≥ d_L(n,k)−1`.

The all-one word belongs to `C^⊥` precisely when every word of `C` has even weight. If some optimal code `C` does not have `1` in its hull `C ∩ C^⊥`, apply the permutation criterion with both inputs equal to `C`. The LCP `(C,σ(C)^⊥)` has security `d_L(n,k)`.

If every optimal code has `1` in its hull, suppose an LCP `(C,D)` attained security `d_L(n,k)`. Both `C` and `D^⊥` have dimension `k` and must be optimal. It follows that `1 ∈ C` and `1 ∈ (D^⊥)^⊥ = D`, contradicting direct-sum complementarity. The lower bound then forces the gap to equal one.

## Explicit padded witness

At length four, take generators `G_A = (1111,1100)` and `G_B = (1100,1010)`. These notations list generator rows. The all-one word is in `A`, and every word of `B` is even, so the unpadded obstruction holds. Append a zero at coordinate 5. Swap coordinates 1 and 5 of the second padded input and take its dual as `D`. Appending a zero instead of prepending one is a common coordinate relabeling.

| Code | Generator rows | Dimension | Minimum distance |
| --- | --- | ---: | ---: |
| `C=Â` | `11110, 11000` | 2 | 2 |
| `D` | `10000, 00010, 01101` | 3 | 1 |
| `D^⊥=σ(B̂)` | `01001, 00101` | 2 | 2 |

The cross Gram matrix for `C,D^⊥` has rows `11,10` and rank 2. The stacked generator of `C,D` has rank 5. The verifier also enumerates both word sets, checks trivial intersection and full direct sum, and obtains security 2.

## Uniqueness wording

For uniqueness of **coordinate-labeled subspaces**, the wording of Conjecture 4.5 is false at `(n,k)=(8,4)`. The following proof establishes the distinction without a classification assumption.

Consider the length-eight evaluation code of the affine linear functions on `GF(2)^3`, ordered lexicographically by input point. It has generators

```text
11111111
01010101
00110011
00001111
```

Its dimension is 4 and each nonconstant affine linear function is 1 at exactly four points. Thus its minimum distance is 4. Swapping positions 1 and 2 yields a different optimal code. In fact the second displayed row changes in exactly two coordinates. If its image remained in the original code, the sum of the two rows would have forbidden weight 2.

For any binary linear `[8,4]` code of distance at least 4, puncturing the last coordinate produces a `[7,4]` code of distance at least 3. A rank-three parity-check matrix of this code has no zero column and no equal columns, since these would yield a word of weight 1 or 2. Its seven columns are therefore exactly the nonzero vectors of `GF(2)^3`. In particular, their sum is zero, so the punctured code contains the all-one word.

The weight-three words span the punctured code. Given any nonzero word in the kernel, choose two distinct positions in its support. The sum of the corresponding nonzero, distinct columns equals a third column, and the three positions define a weight-three kernel word. Adding this word strictly decreases the support size because it removes the two selected positions and adds at most one. Induction proves the spanning assertion.

The omitted coordinate is a linear functional of the punctured word because puncturing is injective. It must be 1 on every weight-three word to retain distance at least 4. The parity functional has the same values on these spanning words, so the omitted coordinate equals parity. This proves that every length-eight code of dimension 4 and distance at least 4 is even-like, contains `1`, and has a word of weight 4. Therefore `d_L(8,4)=4` and the theorem gives `d_LCP(8,4)=3`. For a concrete security-3 LCP, use the affine evaluation code above for `C` and take `D` with generator rows `10000000, 01111000, 01010110, 00110101`. The verifier checks the complementary dimensions and full direct sum and computes `d(C)=4` and `d(D^⊥)=3`.

The verifier counts 30 labeled optimal codes. All 30 belong to one coordinate-permutation orbit. The example only refutes literal labeled uniqueness. Theorem 4.6 establishes the universal hull condition and leaves the number of equivalence classes unspecified.

## Reproduction

Run from the shared workspace root. The temporary Lean audit copy is confined to the problem work directory. The catalog brief used Python 3.12 because the host's default Python 3.9 could not import the repository's `submission_lib.py`.

```sh
PYTHONDONTWRITEBYTECODE=1 python3.12 unsolved-science/tools/unsolved.py brief ARXC-30140
python3 work/ARXC-30140/verify.py
TMPDIR="$PWD/work/ARXC-30140" PYTHONDONTWRITEBYTECODE=1 \
  python3 "$PWD/unsolved-science/tools/lean_check.py" "$PWD/work/ARXC-30140/Solution.lean"
```

The Python verifier uses only the standard library. It enumerates all equal-dimension pairs through length four using the unique reduced-row-echelon generator of each subspace. It uses both exact Gaussian elimination and direct codeword and dual enumeration to check the rank, intersection, dimensions, distance, and security claims. The finite search supplements the proof for arbitrary lengths.

```text
Padded [5,2] witness (1-based input coordinate at each output):
  permutation=(5, 2, 3, 4, 1), swaps=1
  G_C=('11110', '11000'), G_D=('10000', '00010', '01101'), G_Dperp=('01001', '00101')
  rank(G_C G_Dperp^T)=2, rank([G_C; G_D])=5, C intersection D={0}
  d(C), d(D), d(Dperp)=(2, 1, 2), security=2, punctured security=1
[2,1]: d_L=2, d_LCP=1, all optimal hulls contain 1=True
[3,1]: d_L=3, d_LCP=3, all optimal hulls contain 1=False
[3,2]: d_L=2, d_LCP=2, all optimal hulls contain 1=False
[4,1]: d_L=4, d_LCP=3, all optimal hulls contain 1=True
[4,2]: d_L=2, d_LCP=2, all optimal hulls contain 1=False
[4,3]: d_L=2, d_LCP=1, all optimal hulls contain 1=True
Exhaustive small-length verification: 1791 ordered equal-dimension pairs (0 <= n <= 4)
[8,4]: 200787 labeled codes, d_L=4, 30 labeled optima in one permutation orbit, d_LCP=3
PASS
```

`Solution.lean` proves `permutation_lcp_iff`, `padded_permutation_lcp`, and `optimal_security_gap_iff`, including the distance loss bound for puncturing. Its coordinate index type is any finite type, and adjoining `none` to `Option ι` adds exactly one coordinate. The formal code defines the optimal distances as maxima of attainable integer thresholds and proves attainment.

```text
[PASS] ./Solution.lean
   - axiom audit passed on 94 declarations: only propext, Classical.choice, Quot.sound

1/1 Lean file(s) passed.
```
