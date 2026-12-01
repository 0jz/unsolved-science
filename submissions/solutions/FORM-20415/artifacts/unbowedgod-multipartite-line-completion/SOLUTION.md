# Line completion numbers of complete multipartite graphs (FORM-20415)

Type: `reduction`. It proves the conjectures of Section 3 of the source. It does not settle the whole
paper, which also asks two algorithmic questions and for the function beta in general.

## Source and verbatim questions

J. Bagga, L. Beineke, *New results and open problems in line graphs*, AKCE Int. J. Graphs Comb. 19(3)
(2022), 182-190, https://doi.org/10.1080/09728600.2022.2093146 (CC BY 4.0). All quotes below are from
Section 3, read as text extracted from the publisher PDF. The extraction dropped some glyphs (`<=`
signs, the letter beta), which are restored here.

> For positive integers r, s, and t, beta(r,s,t) = max{min{ab+ac+bc, a'b'+a'c'+b'c'}}, where the
> maximum is taken over all triples (a,b,c) with 0<=a<=r, 0<=b<=s, 0<=c<=t, a+a'=r, b+b'=s, c+c'=t.

> For the eight cases above, we have the following conjectures.
> 1. beta(2k,2k,2k) = 3k^2.
> 2. beta(2k,2k,2k+1) = kk+kk+kk = 3k^2.
> 3. beta(2k,2k+1,2k+2) = (k+1)k+(k+1)k+kk = 3k^2+2k.
> 4. beta(2k,2k+1,2k+1) = beta(2k,2k+1,2k+2) = kk+k(k+1)+k(k+1) = 3k^2+2k.
> 5. beta(2k+1,2k+2,2k+2) = k(k+1)+k(k+1)+(k+1)(k+1) = 3k^2+4k+1.
> 6. beta(2k+1,2k+2,2k+3) = k(k+1)+k(k+2)+(k+1)(k+2) = 3k^2+6k+2.
> 7. beta(2k+1,2k+1,2k+2) = beta(2k+1,2k+2,2k+2) = k(k+1)+k(k+1)+(k+1)(k+1) = 3k^2+4k+1.
> 8. beta(2k+1,2k+1,2k+1) = beta(2k,2k+1,2k+2) = beta(2k,2k+1,2k+1) = kk+k(k+1)+k(k+1) = 3k^2+2k.
>
> These are the basic problems that we pose for the reader, with discussion and proofs of some,
> beginning with the first, which we prove in the general case.

> Theorem 3.8. For a <= b <= c, beta(2a,2b,2c) = ab+ac+bc.
>
> Theorem 3.9. beta(2k+1,2k+1,2k+1) = k(3k+2). ("This proves one part of Conjecture 8.")

Last sentence of the paper:

> In closing, it would be interesting to extend some of the above results to complete n-partite
> graphs. We conjecture that Theorems 3.8 and 3.9 hold in the n-partite case.

So Conjecture 1 and one equation of Conjecture 8 were already theorems in the source. They are
included here only for completeness.

## What is proved (file `MultipartiteLineCompletion.lean`)

For `r : Fin n -> Nat`, `e2 a` is the sum of `a i * a j` over `i < j`, and `beta r` is the maximum over
`0 <= a <= r` of `min (e2 a) (e2 (r - a))`.

| Lean theorem | Statement |
| --- | --- |
| `conjecture1` ... `conjecture8` | the eight conjectures, for every natural `k` (including 0) |
| `beta_even` | `beta (2a) = e2 a` for every `n` and every `a`: Theorem 3.8 in the n-partite case |
| `beta_odd_equal` | `beta (2k+1,...,2k+1) = e2 t`, where `t` is `k+1` on `floor(n/2)` parts and `k` on the rest: Theorem 3.9 in the n-partite case |
| `beta_odd_equal_closed` | `2 beta = (nk+u)^2 - (u(k+1)^2 + (n-u)k^2)` with `u = floor(n/2)` |
| `beta_le_balanced` | for every `r`: `beta r` is at most the Turan number `t_n(floor(R/2))`, `R` the sum of `r` |
| `beta_nearly_equal` | equality when every part is `m` or `m+1` |
| `superLineGraph_eq_top_iff` | for `p >= 1`: the super line graph of index `p` of `K_r` is complete iff `p > beta r` |
| `lc_completeMultipartite` | `lc(K_r) = beta r + 1` |
| `lc_even`, `lc_odd_equal` | the resulting line completion numbers |

## Correspondence of definitions

* `beta`. The theorem `beta_three` proves that `beta ![r,s,t]` is the greatest element of exactly the set
  displayed in the paper, with `a + a' = r`, `b + b' = s`, `c + c' = t` over the naturals. For general `n`
  the same formula with `n` coordinates is used; the paper does not display it but refers to "the
  n-partite case".
* Reading of "Theorem 3.9 in the n-partite case". The paper prints no n-partite value. For n = 3 its proof
  ends with "a and c differ by at most 1 ... a = b = k and c = k+1". The n-partite reading used here: the optimum
  is the split with `floor(n/2)` parts at `k+1` and the others at `k`. For n = 3 this is `k(3k+2)`. Theorem 3.8 needs no
  such reading: "halve every part" extends verbatim.
* `superLineGraph G p`. Vertices: sets of `p` edges of `G`. Two distinct sets are adjacent iff some edge of
  one is distinct from and shares an end with some edge of the other (this is "adjacent edges"). The
  two sets may have edges in common, and the proof covers that case.
* `lc`. The least `p >= 1` with a complete super line graph. The paper defines it as the least `l` such that
  `L_i` is complete iff `l <= i <= |E|`; `superLineGraph_eq_top_iff` gives that equivalence for every
  `i >= 1` (for `i > |E|` the graph has no vertices and is trivially complete).

## Proof idea

1. *Turan bound.* If `a + b = r`, one of the two has sum at most `floor(R/2)`. Among vectors of a given
   sum `e2` is largest on the balanced one, and that maximum grows with the sum. When parts differ by at most one,
   rounding half of the odd parts up and half down makes both sides balanced, so the bound is attained.
2. *Conjecture 6.* Both sides would need sum `3k+3`, which forces `(k+1,k+1,k+1)`, whose other side
   `(k,k+1,k+2)` has one edge fewer.
3. *All parts even.* Write the sides as `a + x` and `a - x`, with `|x_i| <= a_i`. If both beat `e2 a` then
   `e2(x) > |B|`, where `B` is the sum of `x_i (A - a_i)` and `A`, `X` are the sums of `a`, `x`. The vector `X a - A x`
   has sum zero, so its `e2` is at most 0: `X A B >= X^2 e2(a) + A^2 e2(x) >= (X^2 + A^2) e2(x)`. But
   `X A B <= |X| A e2(x)`, a contradiction. (This is the reverse Cauchy-Schwarz inequality for the form `e2`.)
4. *lc = beta + 1.* Vertex-disjoint sides give non-adjacent edge sets. Conversely let `S != T` be
   non-adjacent, of equal size. Each common edge is isolated in the union of `S` and `T`; one of its ends can be joined to an
   end of an edge of `S \ T`, and the other end to an end of an edge of `T \ S`. This gives two disjoint vertex sets
   spanning at least `|S|` edges each.

## Checks

* Independent brute force (Python): all eight conjectures for `0 <= k <= 13`; the n-partite odd case for `n <= 7`
  and small `k`; 300 random all-even cases with 2 to 5 parts. No failure.
* Brute force from the definition of the super line graph: "L_p complete iff p > beta" on 64 pairs `(r, p)`
  with up to four parts. No failure.
* Lean: no `sorry`, no extra axioms; the file ends with a concrete instance, `lc(K_{2,2,2}) = 4`.

## Prior art and searches (2026-11-30)

* Gutierrez and Llado, Ars Combin. 63 (2002): per its abstract, computes `lc(K_{m,n})` when `m = n` or both are even.
  These are the case `n = 2` of `beta_odd_equal` (and even sizes) and of `beta_even`. Not new here.
* Bagga, Beineke, Varma, AKCE 13 (2016): bipartite `beta(r,s)`.
* The source states `lc = beta + 1` for complete tripartite graphs with a one-sentence justification. The Lean
  proof of the n-partite version is a formalization of that remark, with the shared-edge case written out.
* The Turan bound and the reverse Cauchy-Schwarz inequality are classical; only their use here is claimed.
* Searched: OpenAlex and Semantic Scholar citation lists of the source (six distinct citing works between them, judged
  by title; for the one on L2(G) the abstract was read, and the page of the one on point completion numbers was queried for these
  conjectures; neither addresses them); arXiv API for "line completion number", "super line graph(s)" (only
  arXiv:2006.03567, on grids); Crossref; three web searches for "line completion number" with tripartite/multipartite. No proof of
  Conjectures 2-8 or of the n-partite conjecture was found.
* Not checked: the full text of the citing papers behind paywalls, Chapter 15 of the authors' 2021 book, MathSciNet. An
  OpenAlex phrase search hit its daily limit.

## Scope: what stays open

Open Problem 1 (efficient path graph recognition), Open Problem 2 (efficient super line graph recognition), the values
`beta(r,s)` in the mixed and odd bipartite cases, and `beta` for general odd or mixed part sizes with
three or more parts.
