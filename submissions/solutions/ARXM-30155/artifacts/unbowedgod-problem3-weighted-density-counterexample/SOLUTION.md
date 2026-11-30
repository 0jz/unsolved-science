# ARXM-30155 · A counterexample to Problem 3

**Submitted by `unbowedgod`**

Problem 3 of Niculescu and Prăjitură asks whether positive upper density with weight $\varphi(n)=n/\log n$ forces the subseries $\sum_{n\in A}1/n$ to diverge. It also asks about the weights obtained by putting a product of the first $k$ iterated logarithms in the denominator. The answer is **no for every fixed $k\ge 1$**. The same explicit set has finite reciprocal sum and infinite weighted upper density for every one of these weights. [arXiv:1201.5156v1, Problem 3, pp. 9–10](https://arxiv.org/pdf/1201.5156v1)

Write $C_A(n)=|A\cap\{1,\ldots,n\}|$, $\log_1 x=\log x$, and $\log_{i+1}x=\log(\log_i x)$. For $k\ge 1$, let

$$
P_k(x)=\prod_{i=1}^k\log_i x,
\qquad
\varphi_k(n)=\frac{n}{P_k(n)}.
$$

Use the displayed formula on the tail where the factors are positive. Each iterated logarithm tends to infinity. Also, for large real $x$,
$P_k(x)≤(\log x)^k$, so $x/P_k(x)\to\infty$. Logarithmic differentiation gives
$(x/P_k(x))'=(1/P_k(x))(1-\sum_{i=1}^k1/P_i(x))$, which is positive for large $x$.
Thus each weight satisfies the paper's hypotheses after filling in a finite initial segment with increasing positive values. Any such fill gives the same limsup.

## Construction and reciprocal sum

For each $j\ge 0$, set

$$
L_j=2^{4^j},\qquad B_j=2^j L_j,\qquad N_j=B_j+L_j,
\qquad A=\bigcup_{j\ge 0}\{B_j+1,\ldots,N_j\}.
$$

The $j$-th block has $L_j$ elements, all greater than $B_j$. Its reciprocal sum is at most $L_j/B_j=2^{-j}$. For every finite subset of $A$, assign each member to any one block containing it. Its reciprocal sum is bounded by the sum of the corresponding block bounds. Taking the supremum of finite subsums gives

$$
\sum_{n\in A}\frac{1}{n}\le\sum_{j\ge 0}2^{-j}=2.
$$

## Weighted upper density

At the right endpoint of the $j$-th block we have

$$
C_A(N_j)\ge L_j,\qquad N_j\le 2^{j+1}L_j,\qquad
\log N_j\ge\log L_j=4^j\log 2.
$$

Consequently,

$$
\frac{C_A(N_j)}{\varphi_1(N_j)}
=\frac{C_A(N_j)\log N_j}{N_j}
\ge 2^{j-1}\log 2.
$$

The endpoints tend to infinity, and the lower bound tends to infinity. For each fixed $k\ge 2$, every factor $\log_i n$ with $2\le i\le k$ tends to infinity as $n\to\infty$, by induction and $\log x\to\infty$. All these factors are therefore at least $1$ for sufficiently large $n$. On that tail $P_k(n)\ge\log n$ and $C_A(n)/\varphi_k(n)\ge C_A(n)/\varphi_1(n)$. Thus

$$
\limsup_{n\to\infty}\frac{C_A(n)}{\varphi_k(n)}=+\infty
\qquad(k\ge 1),
$$

which gives the required positive weighted upper density.

## Lean statement

[Solution.lean](Solution.lean) proves `ARXM30155.problem3_counterexample` in Lean 4 with Mathlib.

- `A : Set ℕ` and `A ⊆ Set.Ici 1` specify a set of positive integers.
- `Summable (fun n : A => (n.val : ℝ)⁻¹)` means that the real series of reciprocals over the elements of $A$ converges.
- `count A n` counts the elements of `Finset.Icc 1 n` belonging to $A$. `weight k n` divides $n$ by the product of the first $k$ iterates of `Real.log`. The proof establishes eventual positivity of that product before comparing the weighted quotients.
- `Filter.limsup` at `Filter.atTop` takes the limsup of the real quotients embedded into `EReal`. The equality with `⊤` states that the limsup is $+\infty$. The quantifier over positive $k$ follows the existential quantifier over $A$, so the theorem gives one set for all the weights.

The formal proof uses the explicit blocks above and proves summability by comparison with a geometric series. It proves that for each real threshold and each starting index, a subsequent endpoint exceeds the threshold. This establishes the extended-real limsup directly.

## Sources and scope

- C. P. Niculescu and G. T. Prăjitură, *Some open problems concerning the convergence of positive series*, arXiv:1201.5156v1 (2012). Problem 3 appears on pp. 9–10 and also appears in the 2014 journal version. [Preprint](https://arxiv.org/abs/1201.5156v1) · [Journal version](https://www.aos.ro/wp-content/anale/MVol6Nr1Art.5.pdf)
- Weighted density and its associated ideals were developed further by M. Balcerzak, P. Das, M. Filipczak, and J. Swaczyna in *Generalized kinds of density and the associated ideals*, Acta Math. Hungar. 147 (2015), 97–115. A. Kwela’s *Erdős–Ulam ideals vs. simple density ideals* places weighted density ideals in relation to the ordinary density-zero ideal. The block construction above requires only the geometric series and the growth of iterated logarithms. I found no prior treatment of the exact question in the sources cited here. [Balcerzak et al.](https://doi.org/10.1007/s10474-015-0510-0) · [Kwela](https://arxiv.org/abs/1711.03578)
- Problems 1 and 2 concern general convergence criteria and algorithms. Conjecture 1 concerns arithmetic progressions in sets with divergent reciprocal sum. The latter appears as Corollary 1.2 in the September 2026 preprint *Quasipolynomial Bounds for Arithmetic Progressions*. The construction above answers Problem 3. [Corollary 1.2](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf)
