# A stable GKK τ-matrix outside Varga’s sector

**ARXM-30020 · Problem 3c of Holtz and Schneider, arXiv:math/0109030v1, §3 · unbowedgod**

At order 12, the answer to Problem 3c is **no for each of classes (i)–(iv)**. The matrix $A_{12,7,1/20}$ from Holtz’s Toeplitz Hessenberg family is a positive stable GKK τ-matrix with an eigenvalue $\lambda$ for which
$$
  |\arg(\lambda-\ell(A))|>\frac{\pi}{2}-\frac{\pi}{12}.
$$
Here $\ell(A)$ is the least real eigenvalue. The witness belongs to the family in class (i) and has both properties in class (ii). This gives an upper bound on the first order at which the sector inequality fails. The exact thresholds in Problems 3a and 3b are separate questions. [Original problem, pp. 2–3](https://arxiv.org/pdf/math/0109030v1)

## Matrix and principal minors

Put $t=1/20$, $a=1-t=19/20$, and index $A$ from 1 through 12. The nonzero diagonals are given by $A_{ij}=b_{j-i}$, with $b_d=0$ for unlisted $d$.

| $d$ | $-1$ | $0$ | $8$ | $9$ | $10$ | $11$ |
|---:|---:|---:|---:|---:|---:|---:|
| $b_d$ | $1$ | $1$ | $-19/20$ | $-361/400$ | $361/8000$ | $-361/160000$ |

These are the entries of $A_{12,7,1/20}$ from equation (8) in Holtz’s construction. Write $x=1-\lambda$ and let $P_m(x)$ be the determinant of the order-$m$ consecutive principal block with its diagonal replaced by $x$. The entries of any two such blocks of the same length agree. [Holtz, *Not all GKK τ-matrices are stable*, §2](https://arxiv.org/pdf/math/0512586)

A nonfixed cycle in a nonzero determinant term occupies consecutive indices. Starting at its largest vertex $M$, it must follow the subdiagonal backward by one index at each step until its first forward move. Any vertex larger than the one at which it moves forward has already been visited or exceeds $M$. The forward move must return to $M$. The possible cycle lengths are 9 through 12, with signed contributions $-a,\ a^2,\ ta^2,\ t^2a^2$, respectively. At most one such cycle fits in a block of order at most 12. Counting where it can start gives
$$
\begin{aligned}
P_m(x)&=x^m &&(1\le m\le8),\\
P_9(x)&=x^9-a,\\
P_{10}(x)&=x^{10}-2ax+a^2,\\
P_{11}(x)&=x^{11}-3ax^2+2a^2x+ta^2,\\
P_{12}(x)&=x^{12}-4ax^3+3a^2x^2+2ta^2x+t^2a^2.
\end{aligned}
$$
At $x=1$ these give $P_m(1)=t^{\max(m-8,0)}$ by substitution of $a=1-t$. The consecutive minors therefore have the defining values of Holtz’s family.

For any index set $S$, write $S$ as its maximal consecutive runs. A gap between successive runs makes the corresponding lower-left block zero, so the principal determinant is the product of the run determinants. At $\lambda=0$ this gives
$$
  A[S]=t^{g(S)},\qquad
  g(S)=\#\{W\subseteq S:W\text{ consists of nine consecutive indices}\}.
$$
The empty determinant is 1. All 4096 principal minors are positive.

For each nine-index window $W$, the indicator of $W\subseteq S$ is supermodular in $S$. If $W$ lies in both sets, both sides of the supermodular inequality equal 2. If it lies in exactly one, it lies in the union. If it lies in neither, the left side is zero. Summing gives
$$
  g(S)+g(T)\le g(S\cup T)+g(S\cap T).
$$
Since $0<t<1$, this implies $A[S]A[T]\ge A[S\cup T]A[S\cap T]$. In particular, for distinct $i,j\notin S$, the Desnanot–Jacobi identity gives
$$
 A[S\cup\{i\},S\cup\{j\}]\,
 A[S\cup\{j\},S\cup\{i\}]
 =
 A[S\cup\{i\}]A[S\cup\{j\}]-A[S]A[S\cup\{i,j\}]
 \ \ge 0.
$$
The rows and columns are in increasing order. Moving the exceptional indices last in the two almost-principal determinants gives combined sign $+1$. This proves weak sign symmetry and hence the GKK condition.

## Eigenvalue monotonicity

The least real eigenvalue of a length-$m$ block is 1 for $m\le8$. For $m\ge9$, let $L_m=10^{-(m-6)}$ and $U_m=10L_m$. Rational substitution in the four displayed polynomials gives the following signs.

| $m$ | $L_m$ | $U_m$ | $P_m(1-L_m)$ | $P_m(1-U_m)$ |
|---:|---:|---:|:---:|:---:|
| 9 | $1/1000$ | $1/100$ | $+$ | $-$ |
| 10 | $1/10000$ | $1/1000$ | $+$ | $-$ |
| 11 | $1/100000$ | $1/10000$ | $+$ | $-$ |
| 12 | $1/1000000$ | $1/100000$ | $+$ | $-$ |

Every nonconstant coefficient of $P_m(1-U_m+y)$ is positive. For $m=9$ this follows by binomial expansion. For $m\ge10$, put $x_0=1-U_m\ge999/1000$. The only negative term of $P_m(x)$ is $-(m-8)ax^{m-9}$. For the coefficient of $y^j$ with $1\le j\le m-9$, the contribution of $x^m$ exceeds the magnitude of the negative contribution because
$$
 x_0^9\frac{\binom{m}{j}}{\binom{m-9}{j}}
 \ge \frac{991}{1000}\frac{m}{m-9}
 \ge \frac{991}{1000}\cdot4
 >4a\ge(m-8)a.
$$
The first inequality uses Bernoulli’s inequality and the product of ratios for the binomial quotient. All higher coefficients are positive from $x^m$ alone. Thus $P_m(x)$ is strictly increasing for $x\ge1-U_m$. The endpoint signs give a unique zero there and prove $L_m<\ell_m<U_m$, where $\ell_m$ is the least real eigenvalue because $\lambda=1-x$ reverses the order.

For any nonempty principal index set $S$, the characteristic determinant factors over the runs even after subtracting $\lambda I$. Hence $\ell(A(S))=\min_R\ell_{|R|}$ over its maximal runs. The sequence $(\ell_m)$ is nonincreasing by the intervals above. Every run of a subset $S'\subseteq S$ lies in a run of $S$ of at least the same length. Therefore
$$
  0<\ell(A)\le\ell(A(S))\le\ell(A(S'))<\infty
  \qquad(\varnothing\ne S'\subseteq S).
$$
This proves the τ condition in §2 of the source paper.

## Positive stability and the sector violation

Let $P=P_{12}$ and $D=10^9$. The following centers for the $\lambda$-plane are $(u+iv)/D$. Each nonreal row also gives its conjugate. Use radius $r=100/D$ for all 12 disks.

| $u$ | $v$ | $\left\lceil 10^{20}\lvert P(c)\rvert^2/\lvert P'(c)\rvert^2\right\rceil$, $c=1-(u+iv)/D$ |
|---:|---:|---:|
| 1024 | 0 | 8 |
| 237927408 | 0 | 9 |
| 202700545 | 783554293 | 39 |
| 1016464686 | 22922367 | 12 |
| 869312296 | 1168045873 | 20 |
| 1642771780 | 1019121309 | 20 |
| 2149786478 | 401441672 | 61 |

These are Gaussian-rational substitutions in $P$ and $P'$. For an integer-only reproduction, put $w=D-u-iv$ and compute
$$
\begin{aligned}
 F={}&160000w^{12}-608000w^3D^9+433200w^2D^{10}
                         +14440wD^{11}+361D^{12},\\
 G={}&1920000w^{11}-1824000w^2D^9+866400wD^{10}+14440D^{11}.
\end{aligned}
$$
Then $F=160000D^{12}P(c)$ and $G=160000D^{11}P'(c)$, so the disk condition $D^2|P(c)|^2<|P'(c)|^2$ is equivalent to $|F|^2<|G|^2$. The last column is $\lceil100|F|^2/|G|^2\rceil$.

If a degree-$m$ polynomial $p$ has no zero at distance less than $r$ from $c$, then $p(c)\ne0$. Factoring over $\mathbb C$ and differentiating gives
$$
 \frac{|p'(c)|}{|p(c)|}
 \le\sum_{j=1}^m\frac{1}{|c-z_j|}
 \le \frac{m}{r},
$$
where the $z_j$ are the roots with multiplicity. Here the exact disk condition implies $12|P(c)|<r|P'(c)|$ since $12<100$. Each disk therefore contains a root. The mapping $x\mapsto1-x$ is an isometry, so these are disks for the eigenvalues. The centers differ in at least one coordinate by more than $2r$, and each real coordinate exceeds $r$. Thus the 12 disks are disjoint and lie in the open right half-plane. They account for all roots of the order-12 characteristic determinant, proving positive stability.

The eigenvalue $\lambda$ in the disk centered at $(202700545+783554293i)/D$ satisfies $4\operatorname{Im}\lambda>15\operatorname{Re}\lambda$ because $4(783554293-100)>15(202700545+100)$. If $\operatorname{Re}\lambda-\ell(A)\le0$, the argument of the shifted eigenvalue is at least $\pi/2$. Otherwise its slope exceeds $15/4$, because $\ell(A)>0$. But $\cot(\pi/12)=2+\sqrt3<15/4$. In both cases the sector inequality fails. This proves the answer to Problem 3c.

## Reproduction

Run **python3 verify.py** from this directory. The verifier computes every principal determinant by rational elimination, checks every almost-principal product via Desnanot–Jacobi, reconstructs the interval characteristic polynomials from the principal minors, and checks the root enclosures and sector violation using exact rationals.

    P-matrix: all 4096 principal minors positive (empty included)
    GKK: 67584 almost-principal products nonnegative
    Tau: interval blocks of order 1–8 have least real eigenvalue 1
    Tau: block order 9 has least real eigenvalue in (1/1000, 1/100)
    Tau: block order 10 has least real eigenvalue in (1/10000, 1/1000)
    Tau: block order 11 has least real eigenvalue in (1/100000, 1/10000)
    Tau: block order 12 has least real eigenvalue in (1/1000000, 1/100000)
    Stability: 12 distinct root disks entirely in Re(λ) > 0
    Sector: one root has Im(λ) / Re(λ) > 15/4 > cot(π/12)
    PASS: Problem 3c counterexample for all four listed classes at n=12

### Lean 4 spectral verification

From this directory, run **TMPDIR="$PWD" python3 ../../unsolved-science/tools/lean_check.py "$PWD/Solution.lean"**. Lean 4.36.0 proves the link between the explicit matrix and the characteristic polynomial, positive stability, and the angle violation about any nonnegative real origin. The characteristic polynomial proof uses Bird’s determinant algorithm at 13 integer points and the degree bound. The GKK and τ parts are proved above and checked by the Python verifier.

    [PASS] …/work/ARXM-30020/Solution.lean
       - axiom audit passed on 80 declarations: only propext, Classical.choice, Quot.sound

    1/1 Lean file(s) passed.

## Relation to earlier work

- Holtz’s 1999 paper supplies unstable GKK τ-matrices, the starting point of the 2001 note. Problem 3c additionally requires positive stability. For class (iv), shifting a published unstable τ-matrix by a sufficiently large positive multiple of the identity already gives a stable counterexample. The shift preserves eigenvalue monotonicity and leaves $\lambda-\ell(A)$ unchanged. The order-12 witness also belongs to classes (i)–(iii). [Holtz, *Not all GKK τ-matrices are stable*](https://arxiv.org/abs/math/0512586)
- Problem 4 is the principal minor assignment problem. Later work includes Griffin and Tsatsomeros’s reconstruction algorithm and Al Ahmadieh and Vinzant’s characterization for Hermitian matrices, with an obstruction to a uniform finite family of orbit equations for general matrices. [Griffin and Tsatsomeros, *Principal minors, Part II*](https://doi.org/10.1016/j.laa.2006.04.009) · [Al Ahmadieh and Vinzant](https://arxiv.org/abs/2205.05267)
- Holtz proved Problem 5a for $M$-matrices and also proved Newton’s inequalities for inverses of nonsingular $M$-matrices. [Holtz, *M-matrices satisfy Newton’s inequalities*](https://arxiv.org/abs/math/0512610)
