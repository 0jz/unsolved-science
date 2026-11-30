# ARXM-30139 · Two-column immanants under p-projections

## Statement and attribution

For every characteristic-zero field $F$, the family
$(\operatorname{Imm}_{(2^N)})_{N\ge 1}$ belongs to VNP over $F$ and is
VNP-hard under polynomially bounded projections over $F$. Here
$(2^N)$ has $N$ rows of length two and its immanant is on $2N\times 2N$
matrices. A projection substitutes a scalar or a single source variable for
each target variable. More precisely, for every $n\ge1$ there is
$N=O(n^2)$ and such a substitution taking the $2N\times2N$ generic
immanant to the $n\times n$ generic permanent.

This is Bürgisser's question as stated in Problem 1.1 of
[Dong, Wu and Gao, arXiv:2608.24045v1](https://arxiv.org/html/2608.24045v1#S1).
The answer and construction are theirs (Theorem 1.3 and Lemmas 2.5–2.8
and 3.1). Below is a proof specialized to the even intermediate matrix
sizes used by the reduction, with an exact companion verifier.
[Bürgisser's original paper](https://doi.org/10.1137/S0097539798367880)
and [Valiant's permanent completeness theorem](https://doi.org/10.1145/800135.804419)
provide the historical and complexity-theoretic references.

## Character and VNP membership

For an $s\times s$ matrix $X$, put
$$
\Phi_X(z)=\sum_{T\subseteq[s]}\det X[T,T]\det X[T^c,T^c]z^{|T|}.
$$
For a permutation $\pi$ of $[s]$, put
$E_\pi(z)=\prod_{C\text{ cycle of }\pi}(1+z^{|C|})$, counting also fixed
points as cycles. A permutation enters a product of complementary
principal determinants precisely when $T$ is a union of its cycles.
Its sign in that product is its full sign. Thus the coefficient of
the generic permutation monomial in $\Phi_X(z)$ is
$\operatorname{sgn}(\pi)E_\pi(z)$. Expansion also gives
$\Phi_{X\oplus B}=\Phi_X\Phi_B$.

For $s=2N$, the character of the permutation action on $k$-subsets
is $[z^k]E_\pi(z)$. Its Frobenius characteristic is
$h_{2N-k}h_k$, since the representation is induced from the trivial
character of $S_{2N-k}\times S_k$. Pieri's rule gives
$\sum_{i=0}^k s_{(2N-i,i)}$ for $k\le N$. Taking the difference for
$k=N$ and $k=N-1$ gives the character indexed by $(N,N)$.
Tensoring with the sign character transposes the partition. Consequently
$$
\operatorname{Imm}_{(2^N)}(X)=([z^N]-[z^{N-1}])\Phi_X(z).
$$

This difference is in VNP. Sum over Boolean vectors $y\in\{0,1\}^{2N}$
and write $D_y=\operatorname{diag}(y)$. On those inputs the determinant
of $D_yXD_y+I-D_y$ is the principal determinant selected by $y$, by
simultaneous row and column reordering. Use $1-y$ for the complementary
determinant. Multiply their product by the difference of the two
Lagrange interpolation selectors for $N$ and $N-1$, evaluated at
$\sum_i y_i$ on the interpolation domain $\{0,\ldots,2N\}$.
These selectors have degree at most $2N$ and use rational constants.
The Boolean summand has polynomial degree and polynomial circuit size
using the polynomial-size determinant circuit.

## From the permanent to the −2-permanent

Define $P_{-2}(X)=\sum_\pi(-2)^{c(\pi)}\prod_i X_{i,\pi(i)}$, where
$c(\pi)$ counts cycles. Construct the weighted digraph with core
vertices $L_i,R_j$ for $1\le i,j\le n$. For every pair $(i,j)$
add six vertices $u_1,u_2,u_3,v_1,v_2,v_3$, private to that pair.
Put weight 1 on $u_r\to v_r$ and weight $W_{rs}$ on $v_r\to u_s$,
where
$$
W=\begin{pmatrix}-1&1/2&1\\-1&1/2&1\\1&-1/2&-1/2\end{pmatrix}.
$$
The four external arcs are $L_i\to u_1$ of weight $a_{ij}$,
$R_j\to u_2$ of weight 1, and $v_1\to R_j,v_2\to L_i$ of weight 1.
All other entries are zero.

In a cover all $u_r\to v_r$ are forced. Contract these edges for
the local calculation. For fixed incoming labels $I$ and outgoing
labels $O$, both contained in $\{1,2\}$, a completion is a bijection
from $\{1,2,3\}\setminus O$ to $\{1,2,3\}\setminus I$.
The labels have equal cardinality or there is no completion. The partial
bijection decomposes into disjoint paths from $I$ to $O$ and internal
cycles. A path of length zero is allowed. Group completions by their
path routing, multiplying each term by $(-2)$ per internal cycle.
The complete table is as follows:

| Incoming | Outgoing | Routing | Internal weighted sum |
|---|---|---|---:|
| empty | empty | empty | 1 |
| 1 | 1 | 1 to 1 | 0 |
| 1 | 2 | 1 to 2 | 0 |
| 2 | 1 | 2 to 1 | 0 |
| 2 | 2 | 2 to 2 | 0 |
| 1, 2 | 1, 2 | identity | 1 |

For a fixed external edge choice and fixed local routings, collapsing
the paths gives a fixed directed cycle cover on the core vertices.
Every cycle of the full cover is either internal to one gadget or a
lift of one core cycle. Therefore the sum over internal completions
factors into the table entries, the fixed product of external weights,
and $(-2)$ per core cycle. The surviving external choices use both
ports of exactly one gadget at each $L_i$ and at each $R_j$.
They are the perfect matchings $(i,\sigma(i))$ and have $n$ core
cycles, one for each matched pair. This gives
$(-2)^n\operatorname{per}(A)$. Change the forced edge $u_1\to v_1$
in each diagonal gadget $(i,i)$ to weight $-1/2$. Every term receives
the same factor $(-1/2)^n$. The resulting adjacency matrix $M(A)$
has size $m=6n^2+2n$ and satisfies
$P_{-2}(M(A))=\operatorname{per}(A)$ identically.

## From the −2-permanent to the immanant

Let $m=6n^2+2n$, which is even. Pick the least $q\ge1$ with
$L=2^q-1\ge 2m+7$, so $L=O(m)$.
Let $P$ be the permutation-pattern matrix supported on disjoint
cycles of lengths $1,2,4,\ldots,2^{q-1}$, with weights 1 except at
one position where the weight is the permutation sign. The unique
permutation has signed product 1. The cycle expansion therefore gives
$\Phi_P(z)=\prod_{i=0}^{q-1}(1+z^{2^i})=S_L(z)=1+z+\cdots+z^L$
by uniqueness of binary digits. Set
$$
B=P\oplus P\oplus P\oplus[1/2],\qquad
K(z)=\Phi_B(z)=\tfrac12(1+z)S_L(z)^3,\qquad
r=3L+1,\quad N=(m+r)/2.
$$
Write $k_j=[z^j]K$, extended by zero outside its support, and
$b_j=[z^j]S_L^3$. The coefficients $k_j$ are symmetric around
$r/2$. For $L+1\le j\le 2L+1$ the expansion
$(1-z^{L+1})^3/(1-z)^3$ gives
$$
b_j=\binom{j+2}{2}-3\binom{j-L+1}{2}.
$$
Its centered second difference is $-2$ on $[L+2,2L]$. As
$k_j=(b_j+b_{j-1})/2$, its centered second difference is $-2$
on $[L+3,2L]$. Every integer $j=N-a$ for $0\le a\le m$
lies in this interval, since $N-m=(3L+1-m)/2\ge L+3$ and
$N=(3L+1+m)/2\le 2L$.

Fix a permutation monomial of $X$, corresponding to $\pi\in S_m$.
Write $e_a=[z^a]E_\pi(z)$. The complementary choice of cycles gives
$e_a=e_{m-a}$. Set $d_j=k_j-k_{j-1}$. Symmetry yields
$d_{r-j}=-d_{j+1}$, and $N-(m-a)=r-(N-a)$. The coefficient
weight before multiplying by the sign of $\pi$ in the immanant
of $X\oplus B$ is therefore
$$
\sum_a e_a d_{N-a}
=\tfrac12\sum_a e_a(d_{N-a}+d_{r-(N-a)})
=\tfrac12\sum_a e_a\cdot 2
=E_\pi(1)=2^{c(\pi)}.
$$
Here the factor 2 is the negative of the centered second difference.
Since $m$ is even, multiplying by the sign of $\pi$ gives
$(-2)^{c(\pi)}$. This is a coefficientwise proof of
$\operatorname{Imm}_{(2^N)}(X\oplus B)=P_{-2}(X)$.

Now set $X=M(A)$. Each entry of $M(A)\oplus B$ is a variable
$a_{ij}$ or a rational constant, and $N=O(m)=O(n^2)$. This
substitution is the required p-projection for every $n\ge1$.
The constants embed into every characteristic-zero field. Valiant's
permanent completeness theorem, transitivity of p-projections and
the membership argument above give VNP-completeness.

## Theorem-to-verifier map

Run `python3.12 verify.py`.

- `boundary_signature` exhausts all internal bijections of the single
  gadget, accumulating rational weights by exact path routing.
  The path contraction and matching argument extend this finite table to
  every input size.
- `padding_curvature` checks the second difference of the expanded padding
  coefficient in the polynomial ring $\mathbb{Q}[j,L]$.
  The interval, reflection and cycle expansion arguments in the proof
  apply the identity to every permutation and every input size.
- Pieri's rule, sign conjugacy, VNP membership and Valiant completeness
  are justified in the written proof.
