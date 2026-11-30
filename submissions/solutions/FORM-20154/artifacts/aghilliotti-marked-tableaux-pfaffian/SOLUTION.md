# A Pfaffian formula for marked standard Young tableaux

Han's Problem 6.2 asks for a formula counting standard Young tableaux with a distinguished cell and a choice of one of its hook positions. Write $H_n$ for the count. The formula below computes $H_n$ by coefficient extraction from a Pfaffian of order at most $n+1$. Each coefficient can be evaluated in polynomial time without enumerating partitions. A single Pfaffian also gives the distribution of the length of the distinguished cell's hook. [Han, *Some Conjectures and Open Problems on Partition Hook Lengths*, §6](https://irma.math.unistra.fr/~guoniu/papers/p60hdpartconj.pdf)

## Formula

Fix a positive even integer $r\ge n$ and an integer $U\ge n+r-1$. Write $B=\binom r2$ and let $y_0,\ldots,y_U$ be auxiliary variables. Form the $r\times r$ skew-symmetric matrix indexed by $0\le i,j<r$ given by

$$M_{ij}(x,\boldsymbol y)=
\sum_{0\le a<b\le U}
\frac{a^i b^j-b^i a^j}{a!b!}x^{a+b}y_a y_b,$$

with $0^0=1$. Define

$$\mathcal D=\sum_{a=0}^U \binom{a+1}{2}\partial_{y_a}
 - \sum_{0\le a<b\le U}(b-a)\partial_{y_a}\partial_{y_b}.$$

Then

$$\boxed{H_n=n!\,[x^{n+B}]\,
\left.\mathcal D\operatorname{Pf}M(x,\boldsymbol y)\right|_{\boldsymbol y=\boldsymbol 1}.}$$

For $n=0$ the count is zero. More generally, for any rational-valued function $F$ of a positive integer, the same expression gives the sum, over all standard tableaux on $n$ cells, of $F(h)$ over the cells of each tableau, if one replaces $\binom{a+1}2$ by $\sum_{h=1}^a F(h)$ and $b-a$ by $F(b-a)$. In particular, with $F(h)=\mathbf 1_{h=j}$, it counts the tableaux with a distinguished cell whose hook length is exactly $j$.

## Proof

Pad a partition $\lambda$ of $n$ to $r$ rows and define its beta numbers $b_i=\lambda_i+r-i$ for $1\le i\le r$. These are strictly decreasing nonnegative integers and sum to $n+B$. Conversely any $r$ distinct nonnegative integers summing to $n+B$ give a unique such partition. Each $b_i$ is at most $n+r-1$.

The multiset of hooks in row $i$ is $\{1,\ldots,b_i\}$ with the numbers $b_i-b_j$ for $j>i$ removed. To see this, let $h_{ic}$ be the hook length in column $c$ of row $i$, and let $\lambda'_c$ be the length of column $c$. Then

$$b_i-h_{ic}=r-\lambda'_c+c-1.$$

The right-hand side is nonnegative and strictly increases with $c$. For $j\le\lambda'_c$ we have $b_j\ge r-\lambda'_c+c$, and for $j>\lambda'_c$ we have $b_j\le r-\lambda'_c+c-2$. Thus $b_i-h_{ic}$ is never a beta number. The number of non-beta integers from $0$ through $b_i-1$ is $b_i-(r-i)=\lambda_i$, so the displayed hook rule accounts for the entire row.

Let $A=\{a_1<\cdots<a_r\}$ be the set of beta numbers in increasing order. By the hook rule and the standard hook-length formula, the number $f^\lambda$ of standard tableaux on $\lambda$ satisfies

$$\frac{f^\lambda}{n!}=\frac{\prod_{a<b\in A}(b-a)}{\prod_{a\in A}a!}.$$

The same row rule gives

$$\sum_{v\in\lambda} F(h_v)
= \sum_{a\in A}\sum_{h=1}^a F(h)
- \sum_{a<b\in A}F(b-a).$$

Now write $v_a=(a^i x^a y_a/a!)_{i=0}^{r-1}$. The skew matrix $M$ represents the two-form $\sum_{a<b}v_a\wedge v_b$. Raise the form to exterior power $r/2$ and divide by $(r/2)!$. Terms with repeated sites vanish. For any fixed increasing subset $A$ of size $r$, its signed matching coefficient in the expansion is the Pfaffian of the $r\times r$ matrix with every strictly upper entry equal to $1$. This Pfaffian is $1$ by expanding in the first row. The alternating signs over columns $2,\ldots,r$ sum to $1$, and each smaller matrix has the same form. Hence

$$\operatorname{Pf}M(x,\boldsymbol y)=
\sum_{\substack{A\subset\{0,\ldots,U\}\\|A|=r}}
\frac{\prod_{a<b\in A}(b-a)}{\prod_{a\in A}a!}
x^{\sum_{a\in A}a}\prod_{a\in A}y_a.$$

The determinant of the columns $v_a$ in increasing order gives the Vandermonde factor. This is the finite discrete version of de Bruijn's ordered determinant identity. [De Bruijn, *On some multiple integrals involving determinants*](https://pure.tue.nl/ws/files/1920642/597510.pdf)

On the square-free term for $A$, $\partial_{y_a}$ evaluated at $\boldsymbol 1$ selects the inclusion of $a$, and $\partial_{y_a}\partial_{y_b}$ selects the simultaneous inclusion of $a,b$. Thus the operator multiplies each term by the sum of hooks, or the sum of $F(h)$ in the generalized formula. Extracting exponent $n+B$ and multiplying by $n!$ gives the required count.

## Exact evaluation

With $r$ the smallest even integer at least $n$, the matrix has order $O(n)$ and $O(n)$ sites suffice. The polynomial is square-free in the marking variables, so its one- and two-variable derivatives at $\boldsymbol 1$ can be evaluated by setting zero, one, or two variables to zero and taking finite differences. This takes $O(n^2)$ Pfaffian evaluations per value of $x$. With $U=n+r-1$, the exponent of any term ranges from $B$ to $B+rn$. Dividing out $x^B$ therefore allows exact recovery of the coefficients by interpolation at $rn+1$ distinct nonzero integers. Integer scaling by $U!$ in each vector $v_a$, fraction-free skew elimination and rational interpolation suffice.

Run `python verify.py --max-n 12` to reproduce the exact comparison with a separate enumeration. The comparison counts standard tableaux by deleting corners and computes hook lengths directly from rows and columns. The check covers $n=0,\ldots,12$. The counting identity holds for every $n$ by the algebraic proof above.

The result answers the marked-tableau enumeration in Problem 6.2. The same problem also asks about the distinct generating function with multiplicative weight $\prod_h(1+1/h)$, whose factor couples all hooks of a shape. The formula above covers additive hook statistics.
