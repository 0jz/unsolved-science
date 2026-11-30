# ARXM-30051 — A strictly non-Volterra QSO with a segment of fixed points

**Contributor** `unbowedgod`

**Answer to Problem 11.** No. On the five-dimensional simplex ($m=6$), there is a strictly non-Volterra quadratic stochastic operator with a nondegenerate line segment of fixed points, including infinitely many interior fixed points. This refutes the extension of Theorem 6(1), which asserts a unique fixed point. [Ganikhodzhaev and Rozikov, §8, Problem 11](https://arxiv.org/pdf/0902.4207v2).

## Construction

Use type labels `0,1,2,3,4,5`. Split them into cyclic triples `(0,1,2)` and `(3,4,5)`, and write $s(i)$ for the successor of $i$ in its own triple. Define the offspring distribution $P_{ij,k}$ for each ordered parent pair $(i,j)$ by these rules.

1. If $i=j$, put all weight on $s(i)$.
2. If $i\ne j$ lie in the same triple, put all weight on the third member of the triple.
3. If $i,j$ lie in different triples, put weight $1/2$ on each of $s(i)$ and $s(j)$.

Every row is nonnegative, sums to one and is symmetric in $i,j$. All allowed offspring differ from both parents, so $P_{ij,i}=P_{ij,j}=0$ as required by equation (13). The map

$$
V(x)_k=\sum_{i,j=0}^5 P_{ij,k}x_i x_j
$$

takes the simplex to itself, since its coordinates are nonnegative and sum to $(\sum_i x_i)^2=1$.

## Fixed points

Let $u=(1/3,1/3,1/3,0,0,0)$ and $v=(0,0,0,1/3,1/3,1/3)$. The offspring of two independent uniformly distributed parents from the same triple is uniform in that triple. Each child has weight one from one diagonal parent pair and two ordered off-diagonal parent pairs among the nine equally likely pairs. For one uniform parent from each triple, the two successors are each uniform within their own triple. Their offspring distribution is $(u+v)/2$ in either parent order.

For $0\le t\le 1$, the state $x(t)=tu+(1-t)v$ therefore satisfies

$$
V(x(t))=t^2u+(1-t)^2v+t(1-t)(u+v)=x(t).
$$

Coordinate $0$ equals $t/3$, so distinct parameters give distinct fixed points. For $0<t<1$ all coordinates are positive.

## Verification and attribution

`Solution.lean` proves the stochastic and strictly non-Volterra conditions, simplex preservation, and the injective family of fixed points over $\mathbb R$. The final theorem `ARXM30051.problem11_counterexample` gives two distinct fixed points explicitly. `verify.py` independently checks the 36 probability rows and all coordinate identities as polynomials over the rationals.

An equiprobable family in later work already refutes the nonattraction clause of Theorem 6(1) in higher dimensions. The construction here refutes the **uniqueness** clause by giving a continuum of fixed points. [Jamilov, Ladra and Mukhitdinov, *On the Equiprobable Strictly Non-Volterra Quadratic Stochastic Operators*](https://doi.org/10.1007/s12346-016-0209-9).
