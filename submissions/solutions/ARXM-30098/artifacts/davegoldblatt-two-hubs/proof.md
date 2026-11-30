# Sharp Euler Sombor bounds for connected graphs with exactly two nonleaf vertices

Das and Bera ask for the extremal Euler Sombor index of a connected graph when its order and leaf count are prescribed. Section 3 leaves the minimum open in general. We determine both extrema and order every isomorphism class in the case of exactly two nonleaf vertices. [Das and Bera, Problem 2 and §3](https://match.pmf.kg.ac.rs/electronic_versions/Match95/n3/match95n3_901-918.pdf)

## Theorem

Let $G$ be a finite simple connected graph on $n\ge4$ vertices with exactly $n-2$ vertices of degree one. Write $H(a,b)=\sqrt{a^2+ab+b^2}$ and

$$
F_n(j)=(n-j-1)H(n-j,1)+(j-1)H(j,1)+H(n-j,j).
$$

The possible Euler Sombor indices, in strictly decreasing order, are $F_n(2),\ldots,F_n(\lfloor n/2\rfloor)$. Each value occurs on exactly one isomorphism class. The maximum has hub degrees $n-2,2$, and the minimum has hub degrees $\lceil n/2\rceil,\lfloor n/2\rfloor$. For $n=4,5$ these extrema coincide.

**Classification.** Let $u,v$ be the two vertices of degree different from one. Connectedness and $n\ge4$ imply both have degree at least two. A shortest path between them has no internal vertex, since any internal vertex needs two neighbors. Thus $uv$ is an edge. Two leaves cannot be adjacent, since together they would form a whole connected component. Consequently each other vertex is adjacent to exactly one of $u,v$. If the hub degrees are $a\ge b$, there are $a-1$ leaves at $u$ and $b-1$ at $v$. This gives $a+b=n$ and $2\le b\le\lfloor n/2\rfloor$.

Conversely, for any integer $j$ in that interval, join two vertices, attach $n-j-1$ new leaves to one and $j-1$ to the other. Both receive at least one leaf, so this connected graph has exactly $n-2$ leaves. The two leaf counts determine it up to isomorphism. Summing $H(d_x,d_y)$ over its edges gives $F_n(j)$.

**Ordering.** Put $L(x)=(x-1)H(x,1)$ and $Q(x)=(x-1)(x+1/2)$. For $x\ge1$, rationalization gives

$$
0\le L(x)-Q(x)=\frac{3(x-1)}{4(H(x,1)+x+1/2)}\le\frac38 .
$$

Indeed $H(x,1)\ge x+1/2$ by squaring, so the denominator inside parentheses is positive and at least $2(x-1)$. For $x\ge y+1$ and $y\ge1$, replacing $(x,y+1)$ by $(x+1,y)$ increases the sum of the two $Q$ terms by $2(x-y)\ge2$. The sum of the two $L$ terms therefore increases by at least $2(x-y)-3/4>0$. The square of the hub-edge weight also increases, by $x-y>0$. The whole index strictly increases at every such step. Taking $x=n-j$ and $y=j-1$ proves $F_n(j)<F_n(j-1)$ for $2\le j\le\lfloor n/2\rfloor$, including the comparison with $F_n(1)$.

## The published upper bound at this boundary

In Theorem 4, equation (5), Das and Bera construct $K_{n,p}$ by attaching $p$ leaves to one vertex of $K_{n-p}$. At $p=n-2$ the unused vertex of $K_2$ also has degree one. The construction therefore produces the star with $n-1$ leaves, and the right side of (5) becomes its index $F_n(1)=(n-1)\sqrt{n^2-n+1}$. Every eligible graph has index at most $F_n(2)<F_n(1)$. Thus (5) gives a valid strict upper bound here, while its proposed graph lies outside the class and the actual maximum is $F_n(2)$. Already at $n=4$ the class consists solely of the path, with index $2\sqrt7+\sqrt{12}$, while (5) gives $3\sqrt{13}$. The proof of Theorem 4 already compares this leaf transfer. Restricting its endpoint to the feasible splits supplies the sharp maximum here. [Das and Bera, Theorem 4 and its proof, pp. 909–915](https://match.pmf.kg.ac.rs/electronic_versions/Match95/n3/match95n3_901-918.pdf)

The maximum on this boundary also follows from the fixed-leaf **tree** theorem of Ren, Cao, Wang and Zhou once the double-star classification is established. Their extremizer subdivides one pendant edge of the star on $p+1$ vertices exactly $n-p-1$ times, hence once in this case. [Ren et al., Theorem 2, p. 750](https://match.pmf.kg.ac.rs/electronic_versions/Match94/n3/match94n3_739-760.pdf)

## Verification

`DoubleStar.lean` defines the index as the sum over the actual unordered edge set of a Mathlib simple graph. Theorems `two_hub_structure` and `graph_score` establish the classification and the value in terms of hub degrees. Theorem `graph_extrema` gives the two bounds and their equality conditions under the exact leaf-count hypothesis, and identifies the profile parameter with the smaller degree of the two nonleaf vertices. Theorems `profile_strict` and `published_endpoint_strict` prove the ordering and the strict comparison with the star. Existence of a graph for every split follows from the explicit construction in the classification proof above.

Run the two checks from the repository root with its pinned Lean toolchain and Python 3.10 or later.

```sh
p=submissions/solutions/ARXM-30098/artifacts/davegoldblatt-two-hubs
python tools/lean_check.py "$p/DoubleStar.lean"
python "$p/check.py"
```

The Python check enumerates every labelled simple graph on four through seven vertices, filters for connectedness and the exact leaf count, and compares radical sums with integer arithmetic. It also checks every pair of consecutive profile values through order 128. The numbers of eligible graphs at orders 4 through 7 are 12, 60, 210 and 630, respectively.
