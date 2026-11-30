# Uniform square-root decision in succinct finite 2-groups

The polycyclic group survey asks for the complexity of the $n$-root problem in §5(5). We answer the uniform decision variant for $n=2$ and the class below. The group is part of the input. [Survey, §5(5)](https://arxiv.org/pdf/1607.05819v2)

**Theorem.** Square-root decision is NP-complete for binary bilinear descriptions of finite 2-groups of nilpotency class at most two and exponent dividing four. NP-hardness holds with a central target and carries over to consistent polycyclic presentations, even when each relative order is two. The succinct representation matters because the group can have exponential order.

## Input and NP membership

The input is a binary table for a bilinear map $B:\mathbb F_2^d\times\mathbb F_2^d\to\mathbb F_2^k$, and a target $(a,t)$ in the group

$$
  G_B=\mathbb F_2^d\times\mathbb F_2^k,\qquad
  (x,z)(y,w)=(x+y,z+w+B(x,y)).
$$

The table stores the $k$-bit vector $B(e_i,e_j)$ for each ordered pair of basis vectors. The encoding includes the $d+k$ bits of the target. Bilinearity gives associativity, $(0,0)$ is the identity, and $(x,z+B(x,x))$ is the inverse of $(x,z)$. The subgroup $0\times\mathbb F_2^k$ is central, with elementary abelian quotient, and the order is $2^{d+k}$. In particular $G_B$ is polycyclic. Since

$$
  (x,z)^2=(0,B(x,x)),
$$

every fourth power is the identity. A verifier rejects a nonzero $a$ and otherwise checks $B(x,x)=t$ from the $d$-bit certificate $x$ in $O(kd^2+d+k)$ field operations, with at most polynomial indexing overhead. All binary tables of the prescribed dimensions define valid groups.

## Reduction from graph 3-colorability

Take an explicitly listed graph with $N$ vertices and $M$ edges. Set $d=2N$, $k=N+M$, and identify $x$ with a function from vertices to $\mathbb F_2^2$. Each output coordinate $r$ is indexed by a vertex or an edge. Let $p_r(x)$ be the two-bit value at vertex $r$ if $r$ is a vertex, and the difference between the two endpoint values if $r$ is an edge. Write its components as $p_{r,1}(x),p_{r,2}(x)$. Define

$$
 B_r(x,y)=p_{r,1}(x)p_{r,1}(y)+p_{r,2}(x)p_{r,2}(y)+p_{r,1}(x)p_{r,2}(y).
$$

The target is $(0,\mathbf 1)$. Over $\mathbb F_2$ the value $a^2+b^2+ab$ is 0 at $(0,0)$ and 1 at each of the three other pairs. Thus $B(x,x)=\mathbf 1$ holds precisely when each vertex value is a nonzero pair and adjacent vertices receive distinct pairs. A square root gives a proper 3-coloring by reading its vertex coordinates. Conversely a proper 3-coloring gives a square root with those coordinates and zero central coordinates.

Each entry of the dense table is obtained by evaluating at two basis vectors using the row's vertex or endpoint indices. There are $(2N)^2(N+M)$ bits to produce, so the reduction runs in polynomial time, including index handling. Graph 3-colorability is NP-complete. [Graph 3-colorability source](https://www.sciencedirect.com/science/article/pii/0304397576900591)

### Consistent polycyclic presentation

Use generators $x_i=(e_i,0)$ and $z_\ell=(0,f_\ell)$, in the order $x_1,\ldots,x_d,z_1,\ldots,z_k$. Set $z^v=\prod_\ell z_\ell^{v_\ell}$. Use these power and commutation relations.

$$
 z_\ell^2=1,\qquad z_\ell\text{ central},\qquad
 x_i^2=z^{B(e_i,e_i)},\qquad
 x_j x_i=x_i x_j z^{B(e_j,e_i)+B(e_i,e_j)}\quad (i<j).
$$

These relations hold in $G_B$. Every word in the presented group can be collected into the ordered form with binary exponents by replacing inverses using the power relations, commuting the $z_\ell$ to the end, sorting the remaining letters with the commutation rules, and reducing powers. There are at most $2^{d+k}$ such forms. The images of the generators generate $G_B$, which has order $2^{d+k}$, so the natural map is an isomorphism and the presentation is consistent. The target is the ordered product of the $z_\ell$. There are $O((d+k)^2)$ relations with right-hand sides of length $O(k+1)$ in generator symbols, giving a polynomial-time translation.

## Lean verification and scope

The theorem *PolycyclicSquareRoot.squareRoot_iff_threeColoring* constructs a group from the graph and proves the equivalence with an actual group square. Lean also checks the group laws, the order formula for finite input, centrality of the commutators, and the fourth-power identity. The bit-complexity analysis and the translation to polycyclic presentations are proved above. The result covers a fixed-exponent decision subproblem with variable input groups. The general search problem and other group encodings require separate analyses.

The quadratic square map for elementary abelian central extensions is established theory. The 2011 work on nilpotent roots gives constructions for specific groups, and the polynomial-time equation solvability results for fixed finite nilpotent groups fix the group before taking inputs. The reduction here lets the group vary with the graph. The checked sources did not establish the same uniform square-root classification. [Quadratic square maps](https://arxiv.org/abs/math/0606374), [Nilpotent root extraction](https://www.ijpam.eu/contents/2011-70-4/11/11.pdf), [Fixed-group equation solvability](https://www.sciencedirect.com/science/article/pii/S0890540102931731)
