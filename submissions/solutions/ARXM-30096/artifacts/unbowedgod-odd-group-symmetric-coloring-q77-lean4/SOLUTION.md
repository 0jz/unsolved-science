# ARXM-30096 — The strict odd-order bound

**Submission handle** `unbowedgod`

Question 7.7 asks whether $\operatorname{ms}_r(G)>1/r^2$ for every finite group $G$ of odd order and every integer $r>1$. The answer is yes. This is also Question 4.3 of the earlier survey. The earlier results cited by both surveys establish the weak bound for all finite groups of odd order and the strict bound for abelian groups. The proof below treats arbitrary finite groups of odd order. [Question 7.7](https://arxiv.org/pdf/1111.1015v1#page=9) · [Question 4.3](https://arxiv.org/html/0901.3356v2#S4)

## Proof

Let $n=|G|$. For $g\in G$, write $s_g(x)=gx^{-1}g$. This is an involution. For any subset $A\subseteq G$, its largest $s_g$-invariant subset is

$$
B_g=A\cap s_g(A)=\{x\in A:s_g(x)\in A\}.
$$

Every ordered pair $(x,y)\in G^2$ has a unique center $g$ such that $s_g(x)=y$. Indeed, that equation is equivalent to $(x^{-1}g)^2=x^{-1}y$. Squaring is bijective in a group of odd order since $z\mapsto z^{(n+1)/2}$ is its inverse by Lagrange's theorem. In particular $g$ is the only fixed point of $s_g$. The map $(g,x)\mapsto(x,s_g(x))$ therefore bijects the pairs with $x\in B_g$ onto $A\times A$. Hence

$$
\sum_{g\in G}|B_g|=|A|^2.
$$

On $B_g$ each nonfixed point belongs to a two-element orbit, giving

$$
|B_g|\equiv \mathbf 1_{g\in A}\pmod 2.
$$

Now let $A$ be a largest color class in an arbitrary $r$-coloring, so $|A|\ge n/r$. If $A=G$, then each $B_g=G$ gives the strict inequality since $r>1$. Otherwise $A$ is nonempty and proper. Choosing one center inside $A$ and one outside it gives slices of opposite parity. Their sizes thus cannot all be equal, so some $g$ satisfies

$$
|B_g|>\frac{1}{n}\sum_{h\in G}|B_h|
     =\frac{|A|^2}{n}\ge\frac{n}{r^2}.
$$

This subset is monochromatic and invariant under $s_g$. Since the possible subset sizes are integers and $G$ and $r$ are fixed, the minimum over colorings of the largest admissible size, divided by $n$, is strictly greater than $1/r^2$.

## Verification

`Solution.lean` proves `OddGroupSymmetry.question_7_7` for a finite group of odd cardinality and every coloring into `Fin r` with $r>1$. Its conclusion supplies $g$, the color, and a finite subset $S$, with reflection invariance and the exact integer inequality $n<r^2|S|$. It derives the double-count identity by a bijection of finite sets and the parity identity by summing over two-element orbits in `ZMod 2`.

Run the repository's Lean 4.36.0 checker and the accompanying Python check from the checkout, with paths to the two files.

```sh
python3.14 tools/lean_check.py <path-to-Solution.lean>
python3.14 <path-to-verify.py>
```

The Python check uses exact integer arithmetic. It exhausts every two- and three-coloring of cyclic groups of orders 1, 3, 5, 7 and 9, and checks 100 deterministic balanced three-colorings of the nonabelian Heisenberg group of order 27. It checks the unique centers, fixed-point parity, double-count identity and strict threshold in these examples. Lean supplies the general proof.
