# ARXM-30044, Problem 5

**Answer.** Let $X$ be a compact Hausdorff space. Every distal subgroup $H$ of the homeomorphism group of $X$ is left bounded in the topology of pointwise convergence. In particular, this gives an affirmative answer to Problem 5 with the compact Hausdorff convention. Transitivity may be omitted. The result is a consequence of Ellis's 1958 theorem on distal transformation groups. This submission supplies a kernel-checked proof of the finite left-translate statement. [Problem 5, arXiv:1202.1619v1, p. 2](https://arxiv.org/pdf/1202.1619v1), [Ellis, Theorem 1](https://doi.org/10.2140/pjm.1958.8.401).

## Statement and conventions

The Lean theorem is `ARXM30044.distal_pointwise_left_bounded`. Its hypothesis uses the source's definition of distality. For distinct $x,y\in X$ and any $z\in X$, some neighborhood of $z$ contains no pair $h(x),h(y)$ with $h\in H$. The topology on $H$ is induced by its inclusion into the product $X^X$. For each identity neighborhood $U$ it gives a finite $F\subseteq H$ such that every $g\in H$ has a factorization $g=f\circ u$, with $f\in F$ and $u\in U$. The inclusion $FU\subseteq H$ holds by closure under composition, so this is precisely $H=FU$.

An identity-preserving subgroup of the semigroup of continuous self-maps consists of homeomorphisms, since the group inverse gives a continuous inverse map. Even if a subgroup of that semigroup is allowed to have its own identity $e$, transitivity forces $e=\mathrm{id}_X$. Every $y\in X$ is the image of some $x$ under $h\in H$, and $e(y)=(e\circ h)(x)=h(x)=y$. For the empty space there is only one self-map.

## Proof

1. Let $E$ be the closure of $H$ in $X^X$. By Tychonoff's theorem it is compact Hausdorff. Right composition $r\mapsto r\circ p$ is continuous for any $p\in X^X$, since at coordinate $x$ it is evaluation at $p(x)$. Left composition $r\mapsto h\circ r$ is continuous for $h\in H$. Using continuity of left composition first gives $h\circ q\in E$ for $q\in E$. Continuity of right composition by $q$ then gives $p\circ q\in E$ for all $p,q\in E$.
2. Every $p\in E$ is injective. If $p(x)=p(y)=z$ for distinct $x,y$, choose an open neighborhood $V$ of $z$ inside the separating neighborhood from distality. The open cylinder requiring both coordinates $x,y$ to land in $V$ contains $p$. It therefore meets $H$, contradicting the separation condition.
3. For $p\in E$, the nonempty compact set $Ep=\{q\circ p:q\in E\}$ is a subsemigroup. Indeed, $(q\circ p)\circ(r\circ p)=((q\circ p)\circ r)\circ p$. By the compact semigroup idempotent lemma, $Ep$ contains an idempotent $a$. Since $a\in E$ it is injective, and $a(a(x))=a(x)$ implies $a(x)=x$. Thus some $q\in E$ satisfies $q\circ p=\mathrm{id}_X$.
4. Given $U$, choose a product-open neighborhood $W$ of $mathrm{id}_X$ whose trace on $H$ lies in $U$. For any $p\in E$, choose $q\in E$ as in step 3. By continuity of right composition by $p$ and density of $H$ in $E$, some $g\in H$ satisfies $g\circ p\in W$. Thus the open sets $V_f=\{p\in X^X:f^{-1}\circ p\in W\}$, indexed by $f\in H$, cover $E$. Compactness gives a finite subcover indexed by $F$. Each $h\in H$ belongs to some $V_f$ with $f\in F$, so $u=f^{-1}\circ h\in W\cap H\subseteq U$, and $h=f\circ u$.

## Verification

From the repository root, after placing the artifacts at the paths declared by the submission JSON, run the checker.

```sh
python3.14 tools/lean_check.py --require-compile submissions/solutions/ARXM-30044/artifacts/distal-pointwise-left-bounded/Solution.lean
```

The proof uses Lean 4.36.0 and the repository's pinned Mathlib. The checker verifies compilation and audits every declaration added by the file against the repository's allowed dependency list.
