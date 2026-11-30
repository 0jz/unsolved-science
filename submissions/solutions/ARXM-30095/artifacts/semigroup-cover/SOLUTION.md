# ARXM-30095 — Monzo’s cover question

Monzo’s Open Question 1 asks whether GRB covers I in the lattice of semigroup inclusion classes. In a semigroup $S$, membership in GRB means that $S^2$ is a rectangular band. Within GRB, membership in I requires that, for every $x,y,z,u,w\in S$, at least one of $xyz=xywz$ and $xyz=xuyz$ holds. The disjunction is evaluated separately for each assignment. [Monzo, Open Question 1](https://arxiv.org/pdf/1411.4860)

Araújo, Araújo and Kinyon answered this question by exhibiting the intermediate inclusion class A consisting of the semigroups in GRB satisfying $xy^2=xy$ or $y^2x=yx$ for every $x,y$. The proof and tables below reproduce their answer. Their separate Problem 3.1 asks for a classification of the entire interval and is outside this result. [Araújo, Araújo and Kinyon, Problem 1.1 and Section 3](https://arxiv.org/pdf/2006.03180)

## Universal containment

Write products without parentheses. In GRB, $(ab)^2=ab$ and
$$
abcde=(ab)(c(de))(de)=(ab)(de)=abde.
$$
The first equality uses idempotence of $de$, and the second uses rectangularity of the square. Consequently $abcab=ab$ and $abbc=abc$, since
$$
abbc=(ab)^2bc=ababbc=abcabbc=a(bc(ab)bc)=abc.
$$

Suppose $S\in I$. For any $a,b,c,d$, if $abcd\ne acd$, the defining inclusion at $(a,c,d,b,w)$ forces $acwd=acd$ for all $w$. Hence for all $v,w$,
$$
vcwd=vccwd=vcacwd=vcacd=vccd=vcd.
$$
Thus $abcd=acd$ or $vcwd=vcd$. Taking $(a,b,c,d)=(z,x,z,x)$ gives $zx=z^2x$ or $vzwx=vzx$. Taking $(a,b,c,d,v,w)=(s,u,y,y,x,x)$ gives $suy^2=sy^2$ or $xy=xy^2$. In the former branch, multiplying on the right by $t$ and applying $abbc=abc$ gives $suyt=syt$.

If $xy^2\ne xy$ and $z^2x\ne zx$, these two consequences give $suyt=syt$ and $vzwx=vzx$ for all indicated variables. Therefore $syx=szyx=szx$ for every $s$. This yields $z^2x=zyx=zxyx=zxzx=zx$, a contradiction. Setting $z=y$ proves $I\subseteq A$. By definition, $A\subseteq GRB$. [Araújo, Araújo and Kinyon, Lemmas 2.1–2.2](https://arxiv.org/pdf/2006.03180)

## Strict containments

In the published 11-element table, all pairs satisfy the defining disjunction of A. The assignment $(x,y,z,u,w)=(2,0,1,2,1)$ has $xyz=6$, $xywz=5$, and $xuyz=10$, so this semigroup is outside I.

In the published 10-element table, $(x,y)=(0,1)$ gives $xy^2=8\ne2=xy$ and $y^2x=6\ne5=yx$, so this semigroup belongs to GRB and lies outside A. This proves $I\subsetneq A\subsetneq GRB$. [Araújo, Araújo and Kinyon, Section 3](https://arxiv.org/pdf/2006.03180)

## Verification

Run from this directory with Lean 4.36.0 and Python 3.12.

```sh
lean SemigroupCover.lean
python3.12 verify.py
```

| Claim | Check |
| --- | --- |
| $I\subseteq A$ for every semigroup | Lean theorem `inclusion`, with associativity as an explicit premise and GRB axiomatized by idempotence and three-factor collapse on products. `paired` proves the stronger three-variable disjunction. The source prints the axioms of the final theorem. |
| Both published tables belong to GRB | `check_grb` checks closure, all associativity triples, idempotence on the square, and all rectangularity triples on the square. |
| The 11-element semigroup belongs to A and lies outside I | `main` checks every ordered pair and exhibits the five-variable violating assignment. |
| The 10-element semigroup lies outside A | `main` exhibits a violating pair. |
