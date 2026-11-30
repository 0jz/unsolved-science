# ARXM-30094 · Compactly supported tiling of unbounded density

Public handle **unbowedgod**

## Claim and attribution

Section 6.3 of Kolountzakis and Lev asks whether a compactly supported, nonzero integrable function can tile the real line with a locally finite translation set of tempered growth that lacks periodic structure. The answer is yes. Tselishchev's Theorem 1.2 already gives a negative answer to the periodicity question at every level using three rationally independent steps. Its following remark suggests verifying finite differences directly. This submission gives a Lean-checked, pointwise construction at level zero, using different steps and spelling out the telescoping.

[Original question, §6.3](https://arxiv.org/abs/2009.09410v2) · [Prior resolution, Theorem 1.2 and following remark](https://arxiv.org/abs/2608.09354v1)

## Construction

Let $t=\sum_{n\ge0}2^{-n!}$ be the base-two Liouville number, and put $a=1$, $b=1+t$, $c=1+t^2$, and $A=a+b+c$. The steps are all at least 1. An integer relation among them yields the polynomial $(i+j+k)+jX+kX^2$ vanishing at $t$. Transcendence forces each coefficient to vanish, so $i=j=k=0$.

Define $P=\{ia+jb+kc : i,j,k\in\mathbb N\}$ and $\Lambda=P\cup(-A-P)$. The integer-relation argument gives unique representations in each cone. The two cones lie in $[0,\infty)$ and $({-\infty},-A]$, respectively. A point of either cone within $[-N,N]$ has each index at most $N$, so $\#(\Lambda\cap[-N,N])\le 2(N+1)^3$ for natural $N$. This gives local finiteness and the cubic growth bound for real radii by rounding up.

For any $M\in\mathbb N$, set $x=\lfloor Mb\rfloor$ and take the $M+1$ points
$$
  \bigl(x-\lfloor jb\rfloor\bigr) + jb,\qquad 0\le j\le M.
$$
They belong to $P$, are distinct, and lie in $[x,x+1)$, giving unbounded density. If $d>0$ were a period, translating any unit interval by $-d\lfloor x/d\rfloor$ would give the same count within the fixed compact interval $[0,d+1]$. Local finiteness would then bound all unit-interval counts. A finite union of translates of a lattice of step $d$ would have period $d$, so this witness cannot have the form of equation (1.4).

## Tiling identity

Write $g(x)=\max(1-|x|,0)$ and $\Delta_d h(x)=h(x)-h(x-d)$. The tile is $f=\Delta_c\Delta_b\Delta_a g$. It is continuous and compactly supported, so it is integrable. At zero the only nonvanishing term of the expanded difference is $g(0)=1$. By continuity, $f$ is nonzero on a set of positive measure.

For every compactly supported $h$, every $y\in\mathbb R$, and every $d>0$, the two finite telescoping sums are
$$
  \sum_{n\ge0}\Delta_d h(y-nd)=h(y),\qquad
  \sum_{n\ge0}\Delta_d h(y+(n+1)d)=-h(y).
$$
At each fixed $x$ there are finitely many translates meeting the support of $f$. Summing over $P$ telescopes in $k,j,i$ and gives $g(x)$. Summing over $-A-P$ applies the second identity in those same three indices and gives $(-1)^3g(x)=-g(x)$. The two contributions cancel for every $x$, with absolute convergence.

## Verification

`Solution.lean` proves `CompactTranslateTiling.counterexample_section_6_3` for the actual translation set with its subtype as sum index. The theorem includes finite support of the summands at every point, measure-theoretic nonvanishing, the cubic count bound, unbounded unit-interval counts, and absence of a positive period. The standard-library Python script `verify.py` separately checks the signed boundary cancellations for finite boxes using exact integer coordinates. The Lean proof establishes the assertions for arbitrary points and bounds.
