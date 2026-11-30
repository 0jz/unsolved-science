# Variable-gap Cantor sets and the freedom to move a deletion

OP3 and OP4 in §4.2 ask for explicit descriptions when every parent at level $n-1$ loses an open interval of prescribed **absolute** length $g_n$. Centered deletions give unique endpoints. If gaps can move, every valid construction is parametrized by a finite measure on binary addresses. This gives a criterion for the result to remain a Cantor set and shows exactly when asymmetric choices exist. [Source questions](https://arxiv.org/pdf/2506.13103)

## The centered construction (OP3)

Assume $g_n>0$ for all $n\ge1$ and $\sum_{n\ge1}2^{n-1}g_n\le1$. Write
$$S_n=1-\sum_{i=1}^n2^{i-1}g_i,\qquad d_n=2^{-n}S_n,\qquad M=\lim_{n\to\infty} S_n.$$
Start with $d_0=1$. At stage $n$ the two children of each surviving interval have length $d_n=(d_{n-1}-g_n)/2>0$. Strictness follows because the remaining tail contains positive terms. For a word $w=(w_1,\dots,w_n)\in\{0,1\}^n$ in left-to-right child notation, define
$$a_w=\sum_{i=1}^n w_i(d_i+g_i),\qquad I_w=[a_w,a_w+d_n].$$
Indeed the left child starts at the parent’s left endpoint and the right child starts $d_n+g_n$ farther right. Thus the requested set is
$$K=\bigcap_{n\ge0}\ \bigcup_{|w|=n}I_w
=\left\{\sum_{i\ge1}\varepsilon_i(d_i+g_i):\varepsilon_i\in\{0,1\}\right\}.$$
The series converges because $d_i+g_i=d_{i-1}-d_i$. Each infinite address has one limit point because $d_n\le2^{-n}$, and disjoint siblings give unique addresses. The set has Lebesgue measure $M$ by continuity from above. This includes nongeometric sequences and positive-measure sets.

## All indefinitely feasible asymmetric deletions (OP4)

At depth $n$ define the total length of all future gaps **inside each one** of the $2^n$ surviving parents:
$$B_n=\sum_{j>n}2^{j-n-1}g_j.$$
Then $B_0=1-M$, $B_n=g_{n+1}+2B_{n+1}$, and $0<B_n\le2^{-n}$. Choose any finite Borel measure $\nu$ of total mass $M$ on $\{0,1\}^{\mathbb N}$. Write $m_w=\nu([w])$ for the mass of the cylinder with prefix $w$; it satisfies $m_w=m_{w0}+m_{w1}$. Define the parent length $L_w$ and its left endpoint $a_w$ by
$$L_w=B_{|w|}+m_w,\qquad
a_\varnothing=0,\quad a_{w0}=a_w,\quad
a_{w1}=a_w+L_{w0}+g_{|w|+1}.$$
Since $L_{w0}+g_{|w|+1}+L_{w1}=L_w$, both children fit exactly, have positive length and are separated by the required open gap. This is also a closed, finite endpoint formula:
$$a_w=\sum_{i:\,w_i=1}\big(B_i+m_{w_1\cdots w_{i-1}0}+g_i\big).$$
Intersect the level unions of $[a_w,a_w+L_w]$ to get the limiting compact set.

**Converse.** In any construction which can continue at every node, the disjoint future gaps in $I_w$ have total length $B_{|w|}$. Thus $m_w=L_w-B_{|w|}\ge0$. Subtracting the two child identities gives $m_w=m_{w0}+m_{w1}$, and the root mass is $M$. This consistent cylinder assignment determines a unique finite measure on binary sequences (equivalently use the consistent finite-dimensional distributions, normalizing if $M>0$). It recovers every endpoint. In fact $m_w$ is the Lebesgue measure left inside $I_w$ after all deletions. The gap-arrangement literature already describes how the lengths of all future gaps determine their placement in zero-measure Cantor constructions. The formulas here account as well for positive residual measure with a fixed deletion at every parent at each given level. [Hare and Mendivil, *Dimensions of linear Cantor sets*, discussion of complementary-gap constructions](https://www.acadiau.ca/~fmendivi/Papers/DimensionsofLinearCantorSets_Hare_Mendivil.pdf)

**Cantor criterion.** The nested intervals of an address $\omega$ have limiting length $\nu(\{\omega\})$, by continuity from above and $B_n\to0$. An atom of mass $a>0$ therefore leaves an entire closed interval of length $a$ in the limiting set. Conversely, for atomless $\nu$ the maximum cylinder mass at depth $n$ tends to zero. Otherwise infinitely many cylinders carry at least a fixed $\epsilon>0$, and their prefix tree has an infinite branch with every prefix mass at least $\epsilon$, giving an atom. The interval meshes then tend uniformly to zero. The address map is a continuous bijection from compact binary space to the limiting set, since all sibling gaps are positive. It is a homeomorphism, proving that the result is a Cantor set. Its measure is always $M$, even for choices that leave an interval.

**Symmetry and examples.** Centering the deletion inside *every* parent is equivalent to $m_{w0}=m_{w1}$ for every $w$, hence $m_w=M2^{-|w|}$. Reflection symmetry of the construction as a whole only requires $m_w=m_{\bar w}$ for the bitwise complement word, because reflection swaps left and right at every level. A mixture with equal weights of two complementary biased Bernoulli measures has this latter symmetry and has off-center gaps beyond the first level. If $M=0$, every cylinder mass must vanish. In that case there is exactly one indefinitely feasible construction for this level-by-level schedule, and all deletions are forced to be centered.

For a concrete nongeometric family choose $g_n=s/[2^{n-1}n(n+1)]$ with $0<s\le1$. Then $B_n=s/[2^n(n+1)]$ and $M=1-s$. For $s=1/2$, the cylinder masses $M(3/4)^{\#0}(1/4)^{\#1}$ give an asymmetric fat Cantor set of measure $1/2$. Placing all the same residual mass on the all-zero address leaves the interval $[0,1/2]$. For $s=1$ the unique placement is centered. Run `python3 check.py` for an independent exact comparison of the finite endpoint sum with direct two-sided deletion in all three examples, and with the reflected endpoints in the centered case. [Rational checker](check.py)

The Lean proof verifies the equivalence between a feasible split and addition of its residual masses, the criterion for centering each gap, and the all-level rigidity theorem for zero remaining mass. The infinite-address and measure arguments are given above. [Lean certificate](CylinderLengths.lean)
