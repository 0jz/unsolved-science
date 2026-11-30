# A transcendental breakpoint in a rational planar instance

Salzman and Srinivasa conjecture in §3.1 that the exact optimizer for their exponential exposure cost cannot in general be computed in the algebraic computation model over the rationals (ACMQ). A single rectangle with rational corners suffices: **the unique minimizing curve has two transcendental breakpoint coordinates**. This settles the algebraic conjecture for explicit exact output. The paper also asks separate questions about combinatorial complexity and approximation, which remain distinct. [Original question, §§2–3.1](https://arxiv.org/pdf/1612.05101) · [De Carufel et al., definition of ACMQ](https://arxiv.org/pdf/1305.5209)

## Reduction to one variable

Use the open rectangle $(0,1)\times(-10,10)$ as the only positive-exposure region, with no forbidden regions. Its boundary has zero exposure under the source definition. The endpoints are $(-1,0)$ and $(2,1)$. Curves are parametrized at unit speed. Outside the rectangle the cost is ordinary length. An uninterrupted interior arc of length $s$ costs $\int_0^s e^t\,dt=e^s-1$.

The three segments through $(0,1/2)$ and $(1,1/2)$ give a competitor of cost $\sqrt5+e-1<5$. Every curve that reaches height $10$ or $-10$ has length at least ten from the start and costs at least its length. Hence such curves cannot minimize. For any remaining candidate consider the first time its horizontal coordinate reaches 1, and the last preceding time it equals 0. Between those times the curve lies strictly in the rectangle. Write $(0,u)$ and $(1,v)$ for the corresponding points. Even if the curve has other visits to the rectangle, its cost is bounded below by
$$\sqrt{1+u^2}+e^{\sqrt{1+(v-u)^2}}-1+\sqrt{1+(1-v)^2}.$$
The prefix and suffix each cost at least their straight-line distance. The intervening arc costs at least the exponential cost of its chord. The three segments realizing those chords attain the bound for $|u|,|v|<10$.

Set $z=v-u$. The two exterior distances are lengths of vectors $(1,u)$ and $(1,1-v)$, whose sum is $(2,1-z)$. The triangle inequality bounds their sum below by $\sqrt{4+(1-z)^2}$, with equality precisely when $u=1-v$, because both horizontal components are one. This reduces the lower bound to
$$F(z)=\sqrt{4+(1-z)^2}+e^{\sqrt{1+z^2}}-1.$$
For every $z\in[0,1]$, the three-segment curve with $u=(1-z)/2$, $v=(1+z)/2$ is feasible and has cost $F(z)$.

## The optimizer and its field

The function $x\mapsto\sqrt{c+x^2}$ has strictly positive second derivative $c/(c+x^2)^{3/2}$ for $c>0$. Composition with the increasing convex exponential preserves strict convexity. Thus $F$ is strictly convex. Write $r=\sqrt{1+z^2}$ and $s=\sqrt{4+(1-z)^2}$. Its derivative is
$$F'(z)=-\frac{1-z}{s}+e^r\frac{z}{r}.$$
It is negative at zero and positive at one. The continuous derivative has a zero $z_*$ strictly between them. Strict convexity makes this the unique global minimizer. Equality in each distance bound requires each of the three arcs to be its straight chord, and the exterior equality fixes both breakpoints. Hence this minimizer gives the unique geometric image over all admissible curves.

Suppose $z_*$ were real algebraic. Then $r$ and $s$ at $z_*$ would be positive algebraic numbers. Stationarity would give
$$e^r=\frac{(1-z_*)r}{z_*s},$$
a real algebraic number. The Hermite–Lindemann theorem gives a transcendental exponential for every nonzero algebraic argument, a contradiction. Thus $z_*$, $(1-z_*)/2$ and $(1+z_*)/2$ are transcendental. The obstruction concerns the coordinates of the optimizing curve itself. [Hermite–Lindemann theorem and formal proof](https://isa-afp.org/entries/Hermite_Lindemann.html)

Starting from rational input, arithmetic operations and extraction of integer-order roots preserve algebraicity. Branches and comparisons choose among algebraic results. Even allowing arbitrary real algebraic root operations still cannot produce the breakpoint coordinates. The same example excludes an exact semialgebraic description of the curve over the real algebraic numbers: its intersection with the line $x=0$ is a singleton, and a singleton semialgebraic over a real closed field has its coordinate in that field. Thus allowing implicit polynomial descriptions of the output does not evade the obstruction.

## Verification

Lean differentiates the scalar objective and checks that its positive stationary displacement must lie outside any square-root-closed real subfield satisfying the positive-exponential exclusion. For the field of real algebraic numbers the latter premise is exactly the classical Hermite–Lindemann consequence cited above. The reduction over arbitrary curves and the uniqueness of its equality cases are proved in the write-up. [Lean certificate](StripCost.lean)
