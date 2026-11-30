# Exact four-point symmetry and discretization of interval colorings

For a blurred two-coloring of four equally spaced points, the least possible maximum monochromatic reflection overlap is **$5/6$ in counting measure, or $5/24$ after normalization**. Up to reflection and interchange of the colors, the only minimizer assigns the first color the probabilities
$$\left(\tfrac12,\ \tfrac12-\tfrac1{2\sqrt3},\ \tfrac12+\tfrac1{2\sqrt3},\ \tfrac12\right).$$
Banakh, Verbitsky and Vorobets gave this coloring as an upper bound in Lemma 2.7. The lower bound and rigidity answer the first case singled out by Banakh’s Problem 6.3. The 2011 survey defines $\mathrm{bms}_r(n)$ using counting measure but quotes the normalized four-point upper bound in the paragraph before the problem. The two values above specify both conventions. [2011 survey, §6](https://arxiv.org/abs/1111.1015) · [Earlier upper-bound construction](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r52)

For Problem 6.6 we give explicit error bounds from both discrete sequences to the true continuous constant. For $r$ colors the blurred normalized error is at most $13/(3rn)$. Ordinary colorings have error at most $13/(3rn)+1/(4n)+\sqrt{\log(4nr)/n}$. This makes the continuous constant computable by finite rational enumeration with a certified error. The optimal error exponents for ordinary colorings and the exact continuous constant remain open in this work. [Discretization proof](RATE.md)

For finite groups, a quantitative parity bound strengthens the known odd-order result in Question 7.7. For two colors on the additive finite field of order $q\equiv3\pmod4$, the exact largest guaranteed size of a symmetric monochromatic set is $(q+5)/4$. [Finite-group proof and prior result](GROUPS.md)

## Four points

A blurred coloring assigns probabilities $p_i$ to red and $1-p_i$ to blue at positions $i=0,1,2,3$. Extend the color weights by zero outside those positions. For a fixed color the counting overlap with reflection $i\mapsto k-i$ is $\sum_i p_i p_{k-i}$. At a fixed point this prescription uses $p_i^2$, precisely the blurred definition in the survey. Take the maximum over $k$ and both colors.

Write $x,y,z,w$ for the four red biases $2p_i-1$. Reversal swaps $y,z$ and color interchange negates both. Together these symmetries allow $z\ge |y|$. Put $H=y+z\ge0$ and $t=w+H$. Four times the maximum over both colors at reflection sums four and three, respectively, is
$$3+B,\quad B=z^2+2wy+2|t|;\qquad
4+2\big(xw+yz+|x+y+z+w|\big).$$
Because $|w|\le1$, we have $xw+|x+H+w|\ge-w(H+w)$. Thus a coloring attaining at most $5/6$ must satisfy
$$B\le \tfrac13,\qquad C=w(w+H)-yz\ge\tfrac13.$$

Suppose first $y<0$. Substituting $w=t-H$ into $B$ gives $B\ge z^2+2(1-z)|t|$. Consequently $z^2\le1/3$, $z\le2/3$, and $|t|\le1/2$. Expanding the difference gives
$$ B-C=H(z-2y)+(3y+z)t+2|t|-t^2
       \ \ge H(z-2y)+|t|/6.$$
Here $|3y+z|\le2z\le4/3$. The two necessary inequalities force $B=C$, $t=0$ and $H=0$ because $z-2y>0$. Hence $w=0$, $y=-z$ and $z^2=1/3$. The central reflection inequality now forces $x=0$.

For $y\ge0$ we have $z\ge y\ge0$. If $w\ge0$, then $B\ge2t$, so $0\le w\le t\le1/6$ and $C\le1/36$. If $w\le0\le t$, then $C\le0$. In the remaining case let $v=-t>0$. We have $H+v=-w\le1$ and $C\le v-yz$, whence $v\ge1/3+yz$. In particular $2y+y^2\le H+yz\le2/3$, so $y\le7/24$. It follows that
$$\begin{aligned}
B&=z^2-2yH+2(1-y)v\\
 &\ge 2/3-2y/3+z^2-2y^2-2y^2z\\
 &\ge 2/3-2y/3-y^2-2y^3>1/3.
\end{aligned}$$
The second inequality subtracts $(z-y)(z+y-2y^2)\ge0$, and the last bound follows by substituting $7/24$ into a decreasing polynomial. All cases with $y\ge0$ contradict the necessary bounds.

At the displayed candidate let $s=1/\sqrt3$. The seven maxima over the two colors, in increasing order of reflection sum, are $1/4,(1+s)/2,5/6,5/6,5/6,(1+s)/2,1/4$. The greatest is $5/6$. Existence and uniqueness follow. The extremal coloring also has congruent color profiles in the sense of the 2003 paper. [Structural properties of extremal asymmetric colorings](https://admjournal.luguniv.edu.ua/index.php/adm/article/view/975)

## Verification

The Lean file proves rigidity from the two necessary bias inequalities, including the reduction that eliminates the first coordinate. It also checks the odd-order arithmetic improvement. The Python program evaluates the seven upper-bound coefficients with exact quadratic-field arithmetic, checks a rational 24-cell continuous upper bound, and verifies the finite-field formula in sample prime orders. The Fourier sampling and all-orders group arguments are given in the accompanying proofs. [Lean certificate](IntervalBounds.lean) · [Exact checker](check.py)
