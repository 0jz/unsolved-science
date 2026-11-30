# A 1-almost-greedy basis that fails 1-semi-greediness

Question 4 of Andrea García's *Greedy algorithms: a review and open problems* asks whether 1-almost-greediness and 1-semi-greediness are equivalent for bases of Banach and quasi-Banach spaces. The equivalence fails for the canonical Schauder basis of real `ℓ¹` under an explicit equivalent norm. [García, §4.1, Question 4](https://doi.org/10.1186/s13660-025-03254-1)

## A norm with Property (A)

Use the coefficients $c_1=0$, $c_2=1/6$, $c_3=1/3$, and $c_i=0$ for all $i>3$. For $n\ge1$, put $a_n=(n+2)/(3n)$. On real $\ell^1$ define
$$
\lVert x\rVert_*=
\sup_{A\subset\mathbb N,\ 0<|A|<\infty}
\left(a_{|A|}\sum_{i\in A}|x_i|
+\left|\sum_{i\notin A}c_i x_i\right|\right).
$$
The triangle inequality and absolute homogeneity hold for each summand in the supremum. The upper bound $\lVert x\rVert_*\le\lVert x\rVert_1$ follows from $a_n\le1$ and $|c_i|\le1/3$. Taking arbitrarily large initial segments for $A$ gives $\lVert x\rVert_*\ge\lVert x\rVert_1/3$. Consequently this is a Banach norm and the canonical unit vectors still give a Schauder basis. Taking $A=\{i\}$ shows $\lVert e_i\rVert_*=1$. This norm adapts the construction with constant tail coefficients in Albiac, Ansorena, Blasco, Chu and Oikhberg. Their construction addresses suppression unconditionality. [Albiac et al., §2](https://arxiv.org/abs/2304.05888)

Let $x\ne0$, let $M=\max_i |x_i|>0$, and let $i$ be a maximizing index outside $A$, where $n=|A|$. Inserting $i$ into $A$ changes its contribution to the supremum by at least
$$
a_{n+1}M-(a_n-a_{n+1})\sum_{j\in A}|x_j|-|c_i|M
\ \ge\left(a_{n+1}-n(a_n-a_{n+1})-\tfrac13\right)M=0.
$$
There are only finitely many maximizing indices, so the supremum is unchanged if restricted to sets $A$ containing all of them. In these terms the maximal coefficients contribute only their absolute values. Moving these coefficients to positions outside the support of the unchanged smaller coefficients, and changing their signs, leaves the norm invariant. Indeed, a permutation taking the old maximal positions to the new ones and fixing the smaller nonzero positions gives a bijection of the restricted sets $A$. It leaves the sum of magnitudes and the tail sum unchanged. The unit vector basis therefore satisfies Property (A) and is 1-almost-greedy by García's Theorem 4.19. [García, §4.1, Theorem 4.19](https://arxiv.org/html/2408.08935v2)

## A strict gap for one-term Chebyshev approximation

Take
$$
x=(101/100,1,1/5,0,\ldots).
$$
Its unique largest coefficient lies at index $1$. The one-term Chebyshev greedy approximation chooses the best scalar multiple of $e_1$. For any such multiple, use $A=\{2\}$ in the norm of the residual. The second coefficient contributes $1$, and the tail always contributes $1/15$ because $c_1=0$. Thus the Chebyshev greedy error is at least $16/15$.

The one-term approximant $(7/5)e_2$ instead gives
$$
y=(101/100,-2/5,1/5,0,\ldots).
$$
For this vector the unrestricted tail sum is zero. When a set $A$ contains a nonzero coordinate, removing any zero coordinates from $A$ only increases $a_{|A|}$ and keeps the two sums unchanged. The supremum for $y$ is thus a maximum over the seven nonempty subsets of $\{1,2,3\}$. Their values are

| $A$ | Contribution |
| --- | ---: |
| $\{1\}$ | $101/100$ |
| $\{2\}$ | $7/15$ |
| $\{3\}$ | $4/15$ |
| $\{1,2\}$ | $151/150$ |
| $\{1,3\}$ | $131/150$ |
| $\{2,3\}$ | $2/5$ |
| $\{1,2,3\}$ | $161/180$ |

Therefore $\lVert y\rVert_*=101/100<16/15$. The greedy error strictly exceeds the error of an available one-term approximant. The basis fails 1-semi-greediness, which answers Question 4 in the negative even for an infinite normalized Schauder basis of a real Banach space.

Run `python3 verify.py` to reproduce the finite calculations with exact rational arithmetic.
