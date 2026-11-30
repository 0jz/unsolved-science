# Exact optimality for five anonymous users

Neely conjectures that his recursive splitting protocol minimizes the expected number of slots until exactly one user transmits. He proves the cases 1, 2, 3, 4 and 6 and singles out five as unresolved. **For five users his protocol is optimal among all allowed protocols**, including those retaining every earlier group and drawing on the entirety of each user's independent private randomness. The optimum is the value $z_5$ already computed by Neely, approximately 2.15575 slots. The new step is the converse. We also determine the exact value of the two-cohort state of sizes two and three. The all-population conjecture remains open. [Neely, introduction and §§IV–V](https://arxiv.org/pdf/2110.09638)

## The two-cohort inequality

Let $z=z_3$ be the optimal value for three initially anonymous users. Neely proved this value and attained it by splitting. If a first three-user trial uses probability q, write
$$A(q)=q^3+(1-q)^3,\qquad S(q)=3q(1-q)^2.$$
All alike gives a restart, one transmitter succeeds, and two transmitters leave a known singleton who can transmit next. Hence $z=\inf_{0<q<1}(2-A-S)/(1-A)$, and $1\le z\le Z=20303569/11355750$ by choosing $q=103/250$. In particular $2-z+(z-1)A(q)-S(q)\ge0$ throughout [0,1], including the endpoints by continuity.

In a group of two and a group of three, let their respective independent transmission probabilities be p and q. The probability that neither cohort splits and the probability of immediate success are respectively
$$Q=(p^2+(1-p)^2)A(q),\qquad S_*=2p(1-p)(1-q)^3+(1-p)^2 S(q).$$
These two events are disjoint. The following inequality holds for all $0\le p,q\le1$:
$$F(p,q,z):=2-z+(z-1)Q-S_*\ \ge 0.$$

Here is an exact certificate. Write $D(q,z)=-2(z-1)A(q)-2(1-q)^3+2S(q)$. Direct expansion gives
$$F(p,q,z)-F(0,q,z)=p[(1-p)D(q,z)+pS(q)].$$
On $81/200\le q\le 9/20$, the four Bernstein coefficients of the cubic $D(q,Z)$ are all positive, their minimum being $133190747/56778750000$. Since $D(q,z)\ge D(q,Z)$ and $F(0,q,z)\ge0$ by the three-user formula, this proves the central strip.

On each remaining strip it suffices to bound $F(p,q,Z)$, since $Q\le1$. Its bidegree is at most (2,3). On $0\le q\le81/200$, a cover by eleven dyadic subdivisions of the strip has every tensor Bernstein coefficient at least $2493951983/11628288000000$. On $9/20\le q\le1$, the full rectangle already has all coefficients at least $6630221/1009400000$. The Bernstein basis is nonnegative and sums to one. The checker reconstructs each coefficient from exact rational sample values, bisecting a rectangle if its current coefficients do not certify it. The samples determine the polynomial by its stated degree; these bounds hold on entire rectangles, including between sample points. [Exact certificate](check_drift.py) · [Lean identities and Bellman inequality](CohortBound.lean)

## From one slot to arbitrary adaptive protocols

For analysis only, condition on the finite matrix of all users' previous actions, before the first success. It fixes the public feedback at each time. Compatibility with this matrix is an intersection of separate conditions on the independent private random tapes, one per user: for each row the protocol must produce the prescribed actions on that prescribed public feedback. Conditional on any positive-probability such matrix, the tapes remain independent. Users with identical action rows have identical conditional laws. This applies to persistent private randomness, arbitrary memory and time-dependent decisions. The argument gives the users no new observations.

Group users by equal past action rows and assign a potential V. Before success take $V=z_5$ for one cohort of five, $V=z$ for two cohorts of sizes two and three, and $V=1$ otherwise. After success set $V=0$. For five users the recursion defining Neely's achievable $z_5$ is
$$z_5=\inf_{0<p<1}\frac{1+z[10p^2(1-p)^3+10p^3(1-p)^2]+5p^4(1-p)}
 {1-p^5-(1-p)^5}.$$
At a split of size two or three, users can silence the pair and run the optimal three-user protocol on the triple. At a split with four transmitters there is a known singleton. At zero or five transmitters they restart, and a single transmission finishes immediately. This proves achievability. The continuous ratio tends to infinity at both endpoints, so the interior infimum is attained.

At one cohort of five all conditional action probabilities equal p. The defining infimum gives $V\le1+\mathbb E[V_{\rm next}]$ for any p (also directly at p=0,1). At two cohorts of sizes two and three, the separate probabilities are p and q. If neither cohort splits, V stays at z; a singleton transmission finishes; every other outcome refines the partition and leaves potential one. The required one-slot bound is exactly
$$z\le 1+Qz+(1-Q-S_*),$$
proved above. In every other live state the potential one is bounded by the cost of the next slot. Iterating gives $z_5\le\mathbb E[\min(T,L)]+\mathbb E[V_L\mathbf 1_{T>L}]$ for every positive integer L, where T is the first success. Finite mean implies the bounded remainder vanishes as L grows; infinite mean already satisfies the desired inequality. Therefore every protocol has expected time at least $z_5$. Starting the same argument at the two-cohort state proves the value there is exactly $z_3$, even though both groups may transmit. ∎

## An algebraic specification of the optimum

In odds $u=q/(1-q)$, the three-user ratio is $(1+3u+6u^2+u^3)/(3u+3u^2)$. Its derivative numerator is $3(u^4+2u^3+3u^2-2u-1)$, which has exactly one positive root by Descartes' rule and its opposite endpoint signs. This specifies z exactly.

In odds $t=p/(1-p)$, the five-user ratio is
$$\frac{1+5t+10(1+z)t^2+10(1+z)t^3+10t^4+t^5}{5t+10t^2+10t^3+5t^4}.$$
Swapping p and 1−p preserves the denominator and the two middle terms in the original probability expression. The four-transmitter term favors p<1/2. To see the optimum is unique, write H for numerator derivative times denominator minus numerator times denominator derivative in the odds formula. For $t=v/(1+v)$, the coefficients in increasing degree of $(1+v)^8 H(v/(1+v))$ are affine functions of z. At z=1 and z=2 respectively they are
```
-5  -60  -260  -500  -275   540  1080   780  225
-5  -60  -210  -100   975  2440  2480  1180  225
```
Throughout $1\le z\le2$ there is exactly one sign change. Thus there is a single critical point on 0<t<1, with the derivative changing from negative to positive. The reflected half-interval cannot improve on it. This selects the optimizing algebraic value unambiguously. Neely's reported numerical optimizer p≈0.238640 and value 2.15575 are values of this formula; their optimality over all protocols is what the lower bound establishes.
