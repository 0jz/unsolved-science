# When outsider actions preserve truthful coalitional best responses

**SOC-20014 · Section 4 · Independent types inside a coalition**

A coalition with at least two members and independent member types can implement every welfare-maximizing best response using Bayesian incentive-compatible, exactly balanced transfers based on its reports if and only if the outsiders’ action distribution is independent of the coalition’s joint type. The equivalence is uniform over finite private-value stage-payoff games for a fixed information structure. When independence fails, there are private-value payoffs with a unique optimal decision at each type profile and a two-report incentive contradiction even if transfers need not balance. A full-support, pairwise-independent example has best-response worth $5/4$ and maximum incentive-compatible worth $1$.

## Model and source question

Forges and Serrano’s 2013 survey asks how the independent-private-values assumptions in Biran and Forges’s coalitional equilibrium analysis can be relaxed. Biran and Forges’s Proposition 1 fixes the outsiders’ strategy. It asserts that a coalition’s welfare-maximizing best response has a Bayesian incentive-compatible implementation with exactly balanced transfers depending on the coalition’s reported profile. The result below keeps that timing, transfer domain, and the underlying private-value assumption. It characterizes the permissible dependence on the outsiders when types inside the coalition remain mutually independent. [Forges and Serrano, §4, DOI](https://doi.org/10.1142/S0219198913400094) · [Authors’ working paper, §4](https://economics.brown.edu/sites/default/files/papers/2011-15_paper.pdf) · [Biran and Forges, §2.2, Proposition 1](https://www.econstor.eu/bitstream/10419/38961/1/629488525.pdf)

Let $S$ be the focal coalition, with $n=|S|\ge 2$. Each member $i$ has finite types $T_i$, with full-support product marginal $q_S=\bigotimes_{i\in S}q_i$, and finite actions $D_i$. Write $v_i(t_i,d,y)$ for member $i$'s stage utility, with $d\in D_S=\prod_{i\in S}D_i$ the internal action profile and $y\in Y$ the finite outsiders’ action profile. Stage values are private because $v_i$ depends on the true type profile only through $t_i$. Dependence on others’ actions is allowed. Fix the outsiders' behavior and let $K(y\mid t)$ be its distribution conditional on the coalition’s **true** type profile $t$. Outsiders’ actions are drawn independently of the coalition mechanism, conditional on $t$.

A best response $f:T_S\to D_S$ chooses a maximizer of

$$
W_t(d)=\sum_{i\in S}\sum_{y\in Y}K(y\mid t)v_i(t_i,d,y)
$$

at each $t$. Transfers $m_i(r)\in\mathbb R$ depend on the coalition’s reported profile $r$. Exact balance means $\sum_i m_i(r)=0$ for every $r$. Bayesian incentive compatibility (BIC) compares truth with every unilateral report, holding other members truthful and integrating over their types and the outsiders’ actions conditional on the deviator’s true type. Members commit ex ante, as in Proposition 1.

## Exact condition for fixed outsider behavior

Fix $T_i,q_S,Y,K$ as above. The following are equivalent.

1. For every choice of finite internal action sets and private-value stage payoffs, every best response $f$ admits BIC report-dependent transfers that balance at each report profile.
2. $K(\cdot\mid t)$ is constant on $T_S$.

**Sufficiency.** If $K$ is constant, set $u_i(t_i,d)=\sum_y K(y)v_i(t_i,d,y)$. Then $f(t)$ maximizes $\sum_i u_i(t_i,d)$ at every $t$. Define

$$
A_i(s)=\sum_{t_{-i}}q_{-i}(t_{-i})\sum_{j\ne i}u_j(t_j,f(s,t_{-i})),\qquad
m_i(r)=A_i(r_i)-\frac{1}{n-1}\sum_{j\ne i}A_j(r_j).
$$

The transfer sum is zero at each $r$. Conditional on true type $t_i$, the expected payoff from $s$ is

$$
\sum_{t_{-i}}q_{-i}(t_{-i})\sum_{j\in S}u_j(t_j,f(s,t_{-i}))
-
\frac{1}{n-1}\sum_{j\ne i}\mathbb E_{q_j}[A_j(T_j)],
$$

where the $j=i$ utility uses the fixed true type $t_i$. Truth maximizes the total utility for every $t_{-i}$ in the first term. The second term is independent of $s$. This is the expected-externality transfer construction applied after integrating out the outsiders. [d’Aspremont and Gérard-Varet, *Bayesian Incentive Compatible Beliefs*](https://www.di.ens.fr/~aspremon/Claude/PDFs/dAsp82a.pdf)

**Necessity.** Suppose $K$ varies. Connect two profiles with different distributions by changing one coordinate at a time. Along some edge the distribution changes. Thus there are a member $i$, types $a,b\in T_i$, a context $h\in T_{-i}$, and an outsider action $y^*$ such that

$$
p_a=K(y^*\mid a,h)>p_b=K(y^*\mid b,h).
$$

Choose $c\in(p_b,p_a)$ outside the finite set $\{K(y^*\mid s,h):s\in T_i\}$, and choose $0<\delta<\min\{p_a-c,c-p_b\}$. Fix another member $j\ne i$. Member $i$ has a binary action $x\in\{0,1\}$, and every other member $k$ chooses an action $z_k\in T_k$. Let $z$ denote those other actions. Define

$$
v_i(s,x,z,y)=x\begin{cases}
-\delta & s=a,\\
\delta & s=b,\\
0 & \text{otherwise},
\end{cases}
$$

$$
v_k(s,x,z,y)=-4\,\mathbf 1_{\{z_k\ne s\}}\quad(k\notin\{i,j\}),
$$

$$
v_j(s,x,z,y)=-4\,\mathbf 1_{\{z_j\ne s\}}+
x\begin{cases}
\mathbf 1_{\{y=y^*\}}-c & z=h,\\
-2 & z\ne h.
\end{cases}
$$

Choosing $z=t_{-i}$ and $x=0$ gives aggregate payoff zero at every true profile. Any incorrect $z$ loses at least $4$, and the entire $x$-term is bounded in magnitude by $2+\delta<3$. Thus every maximizing decision has $z=t_{-i}$. With correct $z$, the contribution of $x=1$ relative to $x=0$ is strictly negative outside $h$. In $h$ it is positive for $a$, negative for $b$, and nonzero for every other type by choice of $c$. The best response is unique everywhere, with $x(a,h)=1$ and $x(b,h)=0$ and both these types choosing $x=0$ outside $h$.

Let $M_i(s)=\mathbb E_{q_{-i}}[m_i(s,T_{-i})]$. Independence inside $S$ gives the same distribution $q_{-i}$ for true type $a$ and true type $b$. For true type $a$, reporting $b$ gains $\delta q_{-i}(h)$ in stage utility. For true type $b$, reporting $a$ gives the same gain. The two truthful-report inequalities therefore require

$$
M_i(a)-M_i(b)\ge\delta q_{-i}(h),\qquad
M_i(b)-M_i(a)\ge\delta q_{-i}(h).
$$

Their sum gives $0\ge 2\delta q_{-i}(h)>0$, a contradiction. This argument holds with transfers of arbitrary magnitude and without a balance requirement. Randomized best responses also fail because the optimizing action is unique in every state.

### Condition in terms of the common prior

For a fixed common prior with product marginal inside $S$, the uniform guarantee over all finite private-value games and all outsider strategies holds exactly when $T_S$ and $T_{-S}$ are independent. Type-block independence implies constancy of $K$ under any outsider strategy. Conversely, let every outsider choose a type label and receive one for its own correct label and zero otherwise. Each outsider coalition then uniquely maximizes its payoff by choosing its true componentwise labels, regardless of $S$'s strategy. Their action profile equals $T_{-S}$. If the type blocks are dependent, this equilibrium strategy makes $K$ vary. The necessity construction gives the unique best response of $S$ and the resulting coalitional equilibrium cannot be made BIC with report-dependent transfers.

## Full-support pairwise-independent example and exact worth

Take $S=\{1,2\}$. Let $T_1,T_2$ be independent fair bits and $T_3=T_1\oplus T_2\oplus E$, where $\oplus$ is addition modulo two and $E$ is independent with $\Pr(E=1)=1/4$. Every pair of types is independent, every profile has positive probability, and $T_3$ depends on $(T_1,T_2)$. Player 1 chooses a bit $x$, player 2 has one action, and player 3 chooses a bit $y$. Payoffs are

$$
v_1=-\mathbf 1_{\{x=T_1\}},\qquad
v_2=3\mathbf 1_{\{x=T_2\oplus y\}},\qquad
v_3=\mathbf 1_{\{y=T_3\}}.
$$

Player 3 uniquely chooses $y=T_3$. In every coalition state, $x=T_1$ yields conditional welfare $5/4$, whereas $x\ne T_1$ yields $3/4$. The unique best response hence has worth $5/4$. Both types of player 1 gain one in stage utility by claiming the opposite bit. Their expected transfer differences cancel, yielding a two-report cycle gap of $2$.

For any randomized direct decision rule, let $P_s$ be the probability that $x=1$ given report $s$ by player 1, averaging over truthful $T_2$ and mechanism randomization. Player 1’s interim utilities before transfers are $P_s-1$ for true type 0 and $-P_s$ for true type 1. The sum of their two BIC inequalities requires $P_0\ge P_1$. Under truth,

$$
\Pr(x=T_1)=\frac{1-P_0+P_1}{2}\le\frac12.
$$

Expected coalition worth is $3/4+\Pr(x=T_1)/2$ and hence at most $1$. The constant action $x=0$ with zero transfers attains $1$ and is BIC for both members. The exact loss in optimal worth is $1/4$.

## Reduction for a specified best response

An instance can have a BIC best response even when $K$ varies. For a specified finite decision rule $f$, let $V_i(t,s)$ be member $i$'s expected stage utility at true type $t$ from report $s$, using the true type profile in $K$. For each member, make a directed graph with an edge $s\to t$ of length $V_i(t,s)-V_i(t,t)$. BIC requires $M_i(t)\ge M_i(s)+V_i(t,s)-V_i(t,t)$. Such interim transfer numbers exist exactly when no directed cycle has positive total length. Necessity follows by summing around the cycle. For sufficiency, take maximum path weights from a new source with zero-length edges to every vertex. Paths can omit cycles of nonpositive weight, so each maximum is finite and the edge inequalities hold. Implement those interim numbers up to constants by setting

$$
m_i(r)=M_i(r_i)-\frac{1}{n-1}\sum_{j\ne i}M_j(r_j).
$$

The transfers sum to zero pointwise. Independence of member types makes the second term an interim constant independent of $i$'s report and true type. Thus the feasibility test is a positive-cycle test for each member, even when outsiders’ behavior depends on the joint coalition type.

## Prior work and scope

The affirmative implication comes from expected-externality transfers. The cycle test is the usual difference-constraints implementation argument, here applied after averaging over the outsiders according to the **true** coalition types. D’Aspremont, Crémer and Gérard-Varet study balanced transfers and efficient implementation through conditions on beliefs about reporting participants’ own type profiles. Jehiel and Moldovanu derive compatibility conditions for efficient implementation with interdependent valuations. The obstruction above arises with independent types among the reporting members. Outsiders’ actions make their averaged payoffs interdependent even though the underlying stage utilities have private values. [Biran and Forges, published article](https://doi.org/10.1016/j.geb.2011.01.009) · [D’Aspremont, Crémer and Gérard-Varet, *Correlation, Independence, and Bayesian Incentives*](https://publications.ut-capitole.fr/id/eprint/2376/1/Cremer_2376.pdf) · [Jehiel and Moldovanu, *Efficient Design with Interdependent Valuations*](https://onlinelibrary.wiley.com/doi/full/10.1111/1468-0262.00240)

Forges and Orzach establish core stability and truthful implementation for selected common-value second-price auctions with connected information partitions. The criterion here instead quantifies over all finite private-value payoffs for a fixed outsider-action distribution. The source-linked contribution is the necessity construction for every nonconstant outsider kernel, together with the pairwise-independent instance and sharp welfare calculation. The literature checked did not establish this kernel criterion. Correlated types within the focal coalition, transfers contingent on outsider actions, interim participation, and existence of the partition-form core remain outside the theorem’s scope. The theorem is a candidate reduction for SOC-20014. [Forges and Orzach, *Core-Stable Rings in Second Price Auctions with Common Values*](https://www.sciencedirect.com/science/article/pii/S0304406811001145)

## Reproduction

Run `python3 jakeybakeypants-check-outsider-kernel.py` from the artifact directory. The standard-library checker verifies rational instances of the theorem, evaluates the constructed deviation cycle, and certifies the upper bound and attainable worth in the pairwise-independent example. The theorem for arbitrary finite inputs follows from the proof.
