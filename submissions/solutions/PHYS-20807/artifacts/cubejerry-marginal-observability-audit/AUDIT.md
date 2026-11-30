# PHYS-20807: a matching energy histogram does not identify the dynamics

Contribution: **spec audit**, by `CubeJerry`.

This audit supplies an exact four-state counterexample to accepting a matching
one-time energy distribution as evidence for a stronger dynamical claim. It
also gives a path observable that identifies the unknown switching rate within
the specified model. It is not a solution of Cohen's general question, an
approved milestone, or a claim that the underlying Markov-chain facts are new.

## 1. The distinct acceptance issue

The preceding [merged audit, PR #602](https://github.com/Okidoki9903/unsolved-science/pull/602),
`PHYS-20807/cubejerry-dynamics-statistics-spec-audit`, supplied an example whose
energy marginal differs from the frozen-equilibrium mixture. This contribution
acknowledges that audit and addresses a different failure: **the complete
energy marginal can be exactly correct while the proposed conditional
equilibrium law is wrong and the path statistics remain unidentified**.

This distinction matters for a claim about dynamics, conditional equilibrium,
currents, or path statistics. If a task asks solely for the energy marginal,
an exact marginal match is a valid answer. The error is promoting that answer
into a stronger claim without a separating observable or identifiability proof.

The current brief, inspected on 2026-11-30, still has no fixed theorem,
registered verifier, or approved milestone for PHYS-20807. That generic defect
is already documented in #602; this audit does not claim it again.

### Source and prior work

The supplied [2005 source](https://doi.org/10.1007/BF02704573) was read in full.
Section 4, pp. 638-639, discusses the dynamics represented by the mixing law
and correlation observables, with local relaxation faster than environmental
change. The present model fixes the generator and shows why the observation
map must also be stated. Its joint discrepancy tends to zero as switching
slows, consistently with the source's scale assumption.

The relevance of temporal information and fluxes is established prior work.
[From time series to superstatistics](https://doi.org/10.1103/PhysRevE.72.056133)
([preprint](https://arxiv.org/abs/cond-mat/0507411)) studies relaxation and
environment time scales and correlation information. [Generalized
superstatistics of nonequilibrium Markovian systems](https://doi.org/10.1016/j.physa.2009.07.038)
([preprint](https://arxiv.org/abs/0706.0829)) treats stationary probabilities
and flux distributions. The contribution here is an exact regression family,
its two-environment algebra, and a proposed acceptance test.

## 2. A thermal model with integer local rates

Use ordered states $(A,0),(A,1),(B,0),(B,1)$, energy $E(x)=x$, unit Boltzmann
constant, and row-vector probabilities. Local upward/downward rates are $(2,4)$
in $A$ and $(1,5)$ in $B$. Environment switches preserve the internal state,
have rate $e>0$ in both directions, and do not depend on that state. In fixed
time units the generator is

$$
Q_e=\begin{pmatrix}
-2-e&2&e&0\\
4&-4-e&0&e\\
e&0&-1-e&1\\
0&e&5&-5-e
\end{pmatrix}.
$$

The frozen laws $\mu_A=(2/3,1/3)$ and $\mu_B=(5/6,1/6)$ satisfy detailed
balance. They are Gibbs laws at positive inverse temperatures $\log2$ and
$\log5$. The code uses their rational Boltzmann factors $1/2$ and $1/5$;
it never numerically evaluates a logarithm or exponential. Both local total
relaxation rates are $6$. The environment weights are $(1/2,1/2)$.

The unique stationary law for $e>0$ is

$$
\pi_e=\frac{(8+3e,\;4+e,\;10+3e,\;2+e)}{24+8e}.
$$

Normalization and $\pi_eQ_e=0$ are checked coefficient by coefficient over
$\mathbb Q[e]$. Every numerator and the denominator is positive. Section 5
gives a symbolic determinant certificate for uniqueness of the normalized
stationary solution. The positive rates on a connected square also imply
irreducibility, so standard finite continuous-time chain theory gives
convergence to this law.

## 3. An exact marginal match hides a current

The frozen joint mixture is $\rho=(1/3,1/6,5/12,1/12)$. For every $e>0$,

$$
\Pr_{\pi_e}(X=1)=\frac{6+2e}{24+8e}=\frac14
=\frac12\left(\frac13+\frac16\right)=\Pr_\rho(X=1).
$$

Thus **every one-time observable depending only on internal energy** has the
same stationary expectation. Extra moments do not resolve the ambiguity,
since $X$ takes only the values $0$ and $1$. Nevertheless,

$$
\rho Q_e=\frac e{12}(1,-1,-1,1)\ne0,
$$

and

$$
\pi_e-\rho=\frac{e}{24(3+e)}(1,-1,-1,1),\qquad
d_{\rm TV}(\pi_e,\rho)=\frac{e}{12(3+e)}>0.
$$

Orient the cycle as $A0\to A1\to B1\to B0\to A0$. On each oriented edge,
the forward stationary probability flux minus the reverse flux equals

$$
J_e=\frac{e}{4(3+e)}>0.
$$

The forward/reverse rate-product ratio is exactly
$(2\cdot e\cdot5\cdot e)/(4\cdot e\cdot1\cdot e)=5/2$.
The full process therefore violates detailed balance despite its
equilibrium-looking energy marginal. Under the local-detailed-balance
reservoir interpretation, the cycle affinity is $\log(5/2)$ and stationary
entropy production is $J_e\log(5/2)>0$. The code certifies the rational
current and rate ratio; the logarithmic thermodynamic interpretation is an
analytical consequence, not a floating-point calculation.

## 4. A path measurement repairs identifiability in this model

Let $N_X(t)$ count internal flips during a stationary trajectory of duration
$t$, excluding environment switches. Integrating the stationary jump intensity
gives, for every $t>0$,

$$
A_e=\frac{\mathbb E_{\pi_e}[N_X(t)]}{t}
=2\pi_e(A0)+4\pi_e(A1)+\pi_e(B0)+5\pi_e(B1)
=\frac{26+9e}{12+4e}.
$$

This is an expected count, not a claim that a realized random count equals its
expectation. The activity is strictly increasing and has an exact inverse:

$$
A_e=\frac94-\frac1{4(3+e)},\qquad
\frac{13}{6}<A_e<\frac94,\qquad
e=\frac{12A_e-26}{9-4A_e}.
$$

Hence exact activity identifies $e$ when the local rates and symmetric,
state-independent switching structure are known. The script checks the inverse
identity, positive derivative numerator, and endpoint inequalities after
clearing positive denominators. This does not provide finite-data error bars
or identify an arbitrary unknown microscopic model.

For a temporal covariance, put $g=X-1/4$ and
$h=\mathbf1_{\{A\}}-1/2$. Direct multiplication gives

$$
Q_eg=-6g+h,\qquad Q_eh=-2eh,
$$

with $\mathbb E_{\pi_e}[g^2]=3/16$ and
$\mathbb E_{\pi_e}[gh]=1/[8(3+e)]$. Therefore the stationary covariance
$C_e(t)=\mathbb E_{\pi_e}[g(X_0)g(X_t)]$ obeys

$$
C'_e(0+)=-\frac{26+9e}{24+8e}=-\frac{A_e}{2}.
$$

The same identities show a stronger ambiguity. If the environment initially
has marginal $(1/2,1/2)$, its marginal remains stationary even when correlated
with the internal state. Then $m(t)=\Pr(X_t=1)$ satisfies

$$
m'(t)=\frac32-6m(t),\qquad
m(t)=\frac14+\left(m(0)-\frac14\right)\exp(-6t),
$$

independently of $e$. All one-time population relaxation curves with the same
initial mean therefore coincide under this condition. Flip counts and temporal
correlations retain information lost by these curves. This does not assert
that the projected internal process is Markovian.

| Quantity | $e=1$ | $e=2$ |
|---|---:|---:|
| Stationary joint law | $(11,5,13,3)/32$ | $(7/20,3/20,2/5,1/10)$ |
| Excited-state marginal | $1/4$ | $1/4$ |
| Joint TV distance from $\rho$ | $1/48$ | $1/30$ |
| Oriented current | $1/16$ | $1/10$ |
| Internal flip activity | $35/16$ | $11/5$ |
| Covariance derivative at zero | $-35/32$ | $-11/10$ |

The activity difference is $1/80$; the covariance-derivative difference in
the order $e=2$ minus $e=1$ is $-1/160$.

## 5. Complete algebra for two environments and two internal states

Let $r_A,r_B>0$ be local relaxation rates and $0<q_A,q_B<1$ frozen excited
probabilities. The local upward/downward rates are $(r_iq_i,r_i(1-q_i))$.
Environment rates are $a>0$ from $A$ to $B$ and $b>0$ in reverse. Define

$$
D=r_Ar_B+r_Ab+r_Ba,\qquad H=(a+b)D>0.
$$

The environment weights are $\nu_A=b/(a+b)$ and $\nu_B=a/(a+b)$.
The stationary law is $(n_{A0},n_{A1},n_{B0},n_{B1})/H$, with

$$
\begin{aligned}
n_{A0}&=b\{r_A(1-q_A)(r_B+b)+ar_B(1-q_B)\},\\
n_{A1}&=b\{r_Aq_A(r_B+b)+ar_Bq_B\},\\
n_{B0}&=a\{r_B(1-q_B)(r_A+a)+br_A(1-q_A)\},\\
n_{B1}&=a\{r_Bq_B(r_A+a)+br_Aq_A\}.
\end{aligned}
$$

The factorization makes positivity explicit. The script checks $\sum n=H$
and $nQ=0$ as identities in six indeterminates. The determinant of the matrix
formed by the first three rows of $Q^\mathsf T$ and a final row of ones is
exactly $-H\ne0$. The fourth stationary equation follows from the generator
row sums. This gives a unique normalized stationary solution over the domain.

Let $m=\pi(A1)+\pi(B1)$ and $m_0=\nu_Aq_A+\nu_Bq_B$. Exact subtraction gives

$$
\boxed{m-m_0=\frac{ab(r_A-r_B)(q_A-q_B)}H.}
$$

The joint excited-state discrepancies and oriented current are

$$
\pi(A1)-\nu_Aq_A=-\frac{abr_B(q_A-q_B)}H,\qquad
\pi(B1)-\nu_Bq_B=\frac{abr_A(q_A-q_B)}H,
$$

$$
J=\frac{abr_Ar_B(q_A-q_B)}H.
$$

Thus the internal marginal equals the frozen mixture **if and only if**
$r_A=r_B$ or $q_A=q_B$. The full joint law equals the frozen joint mixture
**if and only if** $q_A=q_B$. Equal local relaxation rates permit an exact
marginal match at different temperatures while hiding a joint discrepancy
and current. The fixture specializes to $(6,6,1/3,1/6,e,e)$.

The prior audit's unequal-relaxation example is recovered at
$(3,5,1/3,1/5,1,1)$, giving the previous marginal gap $-2/345$.
This is a regression link, not a second claim for that result.

## 6. Proposed acceptance wording and regression cases

Fix the evolution law and explicitly state the observation map. The acceptance
relation must distinguish the following targets:

| Claimed target | Required evidence |
|---|---|
| Internal stationary energy law | Exact marginal and its derivation from the fixed model; no claim of dynamical identification follows automatically. |
| Conditional equilibrium or full joint law | The conditional/joint relation and stationary residual, with approximation scale and error bound when relevant. |
| Identification of dynamical parameters | A fixed parameter class and injective observation map, or an explicit remaining equivalence class. |
| Currents or path behavior | The named observable, such as a current, lag covariance, or jump-count activity, derived from the fixed dynamics. |

Concrete finite regression requirements are:

1. Both $e=1$ and $e=2$ pass a marginal-only target with answer $(3/4,1/4)$.
2. The frozen joint candidate $\rho$ fails an exact finite-rate joint target
   at either rate, despite passing the marginal target.
3. A claim to identify $e$ from the energy histogram or the population
   relaxation curve with stationary initial environment alone fails.
4. The activity observation recovers $e=1$ from $35/16$ and $e=2$ from $11/5$
   within the specified family.
5. Zero-current and switching-independent covariance claims fail.

These are proposed finite regression targets for scientific review, not
catalog milestones or replacements for Cohen's general problem. The catalog
and repository tools, scripts, schemas, workflows and verifiers are unchanged.

## 7. Reproduction and verification boundary

From the repository root:

```bash
python submissions/solutions/PHYS-20807/artifacts/cubejerry-marginal-observability-audit/exact_checks.py
python -O submissions/solutions/PHYS-20807/artifacts/cubejerry-marginal-observability-audit/exact_checks.py
python tools/unsolved.py check submissions/solutions/PHYS-20807/cubejerry-marginal-observability-audit.json
python scripts/verify_submissions.py submissions/solutions/PHYS-20807/cubejerry-marginal-observability-audit.json
```

The first two commands emit identical JSON matching `exact_results.json`.
They use Python 3.10+ standard-library integer and rational arithmetic only.
Checks cover polynomial stationarity, normalization and determinants, current
and observable identities, and activity inversion. Eight positive rational
switching rates are independently solved by Gaussian elimination and complete
directed spanning-tree enumeration. Four additional parameter controls cover
equal temperatures, unequal relaxation, asymmetric switching and rational
rates. Deliberately wrong stationary laws, a perturbed generator, zero current
and an incorrect common covariance slope are rejected.

Coefficient identities apply to all real parameters in the stated domain;
rational test points are additional implementation checks. Positivity and
identifiability use the displayed factorizations and elementary algebra.
The continuous-time interpretation and ordinary mathematical derivation are
documented here. No Lean or Coq formalization is claimed.

Repository checks validate schema, catalog, paths and duplicate-claim rules.
They do not execute this Python certificate or verify the general physical
frontier. Maintainer scientific review remains necessary. This does not
resolve the source's nonequilibrium entropy or Navier-Stokes questions or
assess their complete present-day literature status. The supplied PDF is
not redistributed.
