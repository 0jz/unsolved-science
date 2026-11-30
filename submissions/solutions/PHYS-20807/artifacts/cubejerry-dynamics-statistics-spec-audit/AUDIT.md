# PHYS-20807: specify the dynamics before accepting a statistical law

Contribution: **spec audit**, by `CubeJerry`.

This contribution identifies a missing mathematical target and supplies exact
regression examples for a repaired specification. It does **not** claim to solve
the general dynamics-to-statistics problem, disprove superstatistics, or establish
a new statistical-mechanics result.

## 1. What the current record actually specifies

The repository was inspected at commit
`ffe42e87a2043b881dbd2ebd2308c320010bc6bf`. The PHYS-20807 entry in
[`web/data/shards/physical-sciences.json`](https://github.com/Okidoki9903/unsolved-science/blob/ffe42e87a2043b881dbd2ebd2308c320010bc6bf/web/data/shards/physical-sciences.json)
is a literature-derived record (`source_type: openalex_literature`). Its statement
provides bibliographic context and invites formalization. It does not name a
state space, equations of motion, probability measure, observable, quantified
conclusion, or success criterion.

The advertised adapter is `exact_numeric_verifier`, but the advertised directory
`verifiers/pending/phys-20807` does not exist and PHYS-20807 has no entry in
`VERIFIER_MAP`. The brief expressly says that there is no machine verifier. No
milestones or earlier PHYS-20807 submissions were present at the inspected commit.
The matching catalog entry and verifier observations are recorded in the payload.

The defect is therefore semantic as well as operational: there is no fixed
proposition against which a submitted theorem or exact calculation can be judged.
A correct identity about a contributor-selected model is insufficient evidence
for resolving this catalog entry. This is a risk for scientific review, not an
allegation that the repository automatically awards a solution after a schema
check; its documented workflow still requires a maintainer.

## 2. Full-source review: the catalog conflates several questions

The complete nine-page [2005 source](https://doi.org/10.1007/BF02704573) was read
from a supplied PDF, including visual inspection of the mathematical passages.
The paper presents several related research questions, rather than selecting
one exact numerical task:

| Location in the source | Question or assumption | Consequence for this catalog entry |
|---|---|---|
| Section 2, p. 637 | Extension of equilibrium entropy ideas to nonequilibrium; distinction between entropy content and entropy production/transfer. | A theorem about a stationary probability vector does not settle a nonequilibrium entropy question. |
| Section 4, pp. 638-639 | The physical origin of the mixing law $f(\beta)$ and the dynamical information it represents. | Evaluating an integral with an assumed $f$ is not deriving $f$ from microscopic dynamics. |
| Section 4, p. 638 | Local relaxation time $\tau$ is much shorter than environment time $T$, and observation time satisfies $t\gg T$. | Preserve these scale assumptions and specify limits or finite-scale errors. |
| Section 5, item 3, p. 641 | Connection between superstatistical turbulence models and the Navier-Stokes description. | A finite Markov-chain identity supplies neither a fluid limit nor that connection. |

The catalog does not select among these targets. This audit does not assess the
current literature status of every question raised in 2005.

The source's reference [23], [*Superstatistics*, arXiv:cond-mat/0205097v2](https://arxiv.org/abs/cond-mat/0205097v2),
was also read in full. Its PDF page 4 discusses normalization conditions and
page 10 distinguishes averaging before and after local normalization. These
are established assumptions. The examples below illustrate their importance
for a repaired catalog specification; they do not refute either paper with
its assumptions retained.

## 3. Exact witness: local equilibria and environment weights are insufficient

Consider a continuous-time Markov chain on the ordered states
$(a,0),(a,1),(b,0),(b,1)$. Environment switches preserve the second coordinate
and occur at rate $\varepsilon>0$ in either direction. Within either environment,
the upward rate is 1; the downward rate is 2 in $a$ and 4 in $b$. With row-vector
probabilities, the generator is

$$
Q_\varepsilon=
\begin{pmatrix}
-1-\varepsilon&1&\varepsilon&0\\
2&-2-\varepsilon&0&\varepsilon\\
\varepsilon&0&-1-\varepsilon&1\\
0&\varepsilon&4&-4-\varepsilon
\end{pmatrix}.
$$

The frozen equilibrium laws are $p_a=(2/3,1/3)$ and $p_b=(4/5,1/5)$.
Detailed balance holds: $(2/3)1=(1/3)2$ and $(4/5)1=(1/5)4$.
For energies $(0,1)$ and unit Boltzmann constant, these are Boltzmann laws at
inverse temperatures $\log 2$ and $\log 4$. The code uses the exact factors
$1/2$ and $1/4$, never numerical logarithms or exponentials.

The unique stationary distribution for positive $\varepsilon$ is

$$
\pi_\varepsilon=
\frac{(10+6\varepsilon,\;5+2\varepsilon,\;12+6\varepsilon,\;3+2\varepsilon)}
{30+16\varepsilon}.
$$

The script checks the normalization and stationarity identities coefficient by
coefficient in $\mathbb{Q}[\varepsilon]$. It also checks positive stationary
numerators and denominator, nonnegative off-diagonal rates, and strong
connectivity of the positive-rate graph. Thus the identities hold throughout
the positive real parameter domain, rather than just at sampled parameter
values. The standard finite irreducible-chain theorem supplies uniqueness;
this is an exact algebraic certificate, not a Lean formalization of that theorem.

For every positive switching rate the environment marginal is $(1/2,1/2)$.
The mixture of the frozen equilibria predicts

$$
p_{\mathrm{mix}}(1)=\tfrac12(\tfrac13+\tfrac15)=\frac4{15}.
$$

The actual stationary marginal instead satisfies

$$
p_\varepsilon(1)=\frac{4+2\varepsilon}{15+8\varepsilon},\qquad
p_\varepsilon(1)-p_{\mathrm{mix}}(1)
=-\frac{2\varepsilon}{15(15+8\varepsilon)}.
$$

At $\varepsilon=1$, $\pi_1=(8/23,7/46,9/23,5/46)$ and the excited-state
probability is $6/23$. The difference from $4/15$ is exactly $2/345$.
The full frozen joint mixture
$\nu=(1/3,1/6,2/5,1/10)$ also fails stationarity directly:

$$
\nu Q_\varepsilon=\frac{\varepsilon}{15}(1,-1,-1,1).
$$

Both the local laws and environment weights stay fixed while the stationary
marginal changes with the switching rate. A task that supplies only those laws
and weights has not specified its answer.

The discrepancy tends to zero as $\varepsilon\downarrow0$. This is consistent
with slow-environment averaging. The order of limits matters: first reaching
the stationary law at each positive $\varepsilon$ and then taking this limit
gives $4/15$. If switching is set to zero first and the initial law is the frozen
equilibrium in environment $a$, the excited probability stays $1/3$. The code
checks the distinct zero-switching stationary laws explicitly.

This is a finite stochastic model. It does not purport to derive statistics
from the deterministic Hamiltonian dynamics of an isolated macroscopic system.
The intended model class must be fixed before either claim is evaluated.

## 4. Exact witness: normalization order changes the answer

Use the same energies and inverse temperatures, with weights $(1/2,1/2)$.
The unnormalized local vectors are $(1,1/2)$ and $(1,1/4)$, with respective
partition functions $3/2$ and $5/4$.

| Prescribed operation | Probability vector | Excited probability |
|---|---|---|
| Average the raw vectors, then normalize (type A) | $(8/11,3/11)$ | $3/11$ |
| Normalize each vector, then average (type B) | $(11/15,4/15)$ | $4/15$ |

The excited probabilities differ by $1/165$. Reweighting the type-A mixing
weights in proportion to $(f_a/Z_a,f_b/Z_b)$ gives $(5/11,6/11)$ and reproduces
the type-B result exactly. The script checks both the mismatch and the repaired
identity. These operations follow the distinction already made in the related
primary paper; the contribution is a concrete regression case, not that
distinction itself.

A repaired task must identify the reference measure or density of states,
local partition functions, and what its mixing weights represent.

## 5. Exact witness: invariance is weaker than time-ensemble equivalence

Let a deterministic system on four states have permutation $T=(0\;1)(2\;3)$.
The uniform measure is invariant. For $A=\{0,1\}$, its ensemble probability is
$1/2$, while the infinite-time visit frequencies from initial states $0,1,2,3$
are respectively $(1,1,0,0)$.

The script checks invariance and enumerates each entire two-cycle. These are
exact infinite-time frequencies because the indicator is constant on each
orbit. The example shows that a stationary or invariant law alone cannot imply
a claim about time averages from each initial state. It does not challenge an
ergodic theorem with its hypotheses present.

## 6. Proposed specification repair

Keep PHYS-20807 flagged `community_audit_needed` until a domain maintainer has
selected a mathematical target from the complete source and reviewed its
connection to the physical question. The current general entry can remain a
research topic, but a solution should refer to a fixed, versioned child
statement. Do not infer that the frontier is solved or obsolete from these
elementary witnesses.

The revised statement must fix all of the following before accepting candidates:

| Field | Required content |
|---|---|
| Dynamics | State space, evolution equations or generator, parameters, boundary conditions, and admissible physical model class. |
| Probability | Reference measure, initial ensemble or initial-state quantifiers, and any claimed invariant law. Derive the role of a mixing law rather than freely selecting it to fit the conclusion. |
| Observable and conclusion | Named observables; distinguish stationarity, uniqueness, convergence in distribution, time averages, and a finite-time error bound. |
| Limits | Explicit order of long-time, thermodynamic, and slow-environment limits, with parameter domains and a convergence sense. |
| Assumptions | State ergodicity, local equilibration, integrability, and scale separation when required. Do not assume the conclusion as a hypothesis. |
| Acceptance | A fixed theorem signature or certificate relation, a reviewed correspondence to the physical target, and a functioning checker. Separate algebraic validity from physical relevance and novelty. |

### A fully specified regression target available now

For the particular generator in section 3, an exact candidate is a common
denominator $d\in\mathbb{Q}[\varepsilon]$ and four numerator polynomials
$n_i\in\mathbb{Q}[\varepsilon]$. Acceptance requires

$$
\sum_i n_i=d,\qquad nQ_\varepsilon=0,\qquad
d(\varepsilon)>0,\quad n_i(\varepsilon)\geq0
\quad\text{for every }\varepsilon>0.
$$

The fixed output observable is $(n_1+n_3)/d$ in zero-based state order; the
comparison target is $4/15$. The submitted coefficient certificate satisfies
these conditions and rejects the naive exact-mixture claim for every positive
switching rate. This supplies a precise, reproducible validation example. It is
already resolved here and is **not** offered as a newly open problem, an approved
milestone, or a replacement for the original physical frontier.

For a future general claim, finite examples alone cannot establish universal
quantifiers or an asymptotic limit. A formal proof must include those quantifiers
and the necessary analytic results; a finite exact verifier must have a
certificate whose scope actually matches them.

In particular, reject as a full solution: a mixture identity with an assumed
mixing law; stationarity presented as ergodicity; an exact finite-switching
identity inferred from a slow-switching approximation; or an arbitrary toy
model without a reviewed mapping to the problem.

## 7. Reproduction and verification scope

From the repository root, run:

```bash
python submissions/solutions/PHYS-20807/artifacts/cubejerry-dynamics-statistics-spec-audit/exact_checks.py
python tools/unsolved.py check submissions/solutions/PHYS-20807/cubejerry-dynamics-statistics-spec-audit.json
python scripts/verify_submissions.py submissions/solutions/PHYS-20807/cubejerry-dynamics-statistics-spec-audit.json
```

The first command uses Python 3.10+ standard-library integer and `Fraction`
arithmetic, no packages, randomness, network, floating point, or tolerances.
Its explicit failure checks remain active under `python -O`. Its deterministic
output is stored in `exact_results.json`.

The other two commands check submission structure, catalog consistency, artifact
paths, and the applicable duplicate-claim rules. **They do not run the Python
witness script or verify the general physics problem.** There is no Lean proof
in this contribution. The scientific scope and proposed wording require human
review. No verification infrastructure or catalog files are modified by this PR.

## References

1. Source problem: [DOI 10.1007/BF02704573](https://doi.org/10.1007/BF02704573),
   *Pramana* 64, 635-643 (2005); full article consulted, particularly sections
   2, 4, and 5. The supplied PDF has SHA-256
   `2f621eb336b95cb7c8aeed3b591a14ea1841e5c18c5ca07423fbb4cd0492cfe6`.
2. Related prior work: [DOI 10.1016/S0378-4371(03)00019-0](https://doi.org/10.1016/S0378-4371(03)00019-0),
   *Superstatistics*, *Physica A* 322, 267-275 (2003);
   [versioned arXiv manuscript](https://arxiv.org/abs/cond-mat/0205097v2),
   [full PDF](https://arxiv.org/pdf/cond-mat/0205097v2).
