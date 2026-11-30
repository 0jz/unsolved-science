# PHYS-20060: specify the reduction before claiming exact closure

**Contribution:** specification audit by `CubeJerry`.

**Claim boundary:** this submission does not solve the microscopic theory of
nuclear large-amplitude collective motion. It identifies missing acceptance
criteria, examines the proposed connection to classical kinetic theory, and
supplies an exact finite fermion example to distinguish an invalid unrestricted
closure from a valid reduction for selected observables. The example and the
elementary closure criterion below are not claimed as novel physics.

## 1. What is missing from the catalog

The reviewed upstream commit is
`4cc8abe218458051418a67342e951c3167cbac3c`. The PHYS-20060 record in
`web/data/shards/physical-sciences.json` has canonical JSON SHA-256
`5dfc766b5e1b129bc0799e69878f2ef3b4c05bd4edde704d9bcfee222cbeb85d`
(UTF-8, sorted keys, compact separators, `ensure_ascii=False`).

Its statement is bibliographic metadata, not a quantified physical or
mathematical claim. There is no specified Hamiltonian, state class, reduction
map, target equation, time interval, error norm, or acceptance predicate.
`verifiers/pending/phys-20060` does not exist in that checkout; PHYS-20060 is
absent from `tools/unsolved.py::VERIFIER_MAP` and has no listed milestone.
The brief correctly says that there is no machine verifier yet. Consequently,
a schema pass cannot establish a result about nuclear dynamics.

The loophole is to choose a convenient finite model, retain whatever variables
make it close, or import a theorem about a different physical limit, and then
label that calculation a solution to the entire catalog title. Exact arithmetic
alone does not prevent this substitution.

## 2. What the cited literature actually targets

The source article [1] discusses several research directions. Sections 5.1–5.2,
Eqs. (1)–(10), introduce a collective-submanifold ansatz within TDHFB and expand
in collective momentum. Section 5.3 requires self-consistent collective
generators. Sections 6.1–6.3 concern inertial masses and pairing; Sections
6.5–6.8 concern a five-dimensional collective Hamiltonian and extensions.
Section 6.2 distinguishes the momentum truncation called adiabatic in ASCC
from other meanings of that word. None of this states exact instantaneous
closure for every correlated many-body state.

Subsequent progress must be part of a repaired specification. The 2016 review
[3] derives a Bohr–Mottelson Hamiltonian under an assumption of five collective
coordinate/momentum pairs. The 2026 review [4], especially Sections 7.3 and 8,
discusses collective-inertia calculations and further extensions. This audit
does not assume every question listed in 2010 remains untouched.

The source's pair-transfer discussion in Section 6.3 motivates the algebraic
diagnostic below. It does not make this four-mode example a realistic nuclear
Hamiltonian or a computation of a nuclear collective mass.

## 3. Assessment of the suggested Hilbert-sixth route

Deng, Hani, and Ma [2] give a precise example of how a microscopic-to-macroscopic
reduction can be justified. Their microscopic system consists of classical
elastic hard spheres on a two- or three-dimensional torus. Definition 1.3 fixes
an initial grand-canonical ensemble. Theorem 1, Eqs. (1.16)–(1.18), imposes
Boltzmann–Grad scaling, regularity/weighted bounds, and parameter restrictions,
and estimates correlation functions against the kinetic description. Theorems
2–3 combine kinetic and hydrodynamic limits with specified fluid data.

Those hypotheses do not directly establish a reduction for finite quantum
fermions with pairing and coherent mixing. A proposed application needs new
bridge theorems identifying the microscopic Hamiltonian, state class, limiting
parameter, retained observables, and error control. Calling a collective
variable a probability density does not prove that discarded information is
irrelevant to its evolution.

The attempted direct transfer therefore stops at a model/hypothesis mismatch.
This is not a proof that methods from kinetic theory cannot help nuclear
theory. It identifies the missing mathematical work. The finite witness below
tests a stronger, unrestricted instantaneous closure interpretation; it does
not test or contradict the hypotheses of [2].

## 4. An exact obstruction in a fixed fermionic model

### Model and conventions

Take four fermionic modes satisfying

\[
\{a_i,a_j\}=0,\qquad \{a_i,a_j^\dagger\}=\delta_{ij}I.
\]

The full Fock space has dimension 16. Set \(\hbar=1\),
\(n_i=a_i^\dagger a_i\), and \(N=\sum_i n_i\). Work with density matrices
supported in the entire six-dimensional \(N=2\) sector. Define

\[
|A\rangle=a_1^\dagger a_2^\dagger|0\rangle,\qquad
|B\rangle=a_3^\dagger a_4^\dagger|0\rangle,
\]

\[
T=a_1^\dagger a_2^\dagger a_4a_3,\qquad H=T+T^\dagger.
\]

This is a number-conserving, Hermitian two-body Hamiltonian. On
\(\operatorname{span}\{A,B\}\), it is the matrix
\(\begin{pmatrix}0&1\\1&0\end{pmatrix}\). It vanishes on the other four
two-particle occupation states.

Define normal and anomalous densities by

\[
\gamma_{ij}(\rho)=\operatorname{Tr}(\rho a_j^\dagger a_i),\qquad
\kappa_{ij}(\rho)=\operatorname{Tr}(\rho a_j a_i).
\]

The tested claim is the existence of a function \(F\), valid for **every**
physical density matrix in this sector, such that

\[
\dot\gamma=F(\gamma,\kappa,\operatorname{Tr}(\rho H),p_{\rm occ}),
\]

where \(p_{\rm occ}\) is the complete probability distribution for measurement
in the occupation basis. The Hamiltonian is fixed, and both states below are
compared at the same initial time.

### Witness states

Let

\[
|\psi_\pm\rangle=\frac{|A\rangle\pm i|B\rangle}{\sqrt2},\qquad
\rho_\pm=\frac12
\begin{pmatrix}1&\mp i\\\pm i&1\end{pmatrix}_{A,B},
\]

with all other matrix entries zero. The density matrices themselves lie in
\(\mathbb Q(i)\); verification does not require approximating \(\sqrt2\).
They are Hermitian, idempotent, and have trace one, so they are positive
rank-one projectors. Also \(N\rho_\pm=2\rho_\pm\).

Direct calculation gives

\[
\gamma(\rho_+)=\gamma(\rho_-)=\tfrac12 I_4,\qquad
\kappa(\rho_+)=\kappa(\rho_-)=0,\qquad
\operatorname{Tr}(\rho_+H)=\operatorname{Tr}(\rho_-H)=0.
\]

Both occupation distributions assign probability \(1/2\) to \(A\) and
\(1/2\) to \(B\). Thus all diagonal occupation observables also agree.

Under exact von Neumann evolution \(\dot\rho=-i[H,\rho]\),

\[
\dot\rho_\pm=\pm
\begin{pmatrix}1&0\\0&-1\end{pmatrix}_{A,B},\qquad
\dot\gamma(\rho_\pm)=\pm\operatorname{diag}(1,1,-1,-1).
\]

Identical input data would force \(F\) to return identical derivatives, but
these derivatives differ by \(\operatorname{diag}(2,2,-2,-2)\). Hence the
tested unrestricted closure does not exist. This is a counterexample to the
explicit claim above, not to an assertion made by the source article.

### Why this does not refute TDHFB or quantum probabilities

These are correlated, non-quasifree states. Their generalized one-body density
is \(I_8/2\), whose square is \(I_8/4\); it is not a pure HFB generalized
density. They therefore do not invalidate a variational closure restricted to
the HFB manifold. They also do not exclude history-dependent functionals,
initial-state-dependent equations, controlled limits, or approximate
reductions with proved bounds.

The information loss concerns one-body data and probabilities in a specified
occupation basis. It is not a claim that all quantum information cannot be
expressed through sufficiently rich measurement probabilities.

## 5. A constructive exact reduction for this model

The two states differ in a two-body pair current. Set

\[
X=T+T^\dagger,\quad Y=-i(T-T^\dagger),\quad
Z=(n_1+n_2-n_3-n_4)/2.
\]

For \(H=X\), \(\langle Z\rangle_\pm=0\) and
\(\langle Y\rangle_\pm=\pm1\). On the full \(N=2\) sector,

\[
i[H,Z]=2Y,\qquad i[H,Y]=-2Z.
\]

Thus \(z=\langle Z\rangle\) and \(y=\langle Y\rangle\) obey
\(\dot z=2y\), \(\dot y=-2z\) for every state in that sector, at all times.
Retaining this pair current repairs the particular failure.

The checker also proves the coefficient identities for the family
\(H_{g,\delta}=gX+\delta Z\). For arbitrary real constants \(g,\delta\),

\[
\dot x=-2\delta y,\qquad
\dot y=2\delta x-2gz,\qquad
\dot z=2gy.
\]

This is exact because the coefficients of \(g\) and \(\delta\) are checked
separately as rational matrix identities, not sampled at selected parameter
values. Number conservation keeps the dynamics in the checked sector.
It does not imply three variables describe general nuclei, nor that all
one-body observables of this model are determined by \((x,y,z)\).

## 6. General criterion for an all-state instantaneous closure

Here is an elementary mathematical explanation, included with its proof rather
than presented as a novel theorem. Let \(H,A_1,\ldots,A_k\) be Hermitian
matrices on a finite-dimensional Hilbert space, and retain
\(x_j(\rho)=\operatorname{Tr}(\rho A_j)\). An autonomous derivative depending
only on \(x\), valid for all density matrices, exists if and only if

\[
i[H,A_j]\in\operatorname{span}_{\mathbb R}\{I,A_1,\ldots,A_k\}
\quad\text{for every }j.
\]

**Proof.** Span membership gives an affine formula for each derivative by
taking expectations. Conversely, write \(S\) for that real span, using the
trace inner product on Hermitian matrices. For any Hermitian \(D\in S^\perp\),
\(\operatorname{Tr}D=0\). If \(D\ne0\), choose
\(0<\epsilon<1/(d\|D\|_{\rm op})\), where \(d\) is the Hilbert-space
dimension. Then \(I/d\pm\epsilon D\) are positive trace-one matrices with
equal retained expectations. Closure forces equal derivatives, so
\(\operatorname{Tr}(D\,i[H,A_j])=0\). The same assertion is immediate for
\(D=0\). Thus \(i[H,A_j]\in(S^\perp)^\perp=S\). This also shows why an
arbitrary nonlinear function cannot rescue the all-state closure. The proof
does not apply unchanged to a restricted nonlinear state manifold. \(\square\)

The Python artifact certifies the finite example and operator identities.
It is not a Lean/Coq formalization of this general argument.

## 7. Proposed repaired acceptance contract

Keep PHYS-20060 as a parent research topic until a selected target has the
following fields approved by a domain reviewer:

| Required field | Acceptance requirement |
|---|---|
| Source target | Identify the specific section/equation/question and assess later work. |
| Microscopic model | Fix the Hilbert space, particle statistics, Hamiltonian or functional, boundary conditions, and finite size or scaling family. |
| Admissible states | Specify initial states and justify any quasifree, low-energy, ensemble, or manifold restriction. |
| Reduced data | Define the collective map and say whether higher correlations, phases, memory, or initial-state dependence are retained. |
| Claim | State exact closure, manifold existence, a quantitative approximation, or a fixed observable benchmark, with explicit quantifiers. |
| Accuracy | For an effective theory, prove a specified error bound in a specified norm over a specified interval and regime. Exact certificate arithmetic is a separate issue. |
| Nontrivial reduction | Prescribe the reduced dimension/observables; retaining the entire microscopic state does not count as deriving collective dynamics. |
| Verification | Pin the proposition and checker, separate trusted definitions from submitted artifacts, and require a physical-scope review. |

For a proposed **exact finite all-state closure**, the span criterion supplies
a concrete algebraic contract: input a fixed \(H\), particle sector, and
Hermitian observable list. For a sector projection \(P\), first verify
\([H,P]=0\); then use the compressed operators \(PHP\), \(PA_jP\), and
the sector identity \(P\). This prevents projecting away physical leakage.
Require either exact coefficients expressing
every commutator in the retained span or two physical states with the same
retained data and unequal derivatives. This is a useful benchmark category;
it is not a replacement definition of the whole nuclear problem.

For a **controlled nuclear reduction**, the specification must additionally
fix a physically justified state family and a quantitative error claim.
Any use of [2] must exhibit the bridge and prove its hypotheses. A finite
counterexample to the unrestricted version must be excluded by a stated,
justified assumption, not silently ignored.

## 8. Reproduction and interpretation of checks

From the repository root:

```bash
python submissions/solutions/PHYS-20060/artifacts/cubejerry-lacm-closure/exact_closure.py
python tools/unsolved.py check submissions/solutions/PHYS-20060/cubejerry-lacm-closure-audit.json
python scripts/verify_submissions.py submissions/solutions/PHYS-20060/cubejerry-lacm-closure-audit.json
```

The first command uses only the Python standard library and exact rational
real/imaginary components. It reconstructs fermionic signs from occupation
bitstrings, checks the operator relations and physical-state certificates,
then checks the derivative obstruction and constructive closure. Its
deterministic output is saved as `certificate.json` alongside this report.
The completed run passes 103 checks, including two negative controls that
reject erased phase information and a reversed claimed derivative. The
normal one-body observable span, including the identity, has dimension 16
in the two-particle sector; adding \(i[H,Z]\) increases it to 17. These are
exact ranks, not numerical rank estimates.

The other commands check submission schema, catalog/layout constraints, and
the contribution guard. They must continue to report a need for human review.
The repository does not automatically execute arbitrary Python proof files
as a registered PHYS-20060 physics verifier. No Lean compilation or general
nuclear solution is claimed.

The catalog's `submit --type spec_audit` route currently omits the mandatory
top-level `spec_issue` field. This package uses the documented `submit-init`
audit route and unchanged validators. No protected infrastructure is changed,
and no failing check is bypassed with a draft flag.

## References

1. Matsuyanagi et al. (2010), *Open problems in the microscopic theory of
   large-amplitude collective motion*.
   [DOI](https://doi.org/10.1088/0954-3899/37/6/064018);
   [versioned preprint](https://arxiv.org/abs/1001.2956v1).
2. Deng, Hani, and Ma (2025), *Hilbert's sixth problem: derivation of fluid
   equations via Boltzmann's kinetic theory*.
   [Versioned full text](https://arxiv.org/html/2503.01800v1).
3. Matsuyanagi et al. (2016), *Microscopic derivation of the Bohr–Mottelson
   collective Hamiltonian and its application to quadrupole shape dynamics*.
   [Versioned preprint](https://arxiv.org/abs/1606.08547v1);
   [DOI](https://doi.org/10.1088/0031-8949/91/6/063014).
4. Nakatsukasa and Hinohara (2026), *The finite amplitude method for nuclear
   collective motion*, Sections 7.3 and 8.
   [DOI](https://doi.org/10.1140/epja/s10050-026-01862-z).
