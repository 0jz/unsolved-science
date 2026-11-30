# ASTR-10052.M2 — Recovering a late Page qubit from the radiation

A 24-qubit Haar evaporation model gives a finite-size test of which subsystem can supply the Bell partner of a late emitted qubit. The same Haar draw certifies the following bounds at **all five cuts** after 19 through 23 earlier emissions, with probability at least $15729665/16777217 > 15/16$.

| Source of the decoded partner | Bell overlap at each certified cut |
| --- | --- |
| Remaining interior | At most $17/64 \approx 0.265625$ for every channel |
| Earlier radiation | At least $3969/4096 \approx 0.968994$ for an available channel |

The Bell overlap is the probability that a joint projective measurement of the emitted qubit and the decoded qubit returns $\lvert\Phi^+\rangle$. Use overlap $0.9$ as the decision threshold for a nearly maximally entangled partner. The calculation excludes such a partner in the independent interior and certifies one encoded in the earlier radiation in this ensemble. The decoders can depend on the pure state and the chosen cut. The five claims concern separate choices of cut on the same state. The model specifies a tensor split and a Bell measurement, so an infalling stress tensor or energy density is outside its scope.

The assumption table accepted in [#694](https://github.com/Okidoki9903/unsolved-science/pull/694) motivates the distinction between independent and encoded partners. The calculation in [#744](https://github.com/Okidoki9903/unsolved-science/pull/744) bounds the ensemble-mean overlap for independent partners in a ten-qubit Page model using an entropy deficit. Here the observable is optimized over arbitrary channels on either proposed source, and the result is a single probability bound over five late cuts. The method uses the exact Haar second moment and a recovery argument.

## Model and probability bound

Take a pure Haar-random state on an ordered 24-qubit register and emit the qubits in that order. At cut $k$, let $R$ be the first $k$ emitted qubits, $B$ the next qubit and $A$ the remaining $23-k$ qubits. Write their dimensions as $r,b,a$, with $b=2$ and $D=abr=2^{24}$. All cuts use the same random state. Define

$$
\Delta = \rho_{BA} - \frac{I_B}{b}\otimes\rho_A,
\qquad T = \frac12\lVert \Delta\rVert_1.
$$

For a Haar state $\rho$, invariance and exchange symmetry give $\mathbb E[\rho^{\otimes 2}]=(I+F)/(D(D+1))$, where $F$ swaps the two full registers. The trace against the swap on a subsystem of dimension $s$, with complement of dimension $t$, is $(s+t)/(st+1)$. This equals the expected subsystem purity. Taking the trace of $\Delta^2$, the cross term and product term combine to subtract $\operatorname{Tr}(\rho_A^2)/b$ from $\operatorname{Tr}(\rho_{BA}^2)$. Consequently,

$$
\begin{aligned}
\mathbb E\operatorname{Tr}(\Delta^2)
 &=\frac{ba+r}{D+1} - \frac{a+br}{b(D+1)}
 =\frac{a(b-1/b)}{D+1},\\
\mathbb E T^2
 &\le \frac{ba}{4}\mathbb E\operatorname{Tr}(\Delta^2)
 =\frac{a^2(b^2-1)}{4(D+1)}.
\end{aligned}
$$

The inequality uses Cauchy–Schwarz on the at most $ba$ singular values. Apply Markov's inequality to $T^2$ with threshold $\delta^2=(1/64)^2$. The union bound over interior dimensions $a=16,8,4,2,1$ gives

$$
\Pr[\text{some selected cut has }T>\delta]
 \le\frac{3(16^2+8^2+4^2+2^2+1^2)}{4(2^{24}+1)\delta^2}
 = \frac{1047552}{16777217}.
$$

## Testing the two partner assignments

For any trace-preserving quantum channel from $A$ to a qubit $A'$, the comparison state maps to $I_B/2\otimes\sigma_{A'}$. Its overlap with the Bell projector is $1/4$ for every $\sigma_{A'}$. Contractivity of trace distance under a channel and the measurement bound for a projector give a Bell overlap at most $1/4+T$ on the actual output.

For a partner in $R$, use a purification of the comparison state of the form
$\lvert\Phi^+\rangle_{BR'}\lvert\chi\rangle_{AR''}$, with $\lvert\chi\rangle$ a purification of $\rho_A$. At every selected cut $r\ge ba$, so the purification fits in $R=R'R''$ with $R'$ a qubit. Uhlmann's theorem gives a unitary on $R$ under which the absolute value of the global inner product equals the root fidelity of the two states on $BA$. The Fuchs–van de Graaf inequality bounds that root fidelity below by $1-T$. Apply the unitary, output $R'$, and discard $R''$. The Bell projector on $BR'$ tensored with the spectator identity dominates the projector onto the full comparison purification. The Bell overlap after decoding is therefore at least $(1-T)^2$. This argument establishes existence in the spirit of the Hayden–Preskill decoupling model.

The script also traces two four-qubit controls in exact arithmetic. An independent Bell pair on $BA$ with a fixed radiation state gives overlaps $1$ on $BA$ and $1/4$ on $BR_b$. For the encoded control, start with Bell pairs on $BR_b$ and $AR_a$, and apply CNOT from $R_a$ to $R_b$. The overlap on $BA$ is $1/4$, the raw overlap on $BR_b$ is $1/2$, and undoing CNOT on radiation alone brings the $BR_b$ overlap to $1$.

## Page and entanglement benchmarks

For every cut $0\le k\le24$, put $m=2^{\min(k,24-k)}$ and $n=2^{24}/m$. The Page/Sen exact mean entropy in nats is $H_{mn}-H_n-(m-1)/(2n)$. To enclose this expression at the full register size, the checker uses

$$
 \ln(D/n)-1/n+1/(D+1)\ \le H_D-H_n\ \le\ln(D/n)
$$

from integral bounds for $1/x$. It encloses $\ln 2$ using the first 16 terms of $2\sum_{j\ge0}(1/3)^{2j+1}/(2j+1)$, together with a geometric upper bound on the omitted tail. The resulting rational intervals certify strict rise to 12 emissions, strict fall thereafter, and negative mean conditional entropy $\mathbb E[S(RB)-S(R)]$ at all five tested cuts. Entropy matching checks the ensemble. The second moment gives the state-level recovery probabilities.

For an independent exact check of the benchmark formulas, the checker integrates the induced eigenvalue density proportional to

$$
 \prod_i\lambda_i^{n-m}\prod_{i<j}(\lambda_i-\lambda_j)^2,
 \quad \lambda_i\ge0,\quad \sum_i\lambda_i=1.
$$

It expands the Vandermonde square, and uses the simplex monomial integral
$\prod_i\alpha_i!/(\sum_i\alpha_i+m-1)!$. For entropy it differentiates this Dirichlet integral after giving $\lambda_i$ one extra power, which multiplies the shifted integral by $H_{\sum_i\alpha_i+m}-H_{\alpha_i+1}$ in the $-\lambda_i\ln\lambda_i$ term. The ratios to the integrated density normalization give exact matches to the Page/Sen entropy and Haar purity at eight dimension pairs, including $3\times7$ and $4\times8$. The same integration reproduces the two-purity decoupling moment at $(a,b,r)=(2,2,4),(2,2,5),(2,2,8)$.

## Reproduction

Run from the artifact directory with Python 3.8 or newer. No external packages or random samples are required.

~~~bash
set -o pipefail
python3 verify_page_recovery.py | diff -u result.json -
~~~

The checker exits with an error if a benchmark, control, interval comparison, or claimed constant fails.

## References

- Almheiri, Marolf, Polchinski and Sully, *Black Holes: Complementarity or Firewalls?* [arXiv:1207.3123](https://arxiv.org/abs/1207.3123)
- Page, *Average Entropy of a Subsystem*. [arXiv:gr-qc/9305007](https://arxiv.org/abs/gr-qc/9305007)
- Sen, *Average Entropy of a Quantum Subsystem*. [arXiv:hep-th/9601132](https://arxiv.org/abs/hep-th/9601132)
- Życzkowski and Sommers, *Induced Measures in the Space of Mixed Quantum States*. [arXiv:quant-ph/0012101](https://arxiv.org/abs/quant-ph/0012101)
- Hayden and Preskill, *Black Holes as Mirrors: Quantum Information in Random Subsystems*. [arXiv:0708.4025](https://arxiv.org/abs/0708.4025)
- Uhlmann, *The “Transition Probability” in the State Space of a \*-Algebra*. [DOI:10.1016/0034-4877(76)90060-4](https://doi.org/10.1016/0034-4877(76)90060-4)
- Fuchs and van de Graaf, *Cryptographic Distinguishability Measures for Quantum-Mechanical States*. [arXiv:quant-ph/9712042](https://arxiv.org/abs/quant-ph/9712042)
