# ARXM-30036 — Geometric convergence for the Huang–Noor question

Huang and Noor ask in Remark 1, p. 1571, for a better algorithm for their variational inclusion (2) with a more efficient convergence rate than the stated Fang–Huang estimate \(o(1/n)\). Gürsoy restates this as seeking faster convergence than Fang–Huang and compares error predictions per outer iteration (Definitions 4–5 and Theorem 3). The algorithm below is the admissible constant-control specialization \(\mu_n=1\) of Gürsoy's (17). The proof gives a direct comparison of the actual errors at equal outer iteration counts and an exact accounting of work in calls to the Fang–Huang map.

- [Huang and Noor (2007), Lemma 4, Theorem 2 and Remark 1](https://doi.org/10.1016/j.camwa.2006.08.044)
- [Gürsoy (2015), arXiv:1501.03318v1, equation (17) and Theorems 1 and 3](https://arxiv.org/pdf/1501.03318)

## Statement and proof

Let \(E\) be any real Hilbert space. Suppose \(H:E\to E\) is \(\gamma\)-strongly monotone and \(L\)-Lipschitz. Suppose \(A:E\to E\) is \(s\)-Lipschitz and \(\langle Ax-Ay,Hx-Hy\rangle\ge r\|x-y\|^2\) for every \(x,y\in E\). Assume \(M:E\to 2^E\) has nonempty values, is \(\eta\)-strongly monotone, and \(H+tM\) is onto for **every** \(t>0\). All five constants are positive. For **any** \(\lambda>0\) satisfying Huang and Noor's condition
\[
k=\frac{\sqrt{L^2-2\lambda r+\lambda^2s^2}}{\gamma+\lambda\eta}<1,
\]
define \(F(x)=(H+\lambda M)^{-1}(Hx-\lambda Ax)\). For every common initial point \(x_0\in E\), let \(u_0=v_0=x_0\), \(u_{n+1}=F(u_n)\), and \(v_{n+1}=F(F(v_n))\), for every \(n\ge0\).

To see the contraction, take \(w_i=Hx_i+\lambda m_i\), \(m_i\in M(x_i)\), for \(i=1,2\). Strong monotonicity of both operators and Cauchy–Schwarz give
\[
(\gamma+\lambda\eta)\|x_1-x_2\|^2\le
\langle w_1-w_2,x_1-x_2\rangle\le\|w_1-w_2\|\|x_1-x_2\|.
\]
Thus the inverse is single valued and \(1/(\gamma+\lambda\eta)\)-Lipschitz, and it is defined everywhere by surjectivity. For \(d_H=Hx-Hy\) and \(d_A=Ax-Ay\), the identity
\[
\|d_H-\lambda d_A\|^2=\|d_H\|^2-2\lambda\langle d_A,d_H\rangle+\lambda^2\|d_A\|^2
\]
and the assumptions give an upper bound of \((L^2-2\lambda r+\lambda^2s^2)\|x-y\|^2\). Therefore \(F\) has Lipschitz constant at most \(k\). Banach's fixed-point theorem gives a unique fixed point \(p\). By the definition of the inverse and \(\lambda>0\), \(F(x)=x\) holds exactly when \(-Ax\in M(x)\). Hence \(p\) uniquely solves the original inclusion.

Choose any \(q\) with \(k<q<1\), so \(q>0\) even if \(k=0\). Each application of \(F\) multiplies the error bound by \(q\). By induction \(v_n=u_{2n}\) and, for every \(n\ge0\),
\[
\|u_n-p\|\le q^n\|x_0-p\|,\qquad
\|v_n-p\|\le q^{2n}\|x_0-p\|,\qquad
\|v_n-p\|\le q^n\|u_n-p\|.
\]
The last inequality applies the one-step estimate \(n\) times starting at \(u_n\). It also covers exact termination, when a quotient of actual errors could be undefined. Where the denominator is positive, the actual error ratio is bounded above by \(q^n\) and below by zero. Positive error predictions for all initial points, including \(p\), are \(Cq^{2n}\) and \(Cq^n\) for any \(C>\|x_0-p\|\). Their ratio is \(q^n\to0\).

For every positive integer \(m\), the ratio of successive terms of \(n^m q^{2n}\) tends to \(q^2<1\), so \(n^m\|v_n-p\|\to0\). In particular, the new outer iteration has \(o(n^{-2})\) error, which improves the \(o(n^{-1})\) target. Fang–Huang's own geometric estimate also implies \(o(n^{-m})\) for each such \(m\). The strict improvement between the geometric predictions is per outer iteration. At the same budget of \(2n\) calls, both methods return precisely \(u_{2n}\). The papers supply no quantitative criterion for implementation simplicity or wall-clock workload.

For an explicit bound on the target rate, set \(t=q^{-1}-1>0\). For every integer \(n\ge 2\), the cubic term in the binomial expansion gives
\[
q^{-2n}=(1+t)^{2n}\ge \binom{2n}{3}t^3\ge \frac{n^3t^3}{6}.
\]
Consequently \(n^2\|v_n-p\|\le 6\|x_0-p\|/(nt^3)\), which tends to zero.

## Theorem-to-verifier map

Run `python3.12 verify_rate.py` with SymPy 1.14.0 installed.

| Part of the proof | Exact check |
| --- | --- |
| Lipschitz bound on the resolvent input | Subtract the squared input norm from its upper bound. Use nonnegative slacks \(L^2\|x-y\|^2-\|d_H\|^2\), \(s^2\|x-y\|^2-\|d_A\|^2\), and \(\langle d_A,d_H\rangle-r\|x-y\|^2\). |
| \(v_n=u_{2n}\) and propagation from an arbitrary starting index | Verify the base and successor exponent identities as polynomials in the formal indices. The proof uses induction and composition of the same map. |
| One-step bound and its repeated use | Verify the slack identity for an arbitrary current error bound and arbitrary nonnegative contraction factor. Use \(q-k\ge0\) when enlarging the factor. |
| \(n^2\|v_n-p\|\to0\) | Certify \(\binom{2n}{3}-n^3/6\ge0\) by substituting \(n=h+2\) and checking every coefficient over the exact rationals. |

The verifier checks polynomial identities and coefficient signs symbolically on their full stated domains. The argument uses the displayed analytic proof for the resolvent, Cauchy–Schwarz, Banach's fixed-point theorem, exponentiation and induction, the binomial theorem, and the limiting implications.
