# Which sources determine the steady field from its transport derivatives?

Consider $A=-d/dx+c(x)$ on complex $L^2(\mathbb R)$ with domain $H^1(\mathbb R)$. Assume $c$ is smooth and bounded with bounded derivatives and $\operatorname{Re}c\ge\delta>0$. Let $g\in\bigcap_{n\ge1}D(A^n)$ and let $K_g$ be the closed span of $g,Ag,A^2g,\ldots$. The question asks when $A^{-1}g\in K_g$. For constant absorption and for bounded changes of the dependent variable, the answer is exactly determinacy of a one-dimensional moment problem computed from the source. For general absorption we give a translation criterion and a spatial obstruction that also applies to sources of unbounded support. [Caruso and Michelangeli, Question 3](https://arxiv.org/abs/2406.05777) · [LeftToSolve proposal](https://github.com/lefttosolve2/open-math-agents/pull/147398)

## A criterion for constant and variable absorption

Let $C(x)=\int_0^x c(v)\,dv$. Choose $s>0$ and write $M(x)=\exp(C(x)-sx)$. Suppose there are constants $0<m\le M_0<\infty$ with $m\le |M(x)|\le M_0$ on the closed support of $g$. This holds on the entire line, for example, if the real absorption is periodic with positive mean $s$. The imaginary part of $c$ can be any bounded smooth function under the stated assumptions. Form the unitary Fourier transform of $h=g/M$ and its energy measure

$$d\mu(\xi)=|\widehat h(\xi)|^2\,d\xi.$$

For $g\ne0$ the following are equivalent.

1. Polynomials in $A$ applied to $g$ approximate $A^{-1}g$ in $L^2$.
2. The Hamburger moment problem for $\mu$ is determinate. Equivalently, its moments determine a unique positive measure on the real line.
3. If $P_j$ are the orthonormal polynomials computed from those moments, then $\sum_{j\ge0}|P_j(i)|^2=\infty$.

The zero source is trivially solvable. The moment test is independent of the unknown steady field. Its moments can also be obtained as inner products of derivatives of $h$ by Plancherel. The series criterion follows from the half-line Jacobi operator: at the nonreal spectral parameter $i$ its formal deficiency vector is the sequence $P_j(i)$, and essential self-adjointness is equivalent to determinacy. [Simon, *The classical moment problem as a self-adjoint finite difference operator*](https://arxiv.org/abs/math-ph/9906008)

**Reduction to constant absorption.** Write $B=s-d/dx$. The product rule gives $A(Mv)=M Bv$ locally and $B^n h=M^{-1}A^n g$. All terms on the right vanish off the support of $g$ and belong to $L^2$ by the lower bound on that support. Since $B$ has constant coefficients, this also proves $h\in D(B^n)$ for every $n$. For example, $B^nh\in L^2$ distributionally implies $h\in H^n$ by Fourier transformation. Thus $\mu$ has moments of every order.

The unique inverse is $A^{-1}g(x)=e^{C(x)}\int_x^\infty e^{-C(y)}g(y)\,dy$. Absolute values of its integral kernel are bounded by $e^{-\delta(y-x)}$ for $y\ge x$, so the inverse maps $L^2$ to $L^2$. Its derivative is $cA^{-1}g-g\in L^2$. The homogeneous solution $e^C$ grows at least exponentially to the right, giving uniqueness. Substitution in the integral gives $A^{-1}g=M B^{-1}h$ pointwise almost everywhere, including off the support of $g$. If either inverse is nonzero on a positive-measure part of that complement, both approximation problems fail because every derivative vector vanishes there. Otherwise both inverses and both polynomial orbits live on the support, where multiplication by $M$ gives equivalent norms. This proves equivalence of the two approximation problems even when the change of variable is unbounded outside the source support.

**Why one resolvent detects all polynomials.** In Fourier variables $B$ has symbol $s-i\xi$. Multiplication by $\widehat h$ identifies $L^2(\mu)$ isometrically with its image in Fourier space. Let $K$ be the closure of the complex polynomials in $L^2(\mu)$ and $r(\xi)=1/(s-i\xi)$. Constant-coefficient solvability is equivalent to $r\in K$. If that holds, division of a polynomial by $s-i\xi$ shows that $r$ times every polynomial belongs to $K$. Since $r$ is bounded, $rK\subseteq K$. Complex conjugation preserves $K$, so $\bar r K\subseteq K$ as well. Starting with the constant one, all polynomials in $r,\bar r$ therefore belong to $K$. The map $r$ embeds the one-point compactification of the real line as a circle, sending infinity to zero. The complex Stone–Weierstrass theorem gives uniform density of this algebra in continuous functions on the circle, and hence density in $L^2(\mu)$ for the finite measure in question. Consequently $r\in K$ exactly when $K=L^2(\mu)$.

A determinate Hamburger measure has dense polynomials in $L^2(\mu)$. For an indeterminate moment sequence the representing measures with dense polynomials are precisely the Nevanlinna-extremal measures, which are discrete. Our nonzero $\mu$ is absolutely continuous. This proves the converse and completes the criterion. [Berg and Christensen, polynomial density](https://www.numdam.org/item/AIF_1981__31_3_99_0/) · [Simon, extremal measures and Jacobi extensions](https://arxiv.org/abs/math-ph/9906008)

## An exact transition and a positive error floor

Suppose $m\le |M|\le M_0$ on the whole line and take $|\widehat h(\xi)|^2=\exp(-|\xi|^\alpha)$ with $\alpha>0$. Every power of $A$ is defined on $g=Mh$. Approximation succeeds exactly when **$\alpha\ge1$**.

For $\alpha\ge1$ the weight has a finite exponential moment of some positive order. If $f\in L^2(\mu)$ is orthogonal to all polynomials, Cauchy–Schwarz gives a positive exponential moment for $|f|\,d\mu$ as well. The bilateral Laplace transform of $\bar f\,d\mu$ is holomorphic on a strip around the imaginary axis. All of its derivatives vanish at zero. The identity theorem and uniqueness of the Fourier transform of finite measures give $f=0$. This proves polynomial density, including the endpoint $\alpha=1$.

For $0<\alpha<1$ there is a quantitative obstruction for every polynomial $p$:

$$\|A^{-1}g-p(A)g\|_2\ \ge\ m\sqrt{\pi/s}\,\exp\!\left(-\frac{s^\alpha}{2\cos(\pi\alpha/2)}\right).$$

In the lower half-plane take $F(z)=\exp[-(iz)^\alpha/(2\cos(\pi\alpha/2))]$, with the principal power. Its real-axis boundary values satisfy $|F(\xi)|^2=\exp(-|\xi|^\alpha)$. In the closed lower half-plane $|F(z)|\le \exp(-|z|^\alpha/2)$. For any complex polynomial $P$ the integral over the real line of $F(x)P(x)/(x-is)$ vanishes by closing the contour below. A small indentation at the boundary point zero contributes zero in the limit because the integrand is bounded there. With $P$ replaced by $r(x)=1/(s-ix)$ there is a simple pole at $-is$, and the magnitude of the integral is $\pi|F(-is)|/s$. Cauchy–Schwarz and $\int |x-is|^{-2}\,dx=\pi/s$ give $\|(r-P)F\|_2\ge\sqrt{\pi/s}|F(-is)|$. Plancherel and the lower bound on $|M|$ give the assertion. This argument proves failure directly without a moment-indeterminacy assumption.

For the nonconstant real coefficient $c(x)=2+\cos x$, one can take $s=2$ and $M=e^{\sin x}$. With $\alpha=1/2$, every polynomial approximation has error at least $e^{-2}\sqrt{\pi/2}$ in the stated Fourier normalization. Changing just the spectral tail to $\alpha=1$ gives convergence.

## An obstruction for every uniformly absorbing coefficient

Define $T_tg(x)=e^{C(x)-C(x+t)}g(x+t)$ for $t\ge0$. This is the strongly continuous transport semigroup with generator $-A$ and $\|T_t\|\le e^{-\delta t}$. The **general translation criterion** is

$$A^{-1}g\in K_g \quad\Longleftrightarrow\quad T_tg\in K_g\quad\text{for every }t\ge0.$$

If the right side holds, integrate $T_tg$ in norm over $[0,\infty)$ to obtain $A^{-1}g$. Conversely, if $A^{-1}g\in K_g$, then $A^{-1}K_g\subseteq K_g$ by its action on the polynomial orbit and boundedness. The resolvent identity and the norm bound $\|(A+\lambda)^{-1}\|\le1/(\delta+\lambda)$ successively give invariance under $(A+\lambda)^{-1}$ for every $\lambda\ge0$: from a known $\lambda$ expand in a Neumann series for increments smaller than $\delta+\lambda$. The resolvent norm bound follows directly by adding $\lambda$ to $c$ in the inverse kernel. Finally $[(n/t)(A+n/t)^{-1}]^ng\to T_tg$ for $t>0$. Indeed these powers are averages of $T_vg$ at gamma-distributed times with mean $t$ and variance $t^2/n$, by the Laplace formula for the resolvent and the semigroup law. Strong continuity proves convergence. Since $K_g$ is closed, it contains each translate.

Consequently, if $g$ vanishes on a set $E$ of positive measure and some $T_tg$ has positive $L^2$ mass on $E$, approximation fails. All the $A^ng$ vanish almost everywhere on $E$: each weak derivative of a smooth function vanishes almost everywhere on its zero set, and the assertion follows successively. For the first derivative this follows by differentiability at density points of the zero set. Thus every element of $K_g$ vanishes there as well. In particular, a gap of positive length followed to its right by a nonzero part of the source always obstructs approximation, whatever the behavior of the source to the left. Choosing an appropriate shift is justified by Fubini or by continuity. This includes every nonzero compactly supported smooth source, even if its steady field also has compact support.

Under the support hypothesis of the moment criterion, solvability gives the stronger conclusion that $g$ is nonzero almost everywhere on the entire line. Indeed polynomial density puts every Fourier multiplier $e^{it\xi}\widehat h(\xi)$ in the closed constant-coefficient orbit, for all real $t$. All derivatives of $h$ vanish almost everywhere on its zero set. If that set had positive measure, some translate of $h$ would have positive mass there by Fubini, a contradiction.

The previous catalogue result supplies quantitative moment obstructions for compact sources and a geometric convergence estimate for a transformed bandlimited family. The determinacy criterion here covers all smooth data for coefficients satisfying the stated support condition. For general absorption without that condition, the translation criterion and the gap obstruction still apply; a spectral classification for gapless sources in that setting remains open. [Earlier compact-source and bandlimited results](https://github.com/NOELOO6/unsolved-science-solutions/tree/5a841398b439837226ef625fef3fe89d546df5f5/solutions/ARXM-30167/transport-krylov)
