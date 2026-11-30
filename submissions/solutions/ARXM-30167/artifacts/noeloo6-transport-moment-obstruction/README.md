# When Krylov approximation fails for one-dimensional transport

Question 3 of Caruso and Michelangeli asks for conditions on the datum and coefficient that decide Krylov solvability for $A=-d/dx+c(x)$ in $L^2(\mathbb R)$. For every smooth bounded $c$ with $\operatorname{Re} c\ge\delta>0$, **every nonzero smooth, compactly supported datum fails**. This includes data with arbitrarily many vanishing weighted moments, for which the exact inverse is itself compactly supported. We give lower bounds on the approximation error and a complementary variable-coefficient class with geometric convergence. [Source, Question 3 and equations (4.4)–(4.5)](https://arxiv.org/pdf/2406.05777) · [Background on unbounded Krylov spaces](https://arxiv.org/abs/2001.08127)

## Operator and inverse

Work in complex $L^2(\mathbb R)$ with domain $H^1(\mathbb R)$. Write $C(x)=\int_0^x c(t)\,dt$ and $w=e^{-C}$. For $g\in C_c^\infty$ each $A^ng$ is smooth and supported in the same bounded interval $I=[a,b]$. The closed Krylov space $K$ is the norm closure of the linear span of these vectors, starting with $A^0g=g$. Every vector in $K$ vanishes almost everywhere outside $I$.

The unique inverse is
$$f(x)=e^{C(x)}\int_x^\infty w(s)g(s)\,ds.$$
In absolute value the integral operator is bounded by convolution against a one-sided exponential kernel of $L^1$ norm $1/\delta$, since $|e^{C(x)-C(s)}|\le e^{-\delta(s-x)}$ for $s\ge x$. Thus $\|f\|_2\le\delta^{-1}\|g\|_2$. Differentiation gives $f'=cf-g\in L^2$. A homogeneous solution is a multiple of $e^C$, which grows at least as $e^{\delta x}$ as $x\to+\infty$. Hence the inverse is unique in $H^1$.

## A positive error bound for every nonzero physical-space bump

Put $h=wg$ and $M_j=\int_I x^j h(x)\,dx$. Because $h$ is nonzero there is a smallest $m\ge0$ for which $M_m\ne0$. Otherwise $h$ would integrate to zero against every polynomial on $I$ and, by uniform approximation of the complex conjugate of $h$, have zero squared norm.

If $m=0$, then $f(x)=e^{C(x)}M_0$ for $x<a$. Every $u\in K$ consequently satisfies
$$\|f-u\|_2\ge |M_0|\left(\int_{-\infty}^a |e^{C(x)}|^2\,dx\right)^{1/2}>0.$$

If $m\ge1$, the inverse vanishes on both sides of $I$. Support alone gives no obstruction. For $j<m$ use the bounded functional $L_j(u)=\int_I x^j w(x)u(x)\,dx$ on $L^2$. The identity $wA^n g=(-1)^n h^{(n)}$ follows from $wAu=-(wu)'$. Integration by parts on the line now yields
$$L_j(A^ng)=
\begin{cases}
j(j-1)\cdots(j-n+1)M_{j-n},&n\le j,\\
0,&n>j.
\end{cases}$$
In particular $L_{m-1}$ vanishes on the entire closed Krylov space. On the other hand $(wf)'=-h$, with $wf$ compactly supported, so integration against $x^m$ gives $L_{m-1}(f)=M_m/m$. Cauchy–Schwarz then gives the quantitative obstruction
$$\inf_{u\in K}\|f-u\|_2\ \ge\
\frac{|M_m|}{m\,\|x^{m-1}w\|_{L^2(I)}}>0.$$
All cancellation orders actually occur. Take a smooth compactly supported $\psi$ with nonzero integral and let $g=e^C\psi^{(m)}$. Its first nonzero weighted moment is $(-1)^m m!\int\psi$. For $m\ge1$ its inverse is $-e^C\psi^{(m-1)}$.

## A variable-coefficient class with geometric convergence

The source paper already gives a positive case when $c$ is constant and the Fourier transform of $g$ is smooth and compactly supported. The following explicit polynomial and error estimate also work after a bounded change of the dependent variable. Take $c_0>0$, let $c=c_0+\phi'$ obey the preceding assumptions, and suppose $\phi$ has bounded real part and bounded derivative. Multiplication $T$ by $e^\phi$ is bounded and invertible on $L^2$ and maps $H^1$ onto itself. The product rule gives $A=T(c_0-d/dx)T^{-1}$. Suppose the Fourier transform of $T^{-1}g$ is supported in $[-\Omega,\Omega]$, $\Omega>0$. Every orbit vector exists by similarity and boundedness of the multiplier $z=c_0-i\xi$ on that band.

Let $\tau=c_0/(c_0^2+\Omega^2)$ and $\rho=\Omega/\sqrt{c_0^2+\Omega^2}$. For integers $N\ge1$ define
$$p_{N-1}(z)=\tau\sum_{k=0}^{N-1}(1-\tau z)^k.$$
On the band, $|1-\tau z|^2=(1-\tau c_0)^2+\tau^2\xi^2\le\rho^2<1$. Since $1-zp_{N-1}(z)=(1-\tau z)^N$, Plancherel's theorem and similarity give
$$\|A^{-1}g-p_{N-1}(A)g\|_2
\le \|T\|\,\|T^{-1}\|\,\rho^N\|A^{-1}g\|_2.$$
Thus the polynomial orbit converges geometrically to the inverse throughout this class. For example $c(x)=2+\cos x$ uses $\phi(x)=\sin x$. The two results address Question 3 under specified conditions on $c$ and $g$; a classification for arbitrary data is a further question.

## Verification

`moment_vanishing` verifies in Lean that the integration-by-parts recurrence forces every orbit moment below the first nonzero order to vanish. `excludes_closed_orbit` uses an actual continuous complex-linear functional and the topological closure of the complex span to certify exclusion. The differential identities, existence and uniqueness of the inverse, and the Fourier estimates are proved above. [Lean certificate](MomentObstruction.lean)

## Extension to unbounded sources

A supplementary analytic proof classifies all smooth data for which the integrating factor and its reciprocal are bounded on the source support. It gives an exact moment-determinacy test, a sharp stretched-exponential threshold, and an obstruction for spatial gaps even with general absorption. The Lean file in this submission verifies the two lemmas described above. [Read the supplementary proof](SpectralCriterion.md)
