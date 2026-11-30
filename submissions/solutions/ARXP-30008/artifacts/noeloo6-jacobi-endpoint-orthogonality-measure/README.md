# The orthogonality measure of Alhaidari's first family

For Alhaidari's real, nondegenerate first-family recurrence, the formulas below determine the exact positive-measure parameter range, every atom and its probability mass, the norms of the source polynomials, and their Stieltjes transform. They also identify the entire limit function in Van Assche's Theorem 1. The formulas use two power series evaluated inside their disks of convergence. All real Jacobi indices greater than −1 are covered, including singular endpoints. The construction applies to the hyperbolic continuation of the same recurrence, with a separate count of its negative nodes.

Van Assche established discreteness and existence of the entire reversed-polynomial limit and identified the second family with Wilson polynomials. Our earlier contribution gave weights on the Chebyshev slice and signed support asymptotics. The present result answers the general **first-family orthogonality-measure question** in §2. A related connection-coefficient method for the Coulomb spheroidal equation is due to Schmid. [Alhaidari, equations (2) and (4)](https://arxiv.org/abs/1709.06081) · [Van Assche, §2 and Theorem 1](https://doi.org/10.3842/SIGMA.2019.005) · [Earlier reduction](https://github.com/Okidoki9903/unsolved-science/pull/2076) · [Schmid](https://arxiv.org/abs/2201.09506)

## Parameters and spectral operator

Write $s=\mu+\nu$, $c=(s+1)/2$, $D_n=(n+c)^2+\gamma$, and $d=D_0$. For equation (2), take $C=\cos\theta$, $S=\sin\theta>0$, $\gamma=\alpha$. For equation (4), divide by $2\beta$, put $u=-\log\beta>0$, and take $C=\cosh u$, $S=\sinh u$, $\gamma=-\alpha^2$ real. In both cases $\mu,\nu>-1$. In the trigonometric case the endpoints $S=0$ erase the spectral variable from the recurrence.

On $0<t<1$, take the probability density $\rho(t)=t^\nu(1-t)^\mu/B(\nu+1,\mu+1)$, and write $p=t(1-t)\rho$, $R=C+1-2t$. Let $P_n=P_n^{(\mu,\nu)}(2t-1)$ denote the classical Jacobi polynomial, $h_n=\int P_n^2\rho$, and $p_n=P_n/\sqrt{h_n}$. The Jacobi operator $L$ diagonal in this basis has eigenvalues $n(n+s+1)$ and acts polynomially as $-(p y')'/\rho$. Define $D=L+d$. Its eigenvalues increase strictly since $D_{n+1}-D_n=2n+s+2>0$. [Jacobi normalization](https://dlmf.nist.gov/18.3) · [Differential equations](https://dlmf.nist.gov/18.8)

**Criterion.** A probability measure with nonzero norms in every degree exists exactly for $d>0$. In that case it is the spectral measure at $p_0=1$ of

$$T=S^{-1}D^{-1/2} R D^{-1/2}.$$

To see this, normalize Alhaidari's $H_n$ by $q_n=H_n/\sqrt{h_n}$. The three coefficients of $2t-1$ in the $p_n$ basis are exactly those in the source recurrence after this normalization. Thus $SzD_n q_n=\sum_j R_{nj}q_j$, with $R_{n,n+1}=R_{n+1,n}\ne0$. If $D_n=0$ for some $n$, the recurrence loses its leading degree at the next step. Otherwise symmetry of multiplication by $z$ enforces $D_{n+1}\|q_{n+1}\|^2=D_n\|q_n\|^2=d$. Since $D_n>0$ eventually, all-positive norms require $d>0$. Conversely for $d>0$, the recurrence of $T$ has orthonormal polynomials $\sqrt{D_n/d}\,q_n$, with initial value one and the prescribed signs of the off-diagonals. Its spectral measure is determinate by compact support. Consequently the **original** polynomial norms obey

$$\int H_m(z)H_n(z)\,d\sigma(z)=\delta_{mn}\,d\,h_n/D_n.$$

The two factors $D^{-1/2}$ are Hilbert–Schmidt, so $T$ is trace class. Its tridiagonal off-diagonals imply cyclicity of $1$. Multiplication by $R$ is injective because its zero set is null. Hence zero carries no mass and all nonzero eigenvalues are simple atoms.

## A convergent scalar equation for the atoms

Set $\lambda=1/(Sz)$ for $z\ne0$. The eigenvalue equation becomes $(D-\lambda R)y=0$ with $f=D^{1/2}y$ the eigenvector of $T$. In coordinates this reads

$$t(1-t)y''+[\nu+1-(s+2)t]y'+[\lambda(C+1-2t)-d]y=0.$$

For inputs $(e,A,B)$ generate $u_{-1}=0,u_0=1$ and

$$(k+1)(k+e+1)u_{k+1}=[k(k+s+1)+d-A]u_k-Bu_{k-1}.$$

Let $U(t)=\sum u_k t^k$ with $(e,A,B)=(\nu,\lambda(C+1),-2\lambda)$ and $V(v)=\sum v_k v^k$ with $(\mu,\lambda(C-1),2\lambda)$. Each series converges for argument of modulus below one. This follows either by regular-singular power-series theory or from the recurrence, whose absolute coefficients are bounded by $1+O(1/k)$ and $O(1/k^2)$ on compact $\lambda$-sets. In particular the series and their derivatives at $m=1/2$ are entire in $\lambda$. Denote by $V'$ the derivative with respect to its own argument. Form

$$F(\lambda)=p(m)[U'(m)V(m)+U(m)V'(m)].$$

**All atoms are exactly** $z=1/(S\lambda)$ **over the roots of** $F$. These roots are real, nonzero and simple. At a root let $y$ equal $U(t)$ on the left half and $kV(1-t)$ on the right half. Select $k$ by matching the two Cauchy-data vectors $(U,U')=k(V,-V')$ at $m$. At least one component of the right vector is nonzero. Matching derivatives therefore works even at a midpoint node.

Here are the endpoint details. A local second solution at zero comes from $U(t)\int^t [p(r)U(r)^2]^{-1}dr$. Its endpoint flux $p y'$ tends to a nonzero constant. The regular solution has zero endpoint flux. This holds also for $-1<\nu<0$, when boundedness alone fails to distinguish the two branches, and for the logarithmic case $\nu=0$. In each local solution $p y\to0$. The right endpoint has the same description after interchanging $\mu,\nu$. A vector in the diagonal Jacobi operator domain solving the pencil satisfies the differential equation weakly on the interior. Indeed compactly supported smooth test functions are in that domain by integration by parts against Jacobi polynomials and Parseval. Interior ODE regularity then applies. Green's identity against $1$ and $t$ forces both individual endpoint fluxes to vanish. Conversely the matched regular solution obeys both Jacobi boundary conditions. Testing against each $p_n$ yields $D_n\langle p_n,y\rangle=\lambda\langle p_n,Ry\rangle$. Parseval gives membership in the operator domain and recovers the pencil. This proves both directions. For $d>0$ the energy $E=\int(p|y'|^2+d\rho |y|^2)>0$ equals $\lambda\int R|y|^2\rho$, forcing a real, nonzero $\lambda$.

The normalized probability at this atom is

$$\boxed{\displaystyle
 \sigma(\{z\})=\frac{d\left|\int_0^1 y(t)\rho(t)\,dt\right|^2}
 {\int_0^1 \big(p(t)|y'(t)|^2+d\rho(t)|y(t)|^2\big)\,dt}.}$$

This is the squared projection of $1$ onto $D^{1/2}y$, since $D^{1/2}1=\sqrt d$. Cyclicity makes every listed weight positive and compactness and injectivity make their sum one. Every integral can be evaluated by absolutely convergent sums on the two halves. For example integrate each power on the left via $\int_0^{1/2}t^{\nu+j}(1-t)^\mu dt$ and interchange the endpoint exponents on the right. This uses only the stated parameters and the roots of the explicit scalar function.

## Entire determinant and Stieltjes transform

Write $Q(w)=\lim_n w^n P_n^{\rm monic}(1/w)$ for the reversed-polynomial limit of the **spectral** monic polynomials. Then

$$ Q(w)=\det(I-wT)=\frac{F(w/S)}{F(0)},\qquad
 F(0)=\frac{\Gamma(s+2)}{\Gamma(c+\sqrt{-\gamma})\Gamma(c-\sqrt{-\gamma})}.$$

For the normalization, at $\lambda=0$ the left solution is the Gauss hypergeometric function with numerator parameters $c\pm\sqrt{-\gamma}$ and denominator $\nu+1$. At the right endpoint its singular coefficient for $\mu>0$ away from integer exponents is $\Gamma(\nu+1)\Gamma(\mu)/[\Gamma(c+\sqrt{-\gamma})\Gamma(c-\sqrt{-\gamma})]$. Multiplying its derivative by $p$ gives the formula. Continuity at integer exponents and real-analytic continuation in the Jacobi indices give the same formula throughout $\mu,\nu>-1$ (equivalently continue the identity in the parameters for the two midpoint series). Reciprocal gamma is entire. [Hypergeometric connection formulas](https://dlmf.nist.gov/15.8)

For a proof of the determinant identity put $Y_L(t)=U(t)$, $Y_R(t)=V(1-t)$. Their weighted Wronskian $p(Y_L'Y_R-Y_LY_R')=F$ is constant in $t$. For $F\ne0$, the Green kernel with respect to $\rho\,dt$ is

$$K_\lambda(t,r)=Y_L(\min(t,r))Y_R(\max(t,r))/F(\lambda).$$

Its flux jump is $-1$, and the imposed endpoint fluxes vanish. Differentiating the equation for $Y_L,Y_R$ in $\lambda$, then integrating Green's identity on the two half-intervals, gives $F'=-\int R Y_LY_R\rho$. The two outer boundary terms vanish since the parameter derivative of each normalized endpoint solution is $O(t)$ or $O(1-t)$ at its own endpoint. The second-solution behavior above also gives this vanishing when the opposite endpoint solution is singular. At a root $Y_L,Y_R$ are proportional, so the positive energy identity proves $F'\ne0$.

For real $\lambda$ near zero the inverse $(D-\lambda R)^{-1}$ is positive trace class. Its trace after multiplication by $R$ equals $\int R(t)K_\lambda(t,t)\rho(t)dt$. To justify the diagonal formula, apply the continuous positive-kernel trace formula on compact interior intervals separately to the positive and negative parts of the multiplier, then exhaust the interval. The traces converge by trace class. Thus $F'/F=-\operatorname{tr}[(I-\lambda S T)^{-1} S T]$ by cyclicity, precisely the logarithmic derivative of $\det(I-\lambda S T)$. Normalization at zero and analytic continuation give the claimed entire identity. Finite coordinate compressions converge in trace norm, so their characteristic determinants converge to this same Fredholm determinant, identifying Van Assche's $Q$.

For $\zeta$ off the real spectrum and $\lambda=1/(S\zeta)$ the Stieltjes transform (convention $1/(\zeta-z)$) is

$$\int\frac{d\sigma(z)}{\zeta-z}
 =\frac d\zeta\iint K_\lambda(t,r)\rho(t)\rho(r)\,dt\,dr.$$

Indeed factor $\zeta I-T$ on the Jacobi form domain and use $D^{1/2}1=\sqrt d$. Equivalently solve $(D-\lambda R)v=1$ with the same endpoint conditions and take $(d/\zeta)\int v\rho$. The large-$\zeta$ expansion generates all moments of the orthogonality measure.

## Hyperbolic negative nodes

For $C=\cosh u>1$ the multiplier $R$ is bounded above and strictly positive below. Even for real shifts $\gamma$ outside the all-degrees positive-measure domain, the continuous differential pencil has exactly

$$\#\{n\ge0:(n+c)^2+\gamma<0\}$$

negative eigenparameters, and a zero eigenparameter precisely when some $D_n=0$. Indeed use the closed semibounded form of $D$ in the equivalent Hilbert norm $\int R|y|^2\rho$. Its form domain has compact embedding because $D_n\to\infty$, and its maximal strictly negative subspace has dimension equal to the displayed count by diagonalization. Min-max gives the claim; the positive spectrum is infinite. A zero eigenparameter has no finite reciprocal $z$. For $\gamma=-\alpha^2$ this counts the integers satisfying $|n+c|<|\alpha|$ with strict endpoints. For example $c<0$ requires also checking the lower inequality at $n=0$. This statement concerns the boundary-value spectrum of the continued first-family equation.

## Numerical and formal checks

Run `python3 check.py` with the standard library. Independent tridiagonal inertia and continued-fraction residues agree with the midpoint Wronskian and beta-integral weights at 30 atoms across eight parameter tuples. Eight inhomogeneous-ODE transforms are compared to finite Jacobi continued fractions. The script also checks three normalized Fredholm determinants, gamma normalizations at negative shifts, and hyperbolic negative-node examples with three and zero nodes. Its endpoint calculations use 48-digit decimal arithmetic. `JacobiMeasure.lean` checks the norm invariant and obstruction, the shift and coefficient algebra, and midpoint gluing. The endpoint analysis, spectral identification and trace argument are proved above. [Hosted compiler and axiom check](https://github.com/NOELOO6/unsolved-science-solutions/actions/runs/46426646430)
