# Orthogonality masses from Mathieu functions and signed support asymptotics

Alhaidari asks for analytic properties of two recurrence-defined polynomial families. For the first family this note gives the entire probability measure on the Chebyshev slice and the leading locations of the positive and negative atoms throughout the region specified below. Van Assche already established compact discrete support for the first family and identified the second family with Wilson polynomials. The existing registry submission audits the problem statement. We request reduction credit for the remaining first-family problem. [Alhaidari, equation (2)](https://arxiv.org/abs/1709.06081) · [Van Assche, Section 2](https://doi.org/10.3842/SIGMA.2019.005) · [Registry audit](https://github.com/Okidoki9903/unsolved-science/pull/1691)

## Spectral representation

Assume $\mu,\nu>-1$, $\alpha>0$, and $0<\theta<\pi$. Work in the probability space on $[-1,1]$ with density proportional to $(1-x)^\mu(1+x)^\nu$. Let $p_n$ be its orthonormal Jacobi polynomials, $p_0=1$, and $X$ multiplication by $x$. Set $c=(\mu+\nu+1)/2$ and $D p_n=((n+c)^2+\alpha)p_n$. Reading the three Jacobi multiplication coefficients in Alhaidari's recurrence, then switching to orthonormal Jacobi coordinates, gives the pencil $(\cos\theta-X)y=z\sin\theta\,D y$. Equivalently the symmetric Jacobi matrix for the spectral variable is

$$T=D^{-1/2}(\cos\theta-X)D^{-1/2}/\sin\theta.$$

Indeed, if $X$ has diagonal $b_n$ and upper diagonal $a_{n+1}$, the new diagonal is $(\cos\theta-b_n)/(D_n\sin\theta)$ and the upper diagonal is $-a_{n+1}/(\sin\theta\sqrt{D_nD_{n+1}})$. These are Van Assche's monic recurrence coefficients after squaring the off-diagonal. Changing alternating coordinate signs preserves the spectral measure at $p_0$. All off-diagonals are nonzero, so $p_0$ is cyclic. The operator is compact and injective since $D^{-1/2}$ is compact and injective and $\cos\theta-x$ vanishes only on a null set. The probability measure consists of simple nonzero eigenvalue atoms, with zero carrying no mass.

## Atom locations and weights on the Chebyshev slice

Set $\mu=\nu=-1/2$. In $t=\arccos x$ the measure is $dt/\pi$ on $[0,\pi]$, and $D=-d^2/dt^2+\alpha$ with Neumann conditions. For $z\ne0$ define

$$q=\frac{2}{z\sin\theta},\qquad a=\frac{4\cos\theta}{z\sin\theta}-4\alpha.$$

Then $z$ is an atom precisely when $a=a_{2j}(q)$ for some integer $j\ge0$, where $a_{2j}$ are the even Mathieu characteristic values. For this root take $y(t)=\mathrm{ce}_{2j}(t/2,q)$. Its probability mass is

$$w(z)=\frac{\alpha\left|\int_0^\pi y(t)\,dt\right|^2}{\pi\int_0^\pi (|y'(t)|^2+\alpha|y(t)|^2)\,dt}.$$

To prove both directions, if $Tf=zf$ take $y=D^{-1/2}f$. The eigen-equation implies $y\in\mathrm{Dom}(D)$ and $D y=(\cos\theta-\cos t)y/(z\sin\theta)$. Conversely each nonzero Neumann solution gives the eigenvector $f=D^{1/2}y$. Substituting $s=t/2$ yields the Mathieu equation $u''+(a-2q\cos 2s)u=0$ on $[0,\pi/2]$. Even reflection in the two endpoints gives exactly the even, $\pi$-periodic solutions. Finally $D^{1/2}1=\sqrt\alpha$ and the squared projection of $1$ onto $f$ gives the displayed mass. Simplicity, positivity of the individual masses and their sum of one follow from cyclicity and injectivity. This identifies the measure even when $\cos\theta$ is nonzero. [NIST Mathieu definitions and characteristic values](https://dlmf.nist.gov/28.2)

## Signed atom asymptotics throughout the stated parameter region

For $s\in\{-1,1\}$ let $N_s(\epsilon)$ count eigenvalues of $sT$ greater than $\epsilon$. Then

$$\sqrt\epsilon\,N_s(\epsilon)\longrightarrow C_s=\frac1\pi\int_0^\pi\sqrt{\left[\frac{s(\cos\theta-\cos t)}{\sin\theta}\right]_+}\,dt.$$

Both constants are positive. In decreasing order of magnitude on each side, the atoms satisfy $|z_{s,k}|\sim C_s^2/k^2$. The constants depend only on $\theta$. General power-decaying band-matrix asymptotics provide context for this specialization. [Pushnitski](https://arxiv.org/abs/1710.02652)

Here is a direct counting proof. Standard Jacobi recurrence coefficients satisfy $a_n\to1/2$, $b_n\to0$, and $D_n/n^2\to1$. For $L=\epsilon^{-1/2}$ cut the matrix into $n<\delta L$, $\delta L\le n<ML$, and $n\ge ML$, rounding endpoints. Cutting any one edge changes the count by at most two by the finite-rank variational bound. The first piece contributes at most $\delta L+1$. The tail has norm at most $K/(ML)^2$ by the row-sum bound for a parameter-dependent fixed $K$, so it contributes zero for sufficiently large fixed $M$.

Partition the middle interval in $n/L$ with mesh $h$ held fixed as $L\to\infty$. All further cuts have total rank $O(M/h)$ for equal-length blocks. After division by $\epsilon$, on a block beginning at $u$ the diagonal and off-diagonal converge uniformly up to $O_\delta(h)+o(1)$ row-sum error to the constants $s\cot\theta/u^2$ and $-s/(2u^2\sin\theta)$. An $m$-row constant tridiagonal block has eigenvalues $s(\cos\theta-\cos(j\pi/(m+1)))/(u^2\sin\theta)$ for $1\le j\le m$. By the min-max principle the true count is bracketed by those of the frozen blocks with thresholds $1\pm[O_\delta(h)+o(1)]$. Dividing by $L$, taking $L\to\infty$ then $h\downarrow0$ gives the double integral of the indicator $s(\cos\theta-\cos t)>u^2\sin\theta$ over $[\delta,M]\times[0,\pi]$ with measure $du\,dt/\pi$. Its equality boundary has area zero. Let $\delta\downarrow0$ and take $M$ large enough to contain the support in $u$. Integrating first in $u$ yields $C_s$. Monotone inversion of the count gives the individual-atom asymptotic.

## Reproduction

Run `python3 check.py` using the Python standard library. For three parameter pairs it computes both extremal eigenvalues of a 36-row matrix by tridiagonal inertia, computes their masses from continued-fraction residues, and compares with independent ODE shooting and energy quadrature. Six further finite-section counts test the signed constants. Numerical checks illustrate the analytic proof. Exact atom masses at general Jacobi parameters remain open here.
