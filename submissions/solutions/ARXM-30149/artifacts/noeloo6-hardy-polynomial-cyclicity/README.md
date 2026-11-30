# Deciding every polynomial vector for the weighted composition semigroup

Let $W_n f(z)=(1+\cdots+z^{n-1})f(z^n)$ on the classical Hardy space $H^2$. Manzur, Noor and Santos give a sufficient condition for a family of polynomial vectors in §6. For **every** analytic polynomial, cyclicity under all $W_n$ is equivalent to the absence of a zero of a specific finite polynomial in the open unit polydisk. This resolves the boundary and converse for their family and gives an exact decision algorithm for Gaussian-rational coefficients. The result concerns polynomial vectors of this particular semigroup. The periodic dilation completeness problem for general functions and the Riemann hypothesis remain open. [Source, §§1, 3 and 6](https://arxiv.org/pdf/2111.05398)

The Bohr correspondence and polynomial zero sets have a long history for classical periodic dilation and the Hardy space of Dirichlet series. The normalized operators used here act on a different Hilbert space. The proof establishes both implications for these operators, using joint dilations on a larger space for sufficiency and explicit adjoint eigenvectors on the original space for necessity. [Nikolski](https://doi.org/10.5802/aif.2731) · [Dan and Guo](https://arxiv.org/abs/1908.03113)

## Criterion and examples

Write $v(z)=\sum_{j=0}^M a_j z^j$, with $a_{M+1}=0$. For each n≤M+1 put $d_n=a_{n-1}-a_n$. Index variables by the primes p≤M+1, and let $\nu_p(n)$ denote the exponent of p in n. Form
$$P(w)=\sum_{n=1}^{M+1}\sqrt n\,d_n\prod_p w_p^{\nu_p(n)}.$$
Then the closed linear span of all $W_n v$ equals $H^2$ **if and only if** $P(w)\ne0$ whenever every $|w_p|<1$. A nonzero constant, including the case of no variables, satisfies the test.

For the source's $z+\cdots+z^m-\lambda$, $P=\sqrt{m+1}\,w^{\nu(m+1)}-(1+\lambda)$. The range of the nonconstant monomial on the open polydisk is the open unit disk. Thus cyclicity holds exactly when $|1+\lambda|\ge\sqrt{m+1}$. The source established sufficiency for strict exterior inequality. For an example with two independent primes, $v=1-aW_2 1-bW_3 1$ is cyclic exactly when $\sqrt2|a|+\sqrt3|b|\le1$, by the open disks' Minkowski sum (also valid when a coefficient vanishes).

## A multiplier representation

Set $V_n=W_n/\sqrt n$ and $e=1$. The vectors $W_n e$ are the polynomials $1+\cdots+z^{n-1}$, whose span contains all monomials. They satisfy $V_m V_n=V_{mn}$. Telescoping successive differences therefore gives $v=P((V_p)_p)e$. The orbit closure of v under all $V_n$ is the closure of the range of $P((V_p)_p)$, since the orbit of e spans densely. Scaling individual orbit vectors back to $W_n$ preserves this space.

Embed $H^2$ isometrically into $L^2(0,\infty;dx)$ by putting its jth coefficient on $[j,j+1)$ for j≥0. In this representation $V_n$ is the restriction of the unitary $D_n g(x)=n^{-1/2}g(x/n)$ on the ambient space. The unitary log-coordinate map $g\mapsto e^{u/2}g(e^u)$ and the Fourier transform convert $D_n$ to multiplication by $n^{-it}$. This gives a simultaneous norm bound by the sup norm on the prime torus for every polynomial in the normalized operators, and a Lebesgue spectral integral for each embedded vector.

## Sufficiency, including boundary zeros

Suppose P is nonvanishing throughout the open polydisk. For $1/2\le r<1$, $1/P(rw)$ is holomorphic on a polydisk of radius greater than one, hence uniformly approximable on the closed unit polydisk by Taylor polynomials. Consequently $[P(V)/P(rV)]e$ belongs to the orbit closure of v, by the multiplier bound above. Here all active prime coordinates are scaled by the same r.

The quotients $P(w)/P(rw)$ are bounded uniformly on the unit torus as r tends to one. For fixed w there, factor the one-variable polynomial $P(uw)$ as $P(0)\prod_{j=1}^{d_w}(1-u\beta_j)$, with $|\beta_j|\le1$ and $d_w\le\deg P$. This works because $|u|<1$ puts $uw$ in the open polydisk. The identity
$$|1-r\beta|^2-r|1-\beta|^2=(1-r)(1-r|\beta|^2)\ge0$$
bounds the quotient by $2^{\deg P/2}$. The function $P((p^{-it})_p)$ is a nonzero exponential polynomial with distinct frequencies log n, so its real zeros are discrete. Away from those zeros the ratio tends to one. Dominated convergence in the Lebesgue spectral integral proves convergence of $[P(V)/P(rV)]e$ to e in norm. Its invariant closed subspace thus contains the full dense orbit of e.

## Necessity

If $P(0)=0$, every term in every orbit vector $V_m v$ is a multiple of some $W_j e$ with j≥2. Their first two coefficients coincide. The nonzero vector $1-z$ annihilates their span. This covers the zero polynomial as well.

Now assume $P(0)\ne0$ and P has a zero in the open polydisk. We first show that $D(s)=P((p^{-s})_p)$ has an actual zero in $\operatorname{Re}s>0$. For $0\le u\le1$ grow the closed polydisks with radii $u^{\log p}$ from the origin (all radii are zero at u=0). There is a first parameter $u_*\in(0,1)$ whose polydisk contains a zero, by compactness, continuity and the interior zero hypothesis. There is a zero on its distinguished boundary. Indeed, shrink a first-contact zero coordinatewise into the preceding disks. Its P-values tend to zero; on each preceding disk the minimum modulus is attained on its distinguished boundary by applying the maximum modulus theorem successively to $1/P$. A subsequence of minimizing points gives the boundary zero at $u_*$.

Put $\sigma=-\log u_*>0$ and write the boundary zero as $(p^{-\sigma}\eta_p)_p$, with $|\eta_p|=1$. Unique factorization gives rational independence of the log primes, so Kronecker's theorem for the continuous torus flow supplies real $T_j$ with $(p^{-iT_j})_p\to(\eta_p)_p$. The functions $D(s+iT_j)$ converge uniformly on compact sets to $P((p^{-s}\eta_p)_p)$, which vanishes at σ and tends to $P(0)\ne0$ as real s tends to infinity. Hurwitz's theorem gives zeros of the translates within the right half-plane. Translating back produces the required zero $s_0$ of D.

Define $b(0)=0$, $b(j)=j^{1/2-s_0}$ for j≥1 and $h_j=\overline{b(j+1)-b(j)}$. This is a nonzero square-summable sequence: $h_0=1$ and, for j≥1, integrating the derivative bounds $|h_j|$ by $|1/2-s_0| j^{-1/2-\operatorname{Re}s_0}$. Use the continuous linear functional $L(f)=\sum_j\hat f(j)\overline{h_j}$. The constant coefficient blocks of $V_n$ and a telescoping sum give
$$L(V_n f)=n^{-s_0}L(f),$$
first for polynomials and then by continuity. In particular $L(V_m v)=m^{-s_0}D(s_0)L(e)=0$ for all m, whereas $L(e)=1$. This proves noncyclicity.

## Distance for the source's one-factor family

For $k=m+1$, write $V=V_k$, $c=(1+\lambda)/\sqrt{k}$ and $\rho=1/\sqrt{k}$. In the noncyclic regime $|c|<1$ the distance from e to the cyclic subspace is explicitly
$$\operatorname{dist}(e,\overline{\operatorname{span}}\{W_n v\})^2
 =\frac{(1-|c|^2)(1-\rho^2)}{|1-\rho\overline c|^2}.$$
Indeed $V^*e=\rho e$ and $d=e-\rho Ve$ is a wandering vector of norm $\sqrt{1-\rho^2}$. The orthogonal span of $V^j d$ is reducing for V, contains $e=\sum_{j\ge0}\rho^j V^j d$, and identifies with a scalar unilateral shift. In that copy e is the normalized reproducing kernel at ρ. The orbit closure is the closure of the range of $V-cI$ by the multiplier representation. In the scalar copy its orthogonal complement is generated by the kernel at c. The squared inner product of the two normalized kernels is the claimed distance. For $|c|\ge1$ the distance is zero by the criterion.

## A consequence for the source's RH reformulations

Let $\mathcal N$ be the closed subspace generated by the source's functions $h_j$ from Theorem 1. It is invariant under all $W_n$ and under conjugation of Taylor coefficients (each generator has real coefficients). By the source, RH is equivalent to $1\in\mathcal N$ and also to $\mathcal N=H^2$. Fix k≥2 and a nonzero one-variable polynomial F. Write $F^\#(t)=\overline{F(\overline t)}$. If $G=\gcd(F,F^\#)$ has no open-unit-disk root, then
$$\mathrm{RH}\quad\Longleftrightarrow\quad F(V_k)e\in\mathcal N.$$
Indeed, membership implies membership of its conjugate $F^\#(V_k)e$. A polynomial Bézout identity and invariance put $G(V_k)e$ in the same subspace. The criterion above shows that this vector is cyclic: its Bohr polynomial is G applied to the monomial corresponding to k. The reverse implication is the source's density theorem. In particular, for every nonreal λ the source's $z+\cdots+z^m-\lambda$ is an RH membership test even when it is noncyclic. In that linear case subtracting its coefficient conjugate already gives a nonzero constant. This is a consequence about equivalent tests; it assigns no truth value to RH.

## Exact decisions

For Gaussian-rational input replace $w_p$ by $u_p/\sqrt p$ in P. The test becomes existence of a common zero of two rational real polynomials, with $|u_p|^2<p$. The radicals cancel term by term. Satisfiability means noncyclicity, including when the vector vanishes. Unsatisfiability means cyclicity, including zero-free interiors with boundary zeros. The supplied QF_NRA checker uses exact real algebra; it treats an indeterminate solver result as an error.

With `z3-solver==4.15.4.0` installed, run `python decide.py --self-test` or supply coefficients in increasing degree as real-imaginary pairs, for example `python decide.py '[["-1/2",0],[1,0]]'`. The ten examples include a complex boundary point and both outcomes for a two-prime polynomial. Lean checks the radial inequality and coefficient reconstruction; the analytic equivalence is proved above. [Decision procedure](decide.py) · [Lean certificate](PolynomialCyclicity.lean)
