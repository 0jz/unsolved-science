# A one-quarter-class Jacobi system with spectrum equal to the real line

Ted Chihara's existence question in §2 of the OPSFA13 report asks for examples of one-quarter-class orthogonal polynomial systems whose orthogonality measure has support throughout the real line and whose lower limiting zero parameter is $-\infty$. The recurrence below has rational coefficients, is determinate, and gives an explicit residual bound both for the infinite operator and for its finite sections. Its diagonal and off-diagonal coefficients are nondecreasing. [Chihara's question in the conference report, p. 2](https://arxiv.org/pdf/1607.06196v2#page=2)

## Construction

In the half-line Jacobi matrix $J$ indexed by $n=1,2,\dots$, write $b_n$ for the diagonal and $a_n>0$ for the link from $n$ to $n+1$. Concatenate these blocks in increasing order of $m$ and then of $j$:

$$
m=2,3,\ldots,\qquad j=-m^2,\ldots,m^2,\qquad
L=m^6,\qquad t=j/m .
$$

Use $L+2$ consecutive sites per block. At every site in that block set $a_n=m^2$ and $b_n=2m^2+t$. This defines the link on the right edge of the block as well. In particular the sequence of links never decreases. Within a stage the diagonal values increase between blocks. At the transition from stage $m$ to stage $m+1$ the last diagonal is $2m^2+m$ and the next is $2m^2+3m+1$.

With the source's monic indexing, $c_n=b_n$ and $\lambda_{n+1}=a_n^2$. The diagonal goes to infinity, $b_n/a_n\to2$ because $|t|/m^2\le1/m$, and $a_{n+1}/a_n\to1$ even across a stage boundary. Thus

$$
\frac{\lambda_{n+1}}{c_n c_{n+1}}=
\frac{a_n}{b_n}\frac{a_n}{a_{n+1}}\frac{a_{n+1}}{b_{n+1}}\longrightarrow\frac14 .
$$

Carleman's criterion applies since the sum of $1/a_n$ from just one block per stage is $\sum_{m\ge2}(m^6+2)/m^2=\infty$. Hence the Jacobi operator is essentially self-adjoint on the finite sequences and the Hamburger moment problem is determinate. Its spectral measure at $e_1$ is an orthogonality measure for the recurrence. [Jacobi operators and Carleman's criterion, Teschl, Chapter 2](https://www.mat.univie.ac.at/~gerald/ftp/book-jac/jacop.pdf)

## A four-site residual

Conjugate by the diagonal unitary with entries $(-1)^n$ so that every link acquires a minus sign. In one block, give its interior $L$ sites the value $1/\sqrt L$ and put zero everywhere else. Call this unit vector $u$. At every site strictly inside its support the two link terms cancel $2m^2u$. At the first and last supported sites the residual $(J'-t)u$ is $m^2/\sqrt L$, and at the two buffer sites it is $-m^2/\sqrt L$. The buffer sites keep all four link coefficients inside the constant block. Thus

$$
\|(J'-t)u\|^2=4m^4/L=4/m^2,
\qquad
\langle J'u,u\rangle=t+2m^2/L .
$$

Here $J'$ denotes the conjugated operator. The same identities hold in every leading finite section containing that block. The attached Lean file verifies the residual formula at every integer site for arbitrary block length at least two, and the squared-error calculation. [Lean certificate](BlockResidual.lean)

## Spectrum and zeros

Fix any $E\in\mathbb R$. For each sufficiently large $m$, a nearest integer $j$ to $mE$ lies in $[-m^2,m^2]$. The corresponding block has $|t-E|\le 1/(2m)$. Its unit vector therefore has residual at $E$ of norm at most $5/(2m)$. These vectors have disjoint supports escaping to infinity, hence converge weakly to zero. Weyl's criterion puts $E$ in the essential spectrum. This holds for every real $E$. The vector $e_1$ is cyclic, since the recurrence with positive links successively generates $e_2,e_3,\ldots$ from $e_1$. Its spectral measure therefore has support equal to the whole spectrum, $\mathbb R$.

The finite-dimensional spectral theorem gives the same quantitative conclusion for zeros: every leading section that contains the chosen block has an eigenvalue within $5/(2m)$ of $E$. Indeed, a spectral distance larger than this would give a larger residual for every unit vector. The characteristic polynomial of the leading section is precisely the monic orthogonal polynomial by the tridiagonal determinant recurrence.

Finally, fix a positive integer $k$ and any $R>0$. Choose $k$ distinct sufficiently large stages and in each take $j=-m^2$. The corresponding Rayleigh quotients are $-m+2/m^4<-R$. Their supports are separated by buffers, so their cross terms under $J'$ vanish. By the min–max principle, the $k$th smallest zero in every sufficiently long section is below $-R$. This proves $\xi_k=-\infty$ for every $k$ and hence $\sigma=-\infty$ in the notation of the source.

## Scope and prior work

This is an explicit example for Chihara's existence question. Full-line support here follows from the displayed recurrence. A statement about every one-quarter-class system would require further hypotheses or a separate proof. Świderski studied the finite lower-edge problem under additional hypotheses. Yafaev obtained full-line absolutely continuous spectra in smooth critical regimes. The block construction gives a direct finite-section error bound and makes no assertion about the spectral type of its measure. [Świderski](https://arxiv.org/abs/1501.03420) · [Yafaev](https://arxiv.org/abs/2305.19680)
