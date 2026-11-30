# An excluded vertex in the four-dimensional torus

Gray and Johnson ask for the feasible region of the two-step stay probabilities of balanced red–blue colourings of high-dimensional discrete tori. They propose a convex hull for dimensions $m\ge3$. In dimension $4$ their proposed hull contains $(5/8,25/64)$. In fact every balanced colouring of every torus with side length $n\ge3$ satisfies

$$80p_R-64p_B\;\le\;25-\frac{1}{32^4}.$$

Thus the point is excluded even in the asymptotic region. The underlying obstruction also answers their independent exact cover question negatively for every pair $(m,r)$ with $r\ge2$ and $2m+r$ prime, including their first unresolved case $(4,3)$. [Celebration collection, §6](https://arxiv.org/pdf/2310.18163) · [Gray and Johnson, Questions 10–11](https://arxiv.org/pdf/2307.06054) · [Journal article](https://doi.org/10.1016/j.disc.2025.114645)

## Prime-period obstruction for independent exact covers

Let $d=2m$. An independent exact $r$-cover of the nearest-neighbour graph on $\mathbb Z^m$ is a set $S$ with no adjacent pair such that each point outside $S$ has exactly $r$ neighbours in $S$. Its indicator $f$ satisfies

$$Tf=r\boldsymbol 1,\qquad T=rI+\sum_{i=1}^m(\tau_{e_i}+\tau_{-e_i}),$$

where $(\tau_v f)(x)=f(x+v)$. At points of $S$, the shifts sum to zero. At other points they sum to $r$.

Suppose $p=d+r$ is prime and $r\ge2$. Work with the commuting translation operators modulo $p$. Frobenius yields

$$T^p f = \left(rI+\sum_i(\tau_{pe_i}+\tau_{-pe_i})\right)f \pmod p.$$

Here $r^p\equiv r\pmod p$. Since $T\boldsymbol 1=p\boldsymbol 1$, the covering equation implies $T^p f\equiv0\pmod p$. For each point $x$, the integer

$$r f(x)+\sum_i(f(x+pe_i)+f(x-pe_i))$$

therefore belongs to $\{0,p\}$. If $f(x)=0$, the integer is at most $d<p$, so all the shifted values are zero. If $f(x)=1$, it is at least $r>0$, so all shifted values are one. Thus $f$ is periodic with period $p$ in every coordinate. The use of Frobenius to force a period is related to prime-cardinality tiling arguments. Here the translation operator has weight $r$ at the origin and the equation has right-hand side $r$. [Horak and Kim, §4](https://arxiv.org/abs/1603.00051)

On $(\mathbb Z/p\mathbb Z)^m$ the characters form a basis. For a character indexed by $a=(a_1,\ldots,a_m)$, the eigenvalue of $T$ is

$$r+\sum_{i=1}^m(\zeta^{a_i}+\zeta^{-a_i}),\qquad \zeta=e^{2\pi i/p}.$$

After reducing all exponents to $[0,p-1]$, this is the evaluation at $\zeta$ of an integer polynomial $Q(X)$ of degree at most $p-1$. Its coefficients sum to $p$, and its constant coefficient is at least $r\ge2$. If it vanished at $\zeta$, it would have to be a rational constant multiple of the prime cyclotomic polynomial $\Phi_p(X)=1+X+\cdots+X^{p-1}$. The coefficient sum makes the multiple $1$, contradicting the constant coefficient. Thus every eigenvalue is nonzero. The only periodic solution is the constant $r/p$, which fails to be binary.

This excludes all such pairs $(m,r)$ and in particular $m=4$, $r=3$, $p=11$. The independent exact-cover constructions of Chau concern the existence of a regular graph supporting each prescribed cover size. Here the ambient graph is the fixed integer lattice. [Chau, *Graphs with Independent Exact $r$-covers for all $r$*](https://arxiv.org/abs/2501.05854)

## Local obstruction near a blue vertex

Consider a balanced colouring of the $m$-dimensional torus, with $n\ge3$. Let $a(v)$ be the degree of a red vertex within its colour, and $b(v)$ the degree of a blue vertex within its colour. Put $l=d-r$. Call a red vertex good if $a(v)\in\{0,d\}$, and a blue vertex good if $b(v)=l$.

Assume a blue vertex has only good vertices in the translated box $[-p,2p-2]^m$. Lift the torus colouring to $\mathbb Z^m$ with that blue vertex at the origin. If a red vertex in the box had degree $d$ within its colour, then every neighbour of it would be red. Every such neighbour that lies in the box has positive red degree and is good, so it also has red degree $d$. A path inside the box from the initial vertex to the origin propagates this condition until it contradicts the blue colour of the origin. Hence all red vertices in the box have red degree zero.

Let $f$ be the red indicator on the lifted lattice. It satisfies $Tf=r\boldsymbol 1$ everywhere in the box. For any $x\in[-1,p-1]^m$, the computation of $T^p f(x)=T^{p-1}(Tf)(x)$ only uses $Tf$ at shifts of $x$ by at most $p-1$ nearest-neighbour steps. Those points all lie in $[-p,2p-2]^m$. The Frobenius argument therefore gives $f(x)=f(x\pm pe_i)$ at every such $x$, even though the covering equation was assumed only inside the box.

Restrict $f$ to $[0,p-1]^m$ and extend with period $p$. Every nearest-neighbour value in this periodic extension matches its original value for the purpose of evaluating $Tf$ in the cube. More explicitly, a shifted coordinate equal to $p$ can be wrapped to $0$, using the relation at the point with coordinate $0$. A shifted coordinate equal to $-1$ can be wrapped to $p-1$, using the relation at the point with coordinate $-1$. Thus the extended function is a binary periodic solution of the covering equation, which has just been ruled out.

Each blue vertex consequently has a bad vertex in its translated box. One bad vertex can account for at most $(3p-1)^m$ blue roots, the number of offsets in the box. This bound also holds if some offsets coincide modulo the torus side length. Thus the number of bad vertices is at least $|B|/(3p-1)^m$.

## Quantitative separation

A two-step walk can be counted by its middle vertex, so $d^2p_R=\mathbb E_R[a^2]$ and $d^2p_B=\mathbb E_B[b^2]$, with uniform expectation within each colour. The two classes have the same average internal degree: each has the same size and the same number of incident edges to the other colour. Denote the common average by $\mu$.

Expanding both squares and using $\mathbb E_R[a]=\mathbb E_B[b]=\mu$ gives

$$l^2-2ldp_R+d^2 p_B
=\mathbb E_B[(b-l)^2]+\frac{2l}{d}\mathbb E_R[a(d-a)].$$

A bad blue vertex contributes at least one inside the first expectation. A bad red vertex contributes at least one to the second weighted expectation when $l\ge m$, since $2l/d\ge1$ and $a(d-a)\ge1$. Since the classes have equal size, the deficit is at least the total bad count divided by $|B|$. It follows that for every $2\le r\le m$ such that $p=2m+r$ is prime,

$$2ldp_R-d^2p_B\le l^2-(3p-1)^{-m}.$$

For $m=4$, $r=3$ we have $d=8$, $l=5$, $p=11$ and obtain the displayed inequality. The proposed vertex $(l/d,l^2/d^2)=(5/8,25/64)$ would give equality in the unsharpened bound. The explicit positive gap excludes it and every asymptotic limit equal to it.

## Exact arithmetic check for $(m,r)=(4,3)$

`verify_spectrum.py` independently checks the finite periodic obstruction in characteristic $199$. The element $18$ has order $11$ in that field. The script enumerates all $11^4$ Fourier eigenvalues of $T$ and verifies that none is zero. The Fourier basis remains invertible in this field because $199$ is prime, it contains the requisite roots, and $199\nmid11$. The unique solution of the equation modulo $199$ is the constant $3/11=145$, different from the binary values $0,1$. The periodicity, local-to-global argument and quantitative deficit are supplied by the written proof for arbitrary lattice and torus sizes.
