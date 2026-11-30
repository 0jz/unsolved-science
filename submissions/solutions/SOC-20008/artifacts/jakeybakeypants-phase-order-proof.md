# Exact order of a cubic phase-type distribution with a constant numerator

## Statement

Consider the rational Laplace transform

$$
F(s)=\frac{c(a^2+b^2)}{(s+c)((s+a)^2+b^2)},\qquad c>0,\quad b>0,\quad a>c.
$$

Its minimum number of transient states in a continuous-time phase-type (PH) representation is

$$
n=\left\lceil\frac{\pi}{\arctan((a-c)/b)}\right\rceil .
$$

This answers Conjecture 1 of Commault and Mocanu, §6, p. 577, for their equation (42). Their Theorem 6 supplies the lower bound, Theorem 14 gives the three-state case, and the discussion of the conjecture reports an upper bound of one more state. The construction below attains the lower bound for every admissible real parameter triple. A PH distribution with a genuine complex pair must have a unique real pole of maximal real part, so the assumption $a>c$ covers the entire complex-pole case of (42). When $b=0$ and $a,c>0$, the sum of three independent exponentials of rates $c,a,a$ realizes (42). Its denominator degree is three, even for $a=c$, so its order is three. [Commault and Mocanu (2003)](https://doi.org/10.1080/0020717031000114986), [full text](https://people.smp.uq.edu.au/YoniNazarathy/AMSIschool2016/CommaultMocanu_forAssignment.pdf), [O’Cinneide (1990)](https://doi.org/10.1080/15326349908807134).

## Lower bound

Write $d=a-c>0$. In the source's Theorem 6 a transient generator with $m$ states, spectral abscissa $-\lambda_1$, and a pair of eigenvalues $-\lambda_2\pm i\omega$ obeys $\omega\le(\lambda_2-\lambda_1)\cot(\pi/m)$. To apply this to *any* PH representation of $F$, discard states unreachable from its initial row $\alpha$ and call the remaining generator $T$. All three poles of $F(s)=\alpha(sI-T)^{-1}(-T\mathbf1)$ are eigenvalues of $T$. Moreover the spectral abscissa of the reachable part is exactly $-c$, as follows. [O’Cinneide (1991)](https://doi.org/10.2307/1427620).

For any fixed $u>0$, every entry of $\beta=\alpha e^{uT}$ is positive, since each reachable state has a finite path that can be followed in time $u$. With $\beta_* =\min_i\beta_i$, the survival function satisfies

$$
S(t+u)=\beta e^{tT}\mathbf1\ \ge\ \beta_*\|e^{tT}\|_\infty
\ \ge\ \beta_* e^{t\,s(T)},
$$

where $s(T)$ is the spectral abscissa. The first bound uses nonnegativity of the semigroup and the maximum row sum norm, and the second uses the spectral radius. The simple poles in $F$ give $S(t)=O(e^{-ct})$ by partial fractions and integration from $t$ to infinity. Hence $s(T)\le-c$. The pole $-c$ is an eigenvalue, giving equality. Thus $b\le d\cot(\pi/m)$. The three distinct poles already force $m\ge3$, so this inequality is equivalent to $m\ge n$. Adding unreachable states can only increase the order.

## A generator with exactly the required rotation

Put $\theta=2\arctan(d/b)\in(0,\pi)$ and let $z_j=e^{ij\theta}$ for $0\le j<n$. In counterclockwise order these points cut the unit circle into $n-1$ arcs of angle $\theta$ and a last arc of angle $\delta=2\pi-(n-1)\theta\in(0,\theta]$. All vertices are distinct. We construct a conservative row generator $Q$ such that its action on the complex column $z=(z_j)_j$ is

$$Qz=(-d+ib)z,\qquad Q\mathbf1=0.$$

At vertices $j<n-1$ give the jump $j\to j+1$ rate $\lambda=(d^2+b^2)/(2d)$. The half-angle formula gives $\lambda(e^{i\theta}-1)=-d+ib$.

At the last vertex $z=z_{n-1}$ set $u=z_0-z$, $v=z_{n-2}-z$ and $w=(-d+ib)z$. In coordinates rotated to put $z$ on the positive real axis, the directed chord $u$ and the desired velocity $w$ have respective arguments $\pi/2+\delta/2$ and $\pi/2+\theta/2$. The argument of $v$ in the same ordering is $3\pi/2-\theta/2$. The angular difference between $u$ and $v$ is $\pi-(\delta+\theta)/2\in(0,\pi)$. Consequently there exist unique $p>0$ and $q\ge0$ such that $w=pu+qv$. Explicitly, with $[x,y]=\operatorname{Re}x\operatorname{Im}y-\operatorname{Im}x\operatorname{Re}y$,

$$
p=\frac{[w,v]}{[u,v]},\qquad q=\frac{[u,w]}{[u,v]} .
$$

Give the last vertex rate $p$ to state $0$ and rate $q$ to state $n-2$. Set all other off-diagonals to zero and each diagonal to minus its row's total outgoing rate. This proves both equations for $Q$. The forward rates give a directed cycle through all $n$ states. When $n\theta=2\pi$, $q=0$ and $p=\lambda$, so the construction includes exact sector boundaries.

## Nonnegative output and absorption

Set $r=d/b$. Define a column $h$ on the vertices by

$$h_j=1-\operatorname{Re} z_j-r\operatorname{Im} z_j.$$

The first chord joins the two zeros of this affine functional on the circle. In fact, for $z=e^{i\varphi}$, the expression is $2\sin(\varphi/2)\bigl(\sin(\varphi/2)-r\cos(\varphi/2)\bigr)$. Hence $h_0=h_1=0$ and $h_j>0$ for $2\le j<n$, whose angles lie strictly between $\theta$ and $2\pi$. The zero at state $1$, the first state visited from state $0$, also explains why the realized density and its first derivative both vanish at the origin.

Let $A=Q-cI$ and let $e_0$ be the row selecting state $0$. Since $Q$ acts on $z$ by $-d+ib$, acts on $\mathbf1$ by zero, and is real,

$$
g(t)=e_0 e^{tA}h
=e^{-ct}-e^{-at}\bigl(\cos(bt)+r\sin(bt)\bigr).
$$

The transform is therefore

$$
G(s)=\frac{1}{s+c}-\frac{s+a+d}{(s+a)^2+b^2}
=\frac{d^2+b^2}{(s+c)((s+a)^2+b^2)}.
$$

To put this positive realization in PH form, let $v=(-A)^{-1}h=\int_0^\infty e^{tA}h\,dt$. The integral converges because $Q$ is conservative and $c>0$. Every entry of $v$ is positive because the directed cycle reaches a state with positive $h$ from every vertex. Take $D=\operatorname{diag}(v)$ and $T=D^{-1}AD$. Off-diagonal entries of $T$ are nonnegative, $-T\mathbf1=D^{-1}h\ge0$, and every eigenvalue of $T$ has strictly negative real part by similarity to $A$. These are the transient-generator conditions. With all initial mass at state $0$, the absorption density is

$$
e_0e^{tT}(-T\mathbf1)=g(t)/v_0,\qquad v_0=G(0)=\frac{d^2+b^2}{c(a^2+b^2)} .
$$

Its transform is $G(s)/G(0)=F(s)$, which proves the upper bound and hence the formula for the minimum order.

## Exact certificates

For rational $a,b,c$ every vertex can be computed by repeated multiplication by

$$e^{i\theta}=\frac{b^2-d^2+2ibd}{b^2+d^2}.$$

All rates, determinants and diagonal scalings are then rational. Stop before adding the first new vertex for which the old imaginary part is negative and the new one is nonnegative. Each turn lies strictly between zero and $\pi$, so this is exactly the first crossing of angle $2\pi$, including a return to $1$. The companion Python checker accepts any admissible rational inputs. It implements this stopping rule and checks the generator, support and resolvent identities. It independently verifies the whole transfer of the resulting PH matrix with $k=-T\mathbf1$ and $P(s)=(s+c)((s+a)^2+b^2)$. It checks $P(T)k=0$ entrywise and $(e_0k,e_0Tk,e_0T^2 k)=(0,0,c(a^2+b^2))$. These identities give the cubic constant-numerator transform by multiplying $(sI-T)^{-1}k$ by $P(s)$. Thus each finite certificate checks every transform argument exactly. The proof above covers arbitrary real inputs.

Run `python3 artifacts/jakeybakeypants-phase-order.py` for nine cases, including $b=0$, both sides of the four-state cutoff, exact equality at the cutoff, and examples with 13 and 32 states. Run `python3 artifacts/jakeybakeypants-phase-order.py 2 6/5 1` for an individual five-state example.

The source separately asks in Problem 5 about variable numerators and the existence of a three-state representation. Horváth and Telek subsequently characterized the PH(3) class. The result here concerns the constant numerator in Conjecture 1 and determines the order even when it is arbitrarily large. [Horváth and Telek (2009)](https://doi.org/10.1016/j.peva.2008.11.002).
