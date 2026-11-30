# ARXC-30075 · Katz–Langevin Problem 3.1

Let $L$ be a finite field of characteristic $p$, let $\operatorname{Tr}:L\to\mathbb F_p$ be the absolute trace, and let $f:L\to L$ be any map. Problem 3.1 asks for necessary and sufficient conditions for the full Fourier spectrum of $bf$ to agree with that of $f$ for each $b\in L^\times$. The spectrum in the source is the set of values over all frequencies $a\in L$. [Katz and Langevin, §3, Problem 3.1](https://arxiv.org/pdf/1412.8530v3#page=6)

## Criterion

For $a,b,c,d\in L$, count ordered pairs of points of the graph of $f$ in the homogeneous trace section

$$
C_{b,a;d,c}
=\#\{(x,y)\in L^2:\operatorname{Tr}(bf(x)-ax-df(y)+cy)=0\}.
$$

Form the nonnegative integer

$$
E_f(b,d)=\sum_{a\in L}\ \prod_{c\in L}
       \bigl(C_{b,a;b,a}+C_{d,c;d,c}-2C_{b,a;d,c}\bigr).
$$

Then $f$ has the required invariance **if and only if**

$$
E_f(b,1)+E_f(1,b)=0\qquad\text{for every }b\in L^\times.
$$

In fact, $E_f(b,d)=0$ characterizes inclusion of the spectrum of $bf$ in that of $df$. This gives a test using only finite-field trace and integer arithmetic. It applies to permutations as well as arbitrary maps.

## Proof

Write $g_{b,a}(x)=\operatorname{Tr}(bf(x)-ax)$. For $t\in\mathbb F_p$ let $n_{b,a}(t)=\#g_{b,a}^{-1}(t)$. The trace condition in $C_{b,a;d,c}$ holds exactly when $g_{b,a}(x)=g_{d,c}(y)$. Grouping ordered pairs by the common value gives

$$
C_{b,a;d,c}=\sum_{t\in\mathbb F_p}n_{b,a}(t)n_{d,c}(t).
$$

Consequently the factor in the product defining $E_f$ is

$$
D_{b,a;d,c}:=C_{b,a;b,a}+C_{d,c;d,c}-2C_{b,a;d,c}
            =\sum_{t\in\mathbb F_p}(n_{b,a}(t)-n_{d,c}(t))^2.
$$

It is zero precisely when the two trace-fibre vectors agree.

Put $\zeta=\exp(2\pi i/p)$. The coefficient of $bf$ at $a$ is $W_b(a)=\sum_{j=0}^{p-1}n_{b,a}(j)\zeta^j$, with the residues represented by $0,\ldots,p-1$. Suppose $W_b(a)=W_d(c)$. The integer polynomial

$$
P(X)=\sum_{j=0}^{p-1}(n_{b,a}(j)-n_{d,c}(j))X^j
$$

vanishes at $\zeta$. The minimal polynomial of $\zeta$ over $\mathbb Q$ is $\Phi_p(X)=1+X+\cdots+X^{p-1}$, whose irreducibility follows from Eisenstein at $p$ applied to $\Phi_p(X+1)$. Since $\deg P\le p-1$ when $P\ne0$, $P$ is a constant multiple of $\Phi_p$. Both fibre vectors sum to $|L|$, so $P(1)=0$. As $\Phi_p(1)=p$, the multiple must be zero. The converse follows directly by substituting the fibre vectors in the coefficient formula. This proves

$$
D_{b,a;d,c}=0\quad\Longleftrightarrow\quad W_b(a)=W_d(c).
$$

Every product in $E_f$ is nonnegative. Their sum vanishes exactly when every product has a zero factor, which means that for each $a$ some $c$ has $W_b(a)=W_d(c)$. This is precisely the asserted spectrum inclusion. The two directions of inclusion give the criterion.

For computation, one may form the trace-fibre vectors directly and compare their distinct values. Across all $b\ne0$ and $a\in L$ this requires $(|L|-1)|L|^2$ point evaluations of $g_{b,a}$. The formula for $E_f$ also expresses the test purely in terms of section counts at trace zero.

## Exact examples

Represent $\mathbb F_8=\mathbb F_2[\alpha]/(\alpha^3+\alpha+1)$ by $0,\ldots,7$, encoding $1,\alpha,\alpha^2$ in bits of increasing significance. The permutation with value list $(2,5,6,3,0,4,1,7)$ has spectrum $\{-4,0,4\}$ for every nonzero $b$. The numbers of occurrences of $-4,0,4$ are $(1,4,3)$ for $b=1$ and $(3,4,1)$ for $b=\alpha^2$. The companion [verification script](verify.py) computes the coefficients directly as integers and checks both directional obstructions. It also checks the failure of invariance for $f(x)=x^7$, a map highlighted in the source.

The general equivalence is formalized in [Solution.lean](Solution.lean) as **SpectrumInvariance.problem_3_1**. The proof uses Mathlib's prime-order root-of-unity relation **IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int**, which credits de Launey and Flannery, *Algebraic Design Theory*, Lemma 2.8.5. [Mathlib's cyclotomic roots lemmas](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/RingTheory/Polynomial/Cyclotomic/Roots.lean)
