# A lower bound for the number-of-IRRs question in SOC-20781

Let a real transaction have cashflows $a_0,\ldots,a_n$ with $a_0<0<a_n$. Write $H=1+\sigma_1$ and $L=1+\sigma_K$ for the largest and smallest gross returns of the pure investments in its Cuthbert partition. Let $\beta_1,\ldots,\beta_r$ be the gross returns $1+u>0$ at which the transaction has zero net present value, listed with algebraic multiplicity. In particular, a negative admissible net rate $-1<u<0$ is included. Then

$$
\frac{H}{L}\ \ge\ \left(\frac{n}{n-r+1}\right)^2
\left(\frac{1}{r}\sum_{i=1}^r\beta_i\right)
\left(\frac{1}{r}\sum_{i=1}^r\frac{1}{\beta_i}\right)
\ \ge\ \left(\frac{n}{n-r+1}\right)^2.
$$

This answers both questions in Section 6 of [Cuthbert (2023)](https://doi.org/10.3390/jrfm16080348), including all intermediate odd $r$ between $5$ and $n-1$. The partition theorem and the definition of a pure investment used below are from Section 2 of that paper.

## 1. Discounted prefixes and suffixes

In each pure block $b_0,\ldots,b_d$ at its own gross return $G$, the numbers $v_j=b_j/G^j$ have all prefix sums nonpositive, since invested capitals are nonnegative, and have total sum zero. Thus every suffix sum is nonnegative. All block rates satisfy $0<L\le G\le H$ since the final cashflow is positive and the block rates decrease.

Multiplying $v_j$ by the decreasing positive weights $(G/H)^j$ preserves nonpositivity of every prefix. Indeed, for $V_j=\sum_{i=0}^j v_i$ and decreasing $w_i$, the weighted prefix through $t$ is $w_tV_t+\sum_{j<t}(w_j-w_{j+1})V_j$. With increasing positive weights $(G/L)^j$, the corresponding suffix formula preserves nonnegativity of every suffix. Explicitly, for $T_j=\sum_{i=j}^{d}v_i$, the weighted suffix from $t$ is $w_tT_t+\sum_{j=t+1}^{d}(w_j-w_{j-1})T_j$.

A global prefix consists of complete blocks and a block prefix. A global suffix consists of a block suffix and complete blocks. Shifting a block's time origin multiplies its discounted sums by a positive constant. Hence

$$
\sum_{j=0}^t a_j/H^j\le0,\qquad
\sum_{j=t}^n a_j/L^j\ge0\qquad (0\le t\le n). \tag{1}
$$

Zero cashflows within blocks satisfy the same argument.

## 2. An exact symmetric-polynomial inequality

For positive $x_1,\ldots,x_r$, set $h_0=1$ and let $h_k$ be the sum of all degree-$k$ monomials in these variables, each with coefficient one. Write $S=\sum_i x_i$. For every $k\ge1$,

$$
r k\,h_k \ \ge\ (r+k-1)S\,h_{k-1}. \tag{2}
$$

For $k=1$ the two sides agree. For $k\ge2$ their difference has the following sum-of-squares certificate, where $X$ is the list of variables. Appending $x_i,x_j$ makes two additional copies in that list.

$$
r k\,h_k(X)-(r+k-1)S\,h_{k-1}(X)
=\sum_{i<j}(x_i-x_j)^2 h_{k-2}(X,x_i,x_j). \tag{3}
$$

To verify (3), fix a degree-$k$ monomial $x^\alpha$, and let $s$ be the number of occupied coordinates ($\alpha_i>0$). Its left coefficient is $rk-(r+k-1)s$. In $h_{k-2}(X,x_i,x_j)$ the coefficient of $x^\gamma$ is $(\gamma_i+1)(\gamma_j+1)$ for nonnegative $\gamma$ of the required degree, by distributing each of the two exponents among its two copies. After multiplying by $(x_i-x_j)^2$, a pair of occupied indices contributes $-2$ to the coefficient of $x^\alpha$. This follows by expanding $(\alpha_i-1)(\alpha_j+1)-2\alpha_i\alpha_j+(\alpha_i+1)(\alpha_j-1)$. One occupied index $i$ paired with an unoccupied index contributes $\alpha_i-1$. Two unoccupied indices contribute zero. Summing gives

$$-s(s-1)+(r-s)(k-s)=rk-(r+k-1)s,$$

as required for every monomial. The right side of (3) is nonnegative at positive inputs, proving (2).

## 3. A one-sided root bound

Consider any real cashflow vector of this order with $a_0<0$, $a_n\ne0$, and a gross rate $D>0$ at which all discounted prefixes are nonpositive. Let $\beta_i>0$ be its positive gross roots with multiplicity, and put $m=n-r$. We show

$$D\ge\frac{n}{m+1}\frac{\sum_i\beta_i}{r}. \tag{4}$$

The result concerns $r\ge1$, which holds for the transaction in the theorem by the endpoint signs. Put $x_i=\beta_i/D$ and $F(z)=-\sum_{j=0}^n a_j (z/D)^j$. Its roots $D/\beta_i$ have the same multiplicities as the gross roots because rescaling and reciprocation preserve multiplicities away from zero. Consequently

$$F(z)=Q(z)\prod_i(1-x_i z),\qquad \deg Q=m.$$

The formal power series $F(z)/(1-z)=\sum_{j\ge0} C_j z^j$ has $C_j\ge0$ for every $j$ by the prefix hypothesis, and $C_0=-a_0>0$. For indices above $n$, $C_j=C_n$. The generating function for the $h_k$ is $\prod_i(1-x_i z)^{-1}$. Set $h_{-1}=0$. Since the coefficient of $z^{m+1}$ in $Q$ is zero, multiplying these formal identities gives

$$0=\sum_{j=0}^{m+1} C_j\,(h_{m+1-j}-h_{m-j}). \tag{5}$$

Suppose $D$ were smaller than the right side of (4). Then $S/r>(m+1)/n$. For $1\le k\le m+1$, $(r+k-1)/k$ is at least $(r+m)/(m+1)=n/(m+1)$ since $r\ge1$. Inequality (2) therefore gives $h_k>h_{k-1}$ throughout this range. We also have $h_0-h_{-1}=1$. Every summand in (5) is nonnegative and the term with $j=0$ is positive. This contradicts (5) and proves (4).

## 4. The two extremal rates

Apply (4) first at $D=H$, using the prefix assertion of (1). Now take $b_j=-a_{n-j}$ and $D=1/L$. Every discounted prefix of $b$ is nonpositive because

$$\sum_{j=0}^{t} b_j L^j=-L^n\sum_{i=n-t}^n a_i/L^i\le0.$$

Also $b_0=-a_n<0$. The gross roots of $b$ are $1/\beta_i$ with the same multiplicities, as seen by reversing the transaction polynomial. Applying (4) again bounds $1/L$ below by $n/(m+1)$ times the mean reciprocal gross root. Multiplying the bounds gives the first displayed inequality. Cauchy–Schwarz gives $(\sum_i\beta_i)(\sum_i 1/\beta_i)\ge r^2$, proving the second.

## Reproduction

Run `python3 jakeybakeypants-irr-certificate.py` in this directory. It checks the symbolic coefficient identities in (3) with indeterminate exponents and counts, and exercises the factorization, prefix convolution and bounds on exact rational examples. The proof above supplies the arbitrary-degree factorization and sign argument. The checker uses Python's standard library and integer or rational arithmetic throughout.
