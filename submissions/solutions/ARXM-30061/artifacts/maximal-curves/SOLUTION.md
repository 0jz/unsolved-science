# Three existence questions on maximal curves

The catalog quotes the abstract of Fanali and Giulietti's [On some open problems on maximal curves](https://arxiv.org/html/0906.2948v1). Its introduction asks the following three existence questions. In each, $q$ is allowed to be a prime power, $X$ is a smooth projective geometrically integral $\mathbb{F}_{q^2}$-maximal curve, and its complete Frobenius series $\mathcal{D}=|(q+1)P_0|$ has projective dimension three. Write $\epsilon_2$ for its third generic order and $j_2(P)$ for its third order at $P$, indexing from zero. Can one have

- **A.** $\epsilon_2=3$?
- **B.** $\epsilon_2=2$ and $j_2(P)=3$ at some $P\in X(\mathbb{F}_{q^2})$?
- **C.** $\epsilon_2=2$ and $j_2(P)=q+1-\lfloor2(q+1)/3\rfloor$ at some $P\in X(\mathbb{F}_{q^2})$?

All three answers are yes. The witnesses are those of Fanali and Giulietti, Theorems 3.5 and 4.1. The GK curve in A is due to [Giulietti and Korchmáros](https://arxiv.org/abs/0711.0445). The proof below combines standard curve theory with exact point counts and a direct Hasse-derivative calculation.

## A. The GK curve over $\mathbb{F}_{729}$

Take the smooth projective model of
$$
x^3+x=y^4,\qquad z^7=y^9-y.
$$
The base $x^3+x=y^4$ is a smooth plane quartic (the three partial derivatives of $X^3W+XW^3-Y^4$ cannot vanish simultaneously), hence is geometrically integral of genus three. Its unique point at infinity has $v(x)=-4, v(y)=-3$: in coordinates $X=1$, $Y$ is a parameter and $W+W^3=Y^4$ gives $v(W)=4$.

Over the algebraic closure the function $y^9-y$ has 27 simple finite zeros. There are nine distinct $y$-values, each has three distinct $x$-values, and $y-y_0$ is a local parameter since the derivative with respect to $x$ is one. At infinity $y^9-y$ has pole order 27. The Kummer extension has geometric degree seven by any of the simple zeros, and is tame and totally ramified at these 28 places, with no other ramification. The unique place above infinity is rational, and Riemann–Hurwitz gives $2g-2=7(2\cdot3-2)+28(7-1)=196$. On the affine chart the two defining equations have an invertible Jacobian minor in $x,y$, so counting affine solutions counts points on the smooth model there. The verifier counts 6,075 affine solutions over $\mathbb{F}_{729}$ and adds the point at infinity. The total $6076=729+1+2\cdot99\cdot27$ proves maximality.

At infinity the pole orders of $x,y,z$ are $28,21,27$. The affine ring is free over $k[x]$ with basis $y^jz^h$, $0\le j<4, 0\le h<7$, using the two monic equations in succession. The pole orders $21j+27h$ have distinct residues modulo 28. This rules out cancellation among the leading terms of the basis expansion over $k[x]$. Since the smooth affine chart is the complement of infinity, this computes the full space $L(28P_{\infty})$, with basis $1,z,x,y$. Thus the Frobenius dimension is three.

Compute Hasse derivatives by substituting $z+T$ for $z$ modulo $T^4$. The invertible Jacobian gives unique increments $\delta y,\delta x$ with zero constant term. In characteristic three they are
$$
\delta y=z^7-(z+T)^7,\qquad
R=(y+\delta y)^4-y^4,\qquad
\delta x=R-R^3.
$$
The positive-order row for order two vanishes. In rows one and three, the determinant in the $x,y$ columns is $z^{24}(y^9-y)=z^{31}$. It is nonzero in the function field. In the columns $1,z$, the rows of orders zero and one have determinant one, and the entries in rows of order at least two vanish. Therefore the least third generic order is three by the Hasse-derivative rank criterion. Proposition 2.1(c) of Fanali and Giulietti gives the last generic order $q=27$ for the maximal curve, yielding $(0,1,3,27)$.

## B and C. A Kummer curve over $\mathbb{F}_{49}$

Take the smooth projective model of $z^{16}=t(t+1)^6$. The valuation at $t=0$ is one on the right side and ensures geometric degree sixteen. At $0,-1,\infty$, the valuations of the right side are $1,6,-7$ and the ramification indices are $16,8,16$. The extension is tame, so the total different degree is $(16-1)+(16-2)+(16-1)=44$. Riemann–Hurwitz gives $g=1+(-32+44)/2=7$.

The fibers at zero and infinity each contain one rational point. At $-1$, the element $u=z^8/(t+1)^3$ satisfies $u^2=t$. Its two distinct residual roots in $\mathbb{F}_{49}$ give the two rational points there: in the quadratic intermediate field the place splits, and each of the resulting places is totally ramified of degree eight in the remaining extension. The other fibers are smooth and their rational points are exactly the roots of the defining equation over the corresponding $t$. The exact count is $148=49+1+2\cdot7\cdot7$, proving maximality.

At the rational $P_{\infty}$, the functions $z^3/(t+1), z, z^8/(t+1)^3$ have pole orders $5,7,8$, respectively, and no other poles. At points above $-1$ the valuations of $z,t+1$ are $3,8$, and at infinity they are $-7,-16$. The three pole orders generate $0,5,7,8,10,12,13$ below $2g=14$. The gap theorem allows exactly seven non-gaps in that range, so $L(8P_{\infty})$ has dimension four and orders $(0,1,3,8)$ at $P_{\infty}$.

The generic third order is either two or three by strict increase and $j_2(P_{\infty})=3$. In characteristic seven, the $p$-adic criterion applied to order three forces order two, since $\binom{3}{2}\not\equiv0\pmod 7$. The last generic order is seven by Proposition 2.1(c). This proves B, and the same rational point proves C because $8-\lfloor16/3\rfloor=3$.

## Theorem-to-verifier map

Run `python3.12 verify.py` from this directory. All computations use integer or polynomial arithmetic with exact reductions.

| Claim | Executable verification |
| --- | --- |
| A, field, maximality, Frobenius dimension | `finite_field` verifies inverses in the polynomial quotient. `gk_count_and_basis` exhausts the finite-field fibers, evaluates the genus and maximality equations, and checks the pole residues and basis weights. |
| A, generic third order | `gk_jets` checks both defining equations modulo $T^4$, the identically zero order-two row, and the order-three minor as a polynomial identity modulo the defining relation. |
| B and C, field, maximality, orders at infinity | `finite_field` verifies inverses. `kummer_witness` exhausts the fibers with the normalized branch counts, evaluates the genus and maximality equations, and checks the regularity inequalities, gap count, orders at infinity, and floor identity. |

The proof supplies the geometric hypotheses behind these computations and uses the Kummer ramification formula, Riemann–Hurwitz, the gap theorem, the Hasse-derivative order criterion, and the standard Frobenius-series order facts cited above. The script checks the exact witness calculations used with these theorems.
