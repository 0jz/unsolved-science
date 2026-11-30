# Failure of eventual Laplacian vanishing for a Hessian-nilpotent series

Contributor **unbowedgod**

Open Problem 5.2 of Wenhua Zhao's *Some Properties of and Open Problems on Hessian Nilpotent Polynomials* asks for a nonpolynomial complex formal power series $P$ whose Hessian is nilpotent and for which $\Delta^m(P^{m+1})$ fails to vanish eventually. The four-variable series below has a Hessian whose fourth power is zero and has $\Delta^m(P^{m+1})\ne0$ for every $m\ge 2$. [Zhao, arXiv:0704.1689v2](https://arxiv.org/abs/0704.1689v2) · [Published paper, Open Problem 5.2](https://www.impan.pl/shop/en/publication/transaction/download/product/85371)

## The series

In $R=\mathbb C[[z_1,z_2,z_3,z_4]]$, define
$$
u=z_1+i z_2,\qquad v=z_1-i z_2,\qquad s=z_3+i z_4,\qquad
g=(1-u)^{-1}.
$$

Set $P=g-1-u+vs^2$. The inverse exists in $R$ because $1-u$ has constant term 1. The identity $g-1-u=u^2g$ gives order at least two. If $P$ were a polynomial, $g=P+1+u-vs^2$ would be a polynomial inverse for the nonconstant polynomial $1-u$, impossible because units in a polynomial ring over a field are constant.

## Hessian nilpotence

Use column vectors $a=(1,i,0,0)^{\mathsf T}$, $b=(1,-i,0,0)^{\mathsf T}$ and $c=(0,0,1,i)^{\mathsf T}$. The pairing is the bilinear dot product, so $a^{\mathsf T}b=b^{\mathsf T}a=2$ and every other pairing among $a,b,c$ is zero. The formal product and inverse rules give
$$
H=\operatorname{Hess}P
 = 2g^3 aa^{\mathsf T} + 2s(bc^{\mathsf T}+cb^{\mathsf T}) + 2vcc^{\mathsf T}.
$$

In a product of rank-one matrices, $(xy^{\mathsf T})(zw^{\mathsf T})=(y^{\mathsf T}z)xw^{\mathsf T}$. Only two products survive in $H^2$, giving $H^2=8sg^3(ac^{\mathsf T}+ca^{\mathsf T})$. The pairings among $a,c$ all vanish, so $(H^2)^2=0$.

## Nonvanishing

Let $D_j=\partial/\partial z_j$. Set $U=D_1-iD_2$, $V=D_1+iD_2$, $S=D_3-iD_4$ and $T=D_3+iD_4$. The $D_j$ commute, as is seen coefficientwise on formal series, and hence these four operators commute. Using $i^2=-1$, the standard Laplacian $\sum_j D_j^2$ equals $UV+ST$. Since $T$ kills $u,v,s$, it kills $P^{m+1}$ and every $UV$ iterate of $P^{m+1}$. Consequently $\Delta^m P^{m+1}=U^mV^m P^{m+1}$.

Now $V(P)=2s^2$ and $V(2s^2)=U(2s^2)=0$. Repeated Leibniz differentiation gives
$$
V^m(P^{m+1})=(m+1)!(2s^2)^m P.
$$

Also $U(P)=2(g^2-1)$ and $U(g)=2g^2$, so $U^2(P)=8g^3$. Inductively, differentiating $g^{m+1}$ gives $2(m+1)g^{m+2}$, which yields $U^m(P)=2^m m!\,g^{m+1}$ for every $m\ge 2$. Thus for all those $m$,
$$
\Delta^m P^{m+1}=4^m(m+1)!\,m!\,s^{2m}g^{m+1}\ne 0.
$$

All factors are nonzero in the characteristic-zero domain $R$, completing the proof.

The Lean proof uses Mathlib's multivariate formal power series ring over $\mathbb C$. Its conclusion includes the order bound, exclusion from the polynomial subring, nilpotence of the Hessian, and nonvanishing at arbitrarily large $m$ for the standard Laplacian.
