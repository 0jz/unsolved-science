# Absolutely continuous density for finite-rank unitary perturbations

Section 5 of [Liaw's 2012 survey](https://arxiv.org/pdf/1205.4376v1) asks for the higher-rank counterpart of its scalar density computation in Equation (6.4). [Liaw and Treil (2019), Theorem 5.6](https://doi.org/10.2140/apde.2019.12.449) give the density identity in finite-rank perturbation coordinates. [Liaw, Martin and Treil, Theorem 2.1](https://arxiv.org/abs/2005.02897) give the formula for the full matrix Aleksandrov–Clark family. The proof below follows that computation and gives the resolvent identification in the survey's coordinates. The catalog cites the whole survey. This submission addresses the explicit density question in Section 5.

## Statement

Let $U_0$ and its rank-$n$ unitary extensions $U_A$ be as in (5.3), for arbitrary finite $n\ge 1$. Let $D,D_*$ be the initial and final defect spaces, and $J,J_*$ their isometric inclusions. Thus $U_0$ vanishes on $D$, is an isometry from $D^\perp$ onto $D_*^\perp$, and is completely nonunitary. For every unitary $A:D\to D_*$, set $U_A=U_0+J_*AJ^*$.

Let $M_A(E)=J_*^* E_{U_A}(E)J_*$ be the matrix spectral measure and $m$ normalized Lebesgue measure on the circle. In these defect-space coordinates the survey's characteristic function is $\Theta(z)=zJ_*^*(I-zU_0^*)^{-1}J$. For each $A$, for $m$-almost every $\xi$, set $X=\Theta(\xi) A^*$. Then
$$
  \frac{d(M_A)_{\rm ac}}{dm}(\xi)
  =(I-X^*)^{-1}(I-X^*X)(I-X)^{-1}.
$$
Here $\Theta(\xi)$ is the nontangential boundary value. The trace of this matrix is the density of $\operatorname{tr}M_A$, a scalar measure of maximal spectral type for $U_A$.

## Proof

Fix $A$ and $z$ in the open disk. Write $R_j=(I-zU_j^*)^{-1}$ for $j=0,A$, and $Q=J_*^*R_AJ_*$. Since $U_0^*J_*=0$, we have $R_0J_*=J_*$. The resolvent identity $R_A=R_0+zR_0JA^*J_*^*R_A$ gives $Q=I+\Theta(z)A^*Q$. Write $X=\Theta(z)A^*$. Then $Q=(I-X)^{-1}$ because a square matrix with a right inverse is invertible.

The spectral theorem gives the compressed Carathéodory transform
$$
 H(z)=\int_{\mathbb T}\frac{1+z\bar\zeta}{1-z\bar\zeta}\,dM_A(\zeta)
     =2Q-I=(I+X)(I-X)^{-1}.
$$
Its real part $(H+H^*)/2$ is the Poisson extension of $M_A$. Multiplying $H+H^*$ by $I-X^*$ on the left and $I-X$ on the right yields
$$
 (I-X^*)(I+X)+(I+X^*)(I-X)=2(I-X^*X).
$$
Cancel the invertible factors to obtain the claimed expression for the Poisson extension in the disk.

By Fatou's boundary theorem applied entrywise to the finite matrix measure, this Poisson extension has nontangential limit $d(M_A)_{\rm ac}/dm$ almost everywhere. The bounded analytic matrix $\Theta$ has nontangential limits almost everywhere. The determinant $\det(I-\Theta(z)A^*)$ is bounded analytic and has value 1 at zero. Boundary uniqueness for bounded analytic functions gives a nonzero boundary value almost everywhere. Taking limits in the disk identity proves the formula for the fixed $A$. Since $A$ was arbitrary, this holds for every unitary parameter with an almost-everywhere conclusion for each parameter.

The orthogonal complement of the cyclic span of $D_*$ reduces $U_A$ and is orthogonal to both $D_*$ and $D=U_A^*D_*$. On it $U_A$ equals $U_0$, so complete nonunitarity forces the complement to vanish. Thus $\operatorname{tr}M_A$ has maximal scalar spectral type. If $\Theta$ is inner, the middle factor in the density vanishes almost everywhere for every $A$. Conversely, if even one $U_A$ has purely singular spectrum, the density vanishes almost everywhere. Invertibility gives $I-X^*X=0$ there. Since $X$ is square, it is unitary there, and then $\Theta=XA$ is unitary there. In rank one this becomes $(1-|\theta|^2)/|A-\theta|^2$, the survey's Equation (6.4).

## Theorem-to-verifier map

Run **python3.12 verify_density.py**. The verifier expands the cleared Cayley identity in the free associative ring on two generators with integer coefficients. It compares the coefficient of every word arising in the expansion, with the empty word representing the identity. Specializing the generators to $X$ and $X^*$ proves the algebraic step for arbitrary matrix dimension. Cancellation, spectral representation, cyclicity, and boundary passage are proved above using the stated standard theorems.
