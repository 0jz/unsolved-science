# ARXM-30130 · A self-adjoint counterexample to Problem 22

**Contributor** `unbowedgod`

Problem 22 of Madou, Remizov and Vafadar's survey asks whether a semigroup in the sectorial-form setting of Problem 21, uniformly bounded in the supremum norm, always satisfies
\[
\|gT(t)f\|_\infty\le \|gf\|_\infty\qquad(t\ge 0)
\]
for a strictly positive weight \(g\) with \(g,1/g\in L^\infty\). The answer is negative even when the form is symmetric and nonnegative. In the example below, every strictly positive weight fails at every positive time. [Source survey, §6, Problems 21–22](https://arxiv.org/html/2410.00416v2#Thmproblem22)

## Form and semigroup

Take \(\Omega=\{0,1,2\}\) with counting measure and \(V=\mathbb C^3=L^2(\Omega)\). Use the inner product linear in its first argument, and let
\[
Pu=\frac{u_0+u_1+u_2}{3}(1,1,1),\qquad
a(u,v)=\langle Pu,v\rangle
      =\frac{(u_0+u_1+u_2)\overline{(v_0+v_1+v_2)}}{3}.
\]
The form is densely defined, symmetric and nonnegative, so it has sectorial angle zero. Since \(P\) is the orthogonal projection onto the constants, the square of the form norm is between \(\|u\|_2^2\) and \(2\|u\|_2^2\). Thus the form is closed and the associated operator on the full domain is \(P\).

The generator \(-P\) gives the entire semigroup
\[
T(z)=(I-P)+e^{-z}P.
\]
The projection identities give \(T(0)=I\) and \(T(z+w)=T(z)T(w)\). Orthogonality gives \(\|T(z)u\|_2\le \|u\|_2\) when \(\operatorname{Re}z\ge0\). In particular this is a strongly continuous, bounded analytic semigroup in the setting of the source.

For real \(t\ge 0\), write \(a_t=(1-e^{-t})/3\). Every row of \(T(t)\) has diagonal entry \(1-a_t\) and two off-diagonal entries \(-a_t\). Its absolute row sum is \(1+a_t\le 4/3\). The row sum bounds its action on complex vectors in the supremum norm, and choosing signs to match any row attains it. Thus the exact uniform bound is \(4/3\).

## Every weight fails

Fix any \(t>0\) and any positive weight \(g\). Put \(h_i=1/g_i\) and pick an index \(i\) minimizing \(h_i\). Write \(j,k\) for the other indices. Set \(f_i=h_i, f_j=-h_j, f_k=-h_k\). Then \(\|gf\|_\infty=1\), while
\[
(T(t)f)_i
 = h_i+a_t(h_j+h_k-h_i)
 > h_i.
\]
The strict inequality uses \(a_t>0\), \(h_j\ge h_i\) and \(h_k>0\). Consequently \(\|gT(t)f\|_\infty>1\). Every strictly positive weight and its inverse are bounded on this measure space.

## Attribution and verification

TrueTuring previously documented a negative answer to Problem 22 using a damped rotation in dimension two. The example here uses a symmetric form and a self-adjoint semigroup on three atoms. It gives a violation at each specified positive time. The question as stated allows semigroups that do not preserve the positive cone. [TrueTuring's prior counterexample](https://www.trureturing.org/research/madou-remizov-vafadar-2024-linf-weight-contraction/)

`Solution.lean` checks the projection and form identities, the complex-time semigroup law, differentiability and the generator, Hilbert norm contractivity, the uniform supremum bound and the violation for every positive weight and time. The finite-dimensional argument above identifies these coordinates with the closed sesquilinear form and norms of the survey. `verify.py` checks the rational matrix certificate and the coefficient inequalities in the signed witness. It uses rational values of \(e^{-t}\) through the parameter \(q\), with exact test arithmetic.
