# Counterexample to unique continuation along level surfaces

This answers Problem 2.1 of the arXiv source, numbered Problem 3.1 in the journal. The question takes two nonconstant solutions \(u,v\) of the same elliptic equation. If \(u\) vanishes on a connected smooth hypersurface and \(v\) vanishes on a relatively open patch of it, must \(v\) vanish on the whole hypersurface? The answer is **no** under the stated symmetric, uniformly elliptic, Lipschitz coefficient hypotheses for dimensions \(n\ge 2\). The example takes \(n=3\). [arXiv source, §2](https://arxiv.org/pdf/2003.11441v1) · [Journal source, §3](https://rendiconti.dmi.units.it/volumi/52/031.pdf)

## Construction

Put \(t_+=\max(t,0)\) and define
\[
H_k(x)=x_+^k-2(x-1)_+^k+(x-2)_+^k,
\qquad
\phi(x)=\frac{H_4(x)}{24},\qquad b(x)=-\frac{H_2(x)}4.
\]
For \(k\ge 2\), each shifted positive-part power is differentiable at its join, with derivative zero there. Thus \(H_k'=kH_{k-1}\), so \(\phi''=H_2/2=-2b\) and \(b'=-H_1/2\).

Take \(\Omega=\mathbb R^3\) and set
\[
A(x,y,z)=\begin{pmatrix}1&0&0\\0&1&b(x)\\0&b(x)&1\end{pmatrix},
\qquad u(x,y,z)=z,\qquad v(x,y,z)=yz+\phi(x).
\]
The functions \(H_1,H_2\) satisfy \(0\le H_1\le 1\) and \(0\le H_2\le 2\). For \(H_2\), the four successive pieces cut at \(0,1,2\) are \(0,x^2,2-(x-2)^2,2\). For \(H_1\) they are \(0,x,2-x,0\). Hence \(|b|\le 1/2\) and \(|b'|\le 1/2\). Symmetry and the estimate
\[
|2b(x)\xi_y\xi_z|\le \tfrac12(\xi_y^2+\xi_z^2)
\]
give the uniform bounds \(\tfrac12|\xi|^2\le \xi^T A\xi\le 2|\xi|^2\). The mean value theorem gives global Lipschitz continuity of \(b\) and therefore of \(A\). In Frobenius norm, for example, the Lipschitz constant for \(A\) is at most \(\sqrt{2}/2\) with respect to Euclidean distance.

The fluxes are
\[
A\nabla u=(0,b(x),1),\qquad
A\nabla v=(\phi'(x),z+b(x)y,b(x)z+y).
\]
They are continuously differentiable. The first divergence is zero and the second is \(\phi''(x)+b(x)+b(x)=0\). The equations therefore also hold weakly by integration by parts against compactly supported smooth test functions. Both solutions are nonconstant.

Now take \(S=\{z=0\}\) and \(\Sigma=\{(x,y,0):x<0\}\). The plane is a connected smooth hypersurface, with the global coordinate parametrization \((x,y)\mapsto(x,y,0)\). The half-plane is nonempty, relatively open and proper in \(S\). The trace of \(u\) on \(S\) is zero. For \(x<0\) all three positive-part terms vanish, so \(v|_\Sigma=0\). At \((1,0,0)\in S\), \(v=1/24\).

## Lean certificate

`LevelSurface.counterexample` verifies the symmetric matrix, global coefficient estimate, uniform ellipticity, ordinary derivative-based divergence identities with continuously differentiable fluxes, and the nodal and nonconstancy witnesses. `IsSolution.weak` proves the integral identity for all compactly supported \(C^1\) test functions. The plane is the range of the smooth embedding `planeParam`, whose inverse on the range is the ambient coordinate projection. `witness_value` verifies the exact nonzero value. The coordinate maximum norm used for the coefficient estimate is bounded above by the Euclidean norm.

The source gives an example with a corner for harmonic functions and discusses analytic continuation for the harmonic case on smooth hypersurfaces. Here the hypersurface is a plane and the operator has variable coefficients. [Journal source, Problem 3.1](https://rendiconti.dmi.units.it/volumi/52/031.pdf)
