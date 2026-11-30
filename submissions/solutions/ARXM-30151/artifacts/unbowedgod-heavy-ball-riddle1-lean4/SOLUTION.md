# Scalar heavy-ball does not accelerate

**ARXM-30151 · Open Problem 1, §2 of [arXiv:2502.19916v1](https://arxiv.org/abs/2502.19916v1)**  
**Verification contribution by `unbowedgod`**

This is a reproducible proof of the negative answer to the first riddle. Fotopoulos et al. previously resolved it through projection of planar cycles (Theorem 4.1 and Corollary 4.2). The proof below uses the same geometric idea with a dyadic choice of the period and proves an explicit, deliberately non-sharp rate bound from scratch. The cited later work gives stronger constants. The second riddle is discussed in *Two Answers on Heavy-Ball Dynamics*. [Prior resolution](https://arxiv.org/abs/2610.25104v1) · [Sharper rate bound](https://arxiv.org/abs/2611.12310v1) · [Work on Riddle 2](https://arxiv.org/abs/2610.09912v2)

## Theorem

Let (0<mu/Lle 1/512) with (0<mule L). For every constant step (gammainmathbb R), momentum (etainmathbb R), and factor (0le r<1-256mu/L), there is an (L)-smooth, (mu)-strongly convex function (f:mathbb R	omathbb R) and a real initial pair (x_0,x_1) such that the heavy-ball recurrence

```math
x_{t+1}=x_t-gamma f'(x_t)+eta(x_t-x_{t-1}),qquad tge 1,
```

does not satisfy (|x_t-x_star|le C r^t) for all (t) for any finite (C), where (x_star) is the minimizer. More precisely, either a scalar quadratic has a characteristic root of modulus at least (1-256mu/L), or an admissible piecewise-quadratic scalar objective has an exact nonconstant periodic orbit. The choice of two freely specified initial points is the initialization in the original question.

Gradient descent at step (2/(L+mu)) has a uniform scalar distance contraction factor ((L-mu)/(L+mu)) by the secant inequalities. Its gap from one is (Theta(mu/L)). The heavy-ball lower bound limits its gap from one to (O(mu/L)), answering the acceleration question. An objective-error bound would imply a distance bound with the square root of the error factor by strong convexity, so accelerated scaling in objective error is also excluded.

## 1. Scalar interpolation

Say that a gradient (g) satisfies the curvature bounds if for all (xle y),

```math
mu(y-x)le g(y)-g(x)le L(y-x).
```

For (0<mule L) this implies (L)-Lipschitz continuity. For the primitive (f(x)=int_0^x g(t),dt), the derivative is (g) everywhere. Integrating the displayed bounds, first in the direction (yge x) and then using (g(x)-g(t)) for (y<x), gives

```math
rac{mu}{2}(y-x)^2
le f(y)-f(x)-f'(x)(y-x)
le rac{L}{2}(y-x)^2.
```

The primitive is strongly convex and smooth in the sense of the original problem. It has a unique minimizer because (g) is strictly increasing, tends to (-infty) as (x	o-infty) and to (+infty) as (x	o+infty), and is continuous.

Suppose a finite nonempty collection ((p_i,g_i)) has those same bounds on every ordered pair of samples. Define

```math
h_i(x)=min{g_i+mu(x-p_i),,g_i+L(x-p_i)},qquad
g(x)=max_i h_i(x).
```

Each (h_i) is continuous and piecewise affine with slope (L) to the left of (p_i) and slope (mu) to the right. It therefore satisfies the curvature bounds globally, including intervals crossing (p_i). For the lower bound on (g(y)-g(x)), use an index attaining (g(x)). For the upper bound, use one attaining (g(y)). At (p_j), both branches of (h_j) give (g_j). Every (h_i(p_j)le g_j) follows from the lower sample curvature bound when (p_ile p_j) and from the upper bound when (p_jle p_i). Thus (g(p_j)=g_j), and (f) is piecewise quadratic and continuously differentiable.

## 2. A uniform scalar cycle construction

Write (H=gamma L), (q=mu/L), (delta=1-eta), and assume

```math
-1<eta<1,qquad 0<H<2(1+eta),qquad 64deltale H,qquad qle 1/16.
```

For (K=4,8,16,dots), put (	heta_K=2pi/K) and (a_K=(1+eta)(1-cos	heta_K)). The double-angle identity yields

```math
a_K=2(1+cos	heta_{2K})a_{2K},qquad
a_K/4le a_{2K}le a_K/2.
```

Here (0lecos	heta_{2K}le1). Since (a_4=1+eta>H/2>0), there is a first dyadic (K) with (a_Kle H/2), and it satisfies (H/8<a_Kle H/2).

Fix this (K). Put (d=pi/(2K)=	heta_K/4), (u_t=(4t+1)d), (x_t=cos u_t), and (y_t=sin u_t). The gradient values prescribed by the update are

```math
gamma g_t=a_K x_t+deltasin	heta_K,y_t
           =(1+eta)x_t-x_{t+1}-eta x_{t-1}.
```

The second equality is the cosine addition formula, with indices taken modulo (K). We show the sample gradients satisfy the global interpolation test in Section 1. Given indices (i,j), let (m=(u_i+u_j)/2) and (v=(u_j-u_i)/2). The chord identities give

```math
x_j-x_i=-2sin m,sin v,qquad
y_j-y_i=2cos m,sin v.
```

Now (m=(2(i+j)+1)d), an odd multiple of (d), and (pi=2Kd). Reduce the odd coefficient modulo (2K). The resulting angle is in ([d,pi-d]), so (|sin m|gesin d). Also (|sin	heta_K|=|sin(4d)|le4sin d) by two applications of the sine double-angle identity. Consequently

```math
|sin	heta_K,(y_j-y_i)|le4|x_j-x_i|.
```

Whenever (x_ile x_j), the scaled gradient difference is therefore bounded below by ((a_K-4delta)(x_j-x_i)) and above by ((a_K+4delta)(x_j-x_i)). Since (4deltale H/16), these coefficients satisfy

```math
gammamu=qHle H/16<a_K-4delta,qquad
a_K+4deltale 9H/16<gamma L.
```

Apply Section 1 to obtain the scalar objective with (f'(x_t)=g_t). Its iterates from (x_0,x_1) obey the recurrence for all times by the update identity. The sequence is (K)-periodic and (x_0
e x_1), because (0<u_0<u_1<pi). In fact all (K) samples are distinct. Equality of two cosines requires (u_j-u_i) or (u_i+u_j) to be a multiple of (2pi). The difference has that property only when (i=jmod K), while the sum is (2(2(i+j)+1)d) and never a multiple of (2pi=4Kd). Thus the minimal period is (K).

## 3. All remaining tunings have a slow scalar quadratic

For (f_lambda(x)=lambda x^2/2), (mulelambdale L), the characteristic polynomial is

```math
p_lambda(z)=z^2-(1+eta-gammalambda)z+eta.
```

If (|eta|ge1), the product of the two roots is (eta), so one root has modulus at least one. If (gammale0), (p_mu(1)=gammamule0), giving a real root at least one by continuity and the positive leading coefficient. If (Hge 2(1+eta)), (p_L(-1)=2(1+eta)-Hle0), giving a real root at most (-1). The remaining parameters satisfy the first two cycle hypotheses of Section 2.

Set (R=1-256q), so (1/2le R<1). If (H>64delta), Section 2 applies. Otherwise (gammamu=Hqle64qdelta). If (deltale256q), then (etage Rge R^2), so Vieta yields a root with modulus at least (R). If (delta>256q), put (s=128q). We have (1-sge R>0), (s<delta/2) and (gammamule sdelta/2). It follows that

```math
p_mu(1-s)=gammamu(1-s)-s(delta-s)
           le sdelta/2-s(delta-s)le0.
```

This gives a real root at least (1-s), hence at least (R). These cases cover all real tunings.

To pass from a complex root (z) to real trajectories, use the real and imaginary parts of (z^t), separately. Both obey the real quadratic recurrence. If they both had rate bounds (C_1 r^t) and (C_2 r^t), their sum of absolute values would upper-bound (|z|^t) by ((C_1+C_2)r^t), contradicting (r<|z|). In the cycle case, the constant subsequences at (x_0) and (x_1) have different values, ruling out convergence to any target. This completes the rate statement.

## 4. An explicit purely rational cycle

The Python search also returns ((x_0,x_1,x_2)=(-2,-1,0)) for ((mu,L,gamma,eta)=(1/512,1,3,31/32)). With (u=x+1), one objective is

```math
f(x)=-u/96+(31/64)u^2+(1/64)max(0,u)^2.
```

Its derivative is continuous, with slopes (31/32) and (1) on the two sides of (-1). The three gradients are ((-47/48,-1/96,95/96)). Their exact updates send (0) to (-2) with predecessor (-1), (-2) to (-1) with predecessor (0), and (-1) to (0) with predecessor (-2). This is a separate example illustrating the scalar mechanism. The universal conclusion uses Sections 1–3.

## Verification

`Solution.lean` contains the parameter dichotomy `nonacceleration`, the standard curvature inequalities `admissible_first_order`, and the actual real-orbit conclusion `no_geometric_acceleration`. It uses only Mathlib and Lean's standard axioms.

`verify.py` covers the quantitative branch decisions exactly for rational inputs. In the projected-cycle branch, it represents the data by rational polynomials in (zeta=e^{ipi/(2K)}) modulo (zeta^{2K}+1), checks every step by exact equality in that quotient, and checks every secant inequality with outward rational interval arithmetic. The positive square roots from half-angle identities are enclosed by integer square-root bounds. For dyadic (K), (X^{2K}+1) is irreducible by Eisenstein at (2) after substituting (X+1). Hence a nonzero reduced polynomial gives a nonzero value, and the shrinking sign intervals terminate. The checked secants and the explicit interpolation of Section 1 certify the global curvature bounds. The Python certificates complement the proof over all real parameters.

Run from `work/ARXM-30151/`. The repository checker requires Python 3.10+ and the repository's cached Mathlib build. The recorded run used Python 3.14 and `leanprover/lean4:v4.36.0`.

```sh
python3 verify.py
python3 verify.py --mu 1/8192 --L 1 --gamma 1/512 --beta 65535/65536
TMPDIR="$PWD" python3 ../../unsolved-science/tools/lean_check.py "$PWD/Solution.lean"
```

Python output

```text
PASS unstable-product: quadratic: Vieta product gives root modulus >= 1
PASS nonpositive-step: quadratic: p(1)=0 <= 0, root modulus >= 1
PASS quadratic-boundary: quadratic: p(-1)=0 <= 0, root modulus >= 1
PASS slow-small-step: quadratic: p(3/4)=-2557/8192 <= 0, root modulus >= 3/4
PASS slow-product: quadratic: Vieta product gives root modulus >= 1/2
PASS periodic-large-step: exact period 8: 8 updates and 28 secant pairs
PASS periodic-finer: exact period 32: 32 updates and 496 secant pairs
PASS periodic-scaled: exact period 64: 64 updates and 2016 secant pairs
PASS rational search: integer orbit (-2, -1, 0), sorted gradients ['-47/48', '-1/96', '95/96'], slopes ['31/32', '1']
PASS exact period 256: 256 updates and 32640 secant pairs
```

Lean checker output, with the path abbreviated

```text
[PASS] Solution.lean
   - axiom audit passed on 55 declarations: only propext, Classical.choice, Quot.sound

1/1 Lean file(s) passed.
```

## References

- Goujaud, Taylor, and Dieuleveut. *Open Problem: Two Riddles in Heavy-Ball Dynamics*. Open Problem 1 and §2 specify the scalar question. §3 describes the Lyapunov and cycle question. [arXiv:2502.19916v1](https://arxiv.org/abs/2502.19916v1)
- Fotopoulos, Helcig, Deck, and Alsbach. *Non-Acceleration of the Heavy-Ball Method in 1D*. Theorem 4.1 constructs projected cycles and Corollary 4.2 answers the scalar acceleration question. [arXiv:2610.25104v1](https://arxiv.org/abs/2610.25104v1)
- Hernanz. *The Optimal Rate Constant of Heavy-Ball Momentum on Smooth Strongly Convex Functions*. Appendix D gives a stronger scalar rate bound and credits prior resolutions. [arXiv:2611.12310v1](https://arxiv.org/abs/2611.12310v1)
- Pasechnyuk-Vilensky and Takáč. *Two Answers on Heavy-Ball Dynamics*. [arXiv:2610.09912v2](https://arxiv.org/abs/2610.09912v2)
