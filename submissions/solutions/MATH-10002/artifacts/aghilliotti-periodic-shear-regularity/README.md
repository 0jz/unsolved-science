# MATH-10002.M2 — Global regularity for finite Fourier shear data

Submitted by **@aghilliotti** with Codex assistance.

## Statement

For every viscosity $\nu>0$, every finite set of modes with frequencies $2\pi n_j$ for $n_j\in\mathbb N$, and arbitrary real amplitudes $a_j,b_j$, the unforced three-dimensional periodic Navier–Stokes equations have a global smooth solution with initial velocity
$$
u_0(x)= e_0\sum_j \left(a_j\sin(2\pi n_j x_1)+b_j\cos(2\pi n_j x_1)\right).
$$
Here $x=(x_0,x_1,x_2)$ and $e_0=(1,0,0)$. The **finite Fourier unidirectional shear** assumption imposes a spatial symmetry and finite spectral support. The size, frequencies, phases and number of modes are arbitrary. The result is the periodic existence alternative restricted to this class of initial data. It is an independently written formalization of the classical heat-flow reduction for shear, with no claim of a new general regularity criterion.

## Proof and formal scope

Put $k_j=2\pi n_j$ and
$$
w(y,t)=\sum_j e^{-\nu k_j^2 t}\big(a_j\sin(k_jy)+b_j\cos(k_jy)\big).
$$
The spatial second derivative and the temporal first derivative give $\partial_t w=\nu\partial_y^2 w$, mode by mode and then for the sum. Set $u(x,t)=e_0w(x_1,t)$ and $p(x,t)=0$. The flow varies only with $x_1$, while its only nonzero component points along $x_0$. Hence the divergence and the full convective term vanish. The Laplacian of the nonzero component is exactly $\partial_y^2w$. Smoothness follows from the explicit finite expression. The frequencies give all three spatial unit periods for velocity, and constant pressure gives them for pressure. At time zero, each exponential equals one. The formal momentum equation uses the right-hand time derivative on $t\ge0$, including at zero.

The main Lean theorem is `PeriodicShear.conditional_global_regularity`, under the explicit predicate `PeriodicShear.FiniteFourierUnidirectionalShear`. The theorem `PeriodicShear.global_regular_finite_fourier_shear` constructs the solution from the mode parameters. The more general `PeriodicShear.heat_lifts_to_periodic_navier_stokes` proves the reduction for any globally smooth unit-periodic scalar heat solution. The theorem constructs the velocity and checks the coordinate equations, smoothness, initial condition, and periodicity with no assumed existence of a Navier–Stokes solution.

## References

- [Fefferman’s official Clay problem statement and periodic-pressure erratum](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf)
- [Grenier, Guo and Nguyen, *Spectral instability of general symmetric shear flows in a two-dimensional channel*](https://doi.org/10.1016/j.aim.2016.01.007). The paper records the scalar heat evolution of shear profiles. The Lean artifact lifts the identity to the three-dimensional periodic coordinates.

## Reproduce

In the Unsolved Science checkout, with its pinned Lean 4.36.0 toolchain and Mathlib cache, run the following command from the repository root.

```sh
python3 tools/lean_check.py --require-compile submissions/solutions/MATH-10002/artifacts/aghilliotti-periodic-shear-regularity/PeriodicShear.lean
```

The checker compiles the artifact and audits its declarations against the permitted axioms.
