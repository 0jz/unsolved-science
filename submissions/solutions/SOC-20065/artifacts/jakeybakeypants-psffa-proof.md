# SOC-20065 — Exact analytic solution for independently varying PSFFA rates

Mageed's 2024 preprint, §VI Open Problem One, asks for an analytic solution of its nonstationary M/M/1 pointwise stationary fluid flow approximation (PSFFA), Eq. (9), without imposing a constant arrival-to-service ratio. The solution below is an exact, convergent ordered-integral formula for general rate histories. It also gives an algebraic solution for a family with a smoothly varying, strictly subcritical ratio. [Mageed preprint](https://doi.org/10.21203/rs.3.rs-3900640/v1) · [Author-uploaded full text](https://www.researchgate.net/publication/377772161_Solving_the_Open_Problem_of_Finding_the_Exact_Pointwise_Stable_Fluid_Flow_Approximation_PSFFA_State_Variable_of_a_Non-Stationary_MM1_Queue_with_Potential_Real-Life_PSFFA_Applications_to_Computer_Engin)

The equation is
$$
x'(t)=\lambda(t)-\mu(t)\frac{x(t)}{1+x(t)},\qquad x(0)=x_0\ge0.
\tag{1}
$$
Here `x` is the fluid state. The 1996 PSFFA construction obtains the drift by substituting the stationary relationship between mean and utilization. [Wang, Tipper and Banerjee, Table 1](https://sites.pitt.edu/~dtipper/Cpaper1996_2.pdf)

## Arbitrary arrival and service rates

**Theorem.** For every pair of nonnegative locally integrable rates `λ, μ`, the unique nonnegative absolutely continuous solution of (1) on bounded time intervals can be evaluated on each such interval by finitely composing the following absolutely convergent series. The input to each series consists of its initial state and explicit iterated integrals of the given rates.

Put
$$
y=\frac{1}{1+x},\qquad c_2=\mu-\lambda,\qquad c_3=-\mu,
\qquad D_i f(y)=y^i f'(y)\quad (i\in\{2,3\}).
$$
On a segment `[a,b]`, write `K(a,b) = ∫ₐᵇ (|μ−λ|+μ)`, and suppose `2K(a,b)<1`. For `a ≤ t ≤ b` define
$$
\begin{aligned}
I_{i_1\dots i_m}(a,t)
   &=\int_{a<s_1<\cdots<s_m<t}\prod_{j=1}^m c_{i_j}(s_j)\,ds_1\cdots ds_m,\\
y(t)
   &=y(a)+\sum_{m=1}^{\infty}\sum_{i_1,\ldots,i_m\in\{2,3\}}
      I_{i_1\dots i_m}(a,t)\,
      (D_{i_1}\cdots D_{i_m}\operatorname{id})(y(a)).
\end{aligned}
\tag{2}
$$
Operators compose right to left, so the earliest time corresponds to the leftmost operator. For a word of length `m`, the last factor is `y(a)^(1+sum(i_j−1))` times the positive integer `∏ⱼ (1+∑_{ℓ>j}(i_ℓ−1))`. Truncating (2) after order `N` gives an absolute error in `y(t)` at most `(2K(a,t))^(N+1)`.

**Proof.** Extend the expression `x/(1+x)` to negative `x` by evaluating it at `max(x,0)`. The extended drift is globally Lipschitz in `x` with integrable Lipschitz bound `μ` and has absolute value bounded by `λ+μ`. The integral equation has a unique absolutely continuous solution by contraction on sufficiently short segments in the `μ` integral, followed by concatenation. The negative part has derivative `−λ 1_{x<0}≤0` almost everywhere, so `0≤x(t)≤x₀+∫₀ᵗλ`.

Consequently `0<y≤1` and `y'=c₂y²+c₃y³`. For every polynomial `f`, the chain rule gives
$$
 f(y(t))=f(y(a))+\sum_{i=2}^3\int_a^t c_i(s)(D_if)(y(s))\,ds .
$$
Iterate the identity starting with the identity observable. The remainder after order `N` is the order-`N+1` ordered integral with each monomial evaluated at `y(s₁)`, the state at the earliest integration time, in place of `y(a)`.

By `Dᵢ(yᵏ)=k y^{k+i-1}`, each application increases degree by at most two. After `m` applications the coefficient is at most `1·3·5···(2m−1) ≤ 2^m m!`, which also bounds the monomial on `[0,1]`. The sum of integrals of absolute rate products over words of length `m` is `K(a,t)^m/m!`, by symmetry of the integrand `∏ⱼ (|c₂(sⱼ)|+|c₃(sⱼ)|)` over the cube. Each order is therefore bounded in absolute sum by `(2K(a,t))^m`, and the same bound for the remainder at order `N+1` gives the stated error. This proves (2).

For any finite time horizon, split the interval into finitely many segments of rate mass at most `1/4`. Such a partition exists because the cumulative rate mass is continuous and finite. Compose (2) on these segments and recover `x=1/y−1`. For an optional global truncation bound, use `Mⱼ=1+x₀+∫₀^{tⱼ}λ` at segment endpoints. Clamp each truncated `y` to `[1/Mⱼ,1]` before taking reciprocals. That interval contains the exact segment endpoint from any clamped preceding state, since `x'≤λ`. Reciprocation on the interval is `Mⱼ²`-Lipschitz. The exact flow in `x` is nonexpansive in its initial state, since for two solutions with the same rates the difference `δ` satisfies `δ'=−μδ/((1+x₁)(1+x₂))`. The final error in `x` is therefore at most `Σⱼ Mⱼ² (2K(tⱼ₋₁,tⱼ))^(Nⱼ+1)`. □

Equation (2) specializes the classical Chen–Fliess expansion. The explicit monomial coefficients and rate-mass error bound above use the particular PSFFA drift. The general expansion method predates this application. [Beauchard, Le Borgne and Marbach, §2.2 and §4](https://doi.org/10.5802/crmath.395)

## Algebraic solution with a varying load

Let `s(t)≥1` be any locally absolutely continuous nondecreasing function, with `s(0)=1`. Take
$$
 \mu=2ss',\qquad \lambda=(2s-1)s'.
$$
Where `s'>0`, the ratio is `1−1/(2s)`, which varies with `s` and stays below one. For every initial condition `x₀≥0`, write `z=1+x`. The solution is the unique root `z≥1` of the cubic
$$
 z^3+3s z^2-4s^3=(1+x_0)^3+3(1+x_0)^2-4.
 \tag{3}
$$
Indeed, `z'=s'(2s/z−1)`. For `P(s,z)=z³+3sz²−4s³` its derivative along the flow equals
$$
 3s'(z^2-4s^2)+3z(z+2s)s'(2s/z-1)=0 .
$$
Also `P(s,z)` is strictly increasing for `z≥1`, tends to infinity, and `P(s,1)≤P(1,1)=0` for `s≥1`. The right-hand side of (3) is nonnegative, so the root exists and identifies the solution for all such `s`. Writing `C` for the right-hand side of (3), the elementary form is
$$
 x(t)=s(t)\left[2\cosh\left(\frac13\operatorname{arcosh}
 \left(1+\frac{C}{2s(t)^3}\right)\right)-1\right]-1.
$$
To verify it, set `q=z/s+1`. Equation (3) becomes `q³−3q=2+C/s³`, so the formula follows from `4 cosh³(u)−3 cosh(u)=cosh(3u)`. This class exemplifies separation under a rate constraint different from proportionality. General integrability conditions for Abel equations are prior art. [Harko, Lobo and Mak](https://arxiv.org/abs/1302.0836)

## Comparison with the proportional-rate solution

When `λ=βμ` for constant `β`, the vector field in `z` is a single autonomous drift multiplied by `μ(t)`. Its endpoint therefore depends on the rate history through the service clock `S=∫₀ᵗμ`. For instance, with `α=β−1≠0` and away from the equilibrium `αz+1=0`, direct separation yields
$$
 S=\frac{z-z_0}{\alpha}
   -\frac{\log|1+\alpha z|-\log|1+\alpha z_0|}{\alpha^2}.
$$
The equilibrium gives a constant solution. At `β=1` the corresponding identity is `z²=z₀²+2S`.

Independent rate histories can give different endpoints even with the same cumulative arrivals and cumulative service. For a common service rate, let `ΔA(s)=∫₀ˢ(λ₁−λ₂)` and use the same initial state. Then, with `k=μ/((1+x₁)(1+x₂))`, the integrating factor gives
$$
 x_1(T)-x_2(T)=\Delta A(T)-\int_0^T
 \Delta A(s)k(s)\exp\left(-\int_s^T k(u)\,du\right)ds .
$$
Thus placing more of a fixed arrival mass earlier can strictly decrease the endpoint. This gives a direct reason the general formula (2) uses ordered integrals. The checker certifies one example with constant service `μ=2` and rising and falling affine arrival rates obtained by reversing each other in time.

## Reproduction and scope

Run `python3 jakeybakeypants-psffa-check.py` from this directory. The checker uses exact fractions for polynomial iterated integrals, independently checks orders one and two, certifies agreement with the cubic by rational sign tests, and verifies strict separation for the two reversed arrival histories. At `t=1/16`, with `x₀=1/4`, its outward-rounded rational intervals are

| Case | Certified interval |
| --- | --- |
| Cubic family, `s(t)=1+t` | [0.289051320, 0.289051360] |
| Rising arrival rate, `λ(t)=1+2t` with `μ=2` | [0.289874878, 0.289874897] |
| Falling arrival rate, `λ(t)=9/8−2t` with `μ=2` | [0.289777783, 0.289777802] |
| Rising minus falling | [0.000097076, 0.000097113] |

The theorem answers the source's analytic-solution question in the sense of an exact convergent expansion for all nonnegative locally integrable rate histories. The algebraic formula answers it in finite form for the stated nonconstant-ratio family. The general expansion gives no classification by elementary or special functions. Its exactness pertains to the PSFFA fluid state. The stochastic M/M/1 mean instead has drift `λ−μ Pr(Q>0)`, and initial laws with the same mean can have different nonempty probabilities.
