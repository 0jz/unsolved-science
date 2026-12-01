# A finite benchmark for polynomial identity testing

Work in $\mathbb F_5[x,y]$ with total degree at most two. Coefficients use the order $1,x,y,x^2,xy,y^2$. This space has dimension six. If a polynomial vanishes at $(0,0),(1,0),(2,0)$, its restriction to the $x$ axis is zero. The checks at $(0,0),(0,1),(0,2)$ do the same for the $y$ axis. Only the $xy$ coefficient can remain. The sixth point $(1,1)$ detects it. Conversely at most five fixed evaluations impose at most five linear constraints, leaving a nonzero coefficient vector in their joint kernel. Six fixed evaluations are therefore optimal for this black-box class.

The exhaustive test enumerates all $5^6-1$ nonzero polynomials, evaluates each at all 25 grid points and compares the full set of maximizers with products of two distinct parallel affine lines. Each maximizer vanishes at ten points. The six possible directions, ten unordered line pairs per direction and four nonzero scalars give 240 polynomials. The program verifies equality of coefficient-vector sets, so matching counts alone cannot make it pass.

This computation provides a small exact regression test for proposed algorithms. An asymptotic claim needs a specified input representation, family and resource bound. The six-query result is elementary interpolation; the exhaustive experiment establishes only the stated finite case.

[Schwartz (1980)](https://doi.org/10.1145/322217.322225)
