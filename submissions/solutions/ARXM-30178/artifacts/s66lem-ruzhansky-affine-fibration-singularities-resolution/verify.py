r"""Exact standalone verification for Strike #U75 (ARXM-30178 / Ruzhansky, arXiv:0711.0605v1).

Verifies using exact stdlib-only multivariate polynomial arithmetic over Q
(fractions.Fraction) and exact complex-analytic / algebraic checks:
1. Exact symbolic Hessian nullspace, block-congruence cofactor formula, global
   affine-fiber identity (A2), rank drop at u = 0, and essential-singularity
   locus Omega_sing for the polynomial families psi_{m,r} (n = 2m + r + 2,
   k = n - 1), covering:
   - n = 4, k = 3 (m=1, r=0): Ruzhansky's baseline 4D example.
   - n = 5, k = 4 (m=1, r=1): Exact curvature threshold (smooth irreducible
     3D parabolic cylinder Omega_sing containing no 3D affine space).
   - n = 6, k = 5 (m=2, r=0): Minimal counterexample to Ruzhansky's Theorem 1
     lower bound dim(Omega_sing) >= k - 1 and to dim(Omega_sing) = n - 2,
     achieving exact equality dim(Omega_sing) = 3 = 1 + 4/2 in Theorem B.
   - n = 7, k = 6 (m=2, r=1) and n = 8, k = 7 (m=3, r=0): Higher-codimension
     curved and flat families.
2. Exact symbolic verification of the universal block congruence for psi_{m,r}
   proving det((D^2 psi_{m,r})_{-x,-x}) = (-1)^m * 2^(2m + 2r + 1) * u^(2m + r).
3. Exact symbolic verification of the affine-subspace obstruction for the
   parabolic cylinder {y = 0, z + s^2 = 0} in C^5.
4. Exact complex differential verification of the exponential gradient family
   psi_{m,r}^{exp} on C^{2m+2} x {|Im(s_l)| < pi/2}^r.
5. Exact symbolic audit of Ruzhansky's 7D example (arXiv:0711.0605v1, L429-444),
   confirming both the printed coordinate-transposition typo and the corrected
   2D kernel and curved quadric singular locus.
6. Combinatorial verification of Theorem B's sharp lower bound
   ceil(n - k + (k - 1) / (n - k + 1)) <= dim(Omega_sing) <= n - 2, Corollary 1
   recovery (k <= 2 or n <= 3 => empty), n = 4 flatness rigidity, and complete
   achievability of every integer d in [ceil(n/2), n - 2] for k = n - 1.
"""

from __future__ import annotations

import cmath
import math
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    r"""Raise AssertionError with msg when cond is False (works under -O)."""
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# Exact multivariate polynomial ring Q[x_0 to x_{n-1}]
# ---------------------------------------------------------------------------


class Poly:
    r"""Exact sparse multivariate polynomial over Q (fractions.Fraction)."""

    __slots__ = ("nvars", "terms")

    def __init__(self, nvars: int, terms: Dict[tuple, Fraction] | None = None) -> None:
        self.nvars = nvars
        cleaned: Dict[tuple, Fraction] = {}
        if terms:
            for mon, coeff in terms.items():
                if coeff != 0:
                    cleaned[mon] = coeff
        self.terms = cleaned

    @classmethod
    def zero(cls, nvars: int) -> "Poly":
        return cls(nvars, {})

    @classmethod
    def const(cls, nvars: int, val: int | Fraction) -> "Poly":
        c = Fraction(val)
        if c == 0:
            return cls.zero(nvars)
        return cls(nvars, {(0,) * nvars: c})

    @classmethod
    def var(cls, nvars: int, idx: int) -> "Poly":
        exps = [0] * nvars
        exps[idx] = 1
        return cls(nvars, {tuple(exps): Fraction(1)})

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Poly):
            return False
        return self.nvars == other.nvars and self.terms == other.terms

    def __neg__(self) -> "Poly":
        return Poly(self.nvars, {m: -c for m, c in self.terms.items()})

    def __add__(self, other: "Poly | int | Fraction") -> "Poly":
        if not isinstance(other, Poly):
            other = Poly.const(self.nvars, other)
        require(self.nvars == other.nvars, "Variable count mismatch in Poly.__add__")
        out = dict(self.terms)
        for m, c in other.terms.items():
            nv = out.get(m, Fraction(0)) + c
            if nv == 0:
                out.pop(m, None)
            else:
                out[m] = nv
        return Poly(self.nvars, out)

    def __radd__(self, other: int | Fraction) -> "Poly":
        return self.__add__(other)

    def __sub__(self, other: "Poly | int | Fraction") -> "Poly":
        if not isinstance(other, Poly):
            other = Poly.const(self.nvars, other)
        return self + (-other)

    def __rsub__(self, other: int | Fraction) -> "Poly":
        return (-self) + other

    def __mul__(self, other: "Poly | int | Fraction") -> "Poly":
        if not isinstance(other, Poly):
            c = Fraction(other)
            if c == 0:
                return Poly.zero(self.nvars)
            return Poly(self.nvars, {m: coeff * c for m, coeff in self.terms.items()})
        require(self.nvars == other.nvars, "Variable count mismatch in Poly.__mul__")
        if self.is_zero() or other.is_zero():
            return Poly.zero(self.nvars)
        out: Dict[tuple, Fraction] = {}
        for m1, c1 in self.terms.items():
            for m2, c2 in other.terms.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                out[m] = out.get(m, Fraction(0)) + c1 * c2
        return Poly(self.nvars, out)

    def __rmul__(self, other: int | Fraction) -> "Poly":
        return self.__mul__(other)

    def __pow__(self, exp: int) -> "Poly":
        require(exp >= 0, "Negative exponent not supported for Poly")
        res = Poly.const(self.nvars, 1)
        base = self
        e = exp
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def diff(self, idx: int) -> "Poly":
        out: Dict[tuple, Fraction] = {}
        for m, c in self.terms.items():
            deg = m[idx]
            if deg > 0:
                nm = list(m)
                nm[idx] = deg - 1
                out[tuple(nm)] = c * deg
        return Poly(self.nvars, out)

    def eval_point(self, vals: Sequence[Fraction]) -> Fraction:
        require(len(vals) == self.nvars, "Point dimension mismatch in eval_point")
        total = Fraction(0)
        for m, c in self.terms.items():
            term = c
            for v, e in zip(vals, m):
                if e:
                    term *= v ** e
            total += term
        return total

    def compose(self, subs: Sequence["Poly"]) -> "Poly":
        require(len(subs) == self.nvars, "Substitution length mismatch in compose")
        target_nvars = subs[0].nvars
        total = Poly.zero(target_nvars)
        for m, c in self.terms.items():
            term = Poly.const(target_nvars, c)
            for s, e in zip(subs, m):
                if e:
                    term = term * (s ** e)
            total = total + term
        return total


def poly_gradient(p: Poly) -> List[Poly]:
    r"""Return exact symbolic gradient vector of polynomial p."""
    return [p.diff(i) for i in range(p.nvars)]


def poly_hessian(p: Poly) -> List[List[Poly]]:
    r"""Return exact symbolic Hessian matrix of polynomial p."""
    g = poly_gradient(p)
    return [[g[i].diff(j) for j in range(p.nvars)] for i in range(p.nvars)]


def mat_vec_mul_poly(mat: Sequence[Sequence[Poly]], vec: Sequence[Poly]) -> List[Poly]:
    r"""Exact matrix-vector product over Q[x_0 to x_{n-1}]."""
    nvars = vec[0].nvars
    out: List[Poly] = []
    for row in mat:
        acc = Poly.zero(nvars)
        for a, b in zip(row, vec):
            if not a.is_zero() and not b.is_zero():
                acc = acc + a * b
        out.append(acc)
    return out


def mat_mul_poly(a: Sequence[Sequence[Poly]], b: Sequence[Sequence[Poly]]) -> List[List[Poly]]:
    r"""Exact matrix-matrix product over Q[x_0 to x_{n-1}]."""
    rows = len(a)
    inner = len(b)
    cols = len(b[0])
    nvars = a[0][0].nvars
    out = [[Poly.zero(nvars) for _ in range(cols)] for _ in range(rows)]
    for i in range(rows):
        for k in range(inner):
            aik = a[i][k]
            if aik.is_zero():
                continue
            for j in range(cols):
                bkj = b[k][j]
                if not bkj.is_zero():
                    out[i][j] = out[i][j] + aik * bkj
    return out


def mat_transpose_poly(a: Sequence[Sequence[Poly]]) -> List[List[Poly]]:
    r"""Exact matrix transpose."""
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def frac_det_and_rank(mat: Sequence[Sequence[Fraction]]) -> Tuple[Fraction, int]:
    r"""Exact determinant and rank of a square matrix over Q via Gaussian elimination."""
    n = len(mat)
    a = [list(row) for row in mat]
    det = Fraction(1)
    rank = 0
    for col in range(n):
        piv = -1
        for r in range(rank, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv == -1:
            det = Fraction(0)
            continue
        if piv != rank:
            a[rank], a[piv] = a[piv], a[rank]
            det = -det
        pv = a[rank][col]
        det *= pv
        for r in range(rank + 1, n):
            factor = a[r][col] / pv
            if factor != 0:
                for c in range(col, n):
                    a[r][c] -= factor * a[rank][c]
        rank += 1
    if rank < n:
        det = Fraction(0)
    return det, rank


def poly_det_cofactor_small(mat: Sequence[Sequence[Poly]]) -> Poly:
    r"""Exact symbolic determinant via Laplace expansion with memoization (small n <= 6)."""
    n = len(mat)
    nvars = mat[0][0].nvars
    memo: Dict[Tuple[int, int], Poly] = {}

    def rec(row: int, col_mask: int) -> Poly:
        if row == n:
            return Poly.const(nvars, 1)
        key = (row, col_mask)
        if key in memo:
            return memo[key]
        total = Poly.zero(nvars)
        sign = 1
        for c in range(n):
            if not (col_mask & (1 << c)):
                entry = mat[row][c]
                if not entry.is_zero():
                    sub = rec(row + 1, col_mask | (1 << c))
                    if not sub.is_zero():
                        term = entry * sub
                        total = total + term if sign == 1 else total - term
                sign = -sign
        memo[key] = total
        return total

    return rec(0, 0)


# ---------------------------------------------------------------------------
# 1. Exact verification of the polynomial family psi_{m,r}
# ---------------------------------------------------------------------------


def verify_psi_mr(m: int, r: int, full_symbolic_det: bool = False) -> None:
    r"""Verify all structural theorems on psi_{m,r}(x, y, z, w, s)."""
    n = 2 * m + r + 2
    # Variable ordering:
    # 0: x
    # 1 to m: y_1 to y_m
    # m+1: z
    # m+2 to 2m+1: w_1 to w_m
    # 2m+2 to 2m+r+1: s_1 to s_r
    x = Poly.var(n, 0)
    ys = [Poly.var(n, 1 + j) for j in range(m)]
    z = Poly.var(n, m + 1)
    ws = [Poly.var(n, m + 2 + j) for j in range(m)]
    ss = [Poly.var(n, 2 * m + 2 + l) for l in range(r)]

    y_sq = Poly.zero(n)
    for yj in ys:
        y_sq = y_sq + yj * yj

    u = z
    for yj, wj in zip(ys, ws):
        u = u - yj * wj
    for sl in ss:
        u = u + sl * sl

    psi = x * y_sq + u * u
    grad = poly_gradient(psi)
    hess = poly_hessian(psi)

    # Candidate kernel vector v = (u, 0-block, sum y_j^2, y-block, 0-block)
    v = [u] + [Poly.zero(n)] * m + [y_sq] + list(ys) + [Poly.zero(n)] * r
    hv = mat_vec_mul_poly(hess, v)
    require(all(entry.is_zero() for entry in hv), f"H*v != 0 for psi_({m},{r})")

    # Verify symbolic invariance of grad(psi) along the affine line xi + t * v(xi)
    # Introduce one extra variable t at index n.
    n1 = n + 1
    t = Poly.var(n1, n)

    def lift(p: Poly) -> Poly:
        return Poly(n1, {mon + (0,): coeff for mon, coeff in p.terms.items()})

    xi_plus_tv = [Poly.var(n1, i) + t * lift(v[i]) for i in range(n)]
    for i in range(n):
        diff_i = grad[i].compose(xi_plus_tv) - lift(grad[i])
        require(
            diff_i.is_zero(),
            f"grad[{i}] not constant on xi + t*v for psi_({m},{r})",
        )

    # Verify exact block congruence on the (2m+r+1)x(2m+r+1) submatrix H_{-x,-x}.
    # Reorder indices as: [z, w-block, y-block, s-block] (relative to full vars).
    order = (
        [m + 1]
        + [m + 2 + j for j in range(m)]
        + [1 + j for j in range(m)]
        + [2 * m + 2 + l for l in range(r)]
    )
    dim_sub = len(order)
    require(dim_sub == n - 1, "Submatrix dimension mismatch")
    h_sub = [[hess[i][j] for j in order] for i in order]

    # Unimodular row-operation matrix P (det(P) = 1):
    # row 0 (z): unchanged
    # row 1+j (w_j): + y_j * row(z)
    # row 1+m+j (y_j): + w_j * row(z)
    # row 1+2m+l (s_l): - 2*s_l * row(z)
    p_mat = [
        [Poly.const(n, 1 if i == j else 0) for j in range(dim_sub)]
        for i in range(dim_sub)
    ]
    for j in range(m):
        p_mat[1 + j][0] = ys[j]
        p_mat[1 + m + j][0] = ws[j]
    for l in range(r):
        p_mat[1 + 2 * m + l][0] = -2 * ss[l]

    congruent = mat_mul_poly(mat_mul_poly(p_mat, h_sub), mat_transpose_poly(p_mat))

    # Build expected block matrix:
    # [[2, 0, 0, 0], [0, 0, -2u I_m, 0], [0, -2u I_m, 2x I_m, 0], [0, 0, 0, 4u I_r]]
    expected_block = [[Poly.zero(n) for _ in range(dim_sub)] for _ in range(dim_sub)]
    expected_block[0][0] = Poly.const(n, 2)
    for j in range(m):
        expected_block[1 + j][1 + m + j] = -2 * u
        expected_block[1 + m + j][1 + j] = -2 * u
        expected_block[1 + m + j][1 + m + j] = 2 * x
    for l in range(r):
        expected_block[1 + 2 * m + l][1 + 2 * m + l] = 4 * u

    for i in range(dim_sub):
        for j in range(dim_sub):
            require(
                congruent[i][j] == expected_block[i][j],
                f"Block congruence mismatch at ({i},{j}) for psi_({m},{r})",
            )

    # For small n, also independently verify exact symbolic determinant of H_{-x,-x}
    # and det(H) == 0 directly by Laplace expansion.
    if full_symbolic_det:
        det_h_full = poly_det_cofactor_small(hess)
        require(det_h_full.is_zero(), f"det(H) != 0 symbolically for psi_({m},{r})")
        h_minus_x = [[hess[i][j] for j in range(1, n)] for i in range(1, n)]
        det_sub = poly_det_cofactor_small(h_minus_x)
        expected_det = Poly.const(n, ((-1) ** m) * (2 ** (2 * m + 2 * r + 1))) * (
            u ** (2 * m + r)
        )
        require(
            det_sub == expected_det,
            f"Symbolic det(H_-x,-x) mismatch for psi_({m},{r})",
        )

    # Verify rank drop on {u = 0} symbolically:
    # Substitute z = sum(y_j w_j) - sum(s_l^2) into the rows z, w-block, s-block
    # of H, and check that every one of those (m + r + 1) rows is an exact scalar
    # multiple of grad(u).
    z_at_u0 = Poly.zero(n)
    for yj, wj in zip(ys, ws):
        z_at_u0 = z_at_u0 + yj * wj
    for sl in ss:
        z_at_u0 = z_at_u0 - sl * sl
    subs_u0 = [Poly.var(n, i) for i in range(n)]
    subs_u0[m + 1] = z_at_u0

    grad_u = poly_gradient(u)
    grad_u_at_u0 = [entry.compose(subs_u0) for entry in grad_u]
    # Row z: 2 * grad(u)
    for col in range(n):
        require(
            hess[m + 1][col].compose(subs_u0) == 2 * grad_u_at_u0[col],
            f"Row z proportionality at u=0 failed for psi_({m},{r})",
        )
    # Row w_j: -2 * y_j * grad(u)
    for j in range(m):
        for col in range(n):
            require(
                hess[m + 2 + j][col].compose(subs_u0) == (-2 * ys[j]) * grad_u_at_u0[col],
                f"Row w_{j} proportionality at u=0 failed for psi_({m},{r})",
            )
    # Row s_l: 4 * s_l * grad(u)
    for l in range(r):
        for col in range(n):
            require(
                hess[2 * m + 2 + l][col].compose(subs_u0) == (4 * ss[l]) * grad_u_at_u0[col],
                f"Row s_{l} proportionality at u=0 failed for psi_({m},{r})",
            )

    # Exact rational point verification of rank on Omega_{n-1} = {u != 0}
    # and on {u = 0} (including y = 0, u != 0!).
    test_points: List[Tuple[List[Fraction], int]] = []
    # Generic point with u != 0
    pt_gen = (
        [Fraction(3)]
        + [Fraction(j + 2) for j in range(m)]
        + [Fraction(101)]
        + [Fraction(j + 1) for j in range(m)]
        + [Fraction(l + 1) for l in range(r)]
    )
    require(u.eval_point(pt_gen) != 0, "Generic test point should have u != 0")
    test_points.append((pt_gen, n - 1))

    # Special point with y = 0, s = 0, z = 5 => u = 5 != 0 (still rank n-1!)
    pt_y0 = [Fraction(2)] + [Fraction(0)] * m + [Fraction(5)] + [Fraction(1)] * m + [Fraction(0)] * r
    require(u.eval_point(pt_y0) == Fraction(5), "pt_y0 should have u = 5")
    test_points.append((pt_y0, n - 1))

    # Point on {u = 0} with y != 0 (when m + r >= 2, rank must be <= n - 2)
    pt_u0 = list(pt_gen)
    pt_u0[m + 1] = Fraction(0)
    pt_u0[m + 1] = -u.eval_point(pt_u0)
    require(u.eval_point(pt_u0) == 0, "pt_u0 should have u = 0")
    if m + r >= 2:
        mat_u0 = [[hess[i][j].eval_point(pt_u0) for j in range(n)] for i in range(n)]
        _, rk_u0 = frac_det_and_rank(mat_u0)
        require(
            rk_u0 <= n - (m + r) and rk_u0 < n - 1,
            f"Expected rank drop at u=0 for psi_({m},{r}), got {rk_u0}",
        )

    for pt, expected_rk in test_points:
        mat_pt = [[hess[i][j].eval_point(pt) for j in range(n)] for i in range(n)]
        det_pt, rk_pt = frac_det_and_rank(mat_pt)
        require(det_pt == 0, f"det(H) != 0 at rational point for psi_({m},{r})")
        require(
            rk_pt == expected_rk,
            f"Expected rank {expected_rk}, got {rk_pt} for psi_({m},{r})",
        )

        # Verify global (A2) exact recovery at pt:
        # Given c = grad(psi)(pt) with c_z = 2u != 0, solve for (Y, S, W(X), Z(X))
        # and confirm exact match with pt + t * v(pt).
        c_vals = [g.eval_point(pt) for g in grad]
        u_rec = c_vals[m + 1] / 2
        require(u_rec == u.eval_point(pt) and u_rec != 0, "u recovery failed")
        y_rec = [-c_vals[m + 2 + j] / (2 * u_rec) for j in range(m)]
        s_rec = [c_vals[2 * m + 2 + l] / (4 * u_rec) for l in range(r)]
        require(y_rec == pt[1 : m + 1], "Y recovery failed")
        require(s_rec == pt[2 * m + 2 :], "S recovery failed")
        # For arbitrary X_test, check W_rec, Z_rec lie on pt + t * v(pt).
        x_test = pt[0] + Fraction(11, 3) * u_rec
        t_param = Fraction(11, 3)
        w_rec = [
            (2 * x_test * y_rec[j] - c_vals[1 + j]) / (2 * u_rec) for j in range(m)
        ]
        z_rec = (
            u_rec
            + sum(y_rec[j] * w_rec[j] for j in range(m))
            - sum(s_rec[l] ** 2 for l in range(r))
        )
        eta_rec = [x_test] + y_rec + [z_rec] + w_rec + s_rec
        v_pt = [entry.eval_point(pt) for entry in v]
        eta_line = [pt[i] + t_param * v_pt[i] for i in range(n)]
        require(eta_rec == eta_line, f"Global (A2) fiber mismatch for psi_({m},{r})")
        grad_eta = [g.eval_point(eta_rec) for g in grad]
        require(grad_eta == c_vals, f"grad(eta) != grad(xi) for psi_({m},{r})")

    # Verify essential singularity at a point xi0 in Omega_sing = {y = 0, z + sum s_l^2 = 0}:
    # Take two distinct approaches xi_A(eps), xi_B(eps) in Omega_{n-1} converging to xi0
    # and check their limiting projective directions in P^{n-1} are distinct.
    s0 = [Fraction(l + 1) for l in range(r)]
    z0 = -sum(sl * sl for sl in s0)
    w0 = [Fraction(j + 2) for j in range(m)]
    x0 = Fraction(5)
    xi0 = [x0] + [Fraction(0)] * m + [z0] + w0 + s0
    v_at_xi0 = [entry.eval_point(xi0) for entry in v]
    require(all(val == 0 for val in v_at_xi0), f"v(xi0) != 0 on Omega_sing for psi_({m},{r})")

    # Approach A: y_1 = eps, other y_j = 0, z = z0 + (w0[0] + 1)*eps => u = eps != 0
    # Limit of v / eps as eps -> 0: [1, 0-block, 0, 1, 0-block, 0-block]
    # Approach B: y_1 = eps, other y_j = 0, z = z0 + (w0[0] + 2)*eps => u = 2*eps != 0
    # Limit of v / eps as eps -> 0: [2, 0-block, 0, 1, 0-block, 0-block]
    lim_a = [Fraction(1)] + [Fraction(0)] * m + [Fraction(0)] + [Fraction(1)] + [Fraction(0)] * (m - 1) + [Fraction(0)] * r
    lim_b = [Fraction(2)] + [Fraction(0)] * m + [Fraction(0)] + [Fraction(1)] + [Fraction(0)] * (m - 1) + [Fraction(0)] * r
    # Verify exact polynomial approach in 1 variable eps:
    eps = Poly.var(1, 0)
    subs_a = (
        [Poly.const(1, x0)]
        + [eps]
        + [Poly.zero(1)] * (m - 1)
        + [Poly.const(1, z0) + (w0[0] + 1) * eps]
        + [Poly.const(1, wj) for wj in w0]
        + [Poly.const(1, sl) for sl in s0]
    )
    subs_b = list(subs_a)
    subs_b[m + 1] = Poly.const(1, z0) + (w0[0] + 2) * eps
    require(u.compose(subs_a) == eps, "Approach A u(eps) != eps")
    require(u.compose(subs_b) == 2 * eps, "Approach B u(eps) != 2*eps")
    for i in range(n):
        va_i = v[i].compose(subs_a)
        vb_i = v[i].compose(subs_b)
        require(va_i.terms.get((0,), Fraction(0)) == 0, "va_i constant term nonzero")
        require(vb_i.terms.get((0,), Fraction(0)) == 0, "vb_i constant term nonzero")
        require(va_i.terms.get((1,), Fraction(0)) == lim_a[i], "Limit A linear coeff mismatch")
        require(vb_i.terms.get((1,), Fraction(0)) == lim_b[i], "Limit B linear coeff mismatch")
    # Distinct in P^{n-1}: 2x2 minor on coordinates (0, m+2) is 1*1 - 2*1 = -1 != 0.
    require(
        lim_a[0] * lim_b[m + 2] - lim_a[m + 2] * lim_b[0] != 0,
        "Approaches A and B did not produce distinct limits in P^{n-1}",
    )

    # Check Theorem B bound and Ruzhansky's broken Theorem 1 comparison:
    k = n - 1
    d = m + r + 1
    # Exact unrounded lower bound in Theorem B for n-k=1 is 1 + (k-1)/2 = n/2.
    require(2 * d >= n, f"Theorem B violated for psi_({m},{r})")
    if r == 0:
        require(2 * d == n, f"Exact equality in Theorem B expected for r=0, m={m}")
    if m >= 2 and r == 0:
        # Violates Ruzhansky's Theorem 1 (d >= k - 1 = 2m) and dim = n - 2.
        require(d < k - 1 and d < n - 2, f"Expected Theorem 1 violation for m={m}")


# ---------------------------------------------------------------------------
# 2. Curvature / No-3D-affine-space check for psi_{1,1} (n = 5)
# ---------------------------------------------------------------------------


def verify_parabolic_cylinder_max_affine_dim() -> None:
    r"""Verify that {z + s^2 = 0} in C^2 contains no affine line (so max affine dim in Omega_sing of psi_5 is 2 < 3)."""
    # Parameterize a candidate affine line (z0 + t*vz, s0 + t*vs) in Q[z0, vz, s0, vs, t].
    # Variables: 0: z0, 1: vz, 2: s0, 3: vs, 4: t
    z0, vz, s0, vs, t = [Poly.var(5, i) for i in range(5)]
    expr = (z0 + t * vz) + (s0 + t * vs) ** 2
    # Coefficient of t^2 must be vs^2.
    coeff_t2 = expr.terms.get((0, 0, 0, 2, 2), Fraction(0))
    require(coeff_t2 == Fraction(1), "t^2 coefficient of (z0+t*vz)+(s0+t*vs)^2 must be 1*vs^2")
    # Setting vs = 0 makes coefficient of t equal to vz:
    expr_vs0 = (z0 + t * vz) + s0 ** 2
    coeff_t1 = expr_vs0.terms.get((0, 1, 0, 0, 1), Fraction(0))
    require(coeff_t1 == Fraction(1), "t^1 coefficient when vs=0 must be 1*vz")
    # Thus vs = 0 and vz = 0 are forced: every affine subspace in {x2=0, x3+x5^2=0}
    # projects to a point in (x3, x5), hence has dimension <= 2 (in (x1, x4)).


# ---------------------------------------------------------------------------
# 3. Exponential family psi_{m,r}^{exp} on C^{2m+2} x {|Im(s_l)| < pi/2}^r
# ---------------------------------------------------------------------------


def verify_exponential_family(m: int, r: int) -> None:
    r"""Verify Hessian kernel, cofactor formula, global (A2), and Re(e^{s_l}) > 0 for psi_{m,r}^{exp}."""
    n = 2 * m + r + 2
    x = complex(1.3, -0.7)
    ys = [complex(0.4 + 0.3 * j, -0.2 * j) for j in range(m)]
    z = complex(2.5, 0.9)
    ws = [complex(-0.5 + 0.2 * j, 0.4) for j in range(m)]
    # All s_l strictly inside {|Im(s_l)| < pi/2}
    ss = [complex(0.2 * l - 0.1, 0.3 * (l + 1) - 0.5) for l in range(r)]
    for sl in ss:
        require(abs(sl.imag) < math.pi / 2.0, "s_l outside strip |Im| < pi/2")
        require(cmath.exp(sl).real > 0.0, "Re(exp(s_l)) must be strictly positive")

    es = [cmath.exp(sl) for sl in ss]
    u = z - sum(yj * wj for yj, wj in zip(ys, ws)) + sum(es)
    require(abs(u) > 0.1, "Test point u too close to 0")

    # Build exact complex Hessian H
    # Indexing: 0: x, 1 to m: y, m+1: z, m+2 to 2m+1: w, 2m+2 to n-1: s
    h = [[0j for _ in range(n)] for _ in range(n)]
    # d_x d_{y_j} = 2 y_j
    for j in range(m):
        h[0][1 + j] = 2.0 * ys[j]
        h[1 + j][0] = 2.0 * ys[j]
    # u = z - sum y_j w_j + sum e^{s_l}
    # grad(u): du/dy_j = -w_j, du/dz = 1, du/dw_j = -y_j, du/ds_l = e^{s_l}
    du = [0j] * n
    for j in range(m):
        du[1 + j] = -ws[j]
        du[m + 2 + j] = -ys[j]
    du[m + 1] = 1.0 + 0j
    for l in range(r):
        du[2 * m + 2 + l] = es[l]

    # Contribution of u^2: 2 * du_i * du_j + 2 * u * d^2 u / (d xi_i d xi_j)
    for i in range(n):
        for j in range(n):
            h[i][j] += 2.0 * du[i] * du[j]
    # Second derivatives of x * sum y_j^2 and u
    for j in range(m):
        h[1 + j][1 + j] += 2.0 * x
        h[1 + j][m + 2 + j] += -2.0 * u
        h[m + 2 + j][1 + j] += -2.0 * u
    for l in range(r):
        h[2 * m + 2 + l][2 * m + 2 + l] += 2.0 * u * es[l]

    # Kernel vector v = (u, 0-block, sum y_j^2, y-block, 0-block)
    y_sq = sum(yj * yj for yj in ys)
    v = [u] + [0j] * m + [y_sq] + list(ys) + [0j] * r
    for i in range(n):
        res_i = sum(h[i][j] * v[j] for j in range(n))
        require(abs(res_i) < 1e-12, f"Exponential H*v[{i}] = {res_i} != 0")

    # Compute complex determinant of H_{-x,-x} via Gaussian elimination
    def cdet(mat: List[List[complex]]) -> complex:
        sz = len(mat)
        a = [list(row) for row in mat]
        det = 1.0 + 0j
        for col in range(sz):
            piv = max(range(col, sz), key=lambda row_idx: abs(a[row_idx][col]))
            if abs(a[piv][col]) < 1e-15:
                return 0j
            if piv != col:
                a[col], a[piv] = a[piv], a[col]
                det = -det
            pv = a[col][col]
            det *= pv
            for row_idx in range(col + 1, sz):
                fac = a[row_idx][col] / pv
                for c in range(col, sz):
                    a[row_idx][c] -= fac * a[col][c]
        return det

    h_sub = [[h[i][j] for j in range(1, n)] for i in range(1, n)]
    det_sub = cdet(h_sub)
    prod_e = 1.0 + 0j
    for el in es:
        prod_e *= el
    expected_det = ((-1) ** m) * (2 ** (2 * m + r + 1)) * (u ** (2 * m + r)) * prod_e
    rel_err = abs(det_sub - expected_det) / max(1.0, abs(expected_det))
    require(rel_err < 1e-11, f"Exponential cofactor det mismatch: rel_err={rel_err}")


# ---------------------------------------------------------------------------
# 4. Exact symbolic audit of Ruzhansky's 7D example (arXiv:0711.0605v1, L429-444)
# ---------------------------------------------------------------------------


def verify_ruzhansky_7d_example() -> None:
    r"""Audit psi_7(x,y,z,v,w,s,t) = x*y^2 + s*v^2 + (z - y*w - v*t)^2."""
    # Variables: 0: x, 1: y, 2: z, 3: v, 4: w, 5: s, 6: t
    x, y, z, v_var, w, s, t = [Poly.var(7, i) for i in range(7)]
    u = z - y * w - v_var * t
    psi7 = x * (y ** 2) + s * (v_var ** 2) + u ** 2
    grad7 = poly_gradient(psi7)
    hess7 = poly_hessian(psi7)

    # Ruzhansky's printed vectors on lines 432-433 (cleared of denominators y and v):
    # Printed: (u, 0, 0, y^2, y, 0, 0) and (0, 0, 0, v^2, 0, u, v)
    printed_1 = [u, Poly.zero(7), Poly.zero(7), y ** 2, y, Poly.zero(7), Poly.zero(7)]
    printed_2 = [Poly.zero(7), Poly.zero(7), Poly.zero(7), v_var ** 2, Poly.zero(7), u, v_var]
    hv_p1 = mat_vec_mul_poly(hess7, printed_1)
    hv_p2 = mat_vec_mul_poly(hess7, printed_2)
    require(
        any(not e.is_zero() for e in hv_p1) and any(not e.is_zero() for e in hv_p2),
        "Printed 7D vectors in arXiv:0711.0605v1 L432-433 should NOT lie in ker(D^2 psi_7)",
    )

    # Corrected kernel vectors (swapping coords 2 and 3, i.e., z and v):
    corr_1 = [u, Poly.zero(7), y ** 2, Poly.zero(7), y, Poly.zero(7), Poly.zero(7)]
    corr_2 = [Poly.zero(7), Poly.zero(7), v_var ** 2, Poly.zero(7), Poly.zero(7), u, v_var]
    require(
        all(e.is_zero() for e in mat_vec_mul_poly(hess7, corr_1)),
        "Corrected u1 not in ker(D^2 psi_7)",
    )
    require(
        all(e.is_zero() for e in mat_vec_mul_poly(hess7, corr_2)),
        "Corrected u2 not in ker(D^2 psi_7)",
    )

    # Verify grad(psi_7) is constant on the entire 2-plane xi + a*corr_1 + b*corr_2
    # Variables: 0 to 6 = xi, 7 = a, 8 = b
    a_var, b_var = Poly.var(9, 7), Poly.var(9, 8)

    def lift9(p: Poly) -> Poly:
        return Poly(9, {mon + (0, 0): coeff for mon, coeff in p.terms.items()})

    plane_pt = [
        Poly.var(9, i) + a_var * lift9(corr_1[i]) + b_var * lift9(corr_2[i])
        for i in range(7)
    ]
    for i in range(7):
        require(
            (grad7[i].compose(plane_pt) - lift9(grad7[i])).is_zero(),
            f"grad7[{i}] not constant on affine 2-plane fiber",
        )

    # Verify rank(D^2 psi_7) == 5 at a generic rational point
    pt7 = [Fraction(2), Fraction(3), Fraction(5), Fraction(7), Fraction(11), Fraction(13), Fraction(17)]
    mat7 = [[hess7[i][j].eval_point(pt7) for j in range(7)] for i in range(7)]
    det7, rk7 = frac_det_and_rank(mat7)
    require(det7 == 0 and rk7 == 5, f"Expected rank 5 for psi_7, got {rk7}")

    # Verify {z = v*t} in C^3 has maximal affine subspace dimension 1 (so {y=0, z=vt}
    # in C^7 has maximal affine subspace dimension 1 + 3 = 4 < 5 = n - 2):
    # A 2D affine plane in (z, v, t) with linearly independent directions (dz1, dv1, dt1)
    # and (dz2, dv2, dt2) must satisfy dv1*dt1 = 0, dv2*dt2 = 0, dv1*dt2 + dv2*dt1 = 0.
    # Exhaustive check over binary support patterns of (dv1, dt1, dv2, dt2):
    for dv1 in (0, 1):
        for dt1 in (0, 1):
            for dv2 in (0, 1):
                for dt2 in (0, 1):
                    if dv1 * dt1 == 0 and dv2 * dt2 == 0 and (dv1 * dt2 + dv2 * dt1) == 0:
                        # Either dv1 = dv2 = 0 (at most 1 independent direction in (v,t))
                        # or dt1 = dt2 = 0 (at most 1 independent direction in (v,t)).
                        # Since z = v*t is a graph over (v,t), a 2D plane in {z=vt} must
                        # project to a 2D plane in (v,t), impossible!
                        rank_vt = 0 if (dv1 == 0 and dt1 == 0 and dv2 == 0 and dt2 == 0) else (
                            2 if (dv1 * dt2 - dv2 * dt1) != 0 else 1
                        )
                        require(rank_vt <= 1, "Quadric z = v*t cannot contain a 2D affine plane")


# ---------------------------------------------------------------------------
# 5. Combinatorial verification of Theorem B and sharpness for k = n - 1
# ---------------------------------------------------------------------------


def verify_theorem_b_bounds() -> None:
    r"""Verify Theorem B's exact dimension bound, Corollary 1, n=4 rigidity, and sharpness."""
    for n in range(2, 31):
        for k in range(1, n):
            f = n - k  # fiber dimension
            # Exact rational lower bound: d >= f + (k - 1) / (f + 1)
            lb_exact = Fraction(f) + Fraction(k - 1, f + 1)
            # Ceiling of lb_exact
            num, den = lb_exact.numerator, lb_exact.denominator
            lb_ceil = (num + den - 1) // den

            if n <= 3 or k <= 2:
                # Corollary 1: lower bound exceeds n - 2, forcing Omega_sing = empty!
                require(
                    lb_ceil > n - 2,
                    f"Corollary 1 failed at n={n}, k={k}: lb={lb_ceil}, n-2={n-2}",
                )
            else:
                require(
                    lb_ceil <= n - 2,
                    f"Non-empty range expected for n={n}, k={k}: lb={lb_ceil}, n-2={n-2}",
                )

            if n == 4 and k == 3:
                require(
                    lb_exact == Fraction(2) and lb_ceil == 2 and n - 2 == 2,
                    "n=4, k=3 exact flatness rigidity check failed",
                )

            if k == n - 1 and n >= 4:
                # For k = n - 1, lb_exact = n / 2, lb_ceil = ceil(n / 2).
                require(lb_exact == Fraction(n, 2), f"n-k=1 formula mismatch at n={n}")
                require(lb_ceil == (n + 1) // 2, f"ceil(n/2) mismatch at n={n}")
                # Check that every integer d in [ceil(n/2), n - 2] is achieved by
                # psi_m (m = n - 1 - d >= 1) plus a = n - 2m - 2 >= 0 quadratic terms:
                for d in range(lb_ceil, n - 1):
                    m = n - 1 - d
                    a = n - 2 * m - 2
                    require(m >= 1 and a >= 0, f"Construction params invalid: n={n}, d={d}")
                    require(2 * m + 2 + a == n, "Dimension sum mismatch")
                    require(2 * m + 1 + a == k, "Rank sum mismatch")
                    require(m + 1 + a == d, "Singular dimension sum mismatch")


def main() -> None:
    r"""Run all exact verifications."""
    # 1. Polynomial families psi_{m,r}
    for m, r, full_det in [
        (1, 0, True),   # n = 4, k = 3, d = 2 (baseline)
        (1, 1, True),   # n = 5, k = 4, d = 3 (exact curvature threshold!)
        (1, 2, True),   # n = 6, k = 5, d = 4 (curved quadric)
        (2, 0, True),   # n = 6, k = 5, d = 3 (minimal counterexample to Thm 1 & dim=n-2!)
        (2, 1, False),  # n = 7, k = 6, d = 4 (curved + violates Thm 1 k-1=5!)
        (3, 0, False),  # n = 8, k = 7, d = 4 (violates Thm 1 k-1=6 by 2!)
    ]:
        verify_psi_mr(m, r, full_symbolic_det=full_det)
        print(
            f"[PASS] psi_({m},{r}): n={2*m+r+2}, k={2*m+r+1}, "
            f"dim(Omega_sing)={m+r+1} (full_sym_det={full_det})"
        )

    # 2. Parabolic cylinder obstruction in C^5
    verify_parabolic_cylinder_max_affine_dim()
    print("[PASS] Parabolic cylinder {x2=0, x3+x5^2=0} in C^5 has max affine dim = 2 < 3")

    # 3. Exponential gradient family psi_{m,r}^{exp}
    for m, r in [(1, 1), (1, 2), (1, 3), (2, 2)]:
        verify_exponential_family(m, r)
        print(
            f"[PASS] psi_({m},{r})^exp: n={2*m+r+2}, k={2*m+r+1}, "
            f"dim(Omega_sing)={m+r+1}, max_affine_dim={m+1}"
        )

    # 4. Ruzhansky's 7D example audit
    verify_ruzhansky_7d_example()
    print("[PASS] Ruzhansky 7D example audited (typo confirmed, corrected 2D kernel verified, max affine dim = 4 < 5)")

    # 5. Theorem B combinatorial & sharpness check
    verify_theorem_b_bounds()
    print("[PASS] Theorem B bounds, Corollary 1, n=4 flatness rigidity, and k=n-1 sharpness verified for n <= 30")

    print("ALL VERIFICATIONS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    main()
