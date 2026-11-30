"""Compare extreme Chebyshev-section atoms and weights with continuous Neumann shooting."""
from math import cos, pi, sin


def matrix_atom(alpha, theta, index, size=36):
    d = [n*n + alpha for n in range(size)]
    diag = [cos(theta)/(sin(theta)*v) for v in d]
    edges = [(0.5 if n == 0 else 0.25)/(sin(theta)**2*d[n]*d[n+1])
             for n in range(size-1)]
    radius = (1+abs(cos(theta)))/(alpha*sin(theta))
    lo, hi = -radius, radius
    for _ in range(61):
        mid = (lo+hi)/2
        pivot = diag[0]-mid
        count = int(pivot < 0)
        for k, edge in enumerate(edges, 1):
            if abs(pivot) < 1e-100:
                pivot = -1e-100
            pivot = diag[k]-mid-edge/pivot
            count += pivot < 0
        if count <= index:
            lo = mid
        else:
            hi = mid
    z = (lo+hi)/2
    # Residue of the continued fraction <e0,(zI-J)^(-1)e0>.
    denominator, slope = z-diag[-1], 1.0
    for k in reversed(range(size-1)):
        slope = 1 + edges[k]*slope/denominator**2
        denominator = z-diag[k]-edges[k]/denominator
    return z, 1/slope


def ode_measure(alpha, theta, z, steps=1024):
    def velocity(t, u):
        y, dy, _, _ = u
        return (dy, (alpha-(cos(theta)-cos(t))/(z*sin(theta)))*y,
                y, dy*dy+alpha*y*y)

    def offset(u, du, h):
        return tuple(a+h*b for a, b in zip(u, du))

    h = pi/steps
    u = (1.0, 0.0, 0.0, 0.0)
    for k in range(steps):
        t = k*h
        a = velocity(t, u)
        b = velocity(t+h/2, offset(u, a, h/2))
        c = velocity(t+h/2, offset(u, b, h/2))
        d = velocity(t+h, offset(u, c, h))
        u = tuple(v+h*(p+2*q+2*r+s)/6 for v,p,q,r,s in zip(u,a,b,c,d))
    return u[1], alpha*u[2]**2/(pi*u[3])


if __name__ == "__main__":
    for alpha, theta in [(0.6, 1.2), (1.0, pi/2), (2.0, 1.8)]:
        for index in (0, 35):
            z, matrix_weight = matrix_atom(alpha, theta, index)
            residual, ode_weight = ode_measure(alpha, theta, z)
            assert abs(residual) < 2e-8, (z, residual)
            assert abs(matrix_weight-ode_weight) < 2e-9, (matrix_weight, ode_weight)
            print(f"z={z:+.9f}  mass={ode_weight:.9f}  Neumann residual={residual:.2g}")


def check_count(alpha, theta, sign, eps=1.0e-5, size=1400):
    # Count eigenvalues of sign*J above eps by tridiagonal elimination.
    negative = 0
    prev = 1.0
    for n in range(size):
        dn = n*n+alpha
        pivot = eps-sign*cos(theta)/(sin(theta)*dn)
        if n:
            edge = (0.5 if n == 1 else 0.25)/(sin(theta)**2*dn*((n-1)**2+alpha))
            pivot -= edge/prev
        if abs(pivot) < 1e-100:
            pivot = -1e-100
        negative += pivot < 0
        prev = pivot
    slices = 6000
    constant = sum(max(0, sign*(cos(theta)-cos(pi*(j+0.5)/slices))/sin(theta))**0.5
                   for j in range(slices))/slices
    observed = eps**0.5*negative
    assert abs(observed-constant) < 0.01, (observed, constant)
    print(f"sign={sign:+}  scaled count={observed:.6f}  predicted={constant:.6f}")


if __name__ == "__main__":
    for angle in (1.2, pi/2, 1.8):
        for side in (-1, 1):
            check_count(1.0, angle, side)
