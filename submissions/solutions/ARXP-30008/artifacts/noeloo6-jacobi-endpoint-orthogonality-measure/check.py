"""Check endpoint matching, probability masses and the resolvent without external packages."""
from decimal import Decimal, getcontext
from functools import lru_cache
from math import cos, cosh, exp, gamma, lgamma, sin, sinh, sqrt

getcontext().prec = 48
HALF = Decimal("0.5")


def jacobi_inputs(mu, nu, alpha, size):
    s = mu + nu
    d = [((s+1)/2+n)**2+alpha for n in range(size)]
    b = [(nu-mu)/(s+2)]
    b.extend((nu**2-mu**2)/((2*n+s)*(2*n+s+2)) for n in range(1, size))
    a2 = [4*(mu+1)*(nu+1)/((s+2)**2*(s+3))]
    a2.extend(4*n*(n+mu)*(n+nu)*(n+s) /
              ((2*n+s)**2*(2*n+s+1)*(2*n+s-1)) for n in range(2, size))
    return d, b, a2


def tridiagonal(mu, nu, alpha, center, scale, size):
    d, b, a2 = jacobi_inputs(mu, nu, alpha, size)
    diagonal = [(center-bn)/(scale*dn) for bn, dn in zip(b, d)]
    squared_edges = [u/(scale**2*d[n]*d[n+1]) for n, u in enumerate(a2)]
    return diagonal, squared_edges


def inertia(x, diagonal, squared_edges):
    pivot = diagonal[0]-x
    count = int(pivot < 0)
    for k, edge in enumerate(squared_edges, 1):
        if abs(pivot) < 1e-100:
            pivot = -1e-100
        pivot = diagonal[k]-x-edge/pivot
        count += pivot < 0
    return count


def finite_atom(index, diagonal, squared_edges):
    bound = max(abs(x) for x in diagonal) + 2*sqrt(max(squared_edges)) + 1
    lo, hi = -bound, bound
    for _ in range(65):
        mid = (lo+hi)/2
        if inertia(mid, diagonal, squared_edges) <= index:
            lo = mid
        else:
            hi = mid
    z = (lo+hi)/2
    # The derivative of the continued-fraction denominator is the reciprocal mass.
    den, slope = z-diagonal[-1], 1.0
    for k in reversed(range(len(squared_edges))):
        slope = 1 + squared_edges[k]*slope/den**2
        den = z-diagonal[k]-squared_edges[k]/den
    return z, 1/slope


def coefficients(exponent, s, d, constant, linear, forcing=0, terms=86):
    # u solves (D-lambda*R)u=forcing, with the free endpoint value set below.
    result = [Decimal(0 if forcing else 1)]
    for k in range(terms-1):
        prev = result[k-1] if k else 0
        numerator = (k*(k+s+1)+d-constant)*result[k]-linear*prev
        if k == 0:
            numerator -= forcing
        result.append(numerator/((k+1)*(k+exponent+1)))
    return result


def value_derivative(coefs, x):
    value, derivative = Decimal(0), Decimal(0)
    for c in reversed(coefs):
        derivative = derivative*x+value
        value = value*x+c
    return value, derivative


def halves(mu, nu, alpha, center, lam, forcing=0):
    s = mu+nu
    d = ((s+1)/2)**2+alpha
    amplitude = Decimal(str(lam))
    cosine = Decimal(str(center))
    l = coefficients(nu, s, d, amplitude*(cosine+1), -2*amplitude, forcing)
    r = coefficients(mu, s, d, amplitude*(cosine-1), 2*amplitude, forcing)
    return l, r


@lru_cache(maxsize=12000)
def beta_half(a, b, j):
    # Integrate t^(a+j) (1-t)^b from zero to 1/2 by the binomial series.
    term = Decimal(1)
    series = []
    for m in range(80):
        series.append(term/(a+j+m+1))
        term *= (m-b)/(2*(m+1))
    return HALF**(a+j+1)*sum(series)


def product(x, y):
    result = [Decimal(0)]*(len(x)+len(y)-1)
    for j, a in enumerate(x):
        for k, b in enumerate(y):
            result[j+k] += a*b
    return result


def integrate_half(coefs, a, b):
    return sum(c*beta_half(a, b, j) for j, c in enumerate(coefs))


def moment_energy(coefs, a, b, d):
    deriv = [k*x for k, x in enumerate(coefs) if k]
    integral = integrate_half(coefs, a, b)
    energy = (d*integrate_half(product(coefs, coefs), a, b)
              + integrate_half(product(deriv, deriv), a+1, b+1))
    return integral, energy


def check_case(mu, nu, alpha, theta, hyperbolic=False):
    center, scale = (cosh(theta), sinh(theta)) if hyperbolic else (cos(theta), sin(theta))
    diagonal, squared_edges = tridiagonal(mu, nu, alpha, center, scale, 36)
    beta = Decimal(str(exp(lgamma(nu+1)+lgamma(mu+1)-lgamma(nu+mu+2))))
    mu, nu, alpha = (Decimal(str(v)) for v in (mu, nu, alpha))
    d = ((mu+nu+1)/2)**2+alpha
    indices = (33, 34, 35) if hyperbolic else (0, 1, 34, 35)
    for index in indices:
        z, weight = finite_atom(index, diagonal, squared_edges)
        left, right = halves(mu, nu, alpha, center, 1/(z*scale))
        lv, ld = value_derivative(left, HALF)
        rv, rd = value_derivative(right, HALF)
        residual = abs(lv*rd+ld*rv)/(1+abs(lv*rd)+abs(ld*rv))
        assert residual < 5e-10, (mu, nu, z, residual)
        # Match Cauchy data, including a potential midpoint node.
        match = (lv*rv-ld*rd)/(rv*rv+rd*rd)
        li, le = moment_energy(left, nu, mu, d)
        ri, re = moment_energy(right, mu, nu, d)
        mass = d*(li+match*ri)**2/(beta*(le+match*match*re))
        assert abs(float(mass)-weight) < 2e-9, (mu, nu, z, mass, weight)

    # Independent Stieltjes transform calculation using the inhomogeneous ODE.
    zeta = 1 + max(abs(x) for x in diagonal) + 2*sqrt(max(squared_edges))
    lam = 1/(zeta*scale)
    left, right = halves(mu, nu, alpha, center, lam)
    lp, rp = halves(mu, nu, alpha, center, lam, forcing=1)
    a, b = value_derivative(left, HALF)
    c, e = value_derivative(right, HALF)
    f, g = value_derivative(lp, HALF)
    h, j = value_derivative(rp, HALF)
    # Match lp+u*left to rp+v*right; right derivatives point in reverse.
    det = a*e+b*c
    u = ((h-f)*e+c*(-j-g))/det
    v = (a*(-j-g)-b*(h-f))/det
    lsol = [x+u*y for x, y in zip(lp, left)]
    rsol = [x+v*y for x, y in zip(rp, right)]
    integral = (integrate_half(lsol, nu, mu)+integrate_half(rsol, mu, nu))/beta
    transform = float(d*integral)/zeta
    den = zeta-diagonal[-1]
    for k in reversed(range(len(squared_edges))):
        den = zeta-diagonal[k]-squared_edges[k]/den
    assert abs(transform-1/den) < 1e-11, (transform, 1/den)
    print(f"mu={mu:g}, nu={nu:g}, alpha={alpha:g}: {len(indices)} atoms with masses and transform passed")


def midpoint_wronskian(mu, nu, shift, center, lam):
    mu, nu, shift = (Decimal(str(x)) for x in (mu, nu, shift))
    l, r = halves(mu, nu, shift, center, lam)
    lv, ld = value_derivative(l, HALF)
    rv, rd = value_derivative(r, HALF)
    return float(ld*rv+lv*rd)


def check_determinant(mu, nu, shift, theta):
    center, scale = cos(theta), sin(theta)
    diagonal, squared_edges = tridiagonal(mu, nu, shift, center, scale, 512)
    w = 0.35/(1+max(map(abs, diagonal))+2*sqrt(max(squared_edges)))
    f0 = midpoint_wronskian(mu, nu, shift, center, 0)
    target = midpoint_wronskian(mu, nu, shift, center, w/scale)/f0
    previous, current = 1.0, 1-w*diagonal[0]
    for n in range(1, len(diagonal)):
        previous, current = current, (1-w*diagonal[n])*current-w*w*squared_edges[n-1]*previous
    # The removed diagonal has leading trace (center/scale)/N.
    corrected = current*(1-w*center/(scale*len(diagonal)))
    assert abs(corrected-target) < 8e-6, (corrected, target)
    c = (mu+nu+1)/2
    if shift < 0:
        beta = exp(lgamma(mu+1)+lgamma(nu+1)-lgamma(mu+nu+2))
        observed = f0 * 0.5**(mu+nu+2) / beta
        exact = gamma(mu+nu+2)/(gamma(c+sqrt(-shift))*gamma(c-sqrt(-shift)))
        assert abs(observed-exact) < 1e-10*max(1,abs(exact)), (observed, exact)
    print("Fredholm determinant comparison passed")


def check_negative_hyperbolic_nodes(mu, nu, shift, theta, expected):
    center = cosh(theta)
    d, b, a2 = jacobi_inputs(mu, nu, shift, 48)
    assert sum(x < 0 for x in d) == expected
    bound = min(d)/(center-1)-1
    for index in range(expected):
        lo, hi = bound, 0.0
        for _ in range(65):
            lam = (lo+hi)/2
            diag = [dn-lam*(center-bn) for dn,bn in zip(d,b)]
            count = inertia(0.0, diag, [lam*lam*x for x in a2])
            if count <= index:
                lo = lam
            else:
                hi = lam
        lam = (lo+hi)/2
        residual = midpoint_wronskian(mu, nu, shift, center, lam)
        assert abs(residual) < 2e-8, (lam, residual)
    print(f"{expected} negative hyperbolic nodes matched")


if __name__ == "__main__":
    for case in [(-0.5,-0.5,1,1.2), (0,0,0.6,1.5), (1,2,-2,0.95),
                 (-0.75,-0.25,0.8,1.4), (0.5,-0.25,-0.2,1.8),
                 (-0.875,-0.75,-0.06,1.5), (1.0,0.5,-0.2,0.9,True),
                 (-0.25,0.25,0.8,0.65,True)]:
        check_case(*case)
    for example in [(0,0,0.6,1.5), (1,2,-2,0.95), (-0.875,-0.75,-0.06,1.5)]:
        check_determinant(*example)
    check_negative_hyperbolic_nodes(0, 0, -9, 1, 3)
    check_negative_hyperbolic_nodes(-0.875, -0.75, -0.05, 0.9, 0)
