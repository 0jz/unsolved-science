"""Numerical cross-check of the two exact scalar formulas on the n=1 boundary."""
from math import exp, expm1, log, log1p, pi, sqrt


def simpson(function, left, right, panels=8192):
    step = (right - left) / panels
    interior = sum((4 if j % 2 else 2) * function(left + j * step)
                   for j in range(1, panels))
    return step * (function(left) + interior + function(right)) / 3


def check_one_sample(a, b, v):
    total = 1 + a
    r = a / total

    def data_integrand(z):
        mean = (z + a * b) / total
        variance = (a * v + r * (z - b)**2) / total
        risk = ((1 + mean**2) / variance - 1 + log(variance)) / 2
        return risk * exp(-z*z / 2) / sqrt(2*pi)

    def laplace_integrand(s):
        h = 1 + 2*r*s
        log_f = -a*v*s - r*s*b*b/h - log1p(2*r*s)/2
        factor = 1 + 1/(total**2 * h) + b*b*(1-1/(total*h))**2
        # The limit at s=0 is E[U]-1.
        log_part = (a*v + r*(1+b*b)-1 if s == 0
                    else (expm1(-s) - expm1(log_f))/s)
        return total * exp(log_f) * factor + log_part

    direct = simpson(data_integrand, -12, 12)
    formula = (simpson(laplace_integrand, 0, 40 / min(1, a*v)) - 1 - log(total)) / 2
    q = (1 + a*a*b*b)/total**2
    expected_covariance = (a/total + a*v + a*b*b/total)/total
    bound = (total*(1+q)/(a*v) - 1 + log(expected_covariance))/2
    assert abs(direct - formula) < 2e-8
    assert 0 < direct < bound
    print(f"a={a}, b={b}, v={v}: direct={direct:.8f}, transform={formula:.8f}, bound={bound:.8f}")


if __name__ == "__main__":
    check_one_sample(1, 0, 1)
    check_one_sample(2, 1.5, 0.75)
