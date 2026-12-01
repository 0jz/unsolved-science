from itertools import product


def split_root(d, residue, p):
    roots = [residue + p*t for t in range(p)
             if ((residue + p*t)**2 - d) % (p*p) == 0]
    assert len(roots) == 1
    return roots[0]


def normalized_log(u, p):
    # For a p-adic unit, log_p(u)/p modulo p is obtained
    # from u**(p-1) modulo p**2, with no floating-point error.
    w = pow(u, p-1, p*p)
    assert w % p == 1
    return ((w - 1)//p) * pow(p-1, -1, p) % p


def det3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


def main():
    p = 23
    # K = Q(sqrt(2), sqrt(3)) is totally real of degree 4,
    # so Dirichlet's unit theorem gives unit rank 3.
    # The quadratic norms certify that all three tested elements are units.
    assert (1**2-2, 2**2-3, 5**2-4*6) == (-1, 1, 1)
    a = split_root(2, 5, p)
    b = split_root(3, 7, p)
    signs = list(product((1, -1), repeat=2))
    pairs = {(s*a % p, t*b % p) for s, t in signs}
    assert len(pairs) == 4
    rows = [tuple(normalized_log(u, p) for u in
                  (1+s*a, 2+t*b, 5+2*s*t*a*b)) for s, t in signs]
    scalar = rows[0][0]
    minor = det3(rows[:3]) % p
    assert scalar != 0 and minor != 0
    print(f'p={p}; unit rank=3; split completions={len(pairs)}')
    print(f'Exact normalized log matrix modulo {p}: {rows}')
    print(f'One-place nonzero entry={scalar}; one-place rank=1 (only one row)')
    print(f'Three-row determinant modulo {p}={minor}; simultaneous rank=3')
    print('The nonzero minor certifies this (K, p) exactly, not the universal conjecture.')


if __name__ == '__main__':
    main()
