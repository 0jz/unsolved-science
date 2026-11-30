"""Independent verification of length, primitive order, and four BCH roots using SymPy."""
from sympy import ZZ, factorint
from sympy.polys.galoistools import gf_irreducible_p, gf_pow_mod, gf_add


def coefficients(mask):
    return [ZZ(int(bit)) for bit in bin(mask)[2:]]


def check(s, field_mask, beta_mask, support):
    modulus = coefficients(field_mask)
    beta = coefficients(beta_mask)
    n = 2 ** (2 * s) + 2 ** s + 1
    assert len(modulus) == 3 * s + 1 and gf_irreducible_p(modulus, 2, ZZ)
    assert len(set(support)) == 5 and min(support) >= 0 and max(support) < n
    assert gf_pow_mod(beta, n, modulus, 2, ZZ) == [1]
    for prime in factorint(n):
        assert gf_pow_mod(beta, n // prime, modulus, 2, ZZ) != [1]
    for root in range(1, 5):
        value = []
        for e in support:
            value = gf_add(value, gf_pow_mod(beta, root * e, modulus, 2, ZZ), 2, ZZ)
        assert value == []
    print(f's={s}, n={n}, factors={factorint(n)}, exact order and roots 1,2,3,4 verified')


if __name__ == '__main__':
    check(7, 0x200005, 0x2222, [0, 709, 2490, 3949, 5540])
    check(9, 0x8000027, 0x218659e, [0, 45725, 72851, 157458, 169699])
    check(11, 0x20000004b, 0x1a9c4ee1b, [0, 562855, 1119402, 1434774, 2286801])
