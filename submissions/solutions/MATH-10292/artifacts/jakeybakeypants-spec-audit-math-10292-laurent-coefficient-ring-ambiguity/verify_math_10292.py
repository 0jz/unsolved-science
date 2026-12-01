from fractions import Fraction


def main():
    print('Exact truth values for two first-order ring sentences')
    print('p | structure    | p*1 = 0 | exists x: (p*1)*x = 1')
    for p in (2, 3, 5):
        # For constant p, the constant coefficient of p*x depends only on x[0].
        products_mod_p = {(p * a) % p for a in range(p)}
        inverse_mod_p = 1 % p in products_mod_p
        # A nonzero residue modulo p^2 proves p is nonzero in the p-adic integers.
        zero_in_zp = p % (p * p) == 0
        zero_in_fp = p % p == 0
        # Rational constants embed in the p-adic field.
        p_constant = Fraction(p)
        witness = Fraction(1, p)
        inverse_in_qp = p_constant * witness == 1
        assert products_mod_p == {0}
        assert (zero_in_zp, inverse_mod_p) == (False, False)
        assert (zero_in_fp, inverse_mod_p) == (True, False)
        assert (p_constant == 0, inverse_in_qp) == (False, True)
        rows = (
            ('Z_p((t))', zero_in_zp, inverse_mod_p),
            ('F_p((t))', zero_in_fp, inverse_mod_p),
            ('Q_p((t))', p_constant == 0, inverse_in_qp),
        )
        for structure, zero, inverse in rows:
            print(f'{p} | {structure:12} | {int(zero):7} | {int(inverse)}')
        print(f'    p mod p^2 = {p % (p * p)}, possible p*x[0] mod p = {sorted(products_mod_p)}, Q_p witness = {witness}')


if __name__ == '__main__':
    main()
