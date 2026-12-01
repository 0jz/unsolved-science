from fractions import Fraction

# Literal implementation of the PHYS-21000 verification block:
#   tier1_formal / exact_numeric_verifier /
#   'exact algebraic/numeric verification with zero approximation'.
# The spec defines no target quantity, no reference value, no input schema and no
# arithmetic domain. The only thing a verifier can check is exact equality of
# two submitter-supplied expressions.

def literal_exact_verifier(payload):
    lhs = payload['lhs']
    rhs = payload['rhs']
    return lhs == rhs


def main():
    results = {}

    # Exploit 1: a pure tautology is accepted as a 'verification' of the topic.
    p1 = {
        'claim': 'Binding energy of ethereal electron vortex verified exactly',
        'lhs': Fraction(1, 3) * 3,
        'rhs': Fraction(1, 1),
    }
    results['tautology_passes'] = literal_exact_verifier(p1)

    # Exploit 2: mutually contradictory binding-energy claims both pass,
    # because each submitter defines their own quantity and then 'verifies' it.
    m_e_c2 = Fraction(8187105776823, 10**16)  # about 8.187e-14 J, arbitrary exact rational
    claim_a = {'claim': 'E_bind(electron vortex) = 1 * m_e c^2',
               'lhs': 1 * m_e_c2, 'rhs': m_e_c2}
    claim_b = {'claim': 'E_bind(electron vortex) = 2 * m_e c^2',
               'lhs': 2 * m_e_c2, 'rhs': 2 * m_e_c2}
    a_ok = literal_exact_verifier(claim_a)
    b_ok = literal_exact_verifier(claim_b)
    results['contradictory_claims_both_pass'] = a_ok and b_ok
    # the two asserted energies differ by a factor of 2
    results['asserted_ratio'] = float(claim_b['lhs'] / claim_a['lhs'])

    # Exploit 3: the verdict depends on an unspecified arithmetic domain.
    float_form = {'lhs': 0.1 + 0.2, 'rhs': 0.3}
    frac_from_float = {'lhs': Fraction(0.1) + Fraction(0.2), 'rhs': Fraction(0.3)}
    frac_from_str = {'lhs': Fraction('0.1') + Fraction('0.2'), 'rhs': Fraction('0.3')}
    results['float_domain'] = literal_exact_verifier(float_form)
    results['fraction_of_float_domain'] = literal_exact_verifier(frac_from_float)
    results['decimal_string_domain'] = literal_exact_verifier(frac_from_str)

    # Exploit 4: any empirical physical constant has finite uncertainty, so 'zero
    # approximation' is unattainable. Two CODATA electron-mass values (kg) differ
    # and each passes against itself.
    me_2018 = Fraction('9.1093837015e-31')
    me_2022 = Fraction('9.1093837139e-31')
    results['codata_2018_self_pass'] = literal_exact_verifier({'lhs': me_2018, 'rhs': me_2018})
    results['codata_2022_self_pass'] = literal_exact_verifier({'lhs': me_2022, 'rhs': me_2022})
    results['codata_cross_pass'] = literal_exact_verifier({'lhs': me_2018, 'rhs': me_2022})
    results['codata_rel_diff'] = float(abs(me_2022 - me_2018) / me_2018)

    for k, v in results.items():
        print(k, '=', v)

    assert results['tautology_passes'] is True
    assert results['contradictory_claims_both_pass'] is True
    assert results['asserted_ratio'] == 2.0
    assert results['float_domain'] is False
    assert results['fraction_of_float_domain'] is False
    assert results['decimal_string_domain'] is True
    assert results['codata_2018_self_pass'] and results['codata_2022_self_pass']
    assert results['codata_cross_pass'] is False

    print('PROOF: the literal exact_numeric_verifier accepts a tautology and two')
    print('contradictory binding-energy claims (ratio 2.0) for the same title object.')
    print('The verdict flips with the arithmetic domain: 0.1+0.2==0.3 is False for floats,')
    print('False for Fraction(float) and True for decimal-string Fractions.')
    print('Nothing in the spec ties a pass to the source paper or to a physical target.')


if __name__ == '__main__':
    main()
