from math import lcm


def check_cover(classes):
    moduli = [m for _, m in classes]
    assert moduli and all(m > 0 and m % 2 == 1 for m in moduli)
    assert len(set(moduli)) == len(moduli)
    period = lcm(*moduli)
    covered = sum(any((n - a) % m == 0 for a, m in classes) for n in range(period))
    return covered, period


for classes in ([(0, 1)], [(0, 1), (1, 3), (2, 5)]):
    covered, period = check_cover(classes)
    proper_moduli = all(m > 1 for _, m in classes)
    assert covered == period and not proper_moduli
    print(f'{classes}: {covered}/{period} residues covered in one full period; all moduli > 1: {proper_moduli}')

covered, period = check_cover([(1, 3), (2, 5)])
assert (covered, period) == (7, 15)
print(f'After removing modulus 1 from the three-class witness: {covered}/{period} residues covered; {period - covered} uncovered.')
