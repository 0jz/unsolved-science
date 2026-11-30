from fractions import Fraction

candidates, identified_wrecks, inspected, anchors = 46, 13, 9, 1
unresolved = candidates - identified_wrecks - inspected
assert unresolved == 24 and inspected - anchors == 8
for positives, expected in [(identified_wrecks, (13, 37)), (identified_wrecks + anchors, (14, 38))]:
    rates = [Fraction(positives + unknown, candidates) for unknown in range(unresolved + 1)]
    assert (min(rates), max(rates)) == tuple(Fraction(n, 46) for n in expected)
    print(min(rates), max(rates))
