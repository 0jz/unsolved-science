from itertools import product

# Coordinates in the Q-basis (1, sqrt(2), sqrt(3), sqrt(6)).
# Basis indices encode the exponents of sqrt(2) and sqrt(3) as bits.
BASIS = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))


def mul(x, y):
    out = [0] * 4
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            overlap = i & j
            factor = (2 if overlap & 1 else 1) * (3 if overlap & 2 else 1)
            out[i ^ j] += factor * a * b
    return tuple(out)


def compose(a, b):
    return tuple(x * y for x, y in zip(a, b))


def apply(signs, x):
    return compose(signs, x)


def verify_automorphisms(maps):
    identity = (1, 1, 1, 1)
    checks = 0
    for s in maps:
        assert apply(s, BASIS[0]) == BASIS[0]
        assert compose(s, s) == identity
        for x, y in product(BASIS, repeat=2):
            assert apply(s, mul(x, y)) == mul(apply(s, x), apply(s, y))
            checks += 1
    return checks


def fixed_indices(maps):
    return tuple(i for i, x in enumerate(BASIS) if all(apply(s, x) == x for s in maps))


one, u, v, uv = BASIS
assert mul(u, u) == (2, 0, 0, 0)
assert mul(v, v) == (3, 0, 0, 0)
assert mul(u, v) == uv

# Every Q-automorphism must send u to +/-u and v to +/-v.
# Since u and v generate the field, the following list is exhaustive.
full = tuple((1, a, b, a * b) for a, b in product((1, -1), repeat=2))
assert len(set(full)) == 4
full_checks = verify_automorphisms(full)

# A faithful C2 action that omits the automorphisms negating sqrt(3).
claimed = ((1, 1, 1, 1), (1, -1, 1, -1))
claimed_checks = verify_automorphisms(claimed)
assert len(set(claimed)) == 2 and set(claimed) < set(full)
for i, j in product(range(2), repeat=2):
    assert compose(claimed[i], claimed[j]) == claimed[i ^ j]
assert fixed_indices(claimed) == (0, 2)
assert fixed_indices(full) == (0,)

print(f'Claimed C2 action: {claimed_checks} exact basis-product checks and 4 group-law checks passed.')
print(f'Full Galois group: {len(full)} automorphisms, validated by {full_checks} exact basis-product checks.')
print(f'Claimed image: {len(claimed)} of {len(full)} automorphisms; {len(set(full) - set(claimed))} omitted.')
print(f'Fixed-field degrees over Q: claimed image = {len(fixed_indices(claimed))}; full group = {len(fixed_indices(full))}.')
print('The exact action certificate proves an embedding, not a Galois-group isomorphism.')
