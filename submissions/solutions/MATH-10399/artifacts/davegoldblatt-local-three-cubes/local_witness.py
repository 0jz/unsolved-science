from functools import cache
from itertools import product
from sys import argv


def prime_powers(n):
    div = 2
    while div * div <= n:
        exponent = 0
        while n % div == 0:
            n //= div
            exponent += 1
        if exponent:
            yield div, exponent
        div += 1
    if n > 1:
        yield n, 1


@cache
def seed(modulus, prime, target):
    cube_root = {x**3 % modulus: x for x in range(modulus)}
    for x, y in product(range(1, modulus), range(modulus)):
        z = cube_root.get((target - x**3 - y**3) % modulus)
        if x % prime and z is not None:
            return x, y, z
    return None


def witness(k, m):
    if m < 1:
        raise ValueError("The modulus must be positive.")
    modulus, coords = 1, [0, 0, 0]
    for p, e in prime_powers(m):
        q = 9 if p == 3 and e >= 2 else p
        first = seed(q, p, k % q)
        if first is None:
            assert q == 9 and k % 9 in (4, 5)
            return None
        x, y, z = first
        while q < p**e:
            # Ordinary prime-power digit, or the shifted digit for the ramified prime 3.
            delta = (k - x**3 - y**3 - z**3) // q
            stride, derivative = (q//3, x*x) if p == 3 else (q, 3*x*x)
            x += stride * ((delta * pow(derivative, -1, p)) % p)
            q *= p
        local = (x, y, z)
        coords = [a + modulus * (((b-a)*pow(modulus, -1, q)) % q)
                  for a, b in zip(coords, local)]
        modulus *= q
    assert (sum(x**3 for x in coords) - k) % m == 0
    return tuple(coords)


def self_test():
    checked = 0
    for m in range(1, 121):
        cubes = {x**3 % m for x in range(m)}
        pairs = {(x+y) % m for x in cubes for y in cubes}
        direct = {(x+y) % m for x in cubes for y in pairs}
        for k in range(m):
            predicted = m % 9 != 0 or k % 9 not in (4, 5)
            assert ((witness(k, m) is not None) == predicted == (k in direct))
            checked += 1
    big = 2**11 * 3**9 * 5**6 * 7**3 * 13**4
    for k in range(-150, 151):
        triple = witness(k, big)
        assert (triple is None) == (k % 9 in (4, 5))
    print(f"{checked} independent residue checks, 301 mixed-prime-power checks.")


if __name__ == "__main__":
    if len(argv) == 1:
        self_test()
    else:
        print(witness(int(argv[1]), int(argv[2])))
