from math import isqrt


def digits(n, b):
    result = []
    while n:
        n, d = divmod(n, b)
        result.append(d)
    return result


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


for p in filter(prime, range(2, 20_000)):
    assert digits(p, p) == [0, 1] and digits(p, p+1) == [p]
    for base in range(2, 51):
        ds = digits(p, base)
        assert (len(ds) % 2 == 0 and ds == ds[::-1]) == (p == base + 1)
print("All prime/base pairs passed through prime 19999 and base 50.")
