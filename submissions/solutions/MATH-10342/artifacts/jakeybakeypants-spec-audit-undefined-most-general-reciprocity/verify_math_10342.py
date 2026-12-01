import math
from itertools import product

# ---- Hilbert symbol over Q (exact integer arithmetic) ----
def val(n, p):
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c, n

def leg(u, p):
    return 1 if pow(u % p, (p - 1) // 2, p) == 1 else -1

def hp(a, b, p):
    al, u = val(a, p)
    be, v = val(b, p)
    if p == 2:
        e = lambda x: ((x - 1) // 2) % 2
        w = lambda x: ((x * x - 1) // 8) % 2
        s = e(u) * e(v) + al * w(v) + be * w(u)
        return -1 if s % 2 else 1
    sign = -1 if (al * be * ((p - 1) // 2)) % 2 else 1
    sign *= leg(u, p) ** be * leg(v, p) ** al
    return sign

def hinf(a, b):
    return -1 if (a < 0 and b < 0) else 1

def pf(n):
    n = abs(n)
    s = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            s.add(d)
            n //= d
        d += 1
    if n > 1:
        s.add(n)
    return s

def finite_prod(a, b):
    r = 1
    for p in pf(a) | pf(b) | {2}:
        r *= hp(a, b, p)
    return r

R = [x for x in range(-60, 61) if x != 0]

# (1) Full product formula (all places incl. infinity): exact law
full_ok = sum(1 for a, b in product(R, R) if finite_prod(a, b) * hinf(a, b) == 1)
print(f"[1] full product formula over all places: {full_ok}/{len(R)**2} pairs hold")

# (2) 'Law' that omits the archimedean place, as a verifier with positive-only test data would accept
pos = [x for x in R if x > 0]
pos_ok = sum(1 for a, b in product(pos, pos) if finite_prod(a, b) == 1)
print(f"[2] finite-places-only 'law' on positive test set: {pos_ok}/{len(pos)**2} pass (verifier accepts)")
all_ok = sum(1 for a, b in product(R, R) if finite_prod(a, b) == 1)
print(f"    same false 'law' on all nonzero integer pairs: {all_ok}/{len(R)**2} pass, {len(R)**2-all_ok} FAIL")
print(f"    e.g. (-1,-1): finite product = {finite_prod(-1,-1)} (law needs infinity place)")
assert pos_ok == len(pos) ** 2 and all_ok < len(R) ** 2 and full_ok == len(R) ** 2

# (3) Naive k=3 'reciprocity' with rational primes over Q (no zeta_3 in Q): not symmetric
def primes(n):
    return [p for p in range(2, n) if all(p % d for d in range(2, int(p ** .5) + 1))]
P = [p for p in primes(300) if p % 3 == 1]
is_cube = lambda a, q: pow(a % q, (q - 1) // 3, q) == 1
asym = [(p, q) for i, p in enumerate(P) for q in P[i + 1:] if is_cube(p, q) != is_cube(q, p)]
tot = len(P) * (len(P) - 1) // 2
print(f"[3] naive cubic residue symmetry over Q: {len(asym)}/{tot} prime pairs violate 'p cube mod q <=> q cube mod p'")
print(f"    e.g. 13 is a cube mod 7: {is_cube(13,7)}; 7 is a cube mod 13: {is_cube(7,13)}")
assert is_cube(13, 7) and not is_cube(7, 13) and asym

# (4) mu_3 not in Q: norm residue symbol of order 3 needs zeta_3 in the field
roots = [x for x in range(-1000, 1001) if x != 0 and x ** 3 == 1]
print(f"[4] rational cube roots of unity: {roots} (only 1) -> order-3 Hilbert symbol undefined over Q")
print("CONCLUSION: statement lacks place set, mu_k hypothesis, definition of 'most general'; finite exact checks cannot certify it.")
