from math import gcd, isqrt

EULER = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28, 30, 33, 37, 40, 42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105, 112, 120, 130, 133, 165, 168, 177, 190, 210, 232, 240, 253, 273, 280, 312, 330, 345, 357, 385, 408, 462, 520, 760, 840, 1320, 1365, 1848)


def is_idoneal(n):
    # Idoneality is equivalent to every proper form class of discriminant
    # -4*n being its own inverse. Test the canonical reduced representatives.
    d = 4 * n
    for a in range(1, isqrt(d // 3) + 1):
        for b in range(-a, a + 1):
            c, r = divmod(b * b + d, 4 * a)
            if r or c < a or gcd(gcd(a, b), c) != 1:
                continue
            if b < 0 and (abs(b) == a or a == c):
                continue
            if b != 0 and abs(b) != a and a != c:
                return False
    return True


cutoff = max(EULER)
hits = tuple(n for n in range(1, cutoff + 1) if is_idoneal(n))
assert hits == EULER
print(f'Exact enumeration on [1, {cutoff}]: {len(hits)} idoneal integers, matching Euler\'s list.')

# External theorem input, not established by the bounded enumeration:
# Weinberger's unconditional result allows at most two additional numbers.
known_bound_totals = tuple(len(hits) + extra for extra in range(3))
options = (65, 66, 67)
accepted = tuple(total for total in known_bound_totals if total in options)
assert known_bound_totals == accepted == options
for total in known_bound_totals:
    print(f'Total {total}: passes the disjunctive goal; incompatible with each of the other two exact-count goals.')
print(f'Disjunctive goal rules out {len(known_bound_totals) - len(accepted)} of {len(known_bound_totals)} possibilities left by the known bounds.')