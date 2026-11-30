# Admissibility check for linear forms a + b*n (no prime p divides the product for all n).
from sympy import primerange
def admissible(forms):
    k = len(forms)
    return not any(all(any((a + b * n) % p == 0 for a, b in forms) for n in range(p)) for p in primerange(2, k + 2))
CASES = {"cousin": [(0,1),(4,1)], "sexy": [(0,1),(6,1)], "quadruplet": [(0,1),(2,1),(6,1),(8,1)], "sophie_germain": [(0,1),(1,2)]}
for name, f in CASES.items():
    assert admissible(f), name
    print(name, "admissible")
