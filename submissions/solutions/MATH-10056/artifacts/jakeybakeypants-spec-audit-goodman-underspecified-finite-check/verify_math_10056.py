from fractions import Fraction
from math import factorial, comb

# Goodman's conjectured bound for p-valent f(z)=sum a_n z^n in |z|<1, n>p:
# |a_n| <= sum_{k=1}^p 2k (n+p)! / ((p-k)! (p+k)! (n-p-1)! (n^2-k^2))
def bound(p, n):
    if n <= p:
        raise ValueError('bound undefined for n<=p: (n-p-1)! / (n^2-k^2) break')
    s = Fraction(0)
    for k in range(1, p + 1):
        s += Fraction(2 * k * factorial(n + p),
                      factorial(p - k) * factorial(p + k) * factorial(n - p - 1) * (n * n - k * k))
    return s

print('== 1. Statement text gives no formula, no class, no coefficient range ==')
print('Statement = title only: "Goodman\'s conjecture on the coefficients of multivalued functions".')
print('The literature object is p-VALENT functions (not multi-VALUED ones).')
print('A genuinely multivalued function such as sqrt(z) has no Taylor series at 0, so')
print('"coefficients" are undefined for it, while z^2 (2-valent) is a legitimate case.')

print('\n== 2. Coefficient range n is unspecified; the bound is undefined for n<=p ==')
for p, n in [(1, 1), (2, 2), (3, 3)]:
    try:
        bound(p, n)
    except ValueError as e:
        print(f'p={p}, n={n}: ValueError ->', e)

print('\n== 3. p=1 collapses to the Bieberbach/de Branges theorem (bound == n) ==')
ok = all(bound(1, n) == n for n in range(2, 61))
print('bound(1,n)==n for n=2..60 exact rational check:', ok)
print('=> a pure p=1 submission is a known theorem, not progress; spec does not exclude p=1.')

print('\n== 4. Finite exact check of an explicit p-valent family passes trivially ==')
# f(z) = (z/(1-z)^2)^p is p-valent; a_n = C(n+p-1, 2p-1)
checks = 0
all_pass = True
for p in range(1, 7):
    for n in range(p + 1, p + 61):
        a_n = comb(n + p - 1, 2 * p - 1)
        checks += 1
        if Fraction(a_n) > bound(p, n):
            all_pass = False
print(f'{checks} exact (zero-approximation) coefficient checks, all within bound: {all_pass}')
print('A verifier built on "exact algebraic/numeric verification with zero approximation"')
print('would accept this output, yet it proves nothing about the universal conjecture:')
print('the criterion does not require a proof or a counterexample, and does not define')
print('the accepted artifact (a function, p, n, or a Lean statement).')
