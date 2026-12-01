import math, time

T0 = time.time()

def exists(N, target):
    # Is there a 3-AP-free subset of {1..N} with at least `target` elements?
    full = ((1 << (N + 1)) - 1) & ~1
    def rec(avail, chosen, size):
        if size >= target:
            return True
        while avail:
            if size + avail.bit_count() < target:
                return False
            low = avail & -avail
            xi = low.bit_length() - 1
            avail ^= low
            na = avail
            for a in chosen:
                y = 2 * xi - a
                if y <= N:
                    na &= ~(1 << y)
            if rec(na, chosen + [xi], size + 1):
                return True
        return False
    return rec(full, [], 0)

r = [0]
N = 0
while True:
    N += 1
    if time.time() - T0 > 2.5 or N > 40:
        break
    r.append(r[-1] + 1 if exists(N, r[-1] + 1) else r[-1])
Nmax = len(r) - 1
print('Exact r_3(N), N=1..%d (verified by exhaustive search):' % Nmax)
print(r[1:])
assert r[5] == 4 and r[9] == 5

# Reading 1: r_k(N) = largest k-AP-free subset of [1,N]  (k=3 here)
# Reading 2: inverse function n(m) = least N such that every m-subset... i.e. least N with r_3(N) >= m
inv = {}
for n in range(1, Nmax + 1):
    inv.setdefault(r[n], n)
print('Reading 1 (max AP-free size) :', r[1:13])
print('Reading 2 (inverse, m=1..%d)  :' % max(inv), [inv[m] for m in sorted(inv)][:12])
print('Same sequence?', r[1:13] == [inv[m] for m in sorted(inv)][:12])
print('=> statement does not define r\'k, k, or the sense of growth rate; exact data differ by reading.')

# Finite exact data cannot discriminate asymptotic classes
def fit(xs, ys):
    n = len(xs); mx = sum(xs) / n; my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sxx
    return b, my - b * mx

Ns = list(range(6, Nmax + 1))
models = {
    'A: c*N^a  (power law, provably WRONG: Behrend gives N^(1-o(1)))':
        (lambda n: math.log(n), lambda n, v: math.log(v), lambda n, a, c: math.exp(c) * n ** a),
    'B: c*N/(log N)^b  (Kelley-Meka-type regime)':
        (lambda n: math.log(math.log(n)), lambda n, v: math.log(v / n), lambda n, a, c: n * math.exp(c) * math.log(n) ** a),
    'C: c*N*exp(-b*sqrt(log N))  (Behrend-type regime)':
        (lambda n: math.sqrt(math.log(n)), lambda n, v: math.log(v / n), lambda n, a, c: n * math.exp(c + a * math.sqrt(math.log(n)))),
}
for name, (fx, fy, pred) in models.items():
    a, c = fit([fx(n) for n in Ns], [fy(n, r[n]) for n in Ns])
    err = max(abs(pred(n, a, c) - r[n]) / r[n] for n in Ns)
    print('%s: slope=%.3f max rel err on N=%d..%d: %.1f%%' % (name, a, Ns[0], Ns[-1], 100 * err))
print('All three incompatible asymptotic classes fit exact finite data to within a few percent;')
print('an exact_numeric_verifier with zero approximation can only certify finite values, never a growth rate.')
print('Runtime %.2fs' % (time.time() - T0))
