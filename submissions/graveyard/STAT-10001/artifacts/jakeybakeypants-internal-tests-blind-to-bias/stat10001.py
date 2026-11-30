import random, statistics, math
# Can internal-consistency tests detect a constant systematic offset b in replicate data? (fixed seed)
random.seed(10001)
def trial(n, b, sigma=5.0):
    x = [random.gauss(b, sigma) for _ in range(n)]
    m = statistics.fmean(x); s = statistics.stdev(x)
    # tests using only the data: normality-ish (skew), variance vs known sigma, and mean-vs-0 is NOT available w/o reference
    skew = sum((v-m)**3 for v in x)/n/s**3
    chi = (n-1)*s*s/sigma**2
    from_skew = abs(skew) > 1.96*math.sqrt(6/n)
    from_var = chi > 1.0*(n-1) + 1.645*math.sqrt(2*(n-1))
    return from_skew or from_var
R = 4000
for b in (0.0, 1.0, 5.0, 50.0):
    for n in (20, 200, 2000):
        r = sum(trial(n, b) for _ in range(R))/R
        print(f'b={b} n={n} internal_detect_rate={r:.3f}')
