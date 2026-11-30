"""Certified minimax shrinkage for binary interactions with random coverage."""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb


def binomial_law(m, coverage):
    if m < 0 or not 0 <= coverage <= 1:
        raise ValueError("Need nonnegative sample size and coverage in [0,1].")
    return [comb(m,n)*coverage**n*(1-coverage)**(m-n) for n in range(m+1)]


def calibrate(law, bits=48):
    """Return [t_low,t_high], [risk_low,risk_high]. Input is a count PMF."""
    if not law or any(x < 0 for x in law) or sum(law) != 1 or bits < 0:
        raise ValueError("Invalid count distribution or requested precision.")
    pos = [(n,F(w)) for n,w in enumerate(law) if n and w]
    zero = F(law[0])
    if zero >= sum(w/n for n,w in pos):
        return (F(0),F(0)), (zero/4,zero/4)

    def equation(t):
        return zero + sum(w*(t*t-n)/(n+t)**2 for n,w in pos)

    def midpoint_risk(t):
        return sum(w*n/(4*(n+t)**2) for n,w in pos)

    lo, hi = F(0), F(max(n for n,_ in pos))
    while hi-lo > F(1,2**bits):
        mid = (lo+hi)/2
        value = equation(mid)
        if value == 0:
            lo = hi = mid
        elif value < 0:
            lo = mid
        else:
            hi = mid
    return (lo,hi), (midpoint_risk(hi),midpoint_risk(lo))


def estimate(bounds, seen, positive):
    if not 0 <= positive <= seen:
        raise ValueError("Need 0 <= positive <= seen.")
    if seen == 0:
        return F(1,2),F(1,2)
    ends = [(positive+t/2)/(seen+t) for t in bounds]
    return min(ends),max(ends)


def show(pair):
    return "[" + ", ".join(str(x) for x in pair) + "]"


def self_test():
    # Independent enumeration of Bernoulli outcomes against the centered
    # risk formula; all arithmetic is rational.
    checks = 0
    for m in range(1,6):
        for coverage in (F(0),F(1,4),F(1,2),F(3,4),F(1)):
            law = binomial_law(m,coverage)
            ts, rs = calibrate(law,12)
            for p in (F(0),F(1,3),F(1,2),F(2,3),F(1)):
                for t in set(ts):
                    expanded = F(0)
                    formula = F(0)
                    for n,w in enumerate(law):
                        for x,px in enumerate(binomial_law(n,p)):
                            value = estimate((t,t),n,x)[0]
                            expanded += w*px*(value-p)**2
                        if n == 0:
                            formula += w*(p-F(1,2))**2
                        else:
                            formula += w*(F(n,4)+(t*t-n)*(p-F(1,2))**2)/(n+t)**2
                    assert expanded == formula
                    if ts[0] == ts[1]:
                        assert expanded <= rs[1]
                    checks += 1
    assert calibrate(binomial_law(1,F(3,4)))[0] == (F(1,2),F(1,2))
    assert calibrate(binomial_law(1,F(3,4)))[1] == (F(1,12),F(1,12))
    assert calibrate(binomial_law(1,F(1,4)))[1] == (F(3,16),F(3,16))
    assert calibrate([F(15,16),0,0,F(1,16)])[1] == (F(15,64),F(15,64))
    # Under the hard submodel, summing over a missing bit cancels parity.
    for size in range(1,6):
        for mask in range(2**size-1):
            for theta in (F(0),F(1,7),F(1)):
                marginal = {}
                for x in range(2**size):
                    weight = (theta if x.bit_count()%2==0 else 1-theta)/2**(size-1)
                    marginal[x&mask] = marginal.get(x&mask,0) + weight
                assert set(marginal.values()) == {F(1,2**mask.bit_count())}
    print(f"{checks} exact risk comparisons; both calibration regimes and partial-mask cancellation passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--self-test",action="store_true")
    parser.add_argument("--samples",type=int)
    parser.add_argument("--coverage",type=F)
    parser.add_argument("--seen",type=int)
    parser.add_argument("--positive",type=int)
    parser.add_argument("--bits",type=int,default=32)
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        if None in (args.samples,args.coverage,args.seen,args.positive):
            parser.error("Supply --samples, --coverage, --seen, and --positive.")
        if not 0 <= args.seen <= args.samples:
            parser.error("--seen must lie between zero and --samples.")
        ts,rs = calibrate(binomial_law(args.samples,args.coverage),args.bits)
        print("pseudo-count",show(ts))
        print("minimax squared risk",show(rs))
        print("estimated even-parity probability",show(estimate(ts,args.seen,args.positive)))
