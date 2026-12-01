def compose(outer, inner):
    # A triple (lo, hi, step) sends e_j to e_(j+step) on [lo, hi)
    # and to zero off that interval. None is an unbounded upper endpoint.
    a, b, s = outer
    c, d, t = inner
    lo = max(c, a - t)
    caps = [x for x in (d, None if b is None else b - t) if x is not None]
    hi = min(caps) if caps else None
    assert hi is None or lo < hi
    return lo, hi, s + t


def finite_trace(op):
    lo, hi, step = op
    assert hi is not None
    return hi - lo if step == 0 else 0


def main():
    right = (0, None, 1)
    left = (1, None, -1)
    lr = compose(left, right)
    rl = compose(right, left)
    assert lr == (0, None, 0)
    assert rl == (1, None, 0)
    # The verified interval identities hold on every basis index of l2.
    # Both shifts are bounded, so the identities extend to all of l2.
    # LR - RL is the rank-one projection onto e_0.
    rank_one_trace = finite_trace((0, 1, 0))
    assert rank_one_trace == 1
    print('Infinite shifts: cyclicity requires trace(LR - RL) = 0; rank-one normalization requires 1.')
    for n in (2, 8, 64, 1024, 1048576):
        p = (0, n, 0)
        ln = compose(p, compose(left, p))
        rn = compose(p, compose(right, p))
        lnrn = compose(ln, rn)
        rnln = compose(rn, ln)
        assert lnrn == (0, n - 1, 0)
        assert rnln == (1, n, 0)
        finite = finite_trace(lnrn) - finite_trace(rnln)
        compressed = finite_trace(compose(p, compose(lr, p))) - finite_trace(compose(p, compose(rl, p)))
        assert (finite, compressed) == (0, 1)
        print(f'n={n}: trace of finite-section commutator={finite}; trace of compressed infinite commutator={compressed}')


if __name__ == '__main__':
    main()
