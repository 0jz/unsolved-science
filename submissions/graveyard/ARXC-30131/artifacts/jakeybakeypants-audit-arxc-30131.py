# ARXC-30131: inclusion depth of pattern languages, brute force on variable-only patterns.
# Assumption: for nonerasing pattern languages L(p) <= L(q) iff p = h(q) for a nonerasing
# substitution h (Angluin 1980 criterion, used as the inclusion test).
import itertools, functools

def canon(w):
    m = {}
    return tuple(m.setdefault(c, len(m)) for c in w)

def gens(p):
    """All canonical q with p = h(q): cut p into k consecutive blocks, one variable per
    distinct block content."""
    n = len(p)
    out = set()
    for k in range(1, n + 1):
        for cuts in itertools.combinations(range(1, n), k - 1):
            b = (0,) + cuts + (n,)
            blocks = [p[b[i]:b[i + 1]] for i in range(k)]
            ids = {}
            q = tuple(ids.setdefault(bl, len(ids)) for bl in blocks)
            out.add(canon(q))
    return out

@functools.lru_cache(None)
def D(p):
    # longest strict chain up to the universal pattern x (depth 0)
    if p == (0,):
        return 0
    return 1 + max(D(q) for q in gens(p) if q != p)

for n in range(1, 9):
    P = {canon(w) for w in itertools.product(range(n), repeat=n)}
    print(f"len {n}: patterns={len(P)} max_depth={max(D(p) for p in P)} "
          f"depth(x^n)={D(tuple([0] * n))} depth(all-distinct)={D(tuple(range(n)))}")
