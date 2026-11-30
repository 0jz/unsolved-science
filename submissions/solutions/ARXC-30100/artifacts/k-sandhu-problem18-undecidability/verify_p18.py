from functools import cache
from itertools import product

D, Z, END, AL, BE, A, B = "d", "z", "$", "alpha", "beta", "A", "B"
TAPE = ("0", "1", "_")

def bar(a): return "bar:" + a
def q(a): return "q:" + a

def unique(rs):
    return list(dict.fromkeys((tuple(l), tuple(r)) for l, r in rs))

def zeros(alphabet):
    return unique([((a, Z), (Z,)) for a in alphabet]
                  + [((Z, a), (Z,)) for a in alphabet])

def steps(w, rs):
    for i in range(len(w)):
        for l, r in rs:
            if w[i:i + len(l)] == l:
                yield w[:i] + r + w[i + len(l):]

def normal(w, rs):
    w = tuple(w)
    for _ in range(len(w) + 1):
        v = next(steps(w, rs), None)
        if v is None:
            return w
        assert len(v) < len(w)
        w = v
    raise AssertionError("strict length bound violated")

def critical_pairs(rs):
    for i, (l, r) in enumerate(rs):
        for j, (k, s) in enumerate(rs):
            for off in range(len(l)):
                if i == j and off == 0:
                    continue
                end = min(len(l), off + len(k))
                if l[off:end] == k[:end - off]:
                    w = l + k[max(0, len(l) - off):]
                    yield (r + w[len(l):],
                           w[:off] + s + w[off + len(k):])

def check_cp(rs):
    count = 0
    for u, v in critical_pairs(rs):
        assert normal(u, rs) == normal(v, rs), (u, v)
        count += 1
    return count

# delta[(state, scanned)] = (operation, next_state, written_or_None).
# W writes without moving; L and R move without writing.
def compile_machine(delta, halt="h", tape=TAPE, blank="_"):
    nz = []

    def add(l, r):
        nz.append((tuple(l), tuple(r)))

    for (st, s), (op, target, t) in delta.items():
        p, st = q(target), q(st)
        if op == "W":
            add((st, s, D, D), (p, t))
            if s == blank:
                add((st, BE, D, D), (p, t, BE))
        elif op == "R":
            add((st, s, D, D), (bar(s), p))
            if s == blank:
                add((st, BE, D, D), (bar(blank), p, BE))
        elif op == "L":
            for a in tape:
                add((bar(a), st, s, D, D), (p, a, s))
                if s == blank:
                    add((bar(a), st, BE, D, D), (p, a, BE))
            add((AL, st, s, D, D), (AL, p, blank, s))
            if s == blank:
                add((AL, st, BE, D, D), (AL, p, blank, BE))
        else:
            raise ValueError(op)

    for a in tape:
        for c in tape + (BE,):
            add((a, c, D, D), (a, D, c))
            add((a, D, c, D, D), (a, D, D, c))

    add((BE, END), (Z,))
    add((BE, D, END), (Z,))

    states = sorted({halt} | {st for st, _ in delta}
                    | {target for _, target, _ in delta.values()})
    for st in states:
        if st != halt:
            assert all((st, s) in delta for s in tape)

    alphabet = tape + tuple(map(bar, tape)) + tuple(map(q, states))
    alphabet += (AL, BE, D, Z, END)
    nz = unique(nz)
    rs = unique(nz + zeros(alphabet))
    assert all(len(l) > len(r) for l, r in rs)
    return nz, rs

def initial(start, word, n):
    return (AL, q(start)) + tuple(word) + (BE,) + (D,) * n + (END,)

def uniform(op):
    return {("s", s): (op, "s", s if op == "W" else None)
            for s in TAPE}

def chain(ops):
    return {
        (str(i), s):
        (op, "h" if i + 1 == len(ops) else str(i + 1), t)
        for i, (op, t) in enumerate(ops) for s in TAPE
    }

def canonical(w):
    out, i = [], 0
    while i < len(w):
        if w[i] not in (D, B):
            out.append(w[i])
            i += 1
        else:
            j = i
            while j < len(w) and w[j] in (D, B):
                j += 1
            block = w[i:j]
            out.extend((D,) * block.count(D) + (B,) * block.count(B))
            i = j
    return tuple(out)

@cache
def all_shuffles(d, b):
    if d == b == 0:
        return ((),)
    left = tuple((D,) + w for w in all_shuffles(d - 1, b)) if d else ()
    right = tuple((B,) + w for w in all_shuffles(d, b - 1)) if b else ()
    return left + right

def representatives(w):
    ans, i = [()], 0
    while i < len(w):
        if w[i] not in (D, B):
            ans = [v + (w[i],) for v in ans]
            i += 1
        else:
            j = i
            while j < len(w) and w[j] in (D, B):
                j += 1
            block = w[i:j]
            options = all_shuffles(block.count(D), block.count(B))
            ans = [v + s for v in ans for s in options]
            i = j
    return ans

def quotient_normal_forms(rs):
    @cache
    def run(w):
        successors = {
            canonical(v)
            for u in representatives(w)
            for v in steps(u, rs)
        }
        if not successors:
            return frozenset((w,))
        return frozenset(v for u in successors for v in run(u))
    return lambda w: run(canonical(tuple(w)))

def main():
    cases = [
        ("write forever", uniform("W"), "s", ("0",), False),
        ("right forever", uniform("R"), "s", ("0", "1"), False),
        ("left forever", uniform("L"), "s", (), False),
        ("ordinary/boundary",
         chain((("R", None), ("W", "1"), ("L", None), ("L", None))),
         "0", ("0", "1"), True),
        ("blank/beta",
         chain((("W", "1"), ("R", None), ("R", None), ("L", None))),
         "0", (), True),
        ("empty left", chain((("L", None),)), "0", (), True),
    ]
    for name, delta, start, word, accepts in cases:
        nz, rs = compile_machine(delta)
        assert not list(critical_pairs(nz))
        cp = check_cp(rs)
        witness = [
            n for n in range(161)
            if normal(initial(start, word, n), rs) != (Z,)
        ]
        assert bool(witness) == accepts
        print(name, "rules", len(rs), "CP", cp,
              "first witness", next(iter(witness), None))

    bad_t = unique([
        (("p", D), ("p",)),
        (("p", END), (Z,)),
        ((END, "c"), ("c",)),
        (("p", "c"), (Z,))
    ] + zeros(("p", D, END, "c", Z)))
    check_cp(bad_t)
    bad_r = unique(bad_t + zeros((A, B)) + [
        ((A, B), ("p",)), ((B, END), (Z,))
    ])
    bad_nf = quotient_normal_forms(bad_r)
    assert bad_nf((B, END, "c")) == frozenset(((Z,), (B, "c")))
    print("counterexample:", sorted(bad_nf((B, END, "c"))))

    tiny_t = unique([
        (("p", D), ("p",)), (("p", END), (Z,))
    ] + zeros(("p", D, END, Z)))
    tiny_r = unique(tiny_t + zeros((A, B)) + [
        ((A, B), ("p",)), ((B, END), (Z,))
    ])
    check_cp(tiny_t)
    check_cp(tiny_r)
    run = quotient_normal_forms(tiny_r)
    count = 0
    for length in range(7):
        for w in product(("p", D, END, Z, A, B), repeat=length):
            assert len(run(w)) == 1, w
            count += 1
    print("bounded all-word audit:", count, "words through length 6")

if __name__ == "__main__":
    main()
