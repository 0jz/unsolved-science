import time
from itertools import permutations

t0 = time.time()
N = 4
CELLS = 16
FULL = (1 << CELLS) - 1


def all_grids():
    perms = list(permutations(range(1, 5)))
    out = []

    def ok(rows):
        k = len(rows)
        r = rows[-1]
        for c in range(4):
            if any(rows[i][c] == r[c] for i in range(k - 1)):
                return False
        if k % 2 == 0:
            p = rows[-2]
            if {p[0], p[1], r[0], r[1]} != {1, 2, 3, 4}:
                return False
            if {p[2], p[3], r[2], r[3]} != {1, 2, 3, 4}:
                return False
        return True

    def rec(rows):
        if len(rows) == 4:
            out.append(tuple(x for r in rows for x in r))
            return
        for p in perms:
            rows.append(p)
            if ok(rows):
                rec(rows)
            rows.pop()

    rec([])
    return out


grids = all_grids()
print('Shidoku (4x4 Sudoku) solution grids:', len(grids), '(expected 288)')
assert len(grids) == 288

G = grids[0]
# A clue set S (cells of G given as clues) has a unique solution iff S is not
# contained in the agreement set of G with any other grid H, i.e. iff S hits
# every complement set C_H = cells where H differs from G.
comps = set()
for H in grids[1:]:
    A = 0
    for i in range(CELLS):
        if G[i] == H[i]:
            A |= 1 << i
    comps.add(FULL ^ A)
comps = sorted(comps, key=lambda x: bin(x).count('1'))
min_comps = []
for c in comps:
    if not any((m & c) == m for m in min_comps):
        min_comps.append(c)

uniq = [False] * (1 << CELLS)
for S in range(1 << CELLS):
    ok = True
    for c in min_comps:
        if not (S & c):
            ok = False
            break
    uniq[S] = ok

total_unique = sum(uniq)
irredundant = []
for S in range(1 << CELLS):
    if not uniq[S]:
        continue
    red = False
    m = S
    while m:
        b = m & -m
        if uniq[S ^ b]:
            red = True
            break
        m ^= b
    if not red:
        irredundant.append(S)

sizes = {}
for S in irredundant:
    k = bin(S).count('1')
    sizes[k] = sizes.get(k, 0) + 1
min_size = min(sizes)
max_size = max(sizes)

print('Fixed solution grid G =', G)
print('Uniquely-solvable clue sets for G            :', total_unique)
print('Reading A: inclusion-minimal (irredundant)    :', len(irredundant))
print('   size distribution of irredundant puzzles   :', dict(sorted(sizes.items())))
print('Reading B: minimum-cardinality puzzles        :', sizes[min_size], '(size', min_size, ')')
print('Reading A != Reading B                        :', len(irredundant) != sizes[min_size])
print('Irredundant puzzles that are NOT minimum size :', len(irredundant) - sizes[min_size])
print('Irredundant sizes span', min_size, 'to', max_size)
print('Scale: per-grid count differs from count over all 288 grids (x<=288),')
print('and from count up to Sudoku symmetry; the statement names no convention.')
print('Elapsed: %.2fs' % (time.time() - t0))
print('RESULT: the same small instance yields different "how many minimal puzzles" answers')
print('depending on an undefined meaning of "minimal" -> exact_numeric_verifier has no target.')
