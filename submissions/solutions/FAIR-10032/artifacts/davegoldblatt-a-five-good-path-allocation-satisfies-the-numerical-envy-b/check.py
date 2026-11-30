from itertools import combinations

u = {1: [0, 0, 1, 1, 0], 2: [3, 0, 0, 0, 0]}     # goods a,b,c,d,e in a row
A = {1: [0], 2: [1, 2, 3, 4]}                   # agent 1 gets a, agent 2 gets b..e
val = lambda i, S: sum(u[i][g] for g in S)
umax = max(max(r) for r in u.values())

def efk(i, Ai, Aj, k, outer):  # can i stop envying Aj by removing up to k goods?
    r = min(k, len(Aj))
    if outer:   # l goods off the left end, r-l off the right end (block stays connected)
        rests = [Aj[l:len(Aj) - (r - l)] for l in range(r + 1)]
    else:
        rests = [[g for g in Aj if g not in R] for R in combinations(Aj, r)]
    return any(val(i, Ai) >= val(i, S) for S in rests)

e = val(1, A[2]) - val(1, A[1])
checks = {'envy <= 2*umax (all agents)': e <= 2 * umax,
          'envy <= 2*max u_1': e <= 2 * max(u[1]),
          'EF2, any two goods': efk(1, A[1], A[2], 2, False),
          'EF2, two end goods': efk(1, A[1], A[2], 2, True)}
print('envy', e, checks)
assert e == 2 and list(checks.values()) == [True, True, True, False]
assert efk(2, A[2], A[1], 2, True)   # agent 2 envies a single good: excused

good = []
for c in range(1, 5):
    L, R = list(range(c)), list(range(c, 5))
    for X, Y in ((L, R), (R, L)):
        if efk(1, X, Y, 1, True) and efk(2, Y, X, 1, True):
            good.append((X, Y))
print('contiguous end-removal EF1 allocations (agent 1, agent 2):', good)
assert ([0, 1, 2], [3, 4]) in good
