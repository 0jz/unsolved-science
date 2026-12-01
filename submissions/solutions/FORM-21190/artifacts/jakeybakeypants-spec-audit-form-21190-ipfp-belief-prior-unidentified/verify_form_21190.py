from fractions import Fraction as F

# Frame: 2x2 product space, cell c = 2*x + y. Focal elements are non-empty subsets (bitmask 1..15).
# Marginal targets are bbas on X={0,1} and Y={0,1}; masks 1={0}, 2={1}, 3={0,1}.
TX = {1: F(3, 10), 2: F(2, 10), 3: F(5, 10)}
TY = {1: F(1, 10), 2: F(4, 10), 3: F(5, 10)}
SUBSETS = list(range(1, 16))


def proj(B, axis):
    out = 0
    for c in range(4):
        if B >> c & 1:
            v = (c >> 1) if axis == 0 else (c & 1)
            out |= 1 << v
    return out


def marginal(m, axis):
    d = {1: 0, 2: 0, 3: 0}
    for B, w in m.items():
        d[proj(B, axis)] += w
    return d


def step(m, axis, target):
    cur = marginal(m, axis)
    new = {}
    for B, w in m.items():
        p = proj(B, axis)
        if cur[p] > 0:
            new[B] = w * target[p] / cur[p]
        else:
            new[B] = w
    return new


def residual(m):
    mx, my = marginal(m, 0), marginal(m, 1)
    return sum(abs(mx[k] - TX[k]) for k in TX) + sum(abs(my[k] - TY[k]) for k in TY)


def ipfp(m0, iters):
    m = dict(m0)
    for _ in range(iters):
        m = step(m, 0, TX)
        m = step(m, 1, TY)
    return m


def popcount(B):
    return bin(B).count('1')


# ---- Prior A: uniform bba on all 15 focal sets
pA = {B: F(1, 15) for B in SUBSETS}
# ---- Prior B: mass proportional to 1/|B| (also a valid full-support bba)
z = sum(F(1, popcount(B)) for B in SUBSETS)
pB = {B: F(1, popcount(B)) / z for B in SUBSETS}

print('=== 1. Same marginals, same IPFP, different prior -> different limit ===')
fA = {B: float(w) for B, w in ipfp(pA, 1).items()}
fB = {B: float(w) for B, w in ipfp(pB, 1).items()}


def fstep(m, axis, target):
    cur = {1: 0.0, 2: 0.0, 3: 0.0}
    for B, w in m.items():
        cur[proj(B, axis)] += w
    return {B: (w * float(target[proj(B, axis)]) / cur[proj(B, axis)] if cur[proj(B, axis)] > 0 else w) for B, w in m.items()}


def fres(m):
    r = 0.0
    for axis, T in ((0, TX), (1, TY)):
        cur = {1: 0.0, 2: 0.0, 3: 0.0}
        for B, w in m.items():
            cur[proj(B, axis)] += w
        r += sum(abs(cur[k] - float(T[k])) for k in T)
    return r


def frun(m0, n):
    m = {B: float(w) for B, w in m0.items()}
    for _ in range(n):
        m = fstep(m, 0, TX)
        m = fstep(m, 1, TY)
    return m


LA = frun(pA, 400)
LB = frun(pB, 400)
print('residual A = %.3e, residual B = %.3e' % (fres(LA), fres(LB)))
cell00 = 1  # singleton {cell 0} = joint event (x=0,y=0)
print('m({(0,0)}) prior A limit = %.6f' % LA[cell00])
print('m({(0,0)}) prior B limit = %.6f' % LB[cell00])
l1 = sum(abs(LA[B] - LB[B]) for B in SUBSETS)
print('L1 distance between the two limits = %.6f' % l1)
assert fres(LA) < 1e-9 and fres(LB) < 1e-9 and l1 > 0.05
print('=> both satisfy the marginal constraints to <1e-9 yet differ: result not identified by the stated data')

print()
print('=== 2. Vacuous prior: IPFP never reaches the marginals (support problem) ===')
pV = {B: (F(1) if B == 15 else F(0)) for B in SUBSETS}
LV = frun(pV, 400)
print('residual after 400 sweeps from vacuous prior = %.4f (feasible set is non-empty)' % fres(LV))
assert fres(LV) > 0.3

print()
print('=== 3. Exact arithmetic: no finite exact fixed point, zero-approximation criterion unsatisfiable ===')
m = dict(pA)
for k in range(1, 7):
    m = step(m, 0, TX)
    m = step(m, 1, TY)
    r = residual(m)  # exact Fraction
    print('sweep %d: exact X-marginal residual is nonzero: %s ; ~%.3e' % (k, r != 0, float(r)))
assert residual(m) != 0
print('=> any accepted output needs an unstated tolerance; zero approximation cannot be met by an IPFP iterate, and a tolerance of 1e-3 vs 1e-9 flips accept/reject.')

print()
print('=== 4. Trivial pass: consistent starting bba needs zero iterations ===')
m_triv = dict(pA)
# choose targets equal to prior marginals
mx, my = marginal(m_triv, 0), marginal(m_triv, 1)
TX.update(mx)
TY.update(my)
print('residual at iteration 0 = %s -> exact check passes with no work/no belief-function content' % residual(m_triv))
assert residual(m_triv) == 0
