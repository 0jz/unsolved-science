# An infinitesimal flex that stops at first order

For Karpenkov’s equilibrium conditions, place vertices 0,1,2 at (0,0),(1,0),(2,0). On edges 01,12,02, the stress (−2,−2,1) balances at all three vertices. A transverse velocity of the middle vertex satisfies the linearized bar constraints. A finite transverse shift changes its squared distances to both endpoints by the square of that shift. More generally the fixed lengths 1,1,2 saturate the triangle inequality, so every exact placement remains collinear up to rigid motion.

A square with just its perimeter bars has an actual rhombus family with four equal side lengths and changing diagonals. The two examples distinguish a genuine finite degree of freedom from a first-order motion at a degenerate framework.

## Reproduce

Run with Python 3.

```python
from fractions import Fraction as F

def null_basis(M):
  M = [r[:] for r in M]
  rows, cols = len(M), len(M[0])
  piv, rk = [], 0
  for c in range(cols):
    p = next((r for r in range(rk, rows) if M[r][c] != 0), None)
    if p is None:
      continue
    M[rk], M[p] = M[p], M[rk]
    d = M[rk][c]
    M[rk] = [a / d for a in M[rk]]
    for r in range(rows):
      if r != rk and M[r][c] != 0:
        f = M[r][c]
        M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
    piv.append(c)
    rk += 1
    if rk == rows:
      break
  basis = []
  for fc in [c for c in range(cols) if c not in piv]:
    v = [F(0)] * cols
    v[fc] = F(1)
    for r, pc in enumerate(piv):
      v[pc] = -M[r][fc]
    basis.append(v)
  return rk, basis

def rigidity(P, E):
  R = []
  for i, j in E:
    row = [F(0)] * (2 * len(P))
    for k in (0, 1):
      row[2 * i + k] = P[i][k] - P[j][k]
      row[2 * j + k] = P[j][k] - P[i][k]
    R.append(row)
  return R

def report(name, pts, E):
  P = [(F(x), F(y)) for x, y in pts]
  R = rigidity(P, E)
  rk, motions = null_basis(R)
  stresses = null_basis([list(c) for c in zip(*R)])[1]
  print(name)
  print('  rigidity matrix rank =', rk)
  print('  dim of self-stress fiber W(G,P) =', len(stresses))
  print('  nontrivial infinitesimal motions =', len(motions) - 3)
  for w in stresses:
    ok = True
    for i in range(len(P)):
      for k in (0, 1):
        tot = F(0)
        for (a, b), wab in zip(E, w):
          if i == a:
            tot += wab * (P[b][k] - P[a][k])
          elif i == b:
            tot += wab * (P[a][k] - P[b][k])
        ok = ok and tot == 0
    print('  self-stress on edges', E, '=', [str(x) for x in w])
    print('  vertex equilibrium (Definition 1.1) holds exactly:', ok)
    print('  sign pattern:', ''.join('+' if x > 0 else '-' if x < 0 else '0' for x in w))
  return P, R

TRI = [(0, 1), (1, 2), (0, 2)]
report('A. triangle, generic placement', [(0, 0), (1, 0), (2, 1)], TRI)
P, R = report('B. triangle, collinear, vertex 1 in the middle', [(0, 0), (1, 0), (2, 0)], TRI)
u = [F(0), F(0), F(0), F(1), F(0), F(0)]
print('  first-order length change under u (vertex 1 moves in y):', [str(sum(a * b for a, b in zip(row, u))) for row in R])
triv = [[F(1), F(0)] * 3, [F(0), F(1)] * 3, [c for x, y in P for c in (-y, x)]]
print('  rank of [translations, rotation, u] =', null_basis(triv + [u])[0], '(4 means u is not a rigid motion)')
for t in (F(1, 10), F(1, 100)):
  print('  finite displacement t =', t, ': squared length change of bars 01 and 12 =', (F(1) + t * t) - 1)
print('  bar lengths 1 + 1 - 2 =', 1 + 1 - 2, '(triangle inequality tight: no finite mechanism)')
report('B2. triangle, collinear, vertex 2 in the middle', [(0, 0), (2, 0), (1, 0)], TRI)
SQ = [(0, 1), (1, 2), (2, 3), (3, 0)]
report('C. four-bar square, no diagonals', [(0, 0), (1, 0), (1, 1), (0, 1)], SQ)
for c, s in ((F(0), F(1)), (F(3, 5), F(4, 5)), (F(5, 13), F(12, 13))):
  Q = [(F(0), F(0)), (F(1), F(0)), (1 + c, s), (c, s)]
  bars = [str((Q[i][0] - Q[j][0]) ** 2 + (Q[i][1] - Q[j][1]) ** 2) for i, j in SQ]
  diag = (Q[0][0] - Q[2][0]) ** 2 + (Q[0][1] - Q[2][1]) ** 2
  print('  finite mechanism point cos, sin =', c, s, ': squared bar lengths', bars, 'squared diagonal 02 =', diag)
```

Output:

```text
A. triangle, generic placement
  rigidity matrix rank = 3
  dim of self-stress fiber W(G,P) = 0
  nontrivial infinitesimal motions = 0
B. triangle, collinear, vertex 1 in the middle
  rigidity matrix rank = 2
  dim of self-stress fiber W(G,P) = 1
  nontrivial infinitesimal motions = 1
  self-stress on edges [(0, 1), (1, 2), (0, 2)] = ['-2', '-2', '1']
  vertex equilibrium (Definition 1.1) holds exactly: True
  sign pattern: --+
  first-order length change under u (vertex 1 moves in y): ['0', '0', '0']
  rank of [translations, rotation, u] = 4 (4 means u is not a rigid motion)
  finite displacement t = 1/10 : squared length change of bars 01 and 12 = 1/100
  finite displacement t = 1/100 : squared length change of bars 01 and 12 = 1/10000
  bar lengths 1 + 1 - 2 = 0 (triangle inequality tight: no finite mechanism)
B2. triangle, collinear, vertex 2 in the middle
  rigidity matrix rank = 2
  dim of self-stress fiber W(G,P) = 1
  nontrivial infinitesimal motions = 1
  self-stress on edges [(0, 1), (1, 2), (0, 2)] = ['-1/2', '1', '1']
  vertex equilibrium (Definition 1.1) holds exactly: True
  sign pattern: -++
C. four-bar square, no diagonals
  rigidity matrix rank = 4
  dim of self-stress fiber W(G,P) = 0
  nontrivial infinitesimal motions = 1
  finite mechanism point cos, sin = 0 1 : squared bar lengths ['1', '1', '1', '1'] squared diagonal 02 = 2
  finite mechanism point cos, sin = 3/5 4/5 : squared bar lengths ['1', '1', '1', '1'] squared diagonal 02 = 16/5
  finite mechanism point cos, sin = 5/13 12/13 : squared bar lengths ['1', '1', '1', '1'] squared diagonal 02 = 36/13
```

[Open Problems on Configuration Spaces of Tensegrities](https://doi.org/10.1007/s40598-018-0080-7) · [Full paper](https://link.springer.com/content/pdf/10.1007%2Fs40598-018-0080-7.pdf)
