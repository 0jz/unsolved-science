import os
# Own derivation n=2 SAIRS-FA (4 variables e,i,s,r), delta>0. Field arithmetic, fixed point solved by linear algebra.
import json
import pickle
import sys
import time
from sympy import QQ
from sympy.polys.fields import field as ffield
which = sys.argv[1]  # 'low' (a1..a4,H2) or 'full' (also H3)
t0 = time.time()
K, L, g, h, ei, er, c, d, x, y, p = ffield("L,g,h,ei,er,c,d,x,y,p", QQ)
v0 = L+g+h; v1 = L+ei+er; v2 = L+c+d; sd = (L+g)/v0
T = (1+p)*v0*v1*v2/(L+g)
be = x*T/((x+y)*v2); bi = y*T/((x+y)*ei)
S = v1*v2/(be*v2+bi*ei)          # from e'=0 with i=ei e/v2
# unknown E, R: s' and r' equations, with I=ei E/v2
# s': L - S(be+bi ei/v2)E -(L+h)S + g R = 0 ;  r': (er+c ei/v2)E + h S -(g+L)R = 0
a11 = -S*(be+bi*ei/v2); a12 = g; b1 = -L+(L+h)*S
a21 = er+c*ei/v2; a22 = -(g+L); b2 = -h*S
det = a11*a22-a12*a21
E = (b1*a22-a12*b2)/det; R = (a11*b2-b1*a21)/det
I = ei*E/v2
assert S == sd/(1+p)
assert (be*S-v1)*E+bi*S*I == 0 and ei*E-v2*I == 0
assert L-S*(be*E+bi*I)-(L+h)*S+g*R == 0 and er*E+c*I+h*S-(g+L)*R == 0
print('fixed point ok, positive-check E,I,R,S coefficient signs:', time.time()-t0, flush=True)
J = [[be*S-v1, bi*S, be*E+bi*I, 0], [ei, -v2, 0, 0],
     [-be*S, -bi*S, -(L+h)-be*E-bi*I, g], [er, c, h, -(L+g)]]
from itertools import combinations
def det_(M):
    n = len(M)
    if n == 1: return M[0][0]
    tot = 0
    for j in range(n):
        if M[0][j] == 0: continue
        sub = [[M[i][k] for k in range(n) if k != j] for i in range(1, n)]
        tot += (-1)**j*M[0][j]*det_(sub)
    return tot
def pm(k):
    tot = 0
    for idx in combinations(range(4), k):
        tot += det_([[J[i][j] for j in idx] for i in idx])
    return tot
a1 = -pm(1); a2 = pm(2); a3 = -pm(3); a4 = det_(J)
print('coeffs', time.time()-t0, flush=True)
H2 = a1*a2-a3
Q = {'a1': a1, 'a2': a2, 'a3': a3, 'a4': a4, 'H2': H2}
if which == 'full':
    Q['H3'] = a3*H2-a1**2*a4
print('H', time.time()-t0, flush=True)
HERE = os.path.dirname(os.path.abspath(__file__))
cert = json.load(open(os.path.join(HERE, 'cert_n2.json')))
for _v in cert['poly'].values():  # reassemble numerators published in parts
    for _part in _v.pop('num_parts', []):
        _v['num'].extend(json.load(open(os.path.join(HERE, _part))))
print(cert['vars'])
res = {}
for nm, e in Q.items():
    nt = [(list(m), int(cf)) for m, cf in e.numer.terms()]
    dt = [(list(m), int(cf)) for m, cf in e.denom.terms()]
    neg = sum(1 for m, cf in nt if cf < 0); negd = sum(1 for m, cf in dt if cf < 0)
    cn = {tuple(m): cf for m, cf in cert['poly'][nm]['num']}; cdn = {tuple(m): cf for m, cf in cert['poly'][nm]['den']}
    mn = {tuple(m): cf for m, cf in nt}; md = {tuple(m): cf for m, cf in dt}
    print(nm, 'mine num terms', len(nt), 'neg', neg, 'den terms', len(dt), 'neg', negd, '| equal to cert num:', mn == cn, 'den:', md == cdn, time.time()-t0, flush=True)
    res[nm] = (nt, dt)
pickle.dump(res, open(os.path.join(HERE, 'mine_n2_%s.pkl' % which), 'wb'))
