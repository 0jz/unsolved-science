import pickle, sympy as S, itertools
Qs=[972*Q for Q in pickle.load(open('Qs.pkl','rb'))]
X=S.symbols('a b c d e f g h i')
reps=[(0,0),(0,1),(0,4)]
P=list(itertools.permutations(range(3)));G=[]
for p in P:
  for q in P:
    G.append([3*p[v//3]+q[v%3] for v in range(9)]); G.append([3*q[v%3]+p[v//3] for v in range(9)])
names=['q00','q01','q04']
sq=[]
for Q in Qs:
    assert all(z.is_Integer for z in Q) and all(sum(Q.row(r))==0 for r in range(9))
    B=Q.copy(); terms=[]
    for k in range(8):
        d=B[k,k]; assert d>0
        row=B.row(k)/d; terms.append((d,[row[j] for j in range(9)]))
        B=B-d*row.T*row
    assert B==S.zeros(9,9); sq.append(terms)
# exact check
def form(Q,y): return sum(Q[u,v]*y[u]*y[v] for u in range(9) for v in range(9))
pairs={}
for k,I in enumerate(reps):
    for g in G:
        t=tuple(sorted(g[j] for j in I)); pairs.setdefault(t,(k,g))
assert len(pairs)==45
a,b,c,d,e,f,g,h,i=X
phi=(a+b+c)*(d+e+f)*(g+h+i)+(a+d+g)*(b+e+h)*(c+f+i)-(a*e*i+a*f*h+b*d*i+b*f*g+c*d*h+c*e*g)
tot=sum(X)
rhs=sum(X[t[0]]*X[t[1]]*form(Qs[k],[X[g_[u]] for u in range(9)]) for t,(k,g_) in pairs.items())
assert S.expand(972*tot*(S.Rational(16,243)*tot**3-phi)-rhs)==0; print('exact identity verified')
L=lambda e:str(S.expand(e)).replace('**','^')
def rat(z): return f'({z.p}/{z.q})' if z.q!=1 else f'({z.p})'
def lin(co):
    return ' + '.join(f'{rat(z)}*{x}' for z,x in zip(co,X) if z!=0)
o='''import Mathlib

/-!
# Dittert's conjecture for n = 3 (inequality)

With `s` the sum of the nine entries and `φ = ∏ rows + ∏ columns - per`, the exact identity
`972 * s * (16/243 * s^3 - φ) = ∑_{i ≤ j} xᵢ xⱼ qᵢⱼ(x)` holds, where the `qᵢⱼ` are positive
semidefinite quadratic forms vanishing on constant vectors; up to the symmetries of the problem
(row/column permutations and transpose) there are three of them, `q00`, `q01`, `q04`.
-/

namespace Dittert3

'''
for nm,Q,ts in zip(names,Qs,sq):
    o+=f'/-- Quadratic form of the certificate. -/\ndef {nm} (a b c d e f g h i : ℝ) : ℝ :=\n  {L(form(Q,X))}\n\n'
    o+=f'lemma {nm}_nonneg (a b c d e f g h i : ℝ) : 0 ≤ {nm} a b c d e f g h i := by\n  have key : {nm} a b c d e f g h i =\n      '
    o+=' +\n      '.join(f'{rat(dd)} * ({lin(co)})^2' for dd,co in ts)
    o+=f' := by\n    unfold {nm}; ring\n  rw [key]; positivity\n\n'
terms=[]
for t,(k,g_) in sorted(pairs.items()):
    terms.append((X[t[0]],X[t[1]],f"{names[k]} {' '.join(str(X[g_[u]]) for u in range(9))}"))
binder='(a b c d e f g h i : ℝ)'
PHI='''(a+b+c)*(d+e+f)*(g+h+i) + (a+d+g)*(b+e+h)*(c+f+i)
      - (a*e*i + a*f*h + b*d*i + b*f*g + c*d*h + c*e*g)'''
o+=f'lemma certificate {binder} :\n    972 * (a+b+c+d+e+f+g+h+i) * (16/243 * (a+b+c+d+e+f+g+h+i)^3 - ({PHI})) =\n      '
o+=' +\n      '.join(f'{x}*{y} * {q}' for x,y,q in terms)+' := by\n  unfold q00 q01 q04; ring\n\n'
hyp='(ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)\n    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i)\n    (hs : a + b + c + d + e + f + g + h + i = 3)'
o+=f'/-- Dittert, n = 3: `∏ rows + ∏ columns - per ≤ 16/9` for nonnegative entries of total 3. -/\ntheorem dittert_three {binder} {hyp} :\n    {PHI} ≤ 16/9 := by\n  have key := certificate a b c d e f g h i\n'
for n,(x,y,q) in enumerate(terms):
    o+=f'  have h{n} := mul_nonneg (mul_nonneg h{x} h{y}) ({q.split()[0]}_nonneg {" ".join(q.split()[1:])})\n'
o+='  rw [hs] at key\n  linarith\n\nopen scoped BigOperators\n\n'
o+='''lemma permanent_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.permanent = A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 2 * A 2 1 + A 0 1 * A 1 0 * A 2 2
      + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 + A 0 2 * A 1 1 * A 2 0 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  unfold Matrix.permanent
  rw [hu]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three]
  have e1 : (Equiv.swap (0:Fin 3) 1) 0 = 1 := by decide
  have e2 : (Equiv.swap (0:Fin 3) 1) 1 = 0 := by decide
  have e3 : (Equiv.swap (0:Fin 3) 1) 2 = 2 := by decide
  have e4 : (Equiv.swap (0:Fin 3) 2) 0 = 2 := by decide
  have e5 : (Equiv.swap (0:Fin 3) 2) 1 = 1 := by decide
  have e6 : (Equiv.swap (0:Fin 3) 2) 2 = 0 := by decide
  have e7 : (Equiv.swap (1:Fin 3) 2) 0 = 0 := by decide
  have e8 : (Equiv.swap (1:Fin 3) 2) 1 = 2 := by decide
  have e9 : (Equiv.swap (1:Fin 3) 2) 2 = 1 := by decide
  simp only [Equiv.Perm.coe_mul, Function.comp, Equiv.Perm.coe_one, id, e1, e2, e3, e4, e5, e6,
    e7, e8, e9]
  ring

/-- Matrix form with Mathlib's `Matrix.permanent`. -/
theorem dittert_three_matrix (A : Matrix (Fin 3) (Fin 3) ℝ) (h0 : ∀ i j, 0 ≤ A i j)
    (hs : ∑ i, ∑ j, A i j = 3) :
    (∏ i, ∑ j, A i j) + (∏ j, ∑ i, A i j) - A.permanent ≤ 2 - 6 / 27 := by
  simp only [Fin.sum_univ_three, Fin.prod_univ_three] at hs ⊢
  rw [permanent_fin_three]
  have := dittert_three (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)
    (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _)
    (by linarith)
  linarith

end Dittert3
'''
open('Dittert3.generated.lean','w').write(o)
