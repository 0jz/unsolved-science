#!/usr/bin/env python3
"""ARXP-30061 audit: exact Cayley-table completion oracle. For order n, list ALL labelled group tables with
identity 0 (relabelings of every group of that order), then for k randomly revealed entries (seed fixed) count
how many completions exist; report fraction with a UNIQUE group completion. Exact, no approximation."""
import itertools, random, json
def cyc(n): return [[(i+j)%n for j in range(n)] for i in range(n)]
def s3():
    perms=list(itertools.permutations(range(3)))
    idx={p:i for i,p in enumerate(perms)}
    comp=lambda p,q: tuple(p[q[i]] for i in range(3))
    t=[[idx[comp(p,q)] for q in perms] for p in perms]
    # relabel so identity is 0
    e=idx[(0,1,2)]; m=list(range(6)); m[0],m[e]=m[e],m[0]
    return [[m[t[m[i]][m[j]]] for j in range(6)] for i in range(6)]
def labelled(base,n):
    out=set()
    for p in itertools.permutations(range(1,n)):
        m=(0,)+p; inv={v:i for i,v in enumerate(m)}
        out.add(tuple(tuple(m[base[inv[i]][inv[j]]] for j in range(n)) for i in range(n)))
    return out
def tables(n):
    bases={4:[cyc(4),[[i^j for j in range(4)] for i in range(4)]],5:[cyc(5)],6:[cyc(6),s3()]}[n]
    s=set()
    for b in bases: s|=labelled(b,n)
    return list(s)
random.seed(30061); res={}
for n in (4,5,6):
    T=tables(n); cells=[(i,j) for i in range(n) for j in range(n)]
    row={'n':n,'num_labelled_group_tables':len(T)}
    for k in (n, 2*n, 3*n):
        uniq=0; trials=300
        for _ in range(trials):
            T0=random.choice(T); rev=random.sample(cells,k)
            c=sum(all(t[i][j]==T0[i][j] for i,j in rev) for t in T)
            uniq+= (c==1)
        row['k_%d_unique_completion_frac'%k]=round(uniq/trials,3)
    res[n]=row
print(json.dumps(res,indent=1))
