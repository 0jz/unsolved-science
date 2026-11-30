"""Exact finite checks for isotope reconstruction, scalar queries and radial flatness."""
from fractions import Fraction as F
from itertools import combinations, permutations


def relabel(table, rows, cols, outputs):
    n = len(rows)
    inverse = [0]*n
    for i,o in enumerate(outputs):
        inverse[o] = i
    return tuple(inverse[table[n*rows[i]+cols[j]]] for i in range(n) for j in range(n))


def cyclic(n):
    return tuple((i+j)%n for i in range(n) for j in range(n))


def dihedral(k):
    return tuple((i//k ^ j//k)*k + (i%k + (-1)**(i//k)*(j%k))%k
                 for i in range(2*k) for j in range(2*k))


def support(table, other, n):
    cells = {i for i,(x,y) in enumerate(zip(table,other)) if x!=y}
    bits = {i*n+v for i in cells for v in (table[i],other[i])}
    return cells,bits


def test_small():
    n=4
    permutations4 = list(permutations(range(n)))
    tables = set()
    for reference in (cyclic(n), tuple(i^j for i in range(n) for j in range(n))):
        for rows in permutations4:
            for cols in permutations4:
                for outputs in permutations4:
                    tables.add(relabel(reference,rows,cols,outputs))
    assert len(tables)==576
    target=cyclic(4)
    for table in tables:
        cells,bits = support(target,table,n)
        assert len(bits)==2*len(cells)
    counts={}
    target=cyclic(3)
    p3=list(permutations(range(3)))
    small = {relabel(target,r,c,s) for r in p3 for c in p3 for s in p3}
    for sample in range(1<<9):
        consistent = [table for table in small if all(target[i]==table[i] for i in range(9) if sample>>i&1)]
        assert target in consistent
        counts[sample.bit_count()]=counts.get(sample.bit_count(),0)+(len(consistent)==1)
    assert counts[0]==counts[1]==0 and counts[9]==1
    return len(tables),counts


def test_swaps():
    total=0
    for n,table in [(v,cyclic(v)) for v in (5,12,37)] + [(14,dihedral(7)),(34,dihedral(17))]:
        events=[]
        for a in range(0,n-1,2):
            perm=list(range(n)); perm[a],perm[a+1]=a+1,a
            other=relabel(table,perm,perm,perm)
            cells,bits=support(table,other,n)
            assert 0<len(cells)<=6*n and len(bits)<=12*n
            events.append(bits)
        for left,right in combinations(events,2):
            assert len(left&right)<=48
            total+=1
        for a in range(1,n):
            hits=sum(a in (i,j,table[n*i+j]) for i in range(n) for j in range(n))
            assert hits==3*n-3
    return total


def test_repair():
    n=97; perm=list(range(n)); perm[3],perm[8]=8,3
    identity=list(range(n)); base=cyclic(n)
    other=relabel(base,perm,identity,identity)
    distance=sum(a!=b for a,b in zip(base,other))
    assert 24*distance<n*n and 2*n<=14*distance
    # A noisy normalized map on a noncommutative group. Reconstruct the modal translations.
    size=128; group=dihedral(size//2); inverse=[next(j for j in range(size) if group[i*size+j]==0) for i in range(size)]
    f=list(range(size)); f[1],f[2]=2,1
    repaired=[]
    for x in range(size):
        votes=[0]*size
        for y in range(size):
            votes[group[f[group[x*size+y]]*size+inverse[f[y]]]]+=1
        repaired.append(votes.index(max(votes)))
    assert repaired==list(range(size))
    for p in (1,2,10,57):
        for h in (F(1,4),F(2),F(7,10)):
            s=1-min(F(1,2),h/(18*p))
            assert p*(1-s**3)**2+h*s**4<h


if __name__=='__main__':
    tables,census=test_small()
    pairs=test_swaps(); test_repair()
    print(f'{tables} order-four isotopes, 512 order-three observation masks, {pairs} disjoint swap pairs passed.')
    print('Unique order-three masks by size:',census)
