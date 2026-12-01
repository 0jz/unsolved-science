"""Build the letters, verify all inverse images, and compute exact ranks."""
from fractions import Fraction
from itertools import accumulate


def rational_rank(rows):
    basis={}
    for row in rows:
        v=list(map(Fraction,row))
        for i in sorted(basis):
            if v[i]:
                scale=v[i]
                v=[x-scale*y for x,y in zip(v,basis[i])]
        pivot=next((i for i,x in enumerate(v) if x),None)
        if pivot is not None:
            scale=v[pivot]
            basis[pivot]=[x/scale for x in v]
    return len(basis)


def defect_letter(n,S,T):
    assert len(T)==len(S)+1
    old=sorted(S); new=sorted(T)
    outer=sorted(set(range(n))-T); targets=sorted(set(range(n))-S)
    f=dict(zip(new,old+[old[0]])); f.update(zip(outer,targets))
    return tuple(f[i] for i in range(n))


def verify_chain(n):
    Q=set(range(n)); b=(n+1).bit_length()-1; e=n-(2**b-1)
    sizes=[2**i for i in range(b)]+([e] if e else [])
    end=list(accumulate(sizes)); blocks=[set(range(a,c)) for a,c in zip([0]+end,end)]
    def bits(m):
        h=m>=2**b
        s=m-e if h else m
        return set().union(*(B for i,B in enumerate(blocks[:b]) if s>>i&1),blocks[-1] if h else set())
    states=[bits(m) for m in range(1,n+1)]; assert states[-1]==Q
    letters=set()
    for m,(S,T) in enumerate(zip(states,states[1:]),1):
        if e and m==2**b-1:
            f=defect_letter(n,S,T)
        else:
            v=m-e if m>=2**b else m
            r=(v^(v+1)).bit_length()-1
            L=list(range(n))
            if r:
                low=sorted(set.union(*blocks[:r])); carry=sorted(blocks[r])
                for i,j in zip(carry,low+[low[0]]): L[i]=j
                for i,j in zip(low,carry): L[i]=j
            else:
                j=next(i for i,B in enumerate(blocks) if B<=S)
                L[0]=min(blocks[j])
            f=tuple(L)
        assert {x for x in Q if f[x] in S}==T
        assert len(set(f))==n-1
        letters.add(f)
    degree=[0]*n
    for f in letters:
        double=next(x for x in Q if f.count(x)==2)
        missing=next(x for x in Q if not f.count(x))
        companion=list(range(n)); companion[double]=missing
        for y in list(f)+companion: degree[y]+=1
    assert len(set(degree))==1 and 2*len(letters)+1<=4*b+3
    # Rank is unchanged on restricting to one representative of each constant block.
    rows=[[int(min(B) in S) for B in blocks] for S in states]
    assert rational_rank(rows)==n.bit_length()
    if n>=3: assert rational_rank(rows[1:])==n.bit_length()
    return len(letters)


def test_all_dimensions(n,k,d):
    d0=(k+1).bit_length()
    weights=[2**i for i in range(d0-1)]
    weights.append(n-sum(weights))
    while len(weights)<d:
        idx=next(i for i,x in enumerate(weights) if x>1)
        weights[idx]-=1; weights.append(1)
    choices={}
    for mask in range(1,2**d-1):
        total=sum(w for i,w in enumerate(weights) if mask>>i&1)
        choices.setdefault(total,mask)
    prefixes={(1<<i)-1 for i in range(1,d)}
    selected={sum(weights[:i]):(1<<i)-1 for i in range(1,d)}
    for t,mask in choices.items():
        if len(selected)==k: break
        selected.setdefault(t,mask)
    assert len(selected)==k and prefixes<=set(selected.values())
    rows=[[(v>>i)&1 for i in range(d)] for v in selected.values()]+[[1]*d]
    assert rational_rank(rows)==d


if __name__=='__main__':
    steps=cases=0
    for n in range(2,65):
        verify_chain(n); steps+=n-1
    for n in range(2,13):
        for k in range(1,n):
            for d in range((k+1).bit_length(),k+2):
                test_all_dimensions(n,k,d); cases+=1
    print(f'{steps} unit extensions across 63 Eulerian automata and {cases} feasible dimension triples passed')
