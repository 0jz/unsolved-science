"""Compress each coordinate alphabet by one adjacent merge, deleting conflicts."""
from collections import defaultdict
from itertools import combinations,product
from pathlib import Path


def intersects(diff):
    return diff.count(0)>=2 or (0 in diff and min(diff)<0<max(diff))


def build(points,n):
    single=[[[] for _ in range(n-1)] for _ in range(3)]
    double=defaultdict(list)
    for u,v in combinations(range(len(points)),2):
        a,b=points[u],points[v]
        d=[x-y for x,y in zip(a,b)]
        s=[j for j in range(3) if abs(d[j])==1]
        for i in s:
            q=d.copy()
            q[i]=0
            if intersects(q):
                single[i][min(a[i],b[i])].append((u,v))
        for i,j in combinations(s,2):
            double[i,j,min(a[i],b[i]),min(a[j],b[j])].append((u,v))
    return single,double


def vertex_cover(edges,limit):
    if len(edges)==0:
        return []
    if limit==0:
        return None
    # A disjoint matching gives a lower bound on the number of deletions.
    match=0
    size=0
    for u,v in edges:
        mask=(1<<u)|(1<<v)
        if not match&mask:
            size+=1
            if size>limit:
                return None
            match|=mask
    degree=defaultdict(int)
    for u,v in edges:
        degree[u]+=1
        degree[v]+=1
    t=max(degree,key=degree.get)
    neighbor={v if u==t else u for u,v in edges if t in (u,v)}
    reduced=[p for p in edges if t not in p]
    cover=vertex_cover(reduced,limit-1)
    if cover is not None:
        return [t]+cover
    if len(neighbor)>limit:
        return None
    reduced=[(u,v) for u,v in edges if u not in neighbor and v not in neighbor]
    cover=vertex_cover(reduced,limit-len(neighbor))
    return None if cover is None else sorted(neighbor)+cover


def merge(points,n,prior):
    single,double=build(points,n)
    best=[]
    for a,b,c in product(range(n-1),repeat=3):
        budget=len(points)-prior-1
        if budget<0:
            break
        e=(single[0][a]+single[1][b]+single[2][c]
           +double.get((0,1,a,b),[])+double.get((0,2,a,c),[])+double.get((1,2,b,c),[]))
        drop=vertex_cover(e,budget)
        if drop is None:
            continue
        best=[tuple(x-(x>q) for x,q in zip(p,(a,b,c))) for i,p in enumerate(points) if i not in drop]
        assert all(not intersects([x-y for x,y in zip(p,q)]) for p,q in combinations(best,2))
        prior=len(best)
        yield best,(a,b,c),drop


if __name__ == "__main__":
    source = Path(__file__).resolve().parent
    parent = [
        tuple(map(int, line.split()))
        for line in (source / "parent_n21_f104.txt").read_text().splitlines()
    ]
    best = 94
    for points, gaps, deleted in merge(parent, 21, prior=94):
        best = len(points)
        print("Merge levels", gaps, "omitted parent indices", deleted, "packing size", best)
        if best == 95:
            witness = (source / "n20_f95.txt").read_text()
            replay = "".join(" ".join(map(str, p)) + "\n" for p in sorted(points))
            if replay != witness:
                raise ValueError("95-tripod witness does not match the replay")
    if best != 95:
        raise SystemExit(f"expected conditional optimum 95, got {best}")
    print("Largest packing obtainable from this parent by the specified merges and deletions:", best)
