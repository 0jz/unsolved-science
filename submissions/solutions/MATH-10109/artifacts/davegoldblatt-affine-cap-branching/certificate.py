"""Compute the maximum cap in F₃³ by affine normalization and forced third-point deletion

Three distinct points make an affine line precisely when their vector sum is zero. A spanning cap can be transformed by an affine automorphism to contain the origin and the three coordinate vectors, by choosing an affine basis in it. The remaining search includes or skips each candidate point. On including v, for every existing u it must delete −u−v. No other new collinearity exists. For lower affine dimension we apply the same search separately in dimensions one and two. The program returns the classical optima 2,4,9 and checks its witnesses by a separate triple test. The branch normalizations and bounds apply only to these finite dimensions.

Run with Python 3.10 or later.
"""

from itertools import product,combinations
for dim in (1,2,3):
    pts=list(product(range(3),repeat=dim))
    index={p:i for i,p in enumerate(pts)}
    third=[[index[tuple((-a-b)%3 for a,b in zip(p,q))] for q in pts] for p in pts]
    chosen=[0]+[index[tuple(int(i==j) for j in range(dim))] for i in range(dim)]
    banned=set(chosen)|{third[i][j] for i,j in combinations(chosen,2)}
    best=chosen
    def search(S,T):
        global best
        if len(S)>len(best):best=S
        while len(S)+len(T)>len(best):
            v=min(T);T=T-{v}
            search(S+[v],T-{third[v][u] for u in S})
    search(chosen,set(range(len(pts)))-banned)
    assert len(best)=={1:2,2:4,3:9}[dim]
    assert all(third[a][b]!=c for a,b,c in combinations(best,3))
    print(dim,len(best),[pts[i] for i in best])
