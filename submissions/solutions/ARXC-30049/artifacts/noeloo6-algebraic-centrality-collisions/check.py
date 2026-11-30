"""Build the simple digraph and independently count its rooted closed walks."""
from argparse import ArgumentParser
from fractions import Fraction
from math import factorial, lcm


def product(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def transfer(moments):
    """S J S^-1, where J shifts e_j to e_(j+1) and the first row of S is prescribed."""
    n = len(moments)+1
    s = [[int(i==j) for j in range(n)] for i in range(n)]
    inverse = [row[:] for row in s]
    s[0][1:] = moments
    inverse[0][1:] = [-x for x in moments]
    shift = [[int(i==j+1) for j in range(n)] for i in range(n)]
    return product(product(s,shift),inverse)


def arc_graph(n,control):
    d = len(n)
    q = 1 + max(abs(v) for row in n for v in row)
    def quotient(i,j):
        return q + (1 if (i<d)==(j<d) else -1)*n[i%d][j%d]
    size = 4*d
    arcs, outgoing = [], [[] for _ in range(size)]
    for u in range(size):
        for v in range(size):
            i,j = u//2,v//2
            count = 0 if u==v else (2 if i==j else 1)*quotient(i,j)
            for copy in range(count):
                outgoing[u].append(len(arcs))
                arcs.append((u,v))
    def twin_arc(i):
        return next(a for a in outgoing[2*i] if arcs[a][1]==2*i+1)
    return [outgoing[v] for _,v in arcs], twin_arc(0), twin_arc(control)


def closed_counts(adj,root,degree):
    v = [0]*len(adj)
    v[root] = 1
    counts = [1]
    for _ in range(degree):
        new = [0]*len(adj)
        for weight,targets in zip(v,adj):
            if weight:
                for j in targets:
                    new[j] += weight
        v = new
        counts.append(v[root])
    return counts


def check_graph(adj,a,b,expected):
    assert all(i not in out and len(out)==len(set(out)) for i,out in enumerate(adj))
    deg = len(adj[0])
    inbound = [0]*len(adj)
    for out in adj:
        assert len(out) == deg
        for x in out:
            inbound[x] += 1
    assert set(inbound) == {deg}
    reached, queue = {a}, [a]
    while queue:
        for v in adj[queue.pop()]:
            if v not in reached:
                reached.add(v)
                queue.append(v)
    # Reachability from one vertex + indegree=outdegree implies strong connectivity.
    assert len(reached)==len(adj)
    ca,cb = (closed_counts(adj,i,len(expected)-1) for i in (a,b))
    assert [x-y for x,y in zip(ca,cb)] == expected
    return len(adj),deg,a,b


def prescribe(coeffs):
    """Rational polynomial, low to high, divisible by t^3. Return a compact integer witness."""
    if len(coeffs)<4 or any(coeffs[:3]) or not coeffs[-1]:
        raise ValueError("Use a nonzero polynomial divisible by t^3, with no trailing zeros.")
    raw = [Fraction(0)] + [Fraction(factorial(r))*coeffs[r]/4**(r-2)
                             for r in range(3,len(coeffs))]
    scale = lcm(*(x.denominator for x in raw))
    n = transfer([int(scale*x) for x in raw])
    for row in n:
        row.append(0)
    n.append([0]*len(n[0]))
    return scale,n


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--polynomial",help="comma-separated rational coefficients, low to high")
    args = p.parse_args()
    if args.polynomial:
        c = [Fraction(x) for x in args.polynomial.split(",")]
        scale,n = prescribe(c)
        # Compact output avoids materializing a potentially large graph.
        print("positive scale:",scale,"control index:",len(n)-1,"transfer matrix:",n)
    else:
        n = transfer([0,1,-1])
        adj,i,j = arc_graph(n,1)
        print("vertices, degree, two root indices:",check_graph(adj,i,j,[0,0,0,4,-16,0,0,0]))
        assert prescribe([0,0,0,Fraction(2,3),Fraction(-2,3)])[0] == 1
        print("closed-walk differences at lengths 0 through 7: 0, 0, 0, 4, -16, 0, 0, 0")

    if not args.polynomial:
        tournaments = [[[(i+s)%7 for s in steps] for i in range(7)]
                       for steps in ((1,2,4),(1,2,3))]
        a,b = tournaments
        joined = [row+list(range(7,14)) for row in a]
        joined += [[j+7 for j in row]+list(range(7)) for row in b]
        print("joined tournament vertices, degree and roots:",
              check_graph(joined,0,7,[0,0,0,0,-4]))
