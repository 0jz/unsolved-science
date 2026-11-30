"""Enumerate all positive Markov triples below a maximum-coordinate bound by strict Vieta descent

Let a≤b≤c satisfy a²+b²+c²=3abc. Regarding c as a root of a monic quadratic, the other root c′=3ab−c is integral and positive since cc′=a²+b². The value at b is a²+(2−3a)b², negative whenever a≥2 or a=1,b≥2. Thus c′<b<c in those cases, giving a strictly decreasing parent. For a=b=1 the roots are 1 and 2. Consequently starting at (1,1,1), mutating each coordinate and retaining only sorted children with strictly larger maximum reaches every sorted positive triple. The height-pruned traversal indexes triples by their largest coordinate and checks for repeated maxima. The calculation to 10^80 is a bounded uniqueness check; the universal uniqueness conjecture is unaffected by its outcome.

Lean checks involution, the root product, and the strict descent implication from negativity at the middle coordinate. Python enumerates the height range.

Run with Python 3.10 or later.
"""

H=10**80
todo=[(1,1,1)];seen=set(todo);by_c={}
while todo:
    t=todo.pop();a,b,c=t
    assert a*a+b*b+c*c==3*a*b*c
    if c in by_c:assert by_c[c]==t
    by_c[c]=t
    for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
        w=tuple(sorted((x,y,3*x*y-z)))
        if c<w[-1]<=H and w not in seen:
            seen.add(w);todo.append(w)
assert {(1,1,1),(1,1,2),(1,2,5),(2,5,29),(1,5,13)}<=seen
print(len(seen),"sorted triples with largest coordinate at most 10^80, all maxima unique.")
