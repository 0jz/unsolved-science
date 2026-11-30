"""Exact crossing witnesses on a succinctly represented connected simple bipartite graph."""
from fractions import Fraction as F
from math import prod


def ratio(b,z):
    h = (z**b+z**(-b))/2-1
    return 2*(b+h)/(2*b+h)


def score(scales, powers, z):
    return prod(ratio(b,z)**e for b,e in zip(scales,powers))


if __name__ == "__main__":
    scales, powers = (1,4,16,64,256),(2,-2,2,-2,1)
    points = (F(26,25), F(8,7), F(8,5), F(3), F(8))
    signs = []
    for z in points:
        value = score(scales,powers,z)
        signs.append((value>1)-(value<1))
    assert signs == [1,-1,1,-1,1]
    size = prod((3*b)**abs(e) for b,e in zip(scales,powers))
    print("vertices:",size,"rational arguments:",*[str(z) for z in points],"signs:",signs)
