"""Count halving pairs by sweeping the intersections in the dual line arrangement."""
import argparse
from fractions import Fraction
from itertools import combinations, groupby
from pathlib import Path

def count_halving(points):
    n = len(points)
    if len(set(points)) < n:
        raise ValueError("duplicate points")
    shear = 0
    while len({x + shear*y for x, y in points}) != n:
        shear += 1
    points = [(x + shear*y, y) for x, y in points]
    # Dual lines f_i(t)=y_i-t*x_i are ordered by increasing x at t=-infinity.
    order = sorted(range(n), key=lambda i: points[i][0])
    start = list(order)
    pos = {i: slot for slot, i in enumerate(order)}
    events = sorted((Fraction(points[j][1]-points[i][1], points[j][0]-points[i][0]), i, j)
                    for i,j in combinations(range(n), 2))
    h = 0
    for _, group in groupby(events, key=lambda event: event[0]):
        touched = set()
        for _, i, j in group:
            if i in touched or j in touched:
                raise ValueError("collinear triple")
            touched.update((i,j))
            a,b = pos[i],pos[j]
            if abs(a-b) != 1:
                raise ValueError("nonadjacent crossing")
            below = min(a,b)
            above = n-2-below
            h += abs(below-above) <= 1
            order[a],order[b] = order[b],order[a]
            pos[i],pos[j] = b,a
    assert order == start[::-1]
    return h

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files', nargs='+', type=Path)
    for f in parser.parse_args().files:
        points = [tuple(map(int,line.split())) for line in f.read_text().splitlines() if line.strip()]
        print(f.name, len(points), count_halving(points))
