from fractions import Fraction
from itertools import combinations
from math import comb, lcm
from pathlib import Path
import argparse


def read(path):
    rational = [tuple(map(Fraction, s.split())) for s in Path(path).read_text().splitlines() if s.strip()]
    denominator = lcm(*(c.denominator for p in rational for c in p))
    return [tuple(int(c * denominator) for c in p) for p in rational]


def sign(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def side_masks(points):
    n = len(points)
    if len(set(points)) != n:
        raise ValueError("duplicate points")
    rows = []
    for i, j in combinations(range(n), 2):
        mask = 0
        for k in range(n):
            if k in (i, j):
                continue
            orientation = sign(points[i], points[j], points[k])
            if orientation == 0:
                raise ValueError(f"collinear points: {i + 1}, {j + 1}, {k + 1}")
            mask |= (orientation > 0) << k
        rows.append(((1 << i) | (1 << j), mask, mask.bit_count()))
    return rows


def halving(p, n):
    return min(p, n - 2 - p) == (n - 2) // 2


def counts(rows, n, deleted=0):
    size = n - deleted.bit_count()
    relevant = [(left - (mask & deleted).bit_count()) for ends, mask, left in rows if ends & deleted == 0]
    crossings = 3 * comb(size, 4) - sum(k * (size - 2 - k) for k in relevant)
    return sum(halving(k, size) for k in relevant), crossings


def best_deletion(rows, n, removed):
    scores = []
    remaining = n - removed
    low = (remaining - 2) // 2
    high = remaining - 2 - low
    filtered = [row for row in rows if low <= row[2] <= high + removed]
    for group in combinations(range(n), removed):
        deleted = sum(1 << i for i in group)
        h = sum(low <= left - (mask & deleted).bit_count() <= high
                for ends, mask, left in filtered if ends & deleted == 0)
        scores.append((h, group))
    return max(scores)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("paths", nargs="+")
    parser.add_argument("--delete", type=int, default=0)
    args = parser.parse_args()
    for path in args.paths:
        points = read(path)
        n = len(points)
        rows = side_masks(points)
        print(path, n, counts(rows, n), flush=True)
        for d in range(1, args.delete + 1):
            h, drop = best_deletion(rows, n, d)
            print(f"  {n - d}: H={h}, drop={[i + 1 for i in drop]}", flush=True)
            out = Path(path).with_stem(Path(path).stem + f"_d{d}")
            out.write_text("\n".join(" ".join(map(str, p)) for i, p in enumerate(points) if i not in drop) + "\n")
