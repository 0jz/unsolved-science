"""Verify the four integer witnesses using independent exact algorithms."""

from pathlib import Path
from crossings_verify import crossings
from dual_verify import count_halving
from exact import counts, side_masks


EXPECTED = {
    "n72_H223.txt": (72, 223, 381332),
    "n84_H272.txt": (84, 272, 717574),
    "n84_H271_C717251.txt": (84, 271, 717251),
    "n96_H323.txt": (96, 323, 1242478),
}


def main():
    base = Path(__file__).resolve().parent
    for name, expected in EXPECTED.items():
        points = [tuple(map(int, line.split())) for line in (base / name).read_text().splitlines()]
        n = len(points)
        direct = (n, *counts(side_masks(points), n))
        independent = (n, count_halving(points), crossings(points))
        if direct != expected or independent != expected:
            raise SystemExit(f"{name}: {direct=} {independent=} {expected=}")
        print(f"{name}: {n} points, {direct[1]} halving lines, {direct[2]} crossing pairs")


if __name__ == "__main__":
    main()
