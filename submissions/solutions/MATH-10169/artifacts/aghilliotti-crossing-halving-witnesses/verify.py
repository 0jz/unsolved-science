"""Check the integer witnesses by two exact methods for each metric."""

from pathlib import Path

from crossings_verify import crossings
from dual_verify import count_halving
from exact import counts, side_masks


EXPECTED = {
    "n72_H223_C380901_patch.txt": (72, 223, 380901),
    "n72_H223_C380901_sweep.txt": (72, 223, 380901),
    "n72_H220_C380901.txt": (72, 220, 380901),
    "n84_H273_C717249.txt": (84, 273, 717249),
    "n96_H323_C1238528.txt": (96, 323, 1238528),
}


def main():
    folder = Path(__file__).resolve().parent
    for file, expected in EXPECTED.items():
        points = [tuple(map(int, row.split())) for row in (folder / file).read_text().splitlines()]
        direct = (len(points), *counts(side_masks(points), len(points)))
        independent = (len(points), count_halving(points), crossings(points))
        if direct != expected or independent != expected:
            raise SystemExit(f"{file}: {direct=} {independent=} {expected=}")
        n, halving, crossing = direct
        print(f"{file}: {n} points, {halving} halving lines, {crossing} crossing pairs")


if __name__ == "__main__":
    main()
