"""Count frozen configurations on the periodic 4x4 square. Standard library."""
from collections import Counter


def frozen(state):
    for x in range(4):
        for y in range(4):
            center = (state >> (4*y + x)) & 1
            neighbors = [4*y + (x+1)%4, 4*y + (x-1)%4,
                         4*((y+1)%4) + x, 4*((y-1)%4) + x]
            agrees = sum(((state >> j) & 1) == center for j in neighbors)
            if agrees <= 2:  # A tie or downhill flip has positive rate.
                return False
    return True


if __name__ == "__main__":
    counts = Counter(bin(v).count("1") for v in range(2**16) if frozen(v))
    assert counts == {0: 1, 8: 8, 16: 1}
    print("10 absorbing configurations out of 65536; 8 contain both signs.")
