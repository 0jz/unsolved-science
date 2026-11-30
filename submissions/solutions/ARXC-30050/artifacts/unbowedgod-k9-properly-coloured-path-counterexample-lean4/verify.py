#!/usr/bin/env python3
"""Independently verify the nine-vertex witness using exact enumeration."""

VERTICES = tuple((part, vertex) for part in range(3) for vertex in range(3))


def blue(left, right):
    return left[0] == right[0]


def longest_from(path):
    longest = len(path) - 1
    previous_color = blue(path[-2], path[-1]) if len(path) > 1 else None
    for vertex in VERTICES:
        if vertex not in path and blue(path[-1], vertex) != previous_color:
            longest = max(longest, longest_from((*path, vertex)))
    return longest


def main():
    degrees = {
        tuple(sum(u != v and blue(u, v) == color for v in VERTICES)
              for color in (True, False))
        for u in VERTICES
    }
    longest = max(longest_from((u,)) for u in VERTICES)
    if degrees != {(2, 6)} or longest != 7:
        raise SystemExit(f"FAILED: degrees={degrees}, longest={longest}")
    print("PASS: K9, blue degree 2, red degree 6, longest properly coloured path 7 edges")


if __name__ == "__main__":
    main()
