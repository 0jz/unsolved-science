"""Exhaustive check of one block (three unit jobs, then a common successor) on a 1/K time grid.

Prints, for K = 1..4, the minimum total completion time, the fewest interruptions among the
minimisers, and the best total without interruption. Expected for even K: 6.5, 1, 7.
"""
import functools
import itertools


def block(K):
    @functools.lru_cache(None)
    def rec(rem, last, begun):
        if not any(rem):
            return {0: 0}
        ready = [j for j in range(4) if rem[j] and (j < 3 or sum(rem[:3]) == 0)]
        out = {}
        for m in range(1, min(2, len(ready)) + 1):
            for run in itertools.combinations(ready, m):
                new = tuple(r - (j in run) for j, r in enumerate(rem))
                gap = sum(1 for j in run if begun[j] and not last[j])
                nxt = rec(new, tuple(j in run for j in range(4)),
                          tuple(begun[j] or j in run for j in range(4)))
                unfinished = sum(1 for r in rem if r)
                for c, g in nxt.items():
                    v, w = c + unfinished, g + gap
                    if v not in out or out[v] > w:
                        out[v] = w
        return out

    table = rec((K,) * 4, (False,) * 4, (False,) * 4)
    best = min(table)
    return best / K, table[best], min(v for v, g in table.items() if g == 0) / K


if __name__ == "__main__":
    for K in (1, 2, 3, 4):
        print(K, block(K))
    assert block(2) == (6.5, 1, 7.0) and block(4) == (6.5, 1, 7.0)
