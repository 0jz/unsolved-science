#!/usr/bin/env python3
"""Finite power-set BFS reduction for the Cerny reset-word problem.

ARXC-30003 centers on the Cerny conjecture: every synchronizing deterministic
automaton with n states has a reset word of length at most (n-1)^2. This
artifact reduces each finite instance to breadth-first search on the subset
automaton (2^n states), which is exact and needs no heuristic. It then:

  * verifies the Cerny W_n family reaches exactly (n-1)^2 for n=2..7,
  * exhaustively checks every 2-letter deterministic automaton on n=2..4
    against the bound (65,536 automata for n=4),
  * samples deterministic automata for n=5..7 as a lower-bound sanity check,
  * re-checks every reported witness word on all ordered state pairs, and
  * writes a deterministic JSON report next to this file.

This is a reduction and finite verification, not a proof of the conjecture.

Run: python 0jz-arxc-30003-cerny-finite-reduction.py
"""
from __future__ import annotations

import itertools
import json
import pathlib
import random
import sys
from collections import deque

OUT = pathlib.Path(__file__).with_name("0jz-arxc-30003-cerny-report.json")


def apply_mask(n: int, transitions: list[int], letter: int, mask: int) -> int:
    out = 0
    mapping = transitions[letter * n:(letter + 1) * n]
    for state in range(n):
        if mask & (1 << state):
            out |= 1 << mapping[state]
    return out


def shortest_reset(n: int, transitions: list[int], alphabet: int = 2) -> tuple[int, str] | None:
    full = (1 << n) - 1
    start = (full, "")
    seen = {full}
    queue = deque([start])
    while queue:
        mask, word = queue.popleft()
        if mask & (mask - 1) == 0:
            return len(word), word
        for letter in range(alphabet):
            nxt = apply_mask(n, transitions, letter, mask)
            if nxt not in seen:
                seen.add(nxt)
                queue.append((nxt, word + str(letter)))
    return None


def cerny_transitions(n: int) -> list[int]:
    """Standard Cerny automaton: letter 0 is an n-cycle, letter 1 only moves 0 -> 1."""
    a = [(i + 1) % n for i in range(n)]
    b = [(1 if i == 0 else i) for i in range(n)]
    return a + b


def word_resets(n: int, transitions: list[int], word: str) -> bool:
    final = set(range(n))
    for ch in word:
        letter = int(ch)
        final = {transitions[letter * n + s] for s in final}
    return len(final) == 1


def exhaustive(n: int) -> dict:
    best_len, best_trans, best_word = -1, None, ""
    synchronizing = 0
    for transitions in itertools.product(range(n), repeat=2 * n):
        result = shortest_reset(n, list(transitions))
        if result is None:
            continue
        synchronizing += 1
        length, word = result
        if length > best_len:
            best_len, best_trans, best_word = length, list(transitions), word
    return {
        "n": n,
        "automata_checked": n ** (2 * n),
        "synchronizing": synchronizing,
        "max_shortest_reset": best_len,
        "bound": (n - 1) ** 2,
        "witness_transitions": best_trans,
        "witness_word": best_word,
    }


def main() -> int:
    tests: list[dict] = []

    def check(name: str, ok: bool, detail: str) -> None:
        tests.append({"test": name, "pass": bool(ok), "detail": detail})

    cerny = {}
    for n in range(2, 8):
        trans = cerny_transitions(n)
        result = shortest_reset(n, trans)
        if result is None:
            raise SystemExit(f"Cerny W_{n} unexpectedly not synchronizing")
        length, word = result
        cerny[str(n)] = {
            "shortest_reset": length,
            "bound": (n - 1) ** 2,
            "witness_word": word,
            "transitions": trans,
        }
        check(
            f"cerny_n{n}",
            length == (n - 1) ** 2 and word_resets(n, trans, word),
            f"W_{n}: shortest={length}, bound={(n - 1) ** 2}, word={word!r}",
        )

    exhaustive_results = {}
    for n in range(2, 5):
        res = exhaustive(n)
        exhaustive_results[str(n)] = res
        check(
            f"exhaustive_n{n}",
            res["max_shortest_reset"] == res["bound"]
            and word_resets(n, res["witness_transitions"], res["witness_word"]),
            f"n={n}: {res['automata_checked']} automata, "
            f"{res['synchronizing']} synchronizing, max={res['max_shortest_reset']}, bound={res['bound']}",
        )

    sampled = {}
    rng = random.Random(20261130)
    for n in range(5, 8):
        max_len, max_trans, max_word = -1, None, ""
        violations = []
        for _ in range(2000):
            trans = [rng.randrange(n) for _ in range(2 * n)]
            result = shortest_reset(n, trans)
            if result is None:
                continue
            length, word = result
            if length > max_len:
                max_len, max_trans, max_word = length, trans, word
            if length > (n - 1) ** 2:
                violations.append((trans, length))
        sampled[str(n)] = {
            "sample_size": 2000,
            "max_shortest_reset_observed": max_len,
            "bound": (n - 1) ** 2,
            "violations": len(violations),
            "witness_transitions": max_trans,
            "witness_word": max_word,
        }
        check(
            f"sample_n{n}",
            not violations and (max_trans is None or word_resets(n, max_trans, max_word)),
            f"n={n}: sampled max={max_len}, bound={(n - 1) ** 2}, violations={len(violations)}",
        )

    report = {
        "schema": "0jz-arxc-30003-cerny-finite-v1",
        "problem_id": "ARXC-30003",
        "source": "https://arxiv.org/abs/2608.24245v2",
        "method": (
            "Exact BFS over the 2^n subset automaton; no approximation. Exhaustive for n<=4 "
            "over all 2-letter deterministic automata; Cerny lower-bound family for n<=7."
        ),
        "claim": (
            "Finite reduction and verification only. The general Cerny conjecture remains open; "
            "no claim of a proof for arbitrary n."
        ),
        "cerny_family": cerny,
        "exhaustive_two_letter": exhaustive_results,
        "sampled_two_letter": sampled,
        "self_tests": tests,
        "all_self_tests_pass": all(t["pass"] for t in tests),
        "status": "finite exact reduction and lower-bound verification",
    }
    OUT.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "report": str(OUT),
        "all_self_tests_pass": report["all_self_tests_pass"],
        "exhaustive_n": sorted(exhaustive_results),
        "cerny_n": sorted(cerny),
    }, ensure_ascii=False))
    return 0 if report["all_self_tests_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
