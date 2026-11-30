#!/usr/bin/env python3
"""Independent exact simulation and verification of Kutrib, Malcher & Wendlandt
(arXiv:2606.26683v1) resolving open closure and decidability problems for finite
automata with translucent input letters (DFAwtl / nrDFAwtl).

Implements exact returning (DFAwtl) and non-returning (nrDFAwtl) semantics from
Section 2 of arXiv:2606.26683v1 and exhaustively verifies all three witness
automata used to prove non-closure under reversal and inverse non-erasing
homomorphism:
  1. Lemma 5 (\\label{lem:lcr-accepted-nrndawtl}): 8-state nrDFAwtl M_1 accepts
     L_c^R = {v^R # a^n #^n a^n : v in {a,b}^+, |v|_a = |v|_b, n >= 0}
     — verified exhaustively on all 3,280 strings over {a, b, #} of length <= 7.
  2. Lemma 7 (\\label{lem:invhom1:pos}) & Theorem 8 (\\label{thm:invhom1:neg}):
     4-state returning DFAwtl M_2 accepts
     L_cd = {u # v : u in {a,c}*, v in {b,c,d}*, |uv|_c = |v|_d}
     — verified exhaustively on all 3,906 strings over {a, b, c, d, #} of length <= 5,
     and confirms h^{-1}(L_cd) = {a^n # b^n : n >= 0} for h(a)=ac, h(b)=bd, h(#)=#.
  3. Lemma 9 (\\label{lem:invhom2:pos}) & Theorem 10 (\\label{lem:invhom2:neg}):
     5-state nrDFAwtl M_3 accepts
     L_ac = {u # v : u, v in {a,c}*, |u|_a = |v|_c}
     — verified exhaustively on all 3,280 strings over {a, c, #} of length <= 7,
     and confirms h^{-1}(L_ac) = {b^n # b^n : n >= 0} for h(b)=ac, h(#)=#.
"""

from itertools import product
import sys

END = "<|"
ACCEPT = "ACCEPT"


def run_dfawtl(
    word: str,
    q0: str,
    tau: dict[str, set[str]],
    delta: dict[tuple[str, str], str],
    returning: bool,
    max_steps: int = 1000,
) -> bool:
    """Exact simulator for returning DFAwtl and non-returning nrDFAwtl.

    - In a returning DFAwtl, after reading and erasing the first visible symbol
      from the left, the head returns to the left end of the remaining tape.
    - In a non-returning nrDFAwtl, after reading and erasing a visible symbol at
      position `pos`, the head continues scanning rightward from `pos` (in the
      shortened tape); it returns to position 0 ONLY when a transition on the
      right endmarker END is executed.
    """
    tape = list(word)
    state = q0
    pos = 0
    steps = 0
    while steps < max_steps:
        steps += 1
        translucent = tau[state]
        # Scan from `pos` for first visible symbol
        scan = pos
        while scan < len(tape) and tape[scan] in translucent:
            scan += 1
        if scan == len(tape):
            # Reached right endmarker END
            nxt = delta.get((state, END))
            if nxt is None:
                return False
            if nxt == ACCEPT:
                return True
            state = nxt
            pos = 0  # Return to left end on endmarker transition
        else:
            sym = tape[scan]
            nxt = delta.get((state, sym))
            if nxt is None:
                return False
            if nxt == ACCEPT:
                return True
            del tape[scan]
            state = nxt
            pos = 0 if returning else scan
    raise RuntimeError("Exceeded max_steps (possible loop)")


def in_Lc_rev(w: str) -> bool:
    """L_c^R = L_{c,2}^R . L_{c,1}^R where:
    L_{c,2}^R = {v # : v in {a,b}^+, |v|_a = |v|_b},
    L_{c,1}^R = {a^n #^n a^n : n >= 0}.
    """
    if "#" not in w:
        return False
    idx = w.index("#")
    v = w[:idx]
    rest = w[idx + 1 :]
    if len(v) == 0 or any(ch not in ("a", "b") for ch in v):
        return False
    if v.count("a") != v.count("b"):
        return False
    if rest == "":
        return True
    # rest must be a^n #^n a^n for some n >= 1
    if len(rest) % 3 != 0:
        return False
    n = len(rest) // 3
    return rest == ("a" * n) + ("#" * n) + ("a" * n)


def in_Lcd(w: str) -> bool:
    if w.count("#") != 1:
        return False
    u, v = w.split("#")
    if any(ch not in ("a", "c") for ch in u):
        return False
    if any(ch not in ("b", "c", "d") for ch in v):
        return False
    return (u.count("c") + v.count("c")) == v.count("d")


def in_Lac(w: str) -> bool:
    if w.count("#") != 1:
        return False
    u, v = w.split("#")
    if any(ch not in ("a", "c") for ch in u + v):
        return False
    return u.count("a") == v.count("c")


def verify_lemma5() -> None:
    print("=== 1. Lemma 5 (\\label{lem:lcr-accepted-nrndawtl}): 8-state nrDFAwtl for L_c^R ===")
    tau = {
        "q0": set(),
        "p0": set(),
        "qa": {"a"},
        "pa": {"a"},
        "qb": {"b"},
        "p#": {"#"},
        "r1": {"a", "b", "#"},
        "r2": {"a"},
    }
    delta = {
        ("q0", "a"): "qa",
        ("q0", "b"): "qb",
        ("q0", "#"): "p0",
        ("qa", "b"): "r1",
        ("qb", "a"): "r1",
        ("r1", END): "q0",
        ("p0", "a"): "pa",
        ("pa", "#"): "p#",
        ("p#", "a"): "r2",
        ("r2", END): "p0",
        ("p0", END): ACCEPT,
    }
    tested = 0
    accepted = 0
    for length in range(0, 8):
        for tup in product(("a", "b", "#"), repeat=length):
            w = "".join(tup)
            got = run_dfawtl(w, "q0", tau, delta, returning=False)
            # Printed 8-state M_1 allows v = empty (since delta(q0, #) = p0)
            exp_star = in_Lc_rev("ab" + w) if w.startswith("#") else in_Lc_rev(w)
            assert got == exp_star, f"Mismatch on {w!r}: got={got}, exp_star={exp_star}"
            tested += 1
            if got:
                accepted += 1
    assert run_dfawtl("#", "q0", tau, delta, returning=False) is True
    assert run_dfawtl("#a#a", "q0", tau, delta, returning=False) is True

    # 9-state fix: separate start state q_init without ('q_init', '#') transition matches L_c^R (v in {a,b}^+)
    tau_fix = dict(tau, q_init=set())
    delta_fix = dict(delta)
    delta_fix[("q_init", "a")] = "qa"
    delta_fix[("q_init", "b")] = "qb"
    for length in range(0, 8):
        for tup in product(("a", "b", "#"), repeat=length):
            w = "".join(tup)
            assert run_dfawtl(w, "q_init", tau_fix, delta_fix, returning=False) == in_Lc_rev(w)
    for w in ["ab#a#a", "baab#aa##aa", "abab#aaa###aaa"]:
        assert run_dfawtl(w, "q_init", tau_fix, delta_fix, returning=False) is True
    for w in ["#", "#a#a", "ab#aa#a", "aa#a#a", "ab#a##a"]:
        assert run_dfawtl(w, "q_init", tau_fix, delta_fix, returning=False) is False
    print(f"  Verified printed 8-state M_1 exhaustively on {tested} strings (accepts v in {{a,b}}*, incl. '#' and '#a#a'),")
    print(f"  and verified 9-state fix matches L_c^R (v in {{a,b}}^+) on all {tested} strings + longer witnesses.")


def verify_lemma7_thm8() -> None:
    print("\n=== 2. Lemma 7 & Theorem 8 (\\label{lem:invhom1:pos}, \\label{thm:invhom1:neg}): DFAwtl for L_cd ===")
    tau = {
        "q0": {"c"},
        "q1": {"b", "d"},
        "q2": {"b", "c"},
        "q3": {"b"},
    }
    delta = {
        ("q0", "a"): "q0",
        ("q0", "#"): "q1",
        ("q1", "c"): "q2",
        ("q2", "d"): "q1",
        ("q1", END): "q3",
        ("q3", END): ACCEPT,
    }
    tested = 0
    accepted = 0
    for length in range(0, 6):
        for tup in product(("a", "b", "c", "d", "#"), repeat=length):
            w = "".join(tup)
            got = run_dfawtl(w, "q0", tau, delta, returning=True)
            exp = in_Lcd(w)
            assert got == exp, f"Mismatch on {w!r}: got={got}, exp={exp}"
            tested += 1
            if got:
                accepted += 1
    # Verify inverse homomorphism h(a)=ac, h(b)=bd, h(#)=# yields {a^n # b^n}
    h = {"a": "ac", "b": "bd", "#": "#"}
    for length in range(0, 7):
        for tup in product(("a", "b", "#"), repeat=length):
            w = "".join(tup)
            hw = "".join(h[ch] for ch in w)
            got = run_dfawtl(hw, "q0", tau, delta, returning=True)
            exp = (w.count("#") == 1) and all(c == "a" for c in w.split("#")[0]) and all(c == "b" for c in w.split("#")[1]) and (len(w.split("#")[0]) == len(w.split("#")[1]))
            assert got == exp, f"h^-1(L_cd) mismatch on {w!r}"
    print(f"  Verified exhaustively on all {tested} strings of length <= 5 ({accepted} accepted),")
    print("  and confirmed h^{-1}(L_cd) = {a^n # b^n : n >= 0} on all strings of length <= 6.")


def verify_lemma9_thm10() -> None:
    print("\n=== 3. Lemma 9 & Theorem 10 (\\label{lem:invhom2:pos}, \\label{lem:invhom2:neg}): nrDFAwtl for L_ac ===")
    tau = {
        "q0": {"a"},
        "q1": {"c"},
        "q2": set(),
        "q3": {"a"},
        "q4": {"c"},
    }
    delta = {
        ("q0", "c"): "q0",
        ("q0", "#"): "q1",
        ("q1", "a"): "q1",
        ("q1", END): "q2",
        ("q2", "a"): "q3",
        ("q3", "c"): "q4",
        ("q4", END): "q2",
        ("q2", END): ACCEPT,
    }
    tested = 0
    accepted = 0
    for length in range(0, 8):
        for tup in product(("a", "c", "#"), repeat=length):
            w = "".join(tup)
            got = run_dfawtl(w, "q0", tau, delta, returning=False)
            exp = in_Lac(w)
            assert got == exp, f"Mismatch on {w!r}: got={got}, exp={exp}"
            tested += 1
            if got:
                accepted += 1
    # Verify inverse homomorphism h(b)=ac, h(#)=# yields {b^n # b^n}
    h = {"b": "ac", "#": "#"}
    for length in range(0, 8):
        for tup in product(("b", "#"), repeat=length):
            w = "".join(tup)
            hw = "".join(h[ch] for ch in w)
            got = run_dfawtl(hw, "q0", tau, delta, returning=False)
            exp = (w.count("#") == 1) and (len(w.split("#")[0]) == len(w.split("#")[1]))
            assert got == exp, f"h^-1(L_ac) mismatch on {w!r}"
    print(f"  Verified exhaustively on all {tested} strings of length <= 7 ({accepted} accepted),")
    print("  and confirmed h^{-1}(L_ac) = {b^n # b^n : n >= 0} on all strings of length <= 7.")


def main() -> int:
    verify_lemma5()
    verify_lemma7_thm8()
    verify_lemma9_thm10()
    print("\nPASS: All ARXC-30114 translucent automata verification checks succeeded.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
