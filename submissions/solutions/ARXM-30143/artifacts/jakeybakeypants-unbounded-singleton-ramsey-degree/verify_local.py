#!/usr/bin/env python3
"""Exact local checks for the two-axis ARXM-30143 construction, using only Python 3.9+."""

from dataclasses import dataclass
from itertools import combinations, product
from typing import NamedTuple


class Term(NamedTuple):
    variable: str
    offset: int = 0

    def plus(self, amount):
        return Term(self.variable, self.offset + amount)


class Bound(NamedTuple):
    left: str
    right: str
    upper: int  # left - right <= upper


ZERO = Term("0")
ONE = ZERO.plus(1)
P = (Term("p0"), Term("p1"))
R = (Term("r0"), Term("r1"))
TRUE = ((),)  # a disjunction containing the empty conjunction
FALSE = ()


def le(left, right):
    bound = Bound(left.variable, right.variable, right.offset - left.offset)
    if bound.left == bound.right:
        return TRUE if bound.upper >= 0 else FALSE
    return ((bound,),)


def lt(left, right):
    return le(left.plus(1), right)


def either(*conditions):
    return tuple(branch for condition in conditions for branch in condition)


def both(*conditions):
    return tuple(sum(branches, ()) for branches in product(*conditions))


def eq(left, right):
    return both(le(left, right), le(right, left))


def negate(condition):
    # Over integers, not (x - y <= c) means y - x <= -c - 1.
    return both(*(
        tuple((Bound(bound.right, bound.left, -bound.upper - 1),) for bound in branch)
        for branch in condition
    ))


def assignment(branch):
    """Return an integer solution for one conjunction, or None."""
    variables = {ZERO.variable}
    for left, right, _ in branch:
        variables.update((left, right))
    distance = dict.fromkeys(variables, 0)
    for _ in variables:
        changed = False
        for left, right, upper in branch:
            if distance[left] > distance[right] + upper:
                distance[left] = distance[right] + upper
                changed = True
        if not changed:
            anchor = distance[ZERO.variable]
            return {name: value - anchor for name, value in distance.items()}
    return None  # a negative cycle


class Check:
    def __init__(self, label):
        self.label = label
        self.queries = 0
        self.branches = 0

    def exclude(self, condition, context):
        self.queries += 1
        for branch in condition:
            self.branches += 1
            witness = assignment(branch)
            if witness is not None:
                raise RuntimeError(f"{self.label}: {context}; counterexample {witness}")

    def report(self):
        print(f"{self.label}: {self.queries} checks, {self.branches} explicit conjunctions excluded")


@dataclass(frozen=True)
class Role:
    axis: int
    part: str

    @property
    def path(self):
        return self.part in ("start", "inside", "end")

    @property
    def label(self):
        if not self.path:
            return 0
        return 1 + 3 * self.axis + ("start", "inside", "end").index(self.part)


PATH = tuple(Role(axis, part) for axis in range(2) for part in ("start", "inside", "end"))
GROUP = tuple(Role(axis, "group") for axis in range(2))
HUB = Role(-1, "hub")
ROLES = PATH + GROUP + (HUB,)


class Vertex(NamedTuple):
    role: Role
    index: Term

    def domain(self):
        axis = self.role.axis
        if self.role.part in ("start", "hub"):
            return eq(self.index, ZERO)
        if self.role.part == "end":
            return eq(self.index, P[axis].plus(1))
        upper = P[axis] if self.role.path else R[axis]
        return both(le(ONE, self.index), le(self.index, upper))


SIZED = both(*(le(ZERO, size) for size in P + R))
ALLOWED = both(
    SIZED,
    *(le(r, p) for r, p in zip(R, P)),
    either(
        both(*(eq(r, ZERO) for r in R)),
        both(*(le(ONE, p) for p in P)),
    ),
)
TRANSITIONS = {(0, 0), (0, 1), (1, 2), (2, 2)}


def same(first, second):
    return eq(first.index, second.index) if first.role == second.role else FALSE


def distinct(first, second):
    return negate(same(first, second))


def tuples(arity, roles=ROLES):
    for profile in product(roles, repeat=arity):
        yield tuple(Vertex(role, Term(f"x{i}")) for i, role in enumerate(profile))


def domains(vertices):
    return both(*(vertex.domain() for vertex in vertices))


def complete_guard(vertices):
    # E equals distinctness in both directions on these diagrams.
    return both(*(distinct(a, b) for a, b in combinations(vertices, 2)))


def next_arc(first, second):
    if not (first.role.path and second.role.path and first.role.axis == second.role.axis):
        return FALSE
    return eq(first.index.plus(1), second.index)


def hub_arc(first, second):
    return TRUE if first.role == HUB and second.role in GROUP else FALSE


def clash_arc(axis, first, second):
    if first.role == second.role == GROUP[axis]:
        return distinct(first, second)
    return FALSE


def state(a, h, v, value, phase_marks):
    if phase_marks and a.role.path and hub_arc(h, v):
        mark = v.index if a.role.axis == v.role.axis else ONE
        if value == 0:
            return lt(a.index, mark)
        if value == 1:
            return eq(a.index, mark)
        if value == 2:
            return lt(mark, a.index)
        return FALSE
    return TRUE if value == 0 else FALSE


def active_a(a, h, v):
    if a.role.part not in ("start", "end") or h.role.label != 0 or v.role.label != 0:
        return FALSE
    return hub_arc(h, v)


def active_b(a, b, h, v):
    if not (a.role.path and b.role.path and a.role.axis == b.role.axis):
        return FALSE
    if h.role.label != 0 or v.role.label != 0:
        return FALSE
    return both(next_arc(a, b), hub_arc(h, v))


def active_c(a, h, v, w):
    if a.role.part != "inside" or any(x.role.label != 0 for x in (h, v, w)):
        return FALSE
    return both(hub_arc(h, v), hub_arc(h, w), clash_arc(a.role.axis, v, w))


def check_legality(label, parameter_domain, roles, phase_marks, only_one_extra=False):
    check = Check(label)
    for arity in (3, 4):
        for t in tuples(arity, roles):
            extras = [vertex for vertex in t if not vertex.role.path]
            pointed = TRUE
            if only_one_extra:
                pointed = both(*(same(a, b) for a, b in combinations(extras, 2)))
            base = both(parameter_domain, domains(t), complete_guard(t), pointed)
            if arity == 3:
                a, h, v = t
                endpoint = 0 if a.role.part == "start" else 2
                check.exclude(
                    both(base, active_a(a, h, v), negate(state(a, h, v, endpoint, phase_marks))),
                    ("A", t),
                )
                continue
            a, b, h, v = t
            for first, second in product(range(4), repeat=2):
                if (first, second) not in TRANSITIONS:
                    check.exclude(
                        both(base, active_b(a, b, h, v),
                             state(a, h, v, first, phase_marks), state(b, h, v, second, phase_marks)),
                        ("B", t, first, second),
                    )
            a, h, v, w = t
            check.exclude(
                both(base, active_c(a, h, v, w),
                     state(a, h, v, 1, phase_marks), state(a, h, w, 1, phase_marks)),
                ("C", t),
            )
    check.report()


def check_restrictions():
    # The combined table includes the boundary, bare W, and each pointed table.
    # All unary labels and E values are inherited by construction, even on loops.
    # Any unwanted N, Q, G, or nonzero state would contradict these checks.
    check = Check("boundary, W and pointed table restrictions with repetitions")
    for a, b in tuples(2):
        domain = both(ALLOWED, domains((a, b)))
        if a.role.path and b.role.path:
            forbidden = either(hub_arc(a, b), *(clash_arc(axis, a, b) for axis in range(2)))
        elif not a.role.path and not b.role.path:
            forbidden = next_arc(a, b)
        else:
            forbidden = either(next_arc(a, b), hub_arc(a, b), *(clash_arc(axis, a, b) for axis in range(2)))
        check.exclude(both(domain, forbidden), ("inherited binary", a, b))
        if not a.role.path and not b.role.path:
            check.exclude(
                both(domain, same(a, b), either(hub_arc(a, b), *(clash_arc(axis, a, b) for axis in range(2)))),
                ("pointed binary loop", a, b),
            )
    for t in tuples(3):
        domain = both(ALLOWED, domains(t))
        extras = [vertex for vertex in t if not vertex.role.path]
        if len(extras) == 3:
            check.exclude(both(domain, negate(state(*t, 0, True))), ("bare W ternary", t))
        at_most_one_extra = both(*(same(a, b) for a, b in combinations(extras, 2)))
        check.exclude(both(domain, at_most_one_extra, negate(state(*t, 0, True))), ("pointed ternary", t))
    check.report()


def check_activations():
    """Check the specific guard+antecedent instances used in the upper bound."""
    check = Check("capacity upper-bound rule activations")
    for a, h, v in tuples(3):
        if a.role.part in ("start", "end") and h.role == HUB and v.role in GROUP:
            check.exclude(
                both(SIZED, domains((a, h, v)), negate(both(complete_guard((a, h, v)), active_a(a, h, v)))),
                ("endpoint", a, h, v),
            )
    for a, b, h, v in tuples(4):
        if a.role.path and b.role.path and a.role.axis == b.role.axis and h.role == HUB and v.role in GROUP:
            premise = both(SIZED, domains((a, b, h, v)), eq(a.index.plus(1), b.index))
            check.exclude(
                both(premise, negate(both(complete_guard((a, b, h, v)), active_b(a, b, h, v)))),
                ("successor", a, b, h, v),
            )
    for a, h, v, w in tuples(4):
        if a.role.part == "inside" and h.role == HUB and v.role == w.role == GROUP[a.role.axis]:
            check.exclude(
                both(SIZED, domains((a, h, v, w)), distinct(v, w),
                     negate(both(complete_guard((a, h, v, w)), active_c(a, h, v, w)))),
                ("same-group collision", a, h, v, w),
            )
    check.report()


def check_trail_language():
    """Test every reachable pair in two deterministic automata."""
    initial, dead = -1, -2
    initial_pair = (initial, "initial")
    pending = [initial_pair]
    seen = {initial_pair}
    expected = {
        ("initial", 0): "before",
        ("before", 0): "before",
        ("before", 1): "mark",
        ("mark", 2): "after",
        ("after", 2): "after",
    }
    while pending:
        actual, pattern = pending.pop()
        if (actual == 2) != (pattern == "after"):
            raise RuntimeError(f"Trail automata disagree at {(actual, pattern)}")
        for value in range(4):
            admissible = (actual == initial and value == 0) or (actual, value) in TRANSITIONS
            successor = (value if admissible else dead, expected.get((pattern, value), "dead"))
            if successor not in seen:
                pending.append(successor)
                seen.add(successor)
    print(f"marked trail language 00*12+: {len(seen)} reachable automaton pairs")


def check_gluing():
    """A complete guard must be covered by one of the preserved tables."""
    free_sides = (frozenset("AL"), frozenset("AR"))
    attachment_sides = (frozenset("ALRO"), frozenset("ALZ"), frozenset("ARZ"))

    def examine(label, sides):
        variants = 0
        universe = set.union(*(set(side) for side in sides))
        for arity in (3, 4):
            for t in product(sorted(universe), repeat=arity):
                variants += 1
                guard_possible = all(any({a, b} <= side for side in sides) for a, b in combinations(t, 2))
                if guard_possible and not any(set(t) <= side for side in sides):
                    raise RuntimeError(f"{label}: uncovered possible guard {t}")
        print(f"{label}: {variants} ordered membership profiles")

    # A is the overlap; L and R are the disjoint parts. In the attachment R
    # is the chosen copy outside A, O is the other old vertices, Z is fresh.
    # The old base table allows both L and R; their cross E remains zero
    # from the free union that made that table.
    examine("ordinary free gluing", free_sides)

    # Remove the L/R pair from candidate guards by computing old pair
    # permissions from its free-union pieces AL and ARO.
    pair_sources = (frozenset("AL"), frozenset("ARO")) + attachment_sides[1:]
    variants = 0
    for arity in (3, 4):
        for t in product("ALROZ", repeat=arity):
            if t.count("Z") != 1:
                continue
            variants += 1
            if all(any({a, b} <= side for side in pair_sources) for a, b in combinations(t, 2)):
                if not any(set(t) <= side for side in attachment_sides[1:]):
                    raise RuntimeError(f"one-point attachment: uncovered possible guard {t}")
    print(f"one-point attachment: {variants} ordered membership profiles containing the fresh point")


def main():
    check_legality("boundary", SIZED, PATH, False)
    check_legality("bare W", SIZED, (HUB,) + GROUP, False)
    check_legality("pointed table", SIZED, ROLES, False, only_one_extra=True)
    check_legality("attached W", ALLOWED, ROLES, True)
    check_restrictions()
    check_activations()
    check_trail_language()
    check_gluing()
    print("All exact local checks passed.")


if __name__ == "__main__":
    main()
