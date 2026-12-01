#!/usr/bin/env python3
"""Independent check (no Lean): the test of [2] on the two task sets, and a bus simulation for several arbiters.

[2] = Arora, Maia, Rashid, Nelissen, Tovar, RTNS 2021 (EasyChair preprint 5200), equations (1)-(17)."""
from collections import namedtuple

Task = namedtuple("Task", "name core prio A E R T D")


def C(t):
    return t.A + t.E + t.R


def eta(t, x):
    return -(-x // t.T)


def bound(ts, i):
    """Largest response-time bound of [2] over the jobs of the busy window (Lemma 4.5 value if N_l < N_r)."""
    cores = {t.core for t in ts}
    hep = [t for t in ts if t.core == i.core and t.prio <= i.prio]
    clp = max([C(t) for t in ts if t.core == i.core and t.prio > i.prio] or [0])

    def bus(w):
        nl, tot = sum(eta(h, w) for h in hep) + 1, 0
        for r in cores - {i.core}:
            us = [t for t in ts if t.core == r for _ in range(eta(t, w))]
            a, b = sorted((t.A for t in us), reverse=True), sorted((t.R for t in us), reverse=True)
            tot += sum(a[:nl]) + sum(b[:nl]) - (min(a + b) if len(us) == nl else 0)
        return tot

    def fix(f, x):
        while f(x) != x:
            x = f(x)
        return x
    w = fix(lambda w: clp + bus(w) + sum(eta(h, w) * C(h) for h in hep), clp + sum(map(C, hep)))
    ae, oth = i.A + i.E, [h for h in hep if h != i]
    return max(i.R + fix(lambda s: clp + sum(eta(h, s - ae) * C(h) for h in oth) + bus(s) + k * C(i) + ae,
                         ae + clp + sum(map(C, oth)) + k * C(i)) for k in range(eta(i, w)))


def simulate(ts, releases, arbiter, horizon=300):
    """One time unit at a time; arbiter(requests) gets a list of (request time, core, priority)."""
    jobs = [dict(t=ts[i], rel=r, a=None, r=None) for i, r in releases]
    free, contention = 0, 0
    end = lambda j: j["r"] + j["t"].R if j["r"] is not None else None
    for now in range(horizon):
        if now < free:
            continue
        ready = lambda c: sorted((j for j in jobs if j["t"].core == c and j["rel"] <= now and j["a"] is None),
                                 key=lambda j: j["t"].prio)
        cont = [c for c in {j["t"].core for j in jobs if end(j) == now} if ready(c)]
        if cont:  # A-phase directly after an R-phase of the same core
            j = ready(cont[0])[0]
            j["a"], free = now, now + j["t"].A
            continue
        req = {}
        for c in {t.core for t in ts}:
            run = [j for j in jobs if j["t"].core == c and j["a"] is not None and (end(j) is None or end(j) > now)]
            if run:
                j = run[0]
                q = j["a"] + j["t"].A + j["t"].E
                if j["r"] is None and q <= now:
                    req[c] = (q, c, j["t"].prio, j)
            elif ready(c):
                j = ready(c)[0]
                done = [end(k) for k in jobs if k["t"].core == c and k["r"] is not None]
                req[c] = (max([min(k["rel"] for k in ready(c))] + done), c, j["t"].prio, j)
        if req:
            contention += len(req) > 1
            j = arbiter(list(req.values()))[3]
            if j["a"] is None:
                j["a"], free = now, now + j["t"].A
            else:
                j["r"], free = now, now + j["t"].R
    return {(j["t"].name, j["rel"]): end(j) - j["rel"] for j in jobs}, contention


FCFS = lambda q: min(q, key=lambda x: (x[0], x[1] == 0))
PROC = lambda q: max(q, key=lambda x: x[1])
FTP = lambda q: min(q, key=lambda x: x[2])
S1 = [Task("h", 0, 0, 1, 9, 1, 44, 44), Task("i", 0, 1, 1, 9, 1, 45, 45),
      Task("u", 1, 0, 10, 10, 10, 100, 100), Task("v", 1, 1, 1, 60, 1, 1000, 1000)]
S2 = [Task("l", 0, 8, 1, 1, 1, 2000, 60)] + [Task(f"p{k}", 1, 4 + k, 5, 5, 5, 1000, 1000) for k in range(4)] + \
     [Task(f"q{k}", 2, k, 5, 5, 5, 1000, 1000) for k in range(4)]

if __name__ == "__main__":
    for name, s in (("S1", S1), ("S2", S2)):
        b = {t.name: bound(s, t) for t in s}
        print(name, "bounds of [2]:", b, "accepted:", all(b[t.name] <= t.D for t in s))
        assert all(b[t.name] <= t.D for t in s)
    rel = [(3, 0), (2, 1), (0, 83), (1, 83), (2, 101)]
    for nm, arb in (("FCFS", FCFS), ("processor priority", PROC), ("fixed-task priority", FTP)):
        resp, cont = simulate(S1, rel, arb)
        print("S1", nm, "response of i:", resp[("i", 83)], "deadline 45, decisions with a choice:", cont)
        assert resp[("i", 83)] == 49 and cont == 0
    for nm, arb, want in (("processor priority", PROC, 83), ("fixed-task priority", FTP, 83), ("FCFS", FCFS, None)):
        resp, _ = simulate(S2, [(i, 0) for i in range(9)], arb)
        print("S2", nm, "response of l:", resp[("l", 0)], "deadline 60")
        assert want is None or resp[("l", 0)] == want
