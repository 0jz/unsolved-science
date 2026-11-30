"""Strassen-Winograd 2x2 straight-line program: 7 multiplications, 15 additions, integer coefficients only.

Checks, symbolically and exactly (integer polynomial arithmetic, no floats, no division), that the program
computes C = A*B for generic 2x2 A, B over any commutative ring. Then it reads the bilinear tensor (U, V, W)
off the program and writes it in the verifier's payload format, so the payload and the circuit are the same object.

usage: python rynkatze-winograd-slp.py [out.json]
"""
import json, sys
from collections import defaultdict

# program: (dst, op, x, y); op in "+", "-", "*". Inputs a11..a22, b11..b22.
SLP = [
    ("s1", "+", "a21", "a22"), ("s2", "-", "s1", "a11"), ("s3", "-", "a11", "a21"), ("s4", "-", "a12", "s2"),
    ("t1", "-", "b12", "b11"), ("t2", "-", "b22", "t1"), ("t3", "-", "b22", "b12"), ("t4", "-", "t2", "b21"),
    ("m1", "*", "a11", "b11"), ("m2", "*", "a12", "b21"), ("m3", "*", "s4", "b22"), ("m4", "*", "a22", "t4"),
    ("m5", "*", "s1", "t1"), ("m6", "*", "s2", "t2"), ("m7", "*", "s3", "t3"),
    ("c11", "+", "m1", "m2"), ("u2", "+", "m1", "m6"), ("u3", "+", "u2", "m7"), ("u4", "+", "u2", "m5"),
    ("c12", "+", "u4", "m3"), ("c21", "-", "u3", "m4"), ("c22", "+", "u3", "m5"),
]
OUT = {"c11": (0, 0), "c12": (0, 1), "c21": (1, 0), "c22": (1, 1)}


def poly_eval():
    """polynomial = {tuple(sorted variable names): int coefficient}"""
    v = {f"{m}{i}{j}": {(f"{m}{i}{j}",): 1} for m in "ab" for i in (1, 2) for j in (1, 2)}
    for dst, op, x, y in SLP:
        p, q, r = v[x], v[y], defaultdict(int)
        if op == "*":
            for k1, c1 in p.items():
                for k2, c2 in q.items():
                    r[tuple(sorted(k1 + k2))] += c1 * c2
        else:
            s = 1 if op == "+" else -1
            for k, c in p.items():
                r[k] += c
            for k, c in q.items():
                r[k] += s * c
        v[dst] = {k: c for k, c in r.items() if c}
    return v


def tensor():
    """linear forms of each multiplication's two factors, and each output as a combination of products."""
    lin = {f"{m}{i}{j}": {f"{m}{i}{j}": 1} for m in "ab" for i in (1, 2) for j in (1, 2)}
    prods, U, V = [], [], []
    for dst, op, x, y in SLP:
        if op == "*":
            prods.append(dst)
            U.append([[lin[x].get(f"a{i}{j}", 0) for j in (1, 2)] for i in (1, 2)])
            V.append([[lin[y].get(f"b{i}{j}", 0) for j in (1, 2)] for i in (1, 2)])
            lin[dst] = {dst: 1}
        else:
            s, r = (1 if op == "+" else -1), dict(lin[x])
            for k, c in lin[y].items():
                r[k] = r.get(k, 0) + s * c
            lin[dst] = {k: c for k, c in r.items() if c}
    W = [[[lin[o].get(m, 0) for o in sorted(OUT, key=OUT.get)][2 * i:2 * i + 2] for i in (0, 1)] for m in prods]
    return U, V, W


def main():
    v = poly_eval()
    for o, (i, j) in OUT.items():
        want = {tuple(sorted((f"a{i+1}{k}", f"b{k}{j+1}"))): 1 for k in (1, 2)}
        assert v[o] == want, (o, v[o])
    n_mul = sum(op == "*" for _, op, _, _ in SLP)
    n_add = sum(op in "+-" for _, op, _, _ in SLP)
    assert (n_mul, n_add) == (7, 15)
    U, V, W = tensor()
    assert all(isinstance(c, int) for T in (U, V, W) for M in T for row in M for c in row)
    payload = {"name": "Strassen-Winograd 2x2, 7 multiplications + 15 additions (integer coefficients)",
               "m": 2, "k": 2, "n": 2, "U": U, "V": V, "W": W,
               "straight_line_program": [list(s) for s in SLP], "multiplications": n_mul, "additions": n_add}
    print(f"OK: C = A*B holds as an identity of integer polynomials; {n_mul} mult, {n_add} add/sub, no constants")
    if len(sys.argv) > 1:
        json.dump(payload, open(sys.argv[1], "w"), indent=1)
        print("wrote", sys.argv[1])


if __name__ == "__main__":
    main()
