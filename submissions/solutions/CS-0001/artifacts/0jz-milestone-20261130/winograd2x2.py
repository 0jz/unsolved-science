#!/usr/bin/env python3
"""Independently construct Strassen/Winograd 2x2 rank-7 tensor decomposition over Q
(exact Fractions), as a replication payload for CS-0001.M2."""
import json
from fractions import Fraction as F

# A = [[a11,a12],[a21,a22]], B = [[b11,b12],[b21,b22]]; 7 products (Strassen):
# m1=(a11+a22)(b11+b22) m2=(a21+a22)b11 m3=a11(b12-b22) m4=a22(b21-b11)
# m5=(a11+a12)b22 m6=(a21-a11)(b11+b12) m7=(a12-a22)(b21+b22)
# C: c11=m1+m4-m5+m7, c12=m3+m5, c21=m2+m4, c22=m1-m2+m3+m6
# U_r: linear form in A (2x2), V_r: linear form in B (2x2), W_r: output selector (2x2)
I = F(1)
U = [
    [[I, 0], [0, I]],            # m1: a11+a22
    [[0, 0], [I, I]],            # m2: a21+a22
    [[I, 0], [0, 0]],            # m3: a11
    [[0, 0], [0, I]],            # m4: a22
    [[I, I], [0, 0]],            # m5: a11+a12
    [[-I, 0], [I, 0]],           # m6: a21-a11
    [[0, I], [0, -I]],           # m7: a12-a22
]
V = [
    [[I, 0], [0, I]],            # b11+b22
    [[I, 0], [0, 0]],            # b11
    [[0, I], [0, -I]],           # b12-b22
    [[-I, 0], [I, 0]],           # b21-b11
    [[0, 0], [0, I]],            # b22
    [[I, I], [0, 0]],            # b11+b12
    [[0, 0], [I, I]],            # b21+b22
]
# output contributions: W_r[e][f] = coefficient of c_{ef} in m_r
W = [
    [[I, 0], [0, I]],            # m1 -> c11, c22
    [[0, 0], [I, -I]],           # m2 -> c21 - c22  (c21=+m2, c22=-m2)
    [[0, I], [0, -I]],           # m3 -> c12 + c22? c12=m3+m5, c22=+m3 -> m3: c12+1, c22+1
    [[I, 0], [I, 0]],            # m4 -> c11 + c21
    [[-I, I], [0, 0]],           # m5 -> -c11 + c12
    [[0, 0], [0, I]],            # m6 -> +c22
    [[I, 0], [0, 0]],            # m7 -> c11 only
]
# m3 -> c12 + c22
W[2] = [[0, I], [0, I]]
def ser(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, list):
        return [ser(v) for v in x]
    return x
payload = {"m": 2, "k": 2, "n": 2, "name": "strassen-2x2-rank7-independent", "U": ser(U), "V": ser(V), "W": ser(W)}
with open("winograd_payload.json", "w") as fh:
    json.dump(payload, fh, indent=1)
print("wrote winograd_payload.json, rank =", len(U))
