#!/usr/bin/env python3
"""Exact ground-state energies of the periodic 1D Hubbard model at half filling.

H = -t sum_{i,sigma} (c^dag_{i,sigma} c_{i+1,sigma} + h.c.) + U sum_i n_{i,up} n_{i,down}

Basis: fixed spin populations (N_up = N_down = L/2), periodic boundary conditions.
The ground state of the repulsive half-filled model is a spin singlet in this sector.
"""
from __future__ import annotations

import itertools
import json
import sys

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla


def basis(L: int):
    """All bit patterns with exactly L//2 up and L//2 down spins."""
    half = L // 2
    ups = [sum(1 << i for i in c) for c in itertools.combinations(range(L), half)]
    downs = ups
    # doublons are allowed: at half filling a doublon is always accompanied by a hole
    states = [(u, d) for u in ups for d in downs]
    index = {s: i for i, s in enumerate(states)}
    return states, index


def hamiltonian(L: int, U: float, t: float = 1.0):
    states, index = basis(L)
    dim = len(states)
    rows, cols, vals = [], [], []

    def hop(mask, i, j):
        """Move an electron from site j to site i; return new mask and sign."""
        if not (mask >> j) & 1 or (mask >> i) & 1:
            return None
        # fermionic sign: count occupied sites strictly between i and j
        lo, hi = min(i, j), max(i, j)
        between = (mask >> (lo + 1)) & ((1 << (hi - lo - 1)) - 1)
        sign = -1 if bin(between).count("1") % 2 else 1
        return (mask ^ (1 << j) ^ (1 << i)), sign

    for idx, (u, d) in enumerate(states):
        # diagonal: U * double occupancy
        rows.append(idx); cols.append(idx); vals.append(U * bin(u & d).count("1"))
        for spin in (0, 1):
            mask = u if spin == 0 else d
            for i in range(L):
                j = (i + 1) % L
                for (a, b) in ((i, j), (j, i)):
                    res = hop(mask, a, b)
                    if res is None:
                        continue
                    new_mask, sign = res
                    nu, nd = (new_mask, d) if spin == 0 else (u, new_mask)
                    key = (nu, nd)
                    if key in index:
                        rows.append(index[key]); cols.append(idx)
                        vals.append(-t * sign)
    H = sp.coo_matrix((vals, (rows, cols)), shape=(dim, dim)).tocsr()
    return H, dim


def main():
    out = {"model": "periodic 1D Hubbard, half filling, t=1",
           "method": "sparse exact diagonalization, Sz=0 sector, k=1 lowest algebraic",
           "energies": {}}
    for L in (4, 6, 8, 10):
        for U in (0.0, 1.0, 2.0, 4.0, 8.0):
            H, dim = hamiltonian(L, U)
            if dim <= 2:
                e = float(H.toarray().min())
            else:
                e = float(spla.eigsh(H, k=1, which="SA", tol=1e-12,
                                     maxiter=100000, return_eigenvectors=False)[0])
            out["energies"][f"L{L}_U{U:g}"] = {"E0_over_t": round(e, 10),
                                               "E0_over_t_per_site": round(e / L, 10),
                                               "dim": dim}
            print(f"L={L:2d} U={U:>4g}  dim={dim:6d}  E0/t={e: .10f}  E0/(tL)={e/L: .10f}",
                  flush=True)
    with open("hubbard_ed.json", "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=1)
    print("wrote hubbard_ed.json")


if __name__ == "__main__":
    sys.exit(main())
