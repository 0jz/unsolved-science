"""ARXP-30033, open problem 2 (Korepin & Patu, cond-mat/0701491): limiting block entropy S(inf)
of the XXZ chain in the gapped antiferromagnetic regime.

Closed form from the corner transfer matrix (Peschel, Kaulke, Legeza, Ann. Phys. 8 (1999) 153,
cond-mat/9810174; Calabrese & Cardy, J. Stat. Mech. (2004) P06002, hep-th/0405152, Sec. on XXZ):
H_CTM = sum_{j>=0} 2 j eps n_j, eps = arccosh|Delta|, so one cut of the infinite chain in a
symmetry-broken (Neel-like) ground state has entropy
    S_cut = sum_{j>=1} [ ln(1 + e^{-2 j eps}) + 2 j eps / (e^{2 j eps} + 1) ],
and a block of n spins with n -> infinity has two independent cuts:
    S(inf) = 2 S_cut   (+ ln 2 for the spin-flip-symmetric ground state).

This script checks the formula against exact diagonalization of open chains,
H = sum_i Sx Sx + Sy Sy + D Sz Sz with D = |Delta| > 1 (Korepin's H = -sum(sx sx + sy sy + Delta sz sz),
Delta < -1, is the same chain after rotating every other spin by pi about z).
The symmetry-broken state is (psi0 +/- psi1)/sqrt2 from the two lowest Sz=0 states.
Deterministic (Lanczos tol 1e-13). Runtime about a minute. Requires numpy, scipy.
"""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla

def ctm_cut(D, jmax=2000):
    eps = np.arccosh(D)
    e = 2 * eps * np.arange(1, jmax)
    return float(np.sum(np.log1p(np.exp(-e)) + e * np.exp(-e) / (1 + np.exp(-e))))

def ground_pair(L, D):
    states = np.array([s for s in range(1 << L) if bin(s).count('1') == L // 2])
    idx = {int(s): i for i, s in enumerate(states)}
    rows, cols, vals = [], [], []
    for i, s in enumerate(states):
        s = int(s); diag = 0.0
        for j in range(L - 1):
            a, b = (s >> j) & 1, (s >> (j + 1)) & 1
            diag += D * (0.25 if a == b else -0.25)
            if a != b:
                rows.append(idx[s ^ (1 << j) ^ (1 << (j + 1))]); cols.append(i); vals.append(0.5)
        rows.append(i); cols.append(i); vals.append(diag)
    H = sp.csr_matrix((vals, (rows, cols)), shape=(len(states),) * 2)
    v0 = np.ones(len(states)) / np.sqrt(len(states))
    w, v = sla.eigsh(H, k=2, which='SA', tol=1e-13, v0=v0)
    o = np.argsort(w)
    return states, v[:, o[0]], v[:, o[1]], w[o[1]] - w[o[0]]

def full_vector(states, psi, L):
    f = np.zeros(1 << L); f[states] = psi; return f

def entropy_of(M):
    p = np.linalg.svd(M, compute_uv=False) ** 2; p = p[p > 1e-15]
    return float(-(p * np.log(p)).sum())

def cut_entropy(f, L, l):  # sites 0..l-1 vs rest
    return entropy_of(f.reshape(1 << (L - l), 1 << l).T)

def block_entropy(f, L, a, n):  # block = sites a..a+n-1
    t = f.reshape(1 << (L - a - n), 1 << n, 1 << a)          # (right, block, left)
    M = np.transpose(t, (1, 0, 2)).reshape(1 << n, -1)
    return entropy_of(M)

if __name__ == "__main__":
    print("D      L   gap        S_cut(ED)     S_cut(CTM)    diff       S_block(n=6,ED) 2*S_cut(CTM)  diff")
    for D in (3.0, 4.0, 5.0, 8.0):
        for L in (16, 20):
            states, p0, p1, gap = ground_pair(L, D)
            best = None
            for sgn in (1, -1):
                f = full_vector(states, (p0 + sgn * p1) / np.sqrt(2), L)
                sc = cut_entropy(f, L, L // 2)
                if best is None or sc < best[0]:
                    best = (sc, block_entropy(f, L, (L - 6) // 2, 6))
            sc, sb = best; c = ctm_cut(D)
            print(f"{D:<6} {L:<3} {gap:.2e}  {sc:.10f}  {c:.10f}  {sc-c:+.1e}   {sb:.10f}  {2*c:.10f}  {sb-2*c:+.1e}", flush=True)
