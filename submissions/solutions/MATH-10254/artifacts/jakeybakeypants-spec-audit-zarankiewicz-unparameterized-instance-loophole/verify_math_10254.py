import math, time

t0 = time.time()

def popcount_table(n):
    return [bin(x).count('1') for x in range(1 << n)]

def zarankiewicz(m, n, s, t):
    """Exact z(m,n;s,t): max edges in an m x n bipartite graph with no K_{s,t}
    (s rows sharing t common columns). Exhaustive DFS over row-multisets."""
    pc = popcount_table(n)
    masks = sorted(range(1 << n), key=lambda x: -pc[x])
    best = [0]
    def dfs(idx, depth, edges, levels):
        if edges > best[0]:
            best[0] = edges
        if depth == m:
            return
        for i in range(idx, len(masks)):
            r = masks[i]
            if edges + (m - depth) * pc[r] <= best[0]:
                break  # weights are non-increasing: nothing better further on
            ok = True
            for a in levels[s - 2]:
                if pc[a & r] >= t:
                    ok = False
                    break
            if not ok:
                continue
            new = [levels[0] + (r,)]
            for j in range(1, s - 1):
                new.append(levels[j] + tuple(a & r for a in levels[j - 1]))
            dfs(i, depth + 1, edges + pc[r], tuple(new))
    dfs(0, 0, 0, tuple(() for _ in range(s - 1)))
    return best[0]

# Known values from the literature (Guy's tables / Zarankiewicz)
known = {
    (2, 2, 2, 2): 3, (3, 3, 2, 2): 6, (4, 4, 2, 2): 9, (5, 5, 2, 2): 12,
    (4, 4, 3, 3): 13, (5, 5, 3, 3): 20,
}
print("Exact brute-force 'solutions' of the unparameterized Zarankiewicz statement:")
allok = True
for (m, n, s, t), val in known.items():
    z = zarankiewicz(m, n, s, t)
    kst = (n / 2) * (1 + math.sqrt(4 * n - 3)) if (s, t) == (2, 2) else None
    print(f"  z({m},{n};{s},{t}) = {z}  (literature {val})  match={z == val}"
          + (f"  KST-bound={kst:.2f}" if kst else ""))
    allok &= (z == val)

# Fano plane: 7x7 incidence matrix, 21 edges, K_{2,2}-free: a lower bound witness
lines = [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
rows = [sum(1 << c for c in L) for L in lines]
max_inter = max(bin(rows[i] & rows[j]).count('1') for i in range(7) for j in range(i + 1, 7))
edges = sum(bin(r).count('1') for r in rows)
print(f"Fano witness: edges={edges}, max pairwise row overlap={max_inter} (<2 => K_{{2,2}}-free)")
print(f"KST upper bound for n=7,s=t=2: {(7/2)*(1+math.sqrt(25)):.2f} -> exact numeric check of a graph certifies only a LOWER bound")

print("\nAll brute-force instances reproduce known values:", allok)
print("Statement fixes no (m,n,s,t): each instance above is an 'exact numeric verification with zero approximation',")
print("so a verifier following the stated criteria cannot distinguish solving a trivial/known instance from the open problem.")
print(f"elapsed {time.time()-t0:.2f}s")
