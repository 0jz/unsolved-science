from collections import deque
from math import lcm


def compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def invert(p):
    inv = [0] * len(p)
    for i, val in enumerate(p):
        inv[val] = i
    return tuple(inv)


def perm_order(p):
    visited = [False] * len(p)
    order = 1
    for i in range(len(p)):
        if not visited[i]:
            cycle_len = 0
            j = i
            while not visited[j]:
                visited[j] = True
                j = p[j]
                cycle_len += 1
            order = lcm(order, cycle_len)
    return order


def generate_subgroup(gens, degree):
    ident = tuple(range(degree))
    seen = {ident}
    queue = deque([ident])
    all_gens = list(gens) + [invert(g) for g in gens]
    while queue:
        cur = queue.popleft()
        for g in all_gens:
            nxt = compose(g, cur)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return seen


def has_reflexibility_automorphism(gens, target_images, degree):
    ident = tuple(range(degree))
    rho = {ident: ident}
    queue = deque([ident])
    while queue:
        cur = queue.popleft()
        cur_img = rho[cur]
        for s, t in zip(gens, target_images):
            nxt = compose(s, cur)
            nxt_img = compose(t, cur_img)
            if nxt not in rho:
                rho[nxt] = nxt_img
                queue.append(nxt)
            elif rho[nxt] != nxt_img:
                return False, len(rho)
    return len(set(rho.values())) == len(rho), len(rho)


def build_torus_map(b, c):
    norm_sq = b * b + c * c

    def reduce_pt(x, y):
        u = b * x + c * y
        w = -c * x + b * y
        k1 = u // norm_sq
        k2 = w // norm_sq
        return (x - k1 * b + k2 * c, y - k1 * c - k2 * b)

    origin = reduce_pt(0, 0)
    verts = [origin]
    vert_to_idx = {origin: 0}
    q = deque([origin])
    steps = ((1, 0), (0, 1), (-1, 0), (0, -1))
    while q:
        vx, vy = q.popleft()
        for dx, dy in steps:
            nxt = reduce_pt(vx + dx, vy + dy)
            if nxt not in vert_to_idx:
                vert_to_idx[nxt] = len(verts)
                verts.append(nxt)
                q.append(nxt)

    num_v = len(verts)
    assert num_v == norm_sq
    num_darts = 4 * num_v
    s1 = [0] * num_darts
    s2 = [0] * num_darts
    for v_idx, (vx, vy) in enumerate(verts):
        for d in range(4):
            dx, dy = steps[(d + 1) % 4]
            nv = vert_to_idx[reduce_pt(vx + dx, vy + dy)]
            s1[4 * v_idx + d] = 4 * nv + ((d + 3) % 4)
            s2[4 * v_idx + d] = 4 * v_idx + ((d - 1) % 4)
    return num_v, tuple(s1), tuple(s2)


def main():
    print("=== FORM-20142 Quantitative Spec Audit ===")
    # 1. Toroidal {4,4}_{5,0} vs {4,4}_{4,3}: identical exact numeric invariants
    #    yet opposite chirality status.
    results = []
    for b, c in ((5, 0), (4, 3)):
        num_v, s1, s2 = build_torus_map(b, c)
        deg = 4 * num_v
        grp = generate_subgroup([s1, s2], deg)
        g1 = generate_subgroup([s1], deg)
        g2 = generate_subgroup([s2], deg)
        is_reflexible, visited = has_reflexibility_automorphism(
            [s1, s2], [invert(s1), compose(compose(s1, s1), s2)], deg
        )
        assert perm_order(s1) == 4 and perm_order(s2) == 4
        assert perm_order(compose(s1, s2)) == 2
        assert len(g1 & g2) == 1
        results.append((b, c, num_v, 2 * num_v, num_v, len(grp), is_reflexible))
        print(
            f"Map {{4,4}}_{{{b},{c}}}: Schlafli={{4,4}}, (V,E,F)=({num_v},{2*num_v},{num_v}), "
            f"|G+|={len(grp)}, |<s1>^<s2>|={len(g1 & g2)}, reflexible={is_reflexible} (checked {visited})"
        )

    assert results[0][2:6] == results[1][2:6]
    assert results[0][6] is True and results[1][6] is False
    print("-> Exact numeric collision: {4,4}_{5,0} (regular) and {4,4}_{4,3} (chiral) match on all scalar invariants.")

    # 2. Rank-4 A_5 triple: passes chiral rotation relations, rank-3 intersections,
    #    and non-reflexibility, yet fails rank-4 intersection condition.
    s1 = (1, 2, 3, 4, 0)
    s2 = (4, 1, 0, 3, 2)
    s3 = (1, 2, 0, 3, 4)
    deg = 5
    assert perm_order(s1) == 5 and perm_order(s2) == 3 and perm_order(s3) == 3
    assert perm_order(compose(s1, s2)) == 2
    assert perm_order(compose(s2, s3)) == 2
    assert perm_order(compose(compose(s1, s2), s3)) == 2

    g_all = generate_subgroup([s1, s2, s3], deg)
    g1 = generate_subgroup([s1], deg)
    g2 = generate_subgroup([s2], deg)
    g3 = generate_subgroup([s3], deg)
    g12 = generate_subgroup([s1, s2], deg)
    g23 = generate_subgroup([s2, s3], deg)
    is_reflexible, _ = has_reflexibility_automorphism(
        [s1, s2, s3], [invert(s1), compose(compose(s1, s1), s2), s3], deg
    )
    inter_12_23 = len(g12 & g23)
    assert len(g_all) == 60
    assert len(g1 & g2) == 1 and len(g2 & g3) == 1
    assert is_reflexible is False
    assert inter_12_23 == 12 and len(g2) == 3
    print(
        f"Rank-4 A5 triple: Schlafli_orders=(5,3,3), |G+|={len(g_all)}, "
        f"reflexible={is_reflexible}, |<s1>^<s2>|={len(g1 & g2)}, |<s2>^<s3>|={len(g2 & g3)}, "
        f"|<s1,s2>^<s2,s3>|={inter_12_23} != |<s2>|={len(g2)}"
    )
    print("-> Intersection condition fails (12 != 3): group passes local chiral checks yet is NOT a chiral 4-polytope.")


if __name__ == "__main__":
    main()
