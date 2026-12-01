import math
from decimal import Decimal, getcontext

getcontext().prec = 80


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def norm2(a):
    return dot(a, a)


def vec_angle(u, v):
    cos_t = dot(u, v) / math.sqrt(norm2(u) * norm2(v))
    cos_t = max(-1.0, min(1.0, cos_t))
    return math.acos(cos_t)


def build_mesh(m):
    verts = {
        "S": (0, 0, 0),
        "T": (2 * m, 1, 1),
        "V_A": (m, 0, 0),
        "U_A": (m, -1, -1),
        "W_A": (m, -2, 1),
        "V_B": (m, 1, 0),
        "U_B": (m, 2, 0),
        "W_B": (m, 1, -1),
    }
    tris = [
        ("S", "W_A", "V_A"),
        ("T", "V_A", "W_A"),
        ("S", "V_A", "U_A"),
        ("T", "U_A", "V_A"),
        ("S", "U_A", "W_B"),
        ("T", "W_B", "U_A"),
        ("S", "W_B", "V_B"),
        ("T", "V_B", "W_B"),
        ("S", "V_B", "U_B"),
        ("T", "U_B", "V_B"),
    ]
    return verts, tris


def verify_manifold_and_saddles(verts, tris):
    edge_counts = {}
    for a, b, c in tris:
        area2 = norm2(cross(sub(verts[b], verts[a]), sub(verts[c], verts[a])))
        assert area2 > 0, f"Degenerate triangle {(a, b, c)}"
        for u, v in ((a, b), (b, c), (c, a)):
            key = tuple(sorted((u, v)))
            edge_counts[key] = edge_counts.get(key, 0) + 1

    v_cnt = len(verts)
    e_cnt = len(edge_counts)
    f_cnt = len(tris)
    chi = v_cnt - e_cnt + f_cnt
    assert v_cnt == 8 and e_cnt == 17 and f_cnt == 10 and chi == 1
    assert all(cnt in (1, 2) for cnt in edge_counts.values())
    boundary_edges = sum(1 for cnt in edge_counts.values() if cnt == 1)
    assert boundary_edges == 4

    s, t = verts["S"], verts["T"]
    va, ua, wa = verts["V_A"], verts["U_A"], verts["W_A"]
    vb, ub, wb = verts["V_B"], verts["U_B"], verts["W_B"]

    ang_a1 = vec_angle(sub(s, va), sub(ua, va)) + vec_angle(sub(ua, va), sub(t, va))
    ang_a2 = vec_angle(sub(s, va), sub(wa, va)) + vec_angle(sub(wa, va), sub(t, va))
    assert ang_a1 > math.pi and ang_a2 > math.pi

    ang_b1 = vec_angle(sub(s, vb), sub(ub, vb)) + vec_angle(sub(ub, vb), sub(t, vb))
    ang_b2 = vec_angle(sub(s, vb), sub(wb, vb)) + vec_angle(sub(wb, vb), sub(t, vb))
    assert ang_b1 > math.pi and ang_b2 > math.pi
    return (ang_a1, ang_a2, ang_b1, ang_b2)


def main():
    ties = 0
    inversions = 0
    correct = 0
    example = None

    for m in range(40000, 40500):
        verts, tris = build_mesh(m)
        s, t = verts["S"], verts["T"]
        va, vb = verts["V_A"], verts["V_B"]

        s_va2 = norm2(sub(va, s))
        va_t2 = norm2(sub(t, va))
        s_vb2 = norm2(sub(vb, s))
        vb_t2 = norm2(sub(t, vb))
        assert s_va2 == m * m
        assert va_t2 == m * m + 2
        assert s_vb2 == m * m + 1
        assert vb_t2 == m * m + 1

        dec_la = Decimal(s_va2).sqrt() + Decimal(va_t2).sqrt()
        dec_lb = Decimal(s_vb2).sqrt() + Decimal(vb_t2).sqrt()
        assert dec_lb > dec_la

        flt_la = math.sqrt(s_va2) + math.sqrt(va_t2)
        flt_lb = math.sqrt(s_vb2) + math.sqrt(vb_t2)

        if flt_la == flt_lb:
            ties += 1
        elif flt_la > flt_lb:
            inversions += 1
        else:
            correct += 1

        if example is None and flt_la >= flt_lb:
            angles = verify_manifold_and_saddles(verts, tris)
            bridge_lb = Decimal(m * m + 1).sqrt() + Decimal(m * m + 4).sqrt()
            assert bridge_lb > dec_lb > dec_la
            example = (m, dec_la, dec_lb, flt_la, flt_lb, bridge_lb, angles)

    assert ties + inversions > 0, "Expected IEEE-754 float64 precision collapse"
    m, dec_la, dec_lb, flt_la, flt_lb, bridge_lb, angles = example
    true_gap = dec_lb - dec_la
    ulp_val = math.ulp(flt_la)

    print("=== ARXC-30080 Quantitative Spec Audit Repro ===")
    print(f"Tested integer-coordinate 3D meshes M_m for m in [40000, 40499] (500 cases):")
    print(f"  Exact algebraic ground truth: L_A < L_B strictly in 500 / 500 cases")
    print(f"  IEEE-754 float64 false ties (L_A == L_B): {ties} / 500")
    print(f"  IEEE-754 float64 inversions (L_A > L_B): {inversions} / 500")
    print(f"  IEEE-754 float64 correct (L_A < L_B):    {correct} / 500")
    print(f"\nConcrete counterexample mesh M_{m} (8 vertices, 17 edges, 10 triangles, chi=1):")
    print(f"  Saddle angles at V_A: ({angles[0]:.6f}, {angles[1]:.6f}) rad (> pi = {math.pi:.6f})")
    print(f"  Saddle angles at V_B: ({angles[2]:.6f}, {angles[3]:.6f}) rad (> pi = {math.pi:.6f})")
    print(f"  Exact L_A (S -> V_A -> T) = {dec_la:.20f}")
    print(f"  Exact L_B (S -> V_B -> T) = {dec_lb:.20f}")
    print(f"  Bridge lower bound        = {bridge_lb:.20f}")
    print(f"  Exact gap (L_B - L_A)     = {true_gap:.6e}")
    print(f"  IEEE-754 float64 L_A      = {flt_la!r}")
    print(f"  IEEE-754 float64 L_B      = {flt_lb!r}")
    print(f"  IEEE-754 ULP at L_A       = {ulp_val:.6e} (gap is {float(true_gap) / ulp_val:.6f} ULP)")
    print("Conclusion: unspecified exact_numeric_verifier fails in float64, while exact")
    print("multi-segment comparisons invoke the open Sum-of-Square-Roots problem.")


if __name__ == "__main__":
    main()
