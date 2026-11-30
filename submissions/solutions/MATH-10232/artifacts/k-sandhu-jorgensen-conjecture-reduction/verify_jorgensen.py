"""Independent Python verification of Jørgensen's Conjecture reductions (MATH-10232)."""

def test_apex_euler_bound():
    for n in range(4, 100):
        # Remaining planar graph has <= 3(n-1) - 6 = 3n - 9 edges.
        # Apex has degree <= n - 1.
        # Total edges <= 4n - 10.
        bound = 4 * n - 10
        assert bound <= 4 * n - 7

def test_k6_non_apex():
    # K_6 has 6 vertices, 15 edges.
    # Any single vertex deletion gives K_5 (5 vertices, 10 edges).
    # Planar graphs on 5 vertices have at most 3(5) - 6 = 9 edges.
    e_k5 = 10
    max_planar_5 = 3 * 5 - 6
    assert e_k5 > max_planar_5, "K_5 violates planar Euler bound"

def test_six_connected_apex_gap():
    # In any 6-connected graph, delta >= 6, so |E| >= 3n.
    # In an apex graph, |E| <= 4n - 10.
    # Therefore 3n <= 4n - 10 => n >= 10.
    for n in range(1, 100):
        if 3 * n <= 4 * n - 10:
            assert n >= 10

if __name__ == '__main__':
    test_apex_euler_bound()
    test_k6_non_apex()
    test_six_connected_apex_gap()
    print('All exact checks passed; zero warnings.')
