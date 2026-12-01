from fractions import Fraction
import math


def sq_dist(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


def main():
    print("=== FORM-20363 Spec Audit Repro ===")

    # 1. Exact-zero verifier vs. continuous-time asymptotic convergence (C4 consensus)
    # Laplacian L for 4-cycle has eigenvalues lambda_2 = 2 and lambda_4 = 4.
    t_horizon = 10.0
    lambda_2 = 2.0
    cont_residual = math.exp(-lambda_2 * t_horizon) * math.sqrt(2.0)
    print(f"[1] Continuous-time C4 consensus residual at T={t_horizon}s: {cont_residual:.6e} (> 0)")
    assert cont_residual > 0.0

    # Discrete Euler step e_{k+1} = (I - dt * L) e_k tuned to annihilate lambda_2 = 2 in 1 step
    dt_tuned = Fraction(1, 2)
    factor_mode2 = Fraction(1, 1) - dt_tuned * 2
    factor_mode4 = Fraction(1, 1) - dt_tuned * 4
    print(f"[1b] Tuned Euler dt={dt_tuned}: mode2 factor={factor_mode2}, mode4 factor={factor_mode4}")
    assert factor_mode2 == 0 and abs(factor_mode4) == 1

    # Slightly larger step dt=3/5 diverges on mode4 while remaining finite-step rational
    dt_bad = Fraction(3, 5)
    mode4_amp_10 = abs((Fraction(1, 1) - dt_bad * 4) ** 10)
    print(f"[1c] Euler dt={dt_bad} mode4 amplitude at step 10: {float(mode4_amp_10):.4f} (diverges)")
    assert mode4_amp_10 > 10

    # 2. Distance-based formation flip ambiguity and collision exploit (exact Fraction arithmetic)
    # Unit square targets: d12^2=1, d23^2=1, d34^2=1, d41^2=1, diagonal d13^2=2
    target_sq = {
        (0, 1): Fraction(1),
        (1, 2): Fraction(1),
        (2, 3): Fraction(1),
        (3, 0): Fraction(1),
        (0, 2): Fraction(2),
    }
    # Folded configuration places robot 4 on top of robot 2
    folded = [
        (Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0)),
        (Fraction(1), Fraction(1)),
        (Fraction(1), Fraction(0)),
    ]
    max_edge_err = max(abs(sq_dist(folded[i], folded[j]) - val) for (i, j), val in target_sq.items())
    collision_dist_sq = sq_dist(folded[1], folded[3])
    print(f"[2] Folded square max squared-distance error: {max_edge_err}, d^2(r2, r4)={collision_dist_sq}")
    assert max_edge_err == 0 and collision_dist_sq == 0

    # 3. Actuation-free teleportation vs. bounded-velocity physical lower bound
    # Starting at (0, 1) heading along +x toward target (0, 0) with |v| <= 1, T = 0.5s:
    v_max = 1.0
    horizon = 0.5
    dist_init = 1.0
    min_physical_err = max(0.0, dist_init - v_max * horizon)
    print(f"[3] Bounded-speed (|v|<={v_max}) min error at T={horizon}s: {min_physical_err:.4f} (> 0)")
    assert min_physical_err == 0.5
    print("ALL LOOPHOLES QUANTITATIVELY CONFIRMED.")


if __name__ == "__main__":
    main()
