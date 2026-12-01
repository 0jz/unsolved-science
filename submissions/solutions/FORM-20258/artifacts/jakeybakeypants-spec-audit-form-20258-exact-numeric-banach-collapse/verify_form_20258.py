import itertools
import random
from fractions import Fraction


def norm_l1(vec):
    return sum(abs(c) for c in vec)


def min_multinorm(xs):
    return max(norm_l1(x) for x in xs)


def max_multinorm_l1(xs):
    d = len(xs[0])
    total = Fraction(0)
    for j in range(d):
        total += max(abs(x[j]) for x in xs)
    return total


def verify_multinorm_axioms(dim, n_samples=10):
    rng = random.Random(20258)
    for _ in range(n_samples):
        xs = [
            tuple(Fraction(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(dim))
            for _ in range(3)
        ]
        # (A1) Permutation invariance for n=3
        base = max_multinorm_l1(xs)
        for perm in itertools.permutations(xs):
            assert max_multinorm_l1(list(perm)) == base

        # (A2) Diagonal scaling with |alpha_i| <= 1
        alphas = [Fraction(rng.randint(-4, 4), 4) for _ in range(3)]
        scaled = [tuple(a * c for c in x) for a, x in zip(alphas, xs)]
        assert max_multinorm_l1(scaled) <= max(abs(a) for a in alphas) * base

        # (A3) Padding with zero
        zero = tuple(Fraction(0) for _ in range(dim))
        assert max_multinorm_l1(xs + [zero]) == base

        # (A4) Duplication invariance
        assert max_multinorm_l1(xs + [xs[-1]]) == base

        # Compatibility for n=1
        assert max_multinorm_l1([xs[0]]) == norm_l1(xs[0])


def demonstrate_finite_dim_multinorm_collapse():
    print("=== 1. Finite-Dimensional Multi-Norm Collapse (Exact Rational Arithmetic) ===")
    for dim in (1, 2, 3, 4):
        verify_multinorm_axioms(dim)

    rng = random.Random(42)
    dims = [1, 2, 4, 8]
    ns = [1, 2, 4, 8, 16, 32]
    for d in dims:
        basis = [
            tuple(Fraction(1 if i == j else 0) for j in range(d))
            for i in range(d)
        ]
        ratios = []
        for n in ns:
            xs_basis = [basis[i % d] for i in range(n)]
            r_basis = max_multinorm_l1(xs_basis) / min_multinorm(xs_basis)

            r_rand_max = Fraction(1)
            for _ in range(25):
                xs = [
                    tuple(Fraction(rng.randint(-6, 6), rng.randint(1, 5)) for _ in range(d))
                    for _ in range(n)
                ]
                m_val = min_multinorm(xs)
                if m_val > 0:
                    r_val = max_multinorm_l1(xs) / m_val
                    assert r_val <= d, f"Unexpected ratio {r_val} > {d}"
                    if r_val > r_rand_max:
                        r_rand_max = r_val
            ratios.append((n, int(r_basis), float(r_rand_max)))
        summary = ", ".join(f"n={n}: max_ratio={rb} (inf_dim={n})" for n, rb, _ in ratios)
        print(f"  dim={d}: {summary}")


def demonstrate_cone_normality_false_positive():
    print("\n=== 2. Finite-Dimensional Cone Normality False Positive in C^1([0,1]) ===")
    d_trunc = 3
    k_markov = 1 + 2 * (d_trunc ** 2)
    print(f"  Finite truncation P_{d_trunc} (dim={d_trunc + 1}): Markov normality bound K_{d_trunc} <= {k_markov}")

    for k in (1, 2, 3, 10, 20, 50, 100):
        grid = [Fraction(i, 4) for i in range(5)]
        f_vals = [t ** k for t in grid]
        g_vals = [Fraction(1) for _ in grid]
        assert all(Fraction(0) <= fv <= gv for fv, gv in zip(f_vals, g_vals))

        norm_g = Fraction(1)
        norm_fk = Fraction(1 + k)
        ratio = norm_fk / norm_g
        inside_trunc = k <= d_trunc
        exceeds_markov = ratio > k_markov
        print(
            f"  k={k:3d}: 0 <= t^{k} <= 1, ||t^{k}||_C1 / ||1||_C1 = {int(ratio):3d} "
            f"(in P_{d_trunc}: {str(inside_trunc):5s}, exceeds K_{d_trunc}={k_markov}: {exceeds_markov})"
        )


def main():
    demonstrate_finite_dim_multinorm_collapse()
    demonstrate_cone_normality_false_positive()
    print("\n=== Verdict ===")
    print("CONFIRMED: FORM-20258 pairs an unspecified multi-problem survey title with")
    print("tier1_formal + exact_numeric_verifier (pending). Exact finite-dimensional")
    print("numeric checks collapse all multi-norms to <= d * min_multinorm and make")
    print("non-normal ordered Banach algebra cones appear normal (K_D <= 1 + 2*D^2).")


if __name__ == "__main__":
    main()
