import math
import random
import statistics


def simulate_ecosystem(seed=42, n_patches=30, patch_size=20, generations=60, dispersal="global"):
    rng = random.Random(seed)
    patches = []
    for g in range(n_patches):
        z_center = 0.1 + 0.8 * (g / (n_patches - 1))
        individuals = [min(1.0, max(0.0, z_center + rng.gauss(0.0, 0.15))) for _ in range(patch_size)]
        patches.append(individuals)

    e_abiotic_list = []
    e_biotic_list = []
    e_state = [0.0 for _ in range(n_patches)]
    e_abio = 0.0

    first_gen_metrics = None
    history_z = []

    for gen in range(generations):
        noise_gen = rng.gauss(0.0, 0.12)
        e_abio = 0.5 * e_abio + 0.6 + noise_gen
        e_abiotic_list.append(e_abio)

        patch_means_z = []
        patch_means_w = []
        within_covs = []
        all_z = []
        all_w = []
        patch_individuals_w = []

        for g in range(n_patches):
            z_vals = patches[g]
            z_mean = statistics.mean(z_vals)
            for _ in range(5):
                e_state[g] = 0.5 * e_state[g] + 0.6 + noise_gen - 0.6 * z_mean
            e_biotic_list.append(e_state[g])

            stabilization = math.exp(-(e_state[g] ** 2))
            w_vals = [max(0.01, 1.0 + 1.2 * stabilization - 0.45 * z) for z in z_vals]
            w_mean = statistics.mean(w_vals)

            patch_means_z.append(z_mean)
            patch_means_w.append(w_mean)
            patch_individuals_w.append(w_vals)

            cov_within = sum((w - w_mean) * (z - z_mean) for w, z in zip(w_vals, z_vals)) / patch_size
            within_covs.append(cov_within)
            all_z.extend(z_vals)
            all_w.extend(w_vals)

        grand_z = statistics.mean(all_z)
        grand_w = statistics.mean(all_w)
        history_z.append(grand_z)

        cov_between = sum((wg - grand_w) * (zg - grand_z) for wg, zg in zip(patch_means_w, patch_means_z)) / n_patches
        mean_within_cov = statistics.mean(within_covs)
        total_delta_z = (cov_between + mean_within_cov) / grand_w

        if gen == 0:
            first_gen_metrics = {
                "cov_between": cov_between,
                "mean_within_cov": mean_within_cov,
                "delta_z": total_delta_z,
                "mean_z": grand_z,
            }

        if dispersal == "global":
            total_w = sum(all_w)
            probs = [w / total_w for w in all_w]
            cdf = []
            acc = 0.0
            for p in probs:
                acc += p
                cdf.append(acc)
            cdf[-1] = 1.0
            new_pool = []
            for _ in range(n_patches * patch_size):
                u = rng.random()
                lo, hi = 0, len(cdf) - 1
                while lo < hi:
                    mid = (lo + hi) // 2
                    if cdf[mid] < u:
                        lo = mid + 1
                    else:
                        hi = mid
                parent_z = all_z[lo]
                new_pool.append(min(1.0, max(0.0, parent_z + rng.gauss(0.0, 0.02))))
            patches = [new_pool[g * patch_size : (g + 1) * patch_size] for g in range(n_patches)]
        else:
            total_pw = sum(patch_means_w)
            p_probs = [pw / total_pw for pw in patch_means_w]
            p_cdf = []
            acc = 0.0
            for p in p_probs:
                acc += p
                p_cdf.append(acc)
            p_cdf[-1] = 1.0
            new_patches = []
            for _ in range(n_patches):
                u = rng.random()
                lo, hi = 0, len(p_cdf) - 1
                while lo < hi:
                    mid = (lo + hi) // 2
                    if p_cdf[mid] < u:
                        lo = mid + 1
                    else:
                        hi = mid
                parent_patch = patches[lo]
                pw_vals = patch_individuals_w[lo]
                w_sum = sum(pw_vals)
                i_probs = [w / w_sum for w in pw_vals]
                i_cdf = []
                i_acc = 0.0
                for p in i_probs:
                    i_acc += p
                    i_cdf.append(i_acc)
                i_cdf[-1] = 1.0
                child_patch = []
                for _ in range(patch_size):
                    iu = rng.random()
                    ilo, ihi = 0, len(i_cdf) - 1
                    while ilo < ihi:
                        imid = (ilo + ihi) // 2
                        if i_cdf[imid] < iu:
                            ilo = imid + 1
                        else:
                            ihi = imid
                    child_patch.append(min(1.0, max(0.0, parent_patch[ilo] + rng.gauss(0.0, 0.02))))
                new_patches.append(child_patch)
            patches = new_patches

    mse_abiotic = statistics.mean([e * e for e in e_abiotic_list])
    mse_biotic = statistics.mean([e * e for e in e_biotic_list])
    homeostasis_index = 1.0 - (mse_biotic / mse_abiotic)
    late_mse_abio = statistics.mean([e * e for e in e_abiotic_list[-10:]])
    late_mse_bio = statistics.mean([e * e for e in e_biotic_list[-10 * n_patches :]])
    late_homeostasis = 1.0 - (late_mse_bio / late_mse_abio)

    return {
        "first_gen": first_gen_metrics,
        "initial_z": history_z[0],
        "final_z": history_z[-1],
        "delta_z_total": history_z[-1] - history_z[0],
        "homeostasis_overall": homeostasis_index,
        "homeostasis_late": late_homeostasis,
    }


def main():
    global_res = simulate_ecosystem(seed=42, dispersal="global")
    budding_res = simulate_ecosystem(seed=42, dispersal="budding")

    print("=== BIO-10081 Spec Audit Quantitative Proof ===")
    print(
        f"[1] Ambiguity of 'superorganism' criterion on IDENTICAL global-dispersal ecosystem:\n"
        f"    Gen-0 Price between-group Cov(W_g, Z_g) = {global_res['first_gen']['cov_between']:+.5f} (> 0 => supports 'superorganism')\n"
        f"    Gen-0 Price within-group Cov(w_i, z_i)  = {global_res['first_gen']['mean_within_cov']:+.5f} (< 0 => individual cheating)\n"
        f"    Cumulative Homeostasis Index (1 - MSE_bio/MSE_abio) = {global_res['homeostasis_overall']:.3f} (> 0.50 => passes physiological homeostasis screen)\n"
        f"    Long-term Trait Evolution (Z_final - Z_init) = {global_res['delta_z_total']:+.3f} (collapses from {global_res['initial_z']:.3f} to {global_res['final_z']:.3f}; late homeostasis = {global_res['homeostasis_late']:.3f} => supports 'collection of organisms')"
    )
    print(
        f"[2] Contrast with MLS2 collective-budding ecosystem (true group heritability):\n"
        f"    Long-term Trait Evolution (Z_final - Z_init) = {budding_res['delta_z_total']:+.3f} (rises from {budding_res['initial_z']:.3f} to {budding_res['final_z']:.3f}; late homeostasis = {budding_res['homeostasis_late']:.3f})"
    )

    n_planets = 1
    df_planetary_selection = n_planets - 1
    print(
        f"[3] Planetary unit-of-selection N=1 unidentifiability:\n"
        f"    Observed biospheres N = {n_planets}, degrees of freedom (N - 1) = {df_planetary_selection}\n"
        f"    Between-planet Price covariance Cov(W_planet, Z_planet) is undefined (0/0 denominator); cannot be confirmed under tier3_hybrid_lab."
    )

    assert global_res["first_gen"]["cov_between"] > 0.0
    assert global_res["first_gen"]["mean_within_cov"] < 0.0
    assert global_res["delta_z_total"] < -0.20
    assert budding_res["delta_z_total"] > 0.20
    assert df_planetary_selection == 0
    print("ALL AUDIT ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
