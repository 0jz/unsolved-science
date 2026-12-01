import math

def historical_fitness(t: float, s: float) -> float:
    """Baseline fitness / intrinsic growth rate r(T, S) in historical regime T in [0, 2], S in [0, 1]."""
    return 1.0 - 0.1 * t - 0.2 * s

def model_additive(t: float, s: float) -> float:
    """Extrapolates linearly from historical stressors without novel interaction terms."""
    return 1.0 - 0.1 * t - 0.2 * s

def model_collapse(t: float, s: float) -> float:
    """Identical on historical domain [0, 2] x [0, 1], exhibits synergistic collapse for T > 2, S > 1."""
    novel_t = max(0.0, t - 2.0)
    novel_s = max(0.0, s - 1.0)
    return model_additive(t, s) - 1.5 * (novel_t ** 2) * (novel_s ** 2)

def model_rescue(t: float, s: float) -> float:
    """Identical on historical domain [0, 2] x [0, 1], exhibits plastic/evolutionary facilitation for T > 2, S > 1."""
    novel_t = max(0.0, t - 2.0)
    novel_s = max(0.0, s - 1.0)
    return model_additive(t, s) + 0.8 * (novel_t ** 2) * (novel_s ** 2)

def rmse(preds: list[float], targets: list[float]) -> float:
    sq_err = sum((p - y) ** 2 for p, y in zip(preds, targets))
    return math.sqrt(sq_err / len(targets))

def main() -> None:
    # Dense historical grid across T in [0.0, 2.0] and S in [0.0, 1.0]
    hist_grid = [
        (0.2 * i, 0.1 * j)
        for i in range(11)
        for j in range(11)
    ]
    y_hist = [historical_fitness(t, s) for t, s in hist_grid]

    models = {
        "additive_persistence": model_additive,
        "synergistic_collapse": model_collapse,
        "evolutionary_rescue": model_rescue,
    }

    print("=== BIO-10075 Spec Audit Repro: Non-Identifiability & Unbounded Novel-Env Scope ===")
    print(f"Historical training/screening points evaluated: {len(hist_grid)} in T=[0,2], S=[0,1]")
    for name, fn in models.items():
        preds = [fn(t, s) for t, s in hist_grid]
        err = rmse(preds, y_hist)
        print(f"  Model '{name}': historical RMSE = {err:.6f}")

    # Single-stressor lab validation (T varies, S = 0.0) also fails to separate models
    single_stressor_lab = [(0.5 * k, 0.0) for k in range(9)]  # T up to 4.0, S fixed at 0
    print(f"\nSingle-stressor lab check (T in [0, 4], S=0; n={len(single_stressor_lab)}):")
    for name, fn in models.items():
        preds = [fn(t, s) for t, s in single_stressor_lab]
        y_single = [historical_fitness(t, s) for t, s in single_stressor_lab]
        err = rmse(preds, y_single)
        print(f"  Model '{name}': single-stressor lab RMSE = {err:.6f}")

    # Novel compound environment outside historical & single-stressor hulls: T=4.0, S=2.5
    t_novel, s_novel = 4.0, 2.5
    novel_preds = {name: fn(t_novel, s_novel) for name, fn in models.items()}
    print(f"\nNovel compound environment prediction at (T={t_novel}, S={s_novel}):")
    for name, val in novel_preds.items():
        regime = "PERSISTENCE/GROWTH (r > 0)" if val > 0 else "EXTINCTION/COLLAPSE (r < 0)"
        print(f"  Model '{name}': r = {val:+.4f} -> {regime}")

    spread = max(novel_preds.values()) - min(novel_preds.values())
    print(f"\nPrediction spread across indistinguishable models: {spread:.4f}")
    assert all(rmse([fn(t, s) for t, s in hist_grid], y_hist) == 0.0 for fn in models.values())
    assert novel_preds["additive_persistence"] > 0 and novel_preds["synergistic_collapse"] < 0
    print("VERIFIED: Unconstrained scope & missing OOD multi-stressor protocol allow mutually contradictory models to score 0.000000 RMSE on historical and single-stressor checks.")

if __name__ == "__main__":
    main()
