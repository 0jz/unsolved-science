#!/usr/bin/env python3
"""The cosmological lithium problem: pulls and why retuning eta cannot fix it.

Prediction: BBN at the CMB baryon density, 7Li/H = (4.94 +- 0.72)e-10
(Fields & Olive 2022).  Observation: Spite plateau, (1.6 +- 0.3)e-10.
D/H and Yp are used as the joint constraint because a baryon-density shift
moves 7Li as eta^2 and D/H as eta^-1.6.
"""
import numpy as np

pred_li, obs_li = 4.94e-10, 1.6e-10
sig_pred_li, sig_obs_li = 0.72e-10, 0.3e-10

pred_d, obs_d = 2.60e-5, 2.527e-5
sig_pred_d, sig_obs_d = 0.10e-5, 0.030e-5

pred_y, obs_y = 0.2467, 0.2465
sig_pred_y, sig_obs_y = 0.0006, 0.0034


def pull(p, o, sp, so):
    return abs(p - o) / np.hypot(sp, so)


if __name__ == "__main__":
    ratio = pred_li / obs_li
    print(f"7Li/H prediction {pred_li:.2e} +- {sig_pred_li:.2e}")
    print(f"7Li/H observation {obs_li:.2e} +- {sig_obs_li:.2e}")
    print(f"ratio = {ratio:.2f}, deficit = {np.log10(ratio):.2f} dex, "
          f"pull = {pull(pred_li, obs_li, sig_pred_li, sig_obs_li):.2f} sigma")
    print(f"D/H pull  = {pull(pred_d, obs_d, sig_pred_d, sig_obs_d):.2f} sigma")
    print(f"Yp  pull  = {pull(pred_y, obs_y, sig_pred_y, sig_obs_y):.2f} sigma")
    print()
    # eta test: 7Li ~ eta^2, D ~ eta^-1.6
    eta_shift = ratio ** 0.5
    d_new = pred_d * eta_shift ** -1.6
    print(f"to lower 7Li by {ratio:.2f}x, eta must drop by {eta_shift:.2f}x")
    print(f"then D/H becomes {d_new:.2e} vs observed {obs_d:.2e} "
          f"({pull(d_new, obs_d, sig_pred_d, sig_obs_d):.1f} sigma)")
    print()
    # what lithium depletion would be needed at fixed eta
    print(f"required 7Li reduction at fixed eta: {ratio:.2f}x "
          f"({np.log10(ratio):.2f} dex)")
    print("7Li is made as 7Be via 3He(alpha,gamma)7Be, so any nuclear fix must")
    print("change that rate or the 7Be destruction channels without moving D/H.")
