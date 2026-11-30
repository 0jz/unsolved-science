#!/usr/bin/env python3
"""B+ -> tau+ nu: SM prediction vs the current measurements.

The 2010-era entries quoted a 2.5 sigma excess; the 2025 Belle II measurement
has moved onto the prediction.  Also computes the charged-Higgs factor that a
new-physics claim has to fit.
"""
import numpy as np

SM = [(0.79, 0.08), (0.84, 0.11)]          # x10^-4
BELLE2_2025 = (1.24, np.hypot(0.41, 0.19))  # x10^-4
WA = (1.09, 0.24)                           # x10^-4, world average


def pull(x, s, y, t):
    return abs(x - y) / np.hypot(s, t)


if __name__ == "__main__":
    print(f"Belle II 2025: {BELLE2_2025[0]:.2f} +- {BELLE2_2025[1]:.2f} (x1e-4)")
    print(f"world average: {WA[0]:.2f} +- {WA[1]:.2f} (x1e-4)")
    for sm, se in SM:
        print(f"SM {sm:.2f} +- {se:.2f}: pull vs Belle II = "
              f"{pull(BELLE2_2025[0], BELLE2_2025[1], sm, se):.2f} sigma, "
              f"vs world average = {pull(WA[0], WA[1], sm, se):.2f} sigma")
    print()
    # charged Higgs: BR = BR_SM * (1 - tan^2(beta) m_B^2 / m_H^2)^2
    mB = 5.279
    for tanb in (1, 5, 10, 30, 50):
        for mH in (100, 300, 500):
            f = (1 - tanb ** 2 * mB ** 2 / mH ** 2) ** 2
            if tanb == 1 or tanb == 30:
                print(f"tan(beta)={tanb:2d} m_H={mH:3d} GeV: factor={f:7.3f}, "
                      f"BR={0.79 * f:6.3f} (x1e-4)")
