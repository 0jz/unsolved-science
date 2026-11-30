"""ASTR-10022 dead end: kinematic/transport timescale check of the "Voyager paradox".
Inputs (public values, approximate): V1 termination-shock crossing Dec 2004 at 94 AU;
heliopause crossing Aug 2012 at 121.6 AU. Stdlib only.
"""
AU = 1.495978707e11
YR = 365.25 * 86400
r_ts, r_hp = 94.0, 121.6
dt = 7.7  # years, Dec 2004 -> Aug 2012
v = (r_hp - r_ts) * AU / (dt * YR)
print(f"mean V1 speed TS->HP: {v/1e3:.2f} km/s ({(r_hp-r_ts)/dt:.2f} AU/yr)")
# Convective (solar wind) crossing time of the heliosheath after shock: wind drops ~ 400 -> ~130 km/s
for u in (400e3, 130e3, 100e3):
    print(f"convective time over {r_hp-r_ts:.1f} AU at u={u/1e3:.0f} km/s: {(r_hp-r_ts)*AU/u/YR:.2f} yr")
# diffusion time over L for kappa values (1e21..1e23 cm^2/s = 1e17..1e19 m^2/s)
L = (r_hp - r_ts) * AU
for k in (1e17, 1e18, 1e19):
    print(f"kappa={k:.0e} m^2/s: L^2/kappa = {L*L/k/YR:.2f} yr")
