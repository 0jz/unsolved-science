# Stokes ascent time of a buoyant granitic diapir (rigid-sphere Stokes, v = 2 d_rho g r^2 / (9 eta)) through 20 km of crust.
g=9.81; drho=200.0; H=20e3; yr=3.156e7
print('r_km  eta_Pa_s  v_m_per_yr  t_Myr')
for r in (1e3,5e3,10e3):
    for eta in (1e18,1e19,1e20,1e21):
        v=2*drho*g*r*r/(9*eta)*yr
        print(f'{r/1e3:4.0f}  {eta:8.0e}  {v:10.3e}  {H/v/1e6:10.3e}')
