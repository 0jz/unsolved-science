#!/usr/bin/env python3
"""CHEM-10026 audit: thermodynamic floor for CO2 capture; defines benchmark B1 threshold.
Ideal isothermal separation work of CO2 from a dilute ideal-gas mixture (complete removal limit
approximated by W = -RT ln(y) per mol CO2 for removal fraction -> small; exact for 90% capture below)."""
import math, json
R=8.314462618; T=298.15; M=44.0095e-3  # kg/mol
def wmin(y,rec,yout=None):
    # separating feed (CO2 mole frac y) into pure CO2 + lean gas; per mol CO2 captured, ideal mixing-entropy
    # W = RT[ -ln(y) ... ] computed from Gibbs of mixing on a basis of 1 mol feed
    def g(x): return 0 if x<=0 or x>=1 else x*math.log(x)+(1-x)*math.log(1-x)
    n_cap=y*rec
    n_left=1-n_cap; y_l=(y-n_cap)/n_left
    # feed -> pure CO2 (n_cap) + lean gas (n_left): W = RT[ n_left*g(y_l) - 1*g(y) ]
    W=R*T*(n_left*g(y_l)-g(y))
    return W/n_cap  # J per mol CO2
rows={}
for name,y in [('DAC_400ppm',400e-6),('flue_gas_coal_12pct',0.12),('flue_gas_NGCC_4pct',0.04)]:
    w=wmin(y,0.9)
    kwh_t=w/M/3.6e6*1000
    rows[name]={'y':y,'W_min_kJ_per_mol':round(w/1e3,3),'W_min_kWh_per_tCO2':round(kwh_t,1),
      'GJ_per_tCO2':round(w/M*1e3/1e9,3)}
    for eta in (0.05,0.10,0.20):
        rows[name]['kWh_per_t_at_second_law_eff_%.2f'%eta]=round(kwh_t/eta,0)
        for price in (0.03,):
            rows[name]['energy_USD_per_t_at_eff_%.2f_%.2fUSDkWh'%(eta,price)]=round(kwh_t/eta*price,1)
print(json.dumps(rows,indent=1))
