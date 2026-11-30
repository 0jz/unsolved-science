import math, json
# Offline audit: radiogenic heat decay (McDonough&Sun-style BSE ~20 TW today) and Gough faint-young-Sun.
hl={'U238':4.468,'U235':0.704,'Th232':14.05,'K40':1.248}  # Gyr
h0={'U238':7.5,'U235':0.3,'Th232':8.6,'K40':3.6}  # TW today (assumed split, sums 20.0)
def H(t_ago): return sum(h0[k]*2**(t_ago/hl[k]) for k in h0)
out={'H_today_TW':round(H(0),2),'H_4p5Gya_TW':round(H(4.5),2),'H_3Gya_TW':round(H(3.0),2)}
out['ratio_4p5Ga_over_today']=round(H(4.5)/H(0),2)
# Urey ratio sensitivity: surface heat flow 46 TW (Jaupart) fixed
for q in (44,47,49):
    out['Urey_today_Q%d'%q]=round(H(0)/q,3)
# sensitivity: +-30% on radiogenic budget -> range of H today/Urey
out['Urey_range_for_H_14_to_26TW_Q47']=[round(14/47,2),round(26/47,2)]
L=lambda t_ago:1/(1+0.4*(1-(4.57-t_ago)/4.57)) if False else 1/(1+0.4*(1-(4.57-t_ago)/4.57))
# Gough: L=L0/(1+0.4(1-t/t0)), t age of Sun
Lg=lambda age:1/(1+0.4*(1-age/4.57))
out['L_over_L0_at_4p0Ga']=round(Lg(0.57),3)
out['L_over_L0_at_2p3Ga_snowball']=round(Lg(2.27),3)
out['L_over_L0_at_0p7Ga_snowball']=round(Lg(3.87),3)
print(json.dumps(out,indent=1))
json.dump(out,open('submissions/solutions/GEO-10002/artifacts/jakeybakeypants-audit-geo-10002-results.json','w'),indent=1)
