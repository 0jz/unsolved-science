import math, json
# Idealised eversion-robot tip force: F_tip = P*pi*r^2 (pressure on the everting tip cross-section), minus an assumed material
# eversion-resistance force F0 (assumed constant, a free parameter). Contact pressure on wall = F_net / contact area (assumed disc, radius r).
out={}
rows=[]
for r_mm in (5,10,15):
    for P_kPa in (2,5,10,20):
        r=r_mm/1000;P=P_kPa*1000
        F=P*math.pi*r*r
        for F0 in (0.0,0.3):
            Fn=F-F0
            rows.append({'r_mm':r_mm,'P_kPa':P_kPa,'F0_N':F0,'tip_force_N':round(F,3),'net_N':round(Fn,3),'grows':Fn>0,'tip_contact_pressure_kPa':round(max(Fn,0)/(math.pi*r*r)/1000,3)})
out['rows']=rows
# threshold pressure for growth is F0/(pi r^2)
out['growth_threshold_kPa']={('r=%dmm,F0=0.3N'%m):round(0.3/(math.pi*(m/1000)**2)/1000,3) for m in (5,10,15)}
out['note']='Net tip contact pressure equals P - F0/(pi r^2): independent of radius only when F0=0; a design can be gentle (low contact pressure) yet barely above threshold.'
print(json.dumps(out['growth_threshold_kPa']))
print(json.dumps([x for x in rows if x['r_mm']==10 and x['F0_N']==0.3]))
json.dump(out,open('submissions/solutions/ARXC-30133/artifacts/jakeybakeypants-audit-arxc-30133-results.json','w'),indent=1)
