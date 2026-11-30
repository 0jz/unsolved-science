import math, json
# Parker alpha-omega dynamo wave, local plane-wave dispersion: omega = sqrt(alpha*G*k/2)*(1+i) - eta*k^2 (i.e. growth+oscillation)
YR=3.15576e7; RS=6.957e8
def growth(aG,eta,k): return math.sqrt(abs(aG)*k/2)-eta*k*k
def period(aG,eta,k): return 2*math.pi/math.sqrt(abs(aG)*k/2)
k=1/(0.1*RS)  # wavelength scale 0.1 Rsun (assumed)
target=22*YR
out={'k_per_m':k}
# Fit 1: pick eta, solve alphaG so period=22yr
fits=[]
for eta in (1e7,1e8,1e9):
    w=2*math.pi/target; aG=2*w*w/k           # sqrt(aG k/2)=w
    out['eta=%g'%eta]={'alphaG_s-2':aG,'growth_rate_per_yr':growth(aG,eta,k)*YR,'critical_alphaG':2*eta**2*k**3}
    out['eta=%g'%eta]['supercritical']=aG>2*eta**2*k**3
# degeneracy: same 22 yr period for any growth sign by choosing eta
print(json.dumps(out,indent=1))
json.dump(out,open('submissions/solutions/ASTR-10013/artifacts/jakeybakeypants-audit-astr-10013-results.json','w'),indent=1)
