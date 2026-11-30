"""INFO-10002 spec audit: the 'known cases' of broadcast capacity are model-dependent.
Computes, for the degraded binary-symmetric broadcast channel BSC(p1)->BSC(p2), p1<p2,
the exact superposition-coding capacity region boundary and compares to time sharing.
Shows capacity region is a curve (set), not a scalar, so exact_numeric_verifier has no single number."""
import json, math
def h(x): return 0.0 if x in (0,1) else -x*math.log2(x)-(1-x)*math.log2(1-x)
def conv(a,b): return a*(1-b)+(1-a)*b
p1,p2=0.1,0.2
pts=[]
N=1000
for i in range(N+1):
    a=0.5*i/N  # crossover of cloud-to-satellite
    R2=1-h(conv(a,p2))        # cloud (weak receiver)
    R1=h(conv(a,p1))-h(p1)    # satellite refinement for strong receiver... via degradedness
    pts.append((R1,R2))
# time sharing between (C1,0) and (0,C2)
C1,C2=1-h(p1),1-h(p2)
gaps=[]
for R1,R2 in pts:
    if C1>0:
        ts_R2=C2*(1-R1/C1)
        gaps.append(R2-ts_R2)
res={"p1":p1,"p2":p2,"C1":C1,"C2":C2,
 "corner_a0":pts[0],"corner_a_half":pts[-1],
 "max_gain_over_time_sharing_bits":max(gaps),
 "min_gain":min(gaps),"n_points":len(pts),
 "sum_rate_scalar_values_distinct":sorted({round(r1+r2,6) for r1,r2 in pts[::100]})}
print(json.dumps(res,indent=1))
