import json
# Exact deterministic iterated PD (T=5,R=3,P=1,S=0), 200 rounds, round-robin incl. self-play.
PAY={('C','C'):(3,3),('C','D'):(0,5),('D','C'):(5,0),('D','D'):(1,1)}
def alld(h,o): return 'D'
def allc(h,o): return 'C'
def tft(h,o): return o[-1] if o else 'C'
def grim(h,o): return 'D' if 'D' in o else 'C'
S={'ALLD':alld,'ALLC':allc,'TFT':tft,'GRIM':grim}
def play(a,b,n=200):
    ha,hb=[],[];sa=sb=0
    for _ in range(n):
        x=S[a](ha,hb);y=S[b](hb,ha);p=PAY[(x,y)];sa+=p[0];sb+=p[1];ha.append(x);hb.append(y)
    return sa,sb
names=list(S);M={a:{b:play(a,b)[0] for b in names} for a in names}
def rank(pop):
    tot={a:sum(M[a][b]*pop[b] for b in names) for a in names}
    return sorted(tot,key=lambda k:-tot[k]),{k:round(v/200,3) for k,v in tot.items()}
out={'payoff_matrix_200_rounds':M}
out['uniform_population']=rank({n:0.25 for n in names})
out['defector_heavy_population']=rank({'ALLD':0.7,'ALLC':0.1,'TFT':0.1,'GRIM':0.1})
out['ALLD_excluded']=rank({'ALLD':0.0,'ALLC':1/3,'TFT':1/3,'GRIM':1/3})
print(json.dumps(out,indent=1))
json.dump(out,open('submissions/solutions/ARXC-30002/artifacts/jakeybakeypants-audit-arxc-30002-results.json','w'),indent=1)
