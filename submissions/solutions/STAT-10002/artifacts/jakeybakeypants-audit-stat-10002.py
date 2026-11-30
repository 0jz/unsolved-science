import random, statistics as st, json
random.seed(10002)
def gd(x,y):
    n1,n2=len(x),len(y)
    w1=n1/st.variance(x); w2=n2/st.variance(y)
    return (w1*st.fmean(x)+w2*st.fmean(y))/(w1+w2)
out=[]
for n1,n2,s1,s2 in [(5,5,1,1),(5,8,1,3),(4,10,1,10),(10,10,1,1)]:
    R=40000; mu=0.0
    g=[];a=[];b=[]
    for _ in range(R):
        x=[random.gauss(mu,s1) for _ in range(n1)]
        y=[random.gauss(mu,s2) for _ in range(n2)]
        g.append(gd(x,y)); a.append(st.fmean(x)); b.append(st.fmean(y))
    r=dict(n1=n1,n2=n2,sigma1=s1,sigma2=s2,reps=R,
      bias_GD=round(st.fmean(g),4),mse_GD=round(st.fmean([v*v for v in g]),4),
      mse_xbar1=round(st.fmean([v*v for v in a]),4),mse_xbar2=round(st.fmean([v*v for v in b]),4))
    out.append(r); print(r)
json.dump(out,open('/tmp/gd_results.json','w'))
