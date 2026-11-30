"""Exact threshold optimizer on a rational grid of posterior mean sizes."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import argparse
import json


def optimize(rows,rate,second,k):
    rows=sorted((F(q),F(p)) for q,p in rows)
    rate,second=F(rate),F(second)
    if any(q<=0 or p<=0 for q,p in rows) or sum(p for q,p in rows)!=1:
        raise ValueError("Need positive posterior means and probabilities totaling one.")
    expected=sum(q*p for q,p in rows)
    if rate<0 or rate*expected>=1 or second<sum(p*q*q for q,p in rows):
        raise ValueError("Invalid arrival rate, unstable load, or inconsistent second moment.")
    n=len(rows)
    if not 1<=k<=n:
        raise ValueError("Need one to n priority classes.")
    mass,spare=[F(0)],[F(1)]
    for q,p in rows:
        mass.append(mass[-1]+p)
        spare.append(spare[-1]-rate*q*p)
    def cost(i,j):
        return (mass[j]-mass[i])/(spare[i]*spare[j])
    prev=[None]*(n+1)
    prev[0]=F(0)
    parents=[]
    for groups in range(1,k+1):
        cur=[None]*(n+1)
        parent=[None]*(n+1)
        def fill(lo,hi,left,right):
            if lo>hi:
                return
            j=(lo+hi)//2
            val,arg=min((prev[i]+cost(i,j),i) for i in range(left,min(j-1,right)+1)
                        if prev[i] is not None)
            cur[j],parent[j]=val,arg
            fill(lo,j-1,left,arg)
            fill(j+1,hi,arg,right)
        fill(groups,n,groups-1,n-1)
        parents.append(parent)
        prev=cur
    j=n
    cuts=[]
    for row in reversed(parents):
        cuts.append(j)
        j=row[j]
    return list(reversed(cuts)),expected+rate*second*prev[n]/2


def direct(rows,rate,second,classes):
    remaining=F(1)
    delay=F(0)
    for cls in sorted(set(classes)):
        items=[(q,p) for (q,p),c in zip(rows,classes) if c==cls]
        after=remaining-rate*sum(q*p for q,p in items)
        delay+=sum(p for q,p in items)/(after*remaining)
        remaining=after
    return sum(q*p for q,p in rows)+rate*second*delay/2


def selective(p):
    """Mean response for the balanced two-size example in the write-up."""
    p=F(p)
    return direct([(F(1),p/2),(F(2),1-p),(F(3),p/2)],F(1,4),F(5),[0,1,2])


def self_test():
    count=0
    for n in range(2,7):
        rows=[(F(i+1),F(i+1,n*(n+1)//2)) for i in range(n)]
        rate=F(1,2*n)
        second=sum(p*q*q for q,p in rows)+1
        for k in range(1,min(n,3)+1):
            cuts,val=optimize(rows,rate,second,k)
            assert len(cuts)==k and cuts[-1]==n
            assert val==min(direct(rows,rate,second,[sum(i>=s for s in split)
                                                    for i in range(n)])
                            for split in combinations(range(1,n),k-1))
            if n<=5:
                for assignment in product(range(k),repeat=n):
                    count+=1
                    assert direct(rows,rate,second,assignment)>=val
    print(f"All small threshold optima and {count} unrestricted deterministic assignments checked.")
    for p in [F(0),F(1,2),F(1)]:
        print("predicted fraction",p,"mean response",selective(p))
    # Positive external cost per queried job; half-coverage beats both endpoints.
    cost=F(1,10)
    assert selective(F(1,2))+cost/2 < min(selective(0),selective(1)+cost)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input",nargs="?",type=Path)
    args=ap.parse_args()
    if args.input:
        d=json.loads(args.input.read_text())
        cuts,response=optimize(d["mean_probability"],d["arrival_rate"],d["second_moment"],d["classes"])
        print("class end indices (counts in sorted grid):",cuts,"mean response:",response)
    else:
        self_test()
