from itertools import combinations
def blocks(mask,n):return [i for i in range(n) if mask>>i&1]
def partitions(n):
    if n==0:yield ();return
    for x in partitions(n-1):
        yield x+(1<<(n-1),)
        for i in range(len(x)):yield x[:i]+(x[i]|1<<(n-1),)+x[i+1:]
def search(n):
    arcs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    for graph in range(1<<len(arcs)):
        friends=[0]*n
        for idx,(i,j) in enumerate(arcs):
            if graph>>idx&1:friends[i]|=1<<j
        def score(i,b):return ((friends[i]&b).bit_count(),-((b&~friends[i]).bit_count()-1))
        for part in partitions(n):
            current={i:score(i,b) for b in part for i in blocks(b,n)}; weak=None
            for b in range(1,1<<n):
                cmp=[(score(i,b)>current[i])-(score(i,b)<current[i]) for i in blocks(b,n)]
                if min(cmp)==1:break
                if min(cmp)>=0 and max(cmp)>0:weak=b
            else:
                if weak:return friends,part,weak
for n in range(1,5):
    x=search(n)
    if x:
        f,p,w=x;print('Minimum agents:',n,'friend lists:',[blocks(b,n) for b in f],'partition:',[blocks(b,n) for b in p],'weak blocker:',blocks(w,n));break
else:raise AssertionError('No witness')
