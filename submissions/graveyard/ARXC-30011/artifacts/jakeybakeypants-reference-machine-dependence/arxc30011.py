# Toy Solomonoff-style mixture over repeating-pattern hypotheses (pattern length <= 12), prior 2^-codelength.
# Two equally 'reasonable' codelength conventions; compare predictive P(next bit = 1) on identical data.
import itertools
def hyps(L=12):
    for n in range(1,L+1):
        for p in itertools.product((0,1),repeat=n): yield p
H=list(hyps())
def codeA(p): return len(p)
def codeB(p): return len(p)+2*sum(p)      # 1s are 'more expensive' in this encoding
def pred(data,code):
    w1=w=0.0
    for p in H:
        if all(p[i%len(p)]==x for i,x in enumerate(data)):
            wt=2.0**-code(p); w+=wt
            if p[len(data)%len(p)]==1: w1+=wt
    return w1/w
for data in ([1],[1,1],[1,1,1],[1,1,0,1,1,0],[1,0,1,1,0,1,1,0],[0,1,1,1,0,1,1,1,0,1]):
    print(''.join(map(str,data)).ljust(12),'P_A(next=1)=%.4f  P_B(next=1)=%.4f'%(pred(data,codeA),pred(data,codeB)))
