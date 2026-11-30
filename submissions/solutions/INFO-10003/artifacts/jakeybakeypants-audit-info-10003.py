import math
# Symmetric real Gaussian interference channel, SNR=P, INR=SNR^alpha. Rates in bits/use.
def C(x): return 0.5*math.log2(1+x)
rows=[]
for sdb in (10,20,30):
    snr=10**(sdb/10)
    for a in (0.25,0.5,2/3,1.0,1.5):
        inr=snr**a
        tin=C(snr/(1+inr))              # achievable: treat interference as noise
        single=C(snr)                   # trivial upper bound per user
        if inr>=snr:
            reg='strong';  cap=min(C(snr),0.5*C(snr+inr))   # Sato/Han-Kobayashi: capacity known
            lo=hi=cap
        else:
            reg='open';    lo=tin; hi=single               # capacity only bracketed here
        rows.append((sdb,round(10*math.log10(inr),2),reg,round(lo,4),round(hi,4),round(hi-lo,4)))
print('snr_dB inr_dB regime lower upper width')
for r in rows: print(*r)
op=[r for r in rows if r[2]=='open']
print('strong_regime_rows',len(rows)-len(op),'open_rows',len(op),'of',len(rows))
print('max_open_bracket_width_bits',max(r[5] for r in op))
