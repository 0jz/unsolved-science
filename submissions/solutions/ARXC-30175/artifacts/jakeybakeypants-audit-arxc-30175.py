import cmath, math, random, json
random.seed(7)
def dft(T,N): return [[cmath.exp(-2j*math.pi*t*n/T) for n in range(N)] for t in range(T)]
def cn(s): return complex(random.gauss(0,s/2**.5),random.gauss(0,s/2**.5))
def trial(N,T,sig,reps):
    # y_t = sum_n Phi[t][n] h_n + noise ; LS h_hat = Phi^H y / T  (valid when Phi^H Phi = T I, T=N)
    P=dft(T,N); se=0
    for _ in range(reps):
        h=[cn(1) for _ in range(N)]
        y=[sum(P[t][n]*h[n] for n in range(N))+cn(sig) for t in range(T)]
        for n in range(N):
            e=sum(P[t][n].conjugate()*y[t] for t in range(T))/T
            se+=abs(e-h[n])**2
    return se/(reps*N)
out={'N':16,'noise_var':0.01}
for T in (16,32,64):
    out['T=%d'%T]={'mc_mse':round(trial(16,T,0.1,300),5),'theory_sigma2_over_T':round(0.01/T,5)}
# pilot overhead for catalog-style setting
for N,K in ((256,8),(1024,16)):
    out['min_pilots_N%d_K%d'%(N,K)]={'cascaded_unknowns_per_rx_antenna':N*K,'min_pilot_slots_unstructured':N}
print(json.dumps(out,indent=1))
json.dump(out,open('submissions/solutions/ARXC-30175/artifacts/jakeybakeypants-audit-arxc-30175-results.json','w'),indent=1)
