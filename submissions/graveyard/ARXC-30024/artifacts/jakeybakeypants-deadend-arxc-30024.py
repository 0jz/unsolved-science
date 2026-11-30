#!/usr/bin/env python3
# Is a training-compute threshold a well-defined, exactly verifiable governance quantity?
# Compare FLOP accounting conventions for one fixed transformer config.
T=1e26  # example threshold in FLOP
L,d,ctx=80,8192,4096          # layers, width, context
N=12*L*d*d                    # non-embedding params
print('N = %.3e'%N)
def flops(D,conv):
    if conv=='6ND': return 6*N*D
    if conv=='6ND+attn': return 6*N*D+12*L*d*ctx*D   # adds attention score term
    if conv=='6ND_remat': return 8*N*D                # activation recomputation
    if conv=='fwd_only(2ND)': return 2*N*D
for conv in ('6ND','6ND+attn','6ND_remat','fwd_only(2ND)'):
    # tokens at which this convention hits T
    D=T/(flops(1,conv)); print('%-14s tokens to reach 1e26: %.3e'%(conv,D))
D6=T/flops(1,'6ND')
for conv in ('6ND+attn','6ND_remat','fwd_only(2ND)'):
    print('at D=%.3e (6ND says exactly 1e26): %s gives %.3f x threshold'%(D6,conv,flops(D6,conv)/T))
