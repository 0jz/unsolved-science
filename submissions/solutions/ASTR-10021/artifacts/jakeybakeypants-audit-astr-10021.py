#!/usr/bin/env python3
"""ASTR-10021 audit: how the *definition* of a Hale-law violation controls the violation rate.
TOY MODEL (not solar data): bipole tilt angle ~ N(mu, sigma) deg (Joy's-law-like mean tilt, scatter sigma).
Leader polarity is the one at the westward end of the bipole. A bipole is a 'Hale violation' when its
axis points past +-90 deg so the apparent leader/follower order reverses (tilt beyond 90 deg).
A second definition allows a tolerance: violation only if |tilt| > 90 deg + tol. Seed fixed."""
import random, json, math
random.seed(10021); N=1_000_000
res={}
for sigma in (20,30,40,60):
    tilts=[random.gauss(5,sigma) for _ in range(N)]
    row={}
    for tol in (0,15,30):
        row['tol_%d'%tol]=round(sum(abs(t)>90+tol for t in tilts)/N*100,3)
    res['sigma_%d'%sigma]=row
print(json.dumps(res,indent=1))
