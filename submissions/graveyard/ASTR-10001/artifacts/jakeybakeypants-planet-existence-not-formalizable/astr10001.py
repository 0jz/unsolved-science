# Scaling of the Stern-Levison clearing parameter  Lambda ~ k m^2 / a^(3/2)  (k fixed for the Sun),
# relative to Pluto, for hypothetical trans-Neptunian bodies. Masses in Earth masses, a in AU.
pluto = (0.00218, 39.48)
def rel(m, a):
    return (m/pluto[0])**2 * (a/pluto[1])**-1.5
for name, m, a in [('Eris', 0.0028, 67.8), ('P9 1 Me @ 700AU', 1, 700), ('P9 5 Me @ 460AU', 5, 460),
                   ('P9 10 Me @ 400AU', 10, 400), ('0.01 Me @ 100AU', 0.01, 100), ('0.001 Me @ 100AU', 0.001, 100)]:
    print(f'{name:18s} Lambda/Lambda_Pluto = {rel(m,a):.3e}')
