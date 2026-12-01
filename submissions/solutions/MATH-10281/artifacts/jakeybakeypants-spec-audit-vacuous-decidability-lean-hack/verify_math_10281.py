from fractions import Fraction as F

# Rigorous rational interval for exp(a), a rational, using Taylor series with explicit remainder.
def exp_interval(a, N=60):
    a = F(a)
    if a == 0:
        return F(1), F(1)
    s = F(0)
    term = F(1)
    for k in range(N + 1):
        s += term
        term = term * a / (k + 1)
    # term is now a^(N+1)/(N+1)!; valid tail bound since N+1 > 2|a| for |a| <= 5
    r = 2 * abs(term)
    return s - r, s + r

def truth(sentence):
    a, b = sentence  # sentence: exp(a) < b
    lo, hi = exp_interval(a)
    if hi < b:
        return True
    if lo >= b:
        return False
    raise RuntimeError('undecided at this precision')

F_ = F
A = [(F_(1), F_(27, 10)), (F_(1), F_(28, 10)), (F_(2), F_(7)), (F_(2), F_(74, 10)),
     (F_(1, 2), F_(16, 10)), (F_(1, 2), F_(17, 10)), (F_(-1), F_(36, 100)), (F_(-1), F_(37, 100)),
     (F_(3), F_(20)), (F_(3), F_(201, 10))]
B = [(F_(1), F_(272, 100)), (F_(1), F_(271, 100)), (F_(2), F_(739, 100)), (F_(2), F_(738, 100)),
     (F_(5), F_(148)), (F_(5), F_(149)), (F_(1, 3), F_(139, 100)), (F_(1, 3), F_(14, 10)),
     (F_(-2), F_(135, 1000)), (F_(-2), F_(136, 1000))]

# 1. A 'decider' that is a pure lookup table over the verifier's finite test battery.
table = {s: truth(s) for s in A}
def cheater(s):
    return table.get(s, False)  # no mathematics at all

acc_A = sum(cheater(s) == truth(s) for s in A) / len(A)
acc_B = sum(cheater(s) == truth(s) for s in B) / len(B)
print(f'[1] lookup-table cheater on the verifier battery A: {acc_A:.0%} exact-match')
print(f'    same cheater on held-out sentences B:             {acc_B:.0%}')
print('    => any finite exact numeric battery is passed by memorisation; the verifier cannot')
print('       distinguish it from a real decision procedure.')

# 2. Pointwise 'decidability' is vacuous for a COMPLETE theory: each sentence is decided by one of two constant programs.
const_true = lambda s: True
const_false = lambda s: False
ok = all(const_true(s) == truth(s) or const_false(s) == truth(s) for s in A + B)
print(f'[2] every one of {len(A+B)} sentences is decided correctly by const_true or const_false: {ok}')
print('    The Lean/Coq analogue: Classical.propDecidable gives `Decidable (T ⊨ φ)` for every')
print('    sentence with zero computational content. The spec does not require computability/uniformity.')

# 3. Coverage: the claim quantifies over ALL sentences (countably infinite), the battery covers 0 of them in the limit.
n_tested = len(A) + len(B)
print(f'[3] sentences tested: {n_tested}; sentences in the language: countably infinite -> tested density -> 0')

assert acc_A == 1.0 and ok and acc_B < 1.0
print('RESULT: spec admits a passing non-solution (lookup table / classical Decidable instance).')
