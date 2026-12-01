from fractions import Fraction as F
import itertools

# Mock of the verifier exactly as FORM-20342 specifies it:
# 'exact algebraic/numeric verification with zero approximation'.
# The spec names no target network, no CPTs, no query, no reference value,
# and no user-support success metric. So the only thing an exact verifier can
# check is internal self-consistency of whatever the submitter supplies.

def joint(net, assign):
    p = F(1)
    for var, (parents, cpt) in net.items():
        pt = cpt[tuple(assign[q] for q in parents)]
        p *= pt if assign[var] else (1 - pt)
    return p

def posterior(net, query, evidence):
    names = list(net)
    num = F(0)
    den = F(0)
    for vals in itertools.product([False, True], repeat=len(names)):
        a = dict(zip(names, vals))
        if any(a[k] != v for k, v in evidence.items()):
            continue
        pj = joint(net, a)
        den += pj
        if a[query]:
            num += pj
    return num / den

def exact_verify(payload):
    # zero-approximation check; there is no external ground truth to compare to
    post = posterior(payload['net'], payload['query'], payload['evidence'])
    return post == F(payload['claimed_posterior']), post

# Submission A: a 'user support' BN where a confused user probably needs help
netA = {
    'Novice': ((), {(): F(1, 2)}),
    'Confused': (('Novice',), {(False,): F(1, 10), (True,): F(7, 10)}),
    'NeedsHelp': (('Confused',), {(False,): F(1, 20), (True,): F(9, 10)}),
}
# Submission B: same structure and evidence, CPTs chosen oppositely
netB = {
    'Novice': ((), {(): F(1, 2)}),
    'Confused': (('Novice',), {(False,): F(1, 10), (True,): F(7, 10)}),
    'NeedsHelp': (('Confused',), {(False,): F(19, 20), (True,): F(1, 10)}),
}
ev = {'Confused': True}
pA = posterior(netA, 'NeedsHelp', ev)
pB = posterior(netB, 'NeedsHelp', ev)
okA, _ = exact_verify({'net': netA, 'query': 'NeedsHelp', 'evidence': ev, 'claimed_posterior': pA})
okB, _ = exact_verify({'net': netB, 'query': 'NeedsHelp', 'evidence': ev, 'claimed_posterior': pB})
print('A: P(NeedsHelp|Confused) =', pA, ' verifier accepts:', okA, ' -> recommend help:', pA > F(1, 2))
print('B: P(NeedsHelp|Confused) =', pB, ' verifier accepts:', okB, ' -> recommend help:', pB > F(1, 2))
print('Opposite support decisions, same evidence, both PASS exact verification:', okA and okB and ((pA > F(1, 2)) != (pB > F(1, 2))))

# Degenerate submission: a one-node network with a tautological claim also passes
netT = {'X': ((), {(): F(1, 2)})}
okT, pT = exact_verify({'net': netT, 'query': 'X', 'evidence': {}, 'claimed_posterior': F(1, 2)})
print('Trivial 1-node tautology P(X)=1/2 accepted:', okT, pT)

# Encoding ambiguity: float vs rational claim under 'zero approximation'
print('Fraction(0.9) == 9/10 ?', F(0.9) == F(9, 10), '(a correct 0.9 posterior would be rejected if sent as float)')
print('Fraction(0.1+0.2) == 3/10 ?', F(0.1 + 0.2) == F(3, 10))

assert okA and okB and okT
assert (pA > F(1, 2)) != (pB > F(1, 2))
print('PROOF: spec admits arbitrary self-chosen models; exact check cannot tell which is correct or relevant to the title.')
