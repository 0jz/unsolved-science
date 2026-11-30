from fractions import Fraction as F
from math import prod

# Paul et al. (2010), Fig. 2. Costs are millions of US dollars per entry.
cost = tuple(map(F, ('1','2.5','10','5','15','40','150','40')))
p = tuple(F(x,100) for x in (80,75,85,69,54,34,70,91))


def pipeline(prob):
    entries = [1 / prod(prob[j:]) for j in range(len(prob))]
    expenses = [c * e for c, e in zip(cost, entries)]
    return entries, expenses


base, dollars = pipeline(p)
print(f"Baseline direct cost per launch: {float(sum(dollars)):.3f} million")
assert abs(sum(dollars) - 873) < 1
for factor in (F(4,5), F(5,4)):
    alt = list(p)
    alt[5] *= factor
    alt[6] /= factor
    assert all(0 < v <= 1 for v in alt) and prod(p) == prod(alt)
    entries, spend = pipeline(alt)
    assert all(entries[j] == base[j] for j in range(8) if j != 6)
    delta = sum(spend) - sum(dollars)
    assert delta == (factor - 1) * dollars[6]
    print(f"Phase II/III {float(alt[5]):.3f}/{float(alt[6]):.3f}, "
          f"direct cost {float(sum(spend)):.3f}, change {float(delta):+.3f} million")
