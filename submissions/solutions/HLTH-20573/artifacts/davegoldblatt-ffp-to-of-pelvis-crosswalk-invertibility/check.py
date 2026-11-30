import math
from fractions import Fraction
of_code_by_subtype = [2, 2, 3, 3, 3, 5, 5, 3, 5, 4, 5]
main_type_by_subtype = [1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4]
parent_of_type1 = [2]
parent_of_type2 = [3]
parent_of_type3 = [3, 5]
parent_of_type4 = [4]
of_subgroups_defined = 5

from fractions import Fraction
of = of_code_by_subtype
mt = main_type_by_subtype
n = len(of)
assert n == 11 == len(mt)
codes = sorted(set(of))
assert codes == [2, 3, 4, 5]
sizes = [of.count(c) for c in codes]
assert sizes == [2, 4, 1, 4] and sum(sizes) == n
unused = of_subgroups_defined - len(codes)
assert unused == 1
# subtype-level invertibility
unique_recoverable = sum(1 for c in of if of.count(c) == 1)
assert unique_recoverable == 1
max_subtype_roundtrip = len(codes)
assert Fraction(max_subtype_roundtrip, n) == Fraction(4, 11)
# main-type-level best decoder
per_code = [[sum(1 for o, m in zip(of, mt) if o == c and m == t) for t in range(1, 5)] for c in codes]
assert per_code == [[2, 0, 0, 0], [0, 3, 1, 0], [0, 0, 0, 1], [0, 0, 2, 2]]
best_main = sum(max(row) for row in per_code)
assert best_main == 8 and Fraction(best_main, n) == Fraction(8, 11)
mixed_codes = [c for c, row in zip(codes, per_code) if sum(1 for x in row if x > 0) > 1]
assert mixed_codes == [3, 5]
subtypes_in_mixed = sum(of.count(c) for c in mixed_codes)
assert subtypes_in_mixed == 8
# parent row versus union of subtype rows
parents = [parent_of_type1, parent_of_type2, parent_of_type3, parent_of_type4]
unions = [sorted(set(o for o, m in zip(of, mt) if m == t)) for t in range(1, 5)]
assert unions == [[2], [3], [3, 5], [4, 5]]
matches = [sorted(p) == u for p, u in zip(parents, unions)]
assert matches == [True, True, True, False]
type4_children_of5 = sum(1 for o, m in zip(of, mt) if m == 4 and o == 5)
assert type4_children_of5 == 2
print('class sizes', dict(zip(codes, sizes)), 'unused OF subgroups', unused)
print('recoverable subtypes', unique_recoverable, 'of', n, '| best main-type decoder', best_main, 'of', n)
print('parent-union matches for FFP I-IV', matches)
