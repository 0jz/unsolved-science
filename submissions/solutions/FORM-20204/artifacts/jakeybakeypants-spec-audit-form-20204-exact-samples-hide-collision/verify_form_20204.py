from fractions import Fraction as Q

START, GOAL = (-2, 0), (2, 0)
CENTER = (0, 1)
RADIUS_SQ = Q(1, 4)
SPEED_LIMIT_SQ = 5


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def distance_sq(a, b):
    d = sub(a, b)
    return dot(d, d)


def segment_min_sq(a, b):
    d, w = sub(b, a), sub(CENTER, a)
    dd = dot(d, d)
    t = min(Q(1), max(Q(0), Q(dot(w, d), dd))) if dd else Q(0)
    residual = tuple(x - t * y for x, y in zip(w, d))
    return dot(residual, residual)


def audit(label, path):
    # Path knots occur at times 0, 1, 2. Only times 0 and 2 are sampled.
    a, m, b = path
    edges = ((a, m), (m, b))
    speeds_sq = tuple(distance_sq(p, q) for p, q in edges)
    sampled_min = min(distance_sq(p, CENTER) for p in (a, b))
    continuous_min = min(segment_min_sq(p, q) for p, q in edges)
    sampled_pass = (a, b) == (START, GOAL) and max(speeds_sq) <= SPEED_LIMIT_SQ and sampled_min > RADIUS_SQ
    continuous_safe = continuous_min > RADIUS_SQ
    print(f'{label}: segment speed squares={speeds_sq}, sampled minimum distance squared={sampled_min}, continuous minimum distance squared={continuous_min}, sampled pass={sampled_pass}, continuous safe={continuous_safe}')
    return speeds_sq, sampled_min, continuous_min, sampled_pass, continuous_safe


safe = audit('Safe trajectory', (START, (0, -1), GOAL))
hit = audit('Colliding trajectory', (START, (0, 1), GOAL))
assert safe == ((5, 5), 5, Q(16, 5), True, True)
assert hit == ((5, 5), 5, Q(0), True, False)
print(f'Exact false positive: sampled margin={hit[1] - RADIUS_SQ}, continuous margin={hit[2] - RADIUS_SQ} (squared-distance units).')
