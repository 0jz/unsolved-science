from fractions import Fraction as F

A = ((F(80), F(50), F(3, 100)), (F(35), F(15), F(6, 100)))
L, DX = F(1000), F(5)
NODES = int(L / DX) + 1
MARKER_AGE = F(30)


def rescale(history, factor):
    return tuple((start / factor, end / factor, rate * factor)
                 for start, end, rate in history)


def uplift_rate(history, age):
    return sum((rate for start, end, rate in history if end < age <= start), F(0))


def uplift_since(history, age):
    return sum((rate * max(F(0), min(start, age) - end)
                for start, end, rate in history), F(0))


def forward(history, celerity):
    dt = DX / celerity
    age = L / celerity
    profile = [F(0)] * NODES
    while age > 0:
        step_uplift = uplift_rate(history, age - dt / 2) * dt
        profile = [F(0)] + [z + step_uplift for z in profile[:-1]]
        age -= dt
    return profile


def characteristic(history, celerity):
    return [uplift_since(history, DX * node / celerity) for node in range(NODES)]


B = rescale(A, F(2))
assert B == ((F(40), F(25), F(6, 100)), (F(35, 2), F(15, 2), F(12, 100)))
z_a, z_b = forward(A, F(10)), forward(B, F(20))
assert NODES == 201
assert z_a == z_b == characteristic(A, F(10)) == characteristic(B, F(20))
assert z_a[-1] == F(21, 10)

marker_a = uplift_since(A, MARKER_AGE)
marker_b = uplift_since(B, MARKER_AGE)
assert (marker_a, marker_b) == (F(9, 10), F(3, 2))
separation = marker_b - marker_a
assert separation == F(3, 5)
assert marker_a + F(29, 100) < marker_b - F(29, 100)
assert marker_a + F(3, 10) == marker_b - F(3, 10) == F(6, 5)

plateau_start = uplift_since(rescale(A, F(7, 6)), MARKER_AGE)
plateau_end = uplift_since(rescale(A, F(5, 3)), MARKER_AGE)
assert plateau_start == plateau_end == F(6, 5)

print('Identical elevations at', NODES, 'nodes, head relief', float(z_a[-1]), 'km')
print('Uplift since 30 Ma in km', float(marker_a), float(marker_b))
print('Marker separation in km', float(separation))
