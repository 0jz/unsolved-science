import math

# Use D = 1, where D is the comoving last-scattering diameter.
bound = 0.985
ball_volume = math.pi / 6

# The constrained minimum follows from the endpoint comparison in the text.
limiting_side = bound
limiting_step = bound / math.sqrt(2)
limiting_loop = min(limiting_side, 2 * limiting_step,
                    math.hypot(limiting_side / math.sqrt(2), limiting_step))
half_turn_infimum = limiting_side**2 * limiting_step
cubic_torus_infimum = bound**3
boundary_radius = math.degrees(math.acos(limiting_loop))

# At the quarter point, evaluate the shortest even and odd displacements.
example_side = 0.986
example_step = example_side / math.sqrt(2)
example_loop = min(example_side, 2 * example_step,
                   math.hypot(example_side / math.sqrt(2), example_step))
example_volume = example_side**2 * example_step

assert math.isclose(limiting_loop, bound, rel_tol=0, abs_tol=1e-12)
assert example_loop > bound
assert math.isclose(half_turn_infimum / cubic_torus_infimum, 1 / math.sqrt(2))

print(f'Half-turn infimum {half_turn_infimum:.6f} D^3')
print(f'Cubic torus infimum {cubic_torus_infimum:.6f} D^3')
print(f'Ratios to covering-space ball {half_turn_infimum / ball_volume:.6f}, '
      f'{cubic_torus_infimum / ball_volume:.6f}')
print(f'Limiting axis loop {limiting_step:.6f} D, '
      f'boundary circle radius {boundary_radius:.2f} deg')
print(f'Feasible half-turn example {example_volume:.6f} D^3, '
      f'shortest observer loop {example_loop:.3f} D')
