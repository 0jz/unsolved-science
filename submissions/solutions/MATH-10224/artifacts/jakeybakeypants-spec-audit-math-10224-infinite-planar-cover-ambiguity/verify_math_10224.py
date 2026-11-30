from itertools import permutations


vertices = tuple(range(7))
neighbors = {v: set(vertices) - {v} for v in vertices}
root = 0

# The cover is the prefix tree of finite nonbacktracking walks from root.
# Project each walk to its endpoint in K7.
root_children = sorted(neighbors[root])
assert len(root_children) == len(set(root_children)) == 6
assert {root, *root_children} == set(vertices)

states = tuple(permutations(vertices, 2))
state_set = set(states)
for previous, current in states:
    children = sorted(neighbors[current] - {previous})
    projected_neighbors = [previous, *children]
    assert len(children) == 5
    assert len(projected_neighbors) == len(set(projected_neighbors))
    assert set(projected_neighbors) == neighbors[current]
    assert all((current, child) in state_set for child in children)

# Each nonroot walk has exactly one parent and five children, so the
# prefix graph is an infinite tree. It embeds in the plane by assigning
# each child's subtree a disjoint sector inside its parent's sector.
depth = 6
prefix_vertices = 1 + len(root_children) * sum(5 ** i for i in range(depth))

# A simple graph embedded in the projective plane satisfies m <= 3n - 3
# for n >= 3, by Euler's formula and the face-length bound.
n = len(vertices)
m = sum(len(adjacent) for adjacent in neighbors.values()) // 2
edge_bound = 3 * n - 3
assert m > edge_bound

print(f'Covering map is locally bijective at the root and all {len(states)} directed last-edge states.')
print(f'The planar covering tree has {prefix_vertices} vertices through depth {depth} and five children per nonroot vertex.')
print(f'K7 has {m} edges, exceeding the projective-plane bound of {edge_bound} by {m - edge_bound}.')
