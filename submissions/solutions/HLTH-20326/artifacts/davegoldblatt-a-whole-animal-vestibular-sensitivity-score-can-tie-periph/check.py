"""Compare component and joint gains for two synthetic models."""
gains = [(2, 1), (1, 2)]
joint = [peripheral * central for peripheral, central in gains]
assert joint == [2, 2]
assert [peripheral for peripheral, _ in gains] == [2, 1]
print(joint)
