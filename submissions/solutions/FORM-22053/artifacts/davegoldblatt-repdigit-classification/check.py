from collections import deque

LIMIT = 600
# Every term up to LIMIT is bounded above by the unrestricted doubling sequence.
largest = 2 ** (LIMIT - 2)
repdigits = {}
ones = 1
for length in range(2, len(str(largest)) + 1):
    ones = 10 * ones + 1
    for digit in range(1, 10):
        repdigits[digit * ones] = digit, length

found = []
for order in range(2, LIMIT):
    terms = deque([0] * (order - 1) + [1])
    total = 1
    for index in range(2, LIMIT + 1):
        value = total
        if value in repdigits:
            found.append((index, order, *repdigits[value]))
        total += value - terms.popleft()
        terms.append(value)
assert set(found) == {(10, 2, 5, 2), (8, 3, 4, 2)}
assert all(2**power not in repdigits for power in range(LIMIT - 1))
print(f"All orders through index {LIMIT}: {found}")
