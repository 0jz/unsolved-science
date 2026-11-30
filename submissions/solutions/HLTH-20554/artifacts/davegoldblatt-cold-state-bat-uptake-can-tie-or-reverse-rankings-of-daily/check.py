"""Compare a single-state glucose uptake rate to time-weighted daily totals."""
hours = (2, 2, 20)
rates = [(6, 1, 1), (6, 2, 2), (9, 1, 1)]
amount = [sum(h * r for h, r in zip(hours, row)) for row in rates]
assert sum(hours) == 24 and amount == [34, 56, 40]
assert rates[2][0] > rates[1][0] == rates[0][0]
assert amount[1] > amount[2] > amount[0]
print(amount)
