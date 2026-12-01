import sqlite3
from itertools import product

QUESTION = 'How many distinct customers placed at least one paid order?'
REFERENCE = 'SELECT COUNT(DISTINCT customer_id) FROM orders WHERE paid = 1'
CANDIDATE = 'SELECT COUNT(*) FROM orders WHERE paid = 1'


def results(db, rows):
    db.execute('DELETE FROM orders')
    db.executemany('INSERT INTO orders (customer_id, paid) VALUES (?, ?)', rows)
    return tuple(db.execute(query).fetchone()[0] for query in (REFERENCE, CANDIDATE))


def main():
    db = sqlite3.connect(':memory:')
    db.execute('CREATE TABLE orders (order_id INTEGER PRIMARY KEY, customer_id INTEGER NOT NULL, paid INTEGER NOT NULL CHECK (paid IN (0, 1)))')
    slots = tuple(product(range(1, 5), (0, 1)))
    matches = 0
    observed = set()
    for mask in product((0, 1), repeat=len(slots)):
        rows = [row for row, keep in zip(slots, mask) if keep]
        reference, candidate = results(db, rows)
        matches += reference == candidate
        observed.add(reference)
    total = 2 ** len(slots)
    witness = [(1, 1)] * 128 + [(2, 0)]
    reference, candidate = results(db, witness)
    assert matches == total == 256 and observed == set(range(5))
    assert (reference, candidate) == (1, 128)
    print(QUESTION)
    print(f'Exact fixture matches: {matches}/{total}; reference outputs covered: {sorted(observed)}')
    print(f'Valid database with repeat paid orders: reference={reference}, candidate={candidate}, absolute error={abs(candidate - reference)}')
    print('Perfect exact fixture agreement does not imply SQL semantic equivalence.')
    db.close()


if __name__ == '__main__':
    main()
