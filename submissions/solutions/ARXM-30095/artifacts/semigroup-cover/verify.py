"""Exact checks for the two tables in Section 3 of arXiv:2006.03180."""
from itertools import product

IN_A = (
    (0, 3, 0, 3, 4, 4, 3, 0, 4, 0, 3),
    (0, 4, 0, 3, 4, 4, 3, 0, 4, 0, 3),
    (7, 6, 9, 6, 5, 8, 10, 9, 8, 9, 10),
    (0, 4, 0, 3, 4, 4, 3, 0, 4, 0, 3),
    (0, 4, 0, 3, 4, 4, 3, 0, 4, 0, 3),
    (7, 5, 7, 6, 5, 5, 6, 7, 5, 7, 6),
    (7, 5, 7, 6, 5, 5, 6, 7, 5, 7, 6),
    (7, 6, 7, 6, 5, 5, 6, 7, 5, 7, 6),
    (9, 8, 9, 10, 8, 8, 10, 9, 8, 9, 10),
    (9, 10, 9, 10, 8, 8, 10, 9, 8, 9, 10),
    (9, 8, 9, 10, 8, 8, 10, 9, 8, 9, 10),
)

OUTSIDE_A = (
    (0, 2, 2, 8, 2, 0, 0, 2, 8, 8),
    (5, 3, 4, 3, 7, 6, 6, 7, 9, 3),
    (0, 8, 2, 8, 2, 0, 0, 2, 8, 8),
    (6, 3, 7, 3, 7, 6, 6, 7, 3, 3),
    (5, 9, 4, 9, 4, 5, 5, 4, 9, 9),
    (5, 4, 4, 9, 4, 5, 5, 4, 9, 9),
    (6, 7, 7, 3, 7, 6, 6, 7, 3, 3),
    (6, 3, 7, 3, 7, 6, 6, 7, 3, 3),
    (0, 8, 2, 8, 2, 0, 0, 2, 8, 8),
    (5, 9, 4, 9, 4, 5, 5, 4, 9, 9),
)


def require(condition, label):
    if not condition:
        raise ValueError(label)


def check_grb(table):
    domain = range(len(table))
    require(bool(domain), "empty table")
    require(all(len(row) == len(domain) and all(a in domain for a in row)
                for row in table), "table is malformed")
    require(all(table[table[a][b]][c] == table[a][table[b][c]]
                for a, b, c in product(domain, repeat=3)), "associativity")
    square = set().union(*table)
    require(all(table[a][a] == a for a in square), "square idempotence")
    require(all(table[table[a][b]][c] == table[a][c]
                for a, b, c in product(square, repeat=3)), "square rectangularity")


def in_a(table, x, y):
    return (table[table[x][y]][y] == table[x][y]
            or table[table[y][y]][x] == table[y][x])


def words_in_i(table, x, y, z, u, w):
    xy = table[x][y]
    return (table[xy][z], table[table[xy][w]][z],
            table[table[table[x][u]][y]][z])


def main():
    check_grb(IN_A)
    check_grb(OUTSIDE_A)
    require(all(in_a(IN_A, x, y)
                for x, y in product(range(len(IN_A)), repeat=2)), "11-element A")
    witness_i = next((xs, words) for xs in product(range(len(IN_A)), repeat=5)
                     if (words := words_in_i(IN_A, *xs))[0] not in words[1:])
    witness_a = next((x, y) for x, y in product(range(len(OUTSIDE_A)), repeat=2)
                     if not in_a(OUTSIDE_A, x, y))
    print(f"[PASS] 11-element table in A outside I. (x,y,z,u,w), values = {witness_i}")
    print(f"[PASS] 10-element table in GRB outside A. (x,y) = {witness_a}")


if __name__ == "__main__":
    main()
