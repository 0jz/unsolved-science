# MATH-10033: Primitive, Rational-Surface, Saunderson & `2⁶·3³·5·7·11·19` Divisibility Reductions for the Perfect Cuboid Conjecture

**Target:** `MATH-10033` — *Existence of perfect cuboids and associated cuboid conjectures* (Euler 1719).

## Problem Statement

Does there exist a **perfect cuboid** (perfect Euler brick) — positive integers $(a, b, c, d, e, f, g) \in \mathbb{Z}_{>0}^7$ satisfying:
$$a^2 + b^2 = d^2, \qquad b^2 + c^2 = e^2, \qquad c^2 + a^2 = f^2, \qquad a^2 + b^2 + c^2 = g^2 \, ?$$
The problem remains open in full generality (exhaustive searches have ruled out primitive solutions with smallest edge $\le 5 \times 10^{11}$).

## Formalized Results (`PerfectCuboidReduction.lean`, Lean 4.36.0 + Mathlib v4.36.0)

1. **Primitive & Duality Reductions (`primitive_perfect_cuboid_reduction`, `euler_brick_dual`, `perfect_cuboid_symm_identity`):**
   - Proves that an integer perfect cuboid exists iff a **primitive** perfect cuboid ($\gcd(a, \gcd(b, c)) = 1$) exists.
   - Proves every Euler brick $(a, b, c, d, e, f)$ generates a dual Euler brick $(bc, ca, ab, cd, ae, bf)$, and every perfect cuboid satisfies $(def)^2 + (abc)^2 = g^2 ((bc)^2 + (ca)^2 + (ab)^2)$, forcing $g^2 \mid (def)^2 + (abc)^2$.

2. **Exact Rational Cuboid Surface Equivalence (`int_iff_rat_perfect_cuboid`, `perfect_cuboid_iff_rational_surface`):**
   - Clears denominators to equate integer and rational perfect cuboids, and proves the exact stereographic bijection: a perfect cuboid exists iff there exist $t, u \in \mathbb{Q} \cap (0, 1)$ such that BOTH
     $$u^2 (1 - t^2)^2 + t^2 (1 - u^2)^2 \quad \text{and} \quad (t^2 + u^2)(1 + t^2 u^2)$$
     are rational squares.

3. **Saunderson's Parametric Family (`saunderson_is_euler_brick`, `saunderson_space_diagonal_eq`):**
   - Proves for every Pythagorean triple $x^2 + y^2 = z^2$ that $(x(4y^2 - z^2), y(4x^2 - z^2), 4xyz)$ is an Euler brick with face diagonals $z^3$, $y(4x^2 + z^2)$, $x(4y^2 + z^2)$ and space-diagonal square $(x^2 + y^2)(x^4 + 18 x^2 y^2 + y^4) = z^2((z^2)^2 + (4xy)^2)$.

4. **Complete `2`-adic and `3`-adic Divisibility (`pythagorean_coprime_four_and_three_dvd`, `primitive_euler_brick_two_adic`, `primitive_perfect_cuboid_g_odd`, `primitive_euler_brick_three_adic`, `primitive_perfect_cuboid_three_not_dvd_g`):**
   - Proves unconditionally over $\mathbb{N}$ that in every primitive Euler brick, two edges are divisible by $4$ (at least one by $16$) and one is odd ($64 \mid abc$), two edges are divisible by $3$ (at least one by $9$) and one is not ($27 \mid abc$), and for every primitive perfect cuboid $\gcd(g, 6) = 1$.

5. **Odd-Prime `ZMod p` Obstructions & Combined Divisor Theorem (`euler_brick_five_dvd`, `primitive_perfect_cuboid_seven_dvd_and_g`, `primitive_perfect_cuboid_eleven_dvd_and_g`, `primitive_perfect_cuboid_nineteen_dvd_and_g`, `primitive_perfect_cuboid_necessary_conditions`):**
   - Reduces `ZMod p` solvability via $x = a c^{-1}, y = b c^{-1}$ and proves via kernel `decide` that $5 \mid abc$, $7 \mid abc$, $11 \mid abc$, $19 \mid abc$, and $7, 11, 19 \nmid g$, combining to:
     $$12640320 = 2^6 \cdot 3^3 \cdot 5 \cdot 7 \cdot 11 \cdot 19 \mid a b c \qquad \text{and} \qquad \gcd(g, 2 \cdot 3 \cdot 7 \cdot 11 \cdot 19) = 1.$$

## Independent Computational Verification (`verify_perfect_cuboid_reduction.py`)

Independently checks 7 primitive Euler bricks and their dual bricks, exhaustively verifies the $\mathbb{Z}/p\mathbb{Z}$ obstructions for $p \in \{5, 7, 11, 19\}$, tests the exact rational $(t, u)$ stereographic surface map via `fractions.Fraction`, and verifies Saunderson's family across 121 primitive Pythagorean triples.
