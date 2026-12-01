# The MH-game on finite groups: the cases the paper leaves open, and player B

## Target

FORM-21075 is M. Abobala, *A study of novel algebraic game over some finite groups and open problems*,
Galoitica J. Math. Struct. Appl. 1 (2022), 42–47. Three players choose the elements of a finite group in
turn. After each round of three choices (the last may be shorter) the product of that round is computed and
its owner at the end of the game gets a point. Most points win; if two players have the same number of
points, the player who chose the identity wins. `G` is an *MH-group* if some player has a winning strategy
(Definition 3.14).

What the paper leaves open, in its own words:

- Result 3.15: "Z_2, Z_3, Z_4, Z_5, Z_6, Z_7, Z_8, Z_2×Z_2, Z_10 and S_3 are MH-groups; but Z_9 maybe not."
- "The authors hope that MH-game will be analyzed over Z_2×Z_2×Z_2, Z_8, Z_4×Z_2, and D_4 in future research."
- Open Problems: "1-) Describe all MH-abelian groups. 2-) Describe all MH-non abelian groups."

## Results (all in `MHGame.lean`)

1. **Z_9 is not an MH-group** (`Z9_not_MH`), whatever A's first choice. Theorem 3.12 only treats the opening 0.
2. **The four requested groups.** Z_2×Z_2×Z_2 is an MH-group, A wins (`Z2xZ2xZ2_A_wins`). Z_8, Z_4×Z_2 and D_4 are
   not (`Z8_not_MH`, `Z4xZ2_not_MH`, `D4_not_MH`). So the entry Z_8 in Result 3.15 is an error.
3. **Every group of order at most 11 is decided.** A wins in all groups of order ≤ 7 and of order 10 (one argument
   for all of them, `A_wins_small`); Q_8, Z_3×Z_3 and the group of order 11 are not MH-groups. With the
   classification of groups of order ≤ 11 (quoted, not formalized): the MH-groups of order ≤ 11 are exactly
   those of order ≤ 7, Z_2×Z_2×Z_2, Z_10 and D_5.
4. **In no finite group, abelian or not, does B have a winning strategy** (`B_never_wins`).

Every statement is proved for three readings of the tie rule: (`top`) when there is no unique leader the owner
of the identity wins; (`leaders`) the same, but only if that player is one of the leaders; (`anyTwo`) literally,
whenever any two of the scores agree. The reading does not change which groups are MH-groups here.

## Proofs

*A wins for orders 4–7 and 10.* A opens with `1`. If B, C choose `b, c`, the first round has product `bc ∉ {b, c}`, so
it is `1` or free, and A takes it: one point. If `n ≡ 1 mod 3` the last round is a single choice of A, a second
point. There are `⌈n/3⌉` rounds, so no one has more points than A, and A owns the identity.

*B never wins.* Let A and C cooperate. A opens with `1` and later takes the product of the previous round whenever it
is free. In round `k`, after the choices `a, b`, there are `n − 3k + 1` free elements and B owns `k`. Since `c ↦ abc` is
injective, for `n ≥ 4k` C can choose `c` so that `abc` does not belong to B. Then the point goes to A or C, or the
product is free and A takes it. So the first `⌊n/4⌋` rounds give B nothing, nor does a last round of one choice.
Counting gives `max(A, C) ≥ B` for all `n ∉ {2, 3, 11}`, and A owns the identity, so B does not win. Orders 2 and 3 are
won by A; order 11 is checked by the search below.

*The other groups.* `hasWinningStrategy_iff` proves that a winning strategy exists iff backward induction says so.
`winN` is a backward induction on a multiplication table, proved correct (`winN_iff`, `winN_mono`) and evaluated
by the kernel (`decide +kernel`, no compiled code). Results are stated for every group isomorphic to the named one.

*A slip in the paper.* In the proof of Theorem 3.12 the play 0,1,3 / 4,7,8 / 2,5,6 on Z_9 is said to be won by B. Under
Definition 3.1 A has two points (products 4 and 4) and B one, so A wins it (`theorem_3_12_line`). The theorem itself
is true.

## Scope

- The *complete* description of MH-groups (Open Problems 1 and 2) stays open for orders ≥ 12: whether A or C can win
  in some larger group is not proved here. `check.py --more` (brute force, not Lean) finds no MH-group among the groups
  of order 12 and Z_13.
- "Winning strategy" means beating every joint behaviour of the two other players, as in the paper's proofs.
- The paper has no citations that we could find and no follow-up settling these cases (searched November 2026).

## Reproduce

`python tools/lean_check.py <path>/MHGame.lean` (about a minute) and, independently of Lean, `python check.py`.
