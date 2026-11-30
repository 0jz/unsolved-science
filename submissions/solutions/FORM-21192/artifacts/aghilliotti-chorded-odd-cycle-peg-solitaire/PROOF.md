# A chorded odd cycle that is not freely solvable

Robert Beeler asks whether every odd cycle with one chord is freely solvable in his May 24, 2013 talk, slide 10. He restates it as a conjecture in his April 20, 2017 talk, on the slide “Other Results About Chorded Cycles.” Free solvability requires that every choice of the initial hole admit a sequence ending with one peg. [2013 source](https://faculty.etsu.edu/beelerr/cumberlandtalk.pdf), [2017 restatement](https://faculty.etsu.edu/beelerr/pegsol-talk-wcu.pdf).

Take the cycle on vertices 0 through 18 in cyclic order and add the chord joining 0 to 8. An initial hole at vertex 9 or 18 cannot reach a single peg. Every other initial hole can. This is the unique counterexample up to isomorphism on at most 19 vertices. The slide also states free solvability of C(2n+1,m) for n at most 9 and m at most n. For n = 9 and m = 8 the board here satisfies those printed bounds. The 2017 slides give the same assertion and cite Beeler and Gray, “Peg solitaire on graphs with seven vertices or less,” Congressus Numerantium 211 (2012), 151–159. The counterexample applies to the bounds stated in the slides. The 2012 paper’s full text was unavailable, so its exact statement could not be checked.

## Exact state transition

A graph jump is an ordered triple (x,y,z) of distinct vertices with edges xy and yz. With pegs at x and y and a hole at z, the move removes both pegs and places a peg at z. We consider every such triple, including those that use the chord in either direction as either of their two edges.

Encode a board by the integer s whose bit i is 1 exactly when vertex i holds a peg. A jump (x,y,z) is legal when bits x and y are 1 and bit z is 0. Its result is s + 2^z − 2^x − 2^y. The counterexample graph has seventeen degree-two vertices and two degree-three vertices. A vertex of degree d is the middle of d(d−1) ordered triples, giving 46 possible jumps.

An initial one-hole board on 19 vertices has 18 pegs, and a jump removes exactly one. Thus a solution exists precisely when the forward closure has a configuration after 17 jumps. Given a set S of configurations, form its next layer by taking the union of the outputs of all legal jumps on all elements of S. By induction from the single initial board, the i-th layer contains exactly the boards reachable in i legal jumps.

## Forward certificate

The forward verifier encodes a set of boards as a larger integer with bit s recording membership of the board s. For a graph on n vertices, set B = 2^n, the number of possible boards. For vertex v put b = 2^v. An integer with bit s set exactly when the board s has a peg at v is

~~~text
O_v = ((2^B − 1) / (2^b + 1)) * 2^b.
~~~

The quotient is exact because b divides B and B/b is even. In the binary expansion, this mask repeats blocks of b zero bits followed by b one bits, starting at the least significant end. To see this, write 2^B − 1 as (2^(2b) − 1) times the geometric sum with ratio 2^(2b) and B/(2b) terms. Dividing by 2^b + 1 leaves the block 2^b − 1 in each term before the final shift by b.

For each ordered jump (x,y,z), intersect the current set with O_x, O_y and the complement of O_z in the B-bit domain. Shift the resulting integer left by the jump offset 2^z − 2^x − 2^y if nonnegative, or right by its absolute value otherwise. Every retained bit is shifted to the exact resulting board index. Taking the bitwise OR over all jumps implements the one-step closure.

With either hole 9 or hole 18, the exact layer populations from step zero through step 17 are

~~~text
1, 3, 10, 35, 115, 310, 792, 1734, 3304,
5439, 7610, 8440, 7230, 4310, 1741, 468, 74, 0.
~~~

The last layer is empty. Reflection i ↦ 8−i modulo 19 exchanges the two failing holes and preserves the graph. With hole 8 the same recurrence leaves exactly the singleton boards with their pegs at 12 and 15 after 17 jumps.

## Independent reverse certificate and minimum order

The reverse check generates graph edges explicitly and enumerates triples of distinct vertices. It begins with every singleton board. Applying a reverse jump to a board requires x and y to be empty and z to be occupied. It empties z and places pegs at x and y. The check stores individual board masks in a set and repeats this step n−2 times, so membership in the last reverse layer is equivalent to solvability from that one-hole board. For the counterexample, the reverse layer populations are

~~~text
19, 20, 54, 145, 471, 1301, 3245, 7038, 13242,
21208, 27312, 26507, 18512, 9219, 3292, 838, 145, 17.
~~~

Reading the 17 boards of the last layer identifies the missing initial holes as 9 and 18.

Every one-chord odd cycle on n vertices is isomorphic to the cycle in standard cyclic order with chord from 0 to an integer m in [2,floor(n/2)], since rotation fixes one endpoint at 0 and reflection can choose the nearer orientation for the other endpoint. A triangle has no possible chord. The reverse algorithm checks all 36 such boards from order 5 through 19, testing all 516 one-hole starts. It finds exactly the two failures reported above.

## Independent midpoint check

A separately written C++20 checker uses arrays of Boolean cells and ordered sets of boards. It takes eight legal jumps from the starting board, forming a set of ten-peg boards. Separately, from the complement of each singleton goal, it takes nine legal jumps and complements the resulting boards. A legal jump under board complementation is a reverse jump, so an intersection is equivalent to a complete solution through the chosen middle layer.

For holes 9 and 18 the two midpoint sets have sizes 3,304 and 21,208, and their intersection is empty. For hole 8 the midpoint sets have sizes 3,949 and 21,208, and their intersection has size 3. This checks the two failures and a positive case using another state representation and a distinct traversal.

## Reproduction

Run `python verify.py` with Python 3.10 or later. The independent reverse check enumerates every start at the stated orders. The Lean component `ExactSearch.lean` kernel-checks the three forward bitset results at holes 8, 9 and 18. The argument identifying the integer recurrence with legal moves is given above.

Build the midpoint checker with `g++ -std=c++20 -O2 meet.cpp -o /tmp/peg-solitaire-meet` and run `/tmp/peg-solitaire-meet`.
