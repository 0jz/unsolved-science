# ARXM-30143 — A finitely forbidden class with infinite singleton big Ramsey degree

Dobrinen's first yes-or-no question in Problem 6.1 asks whether every strong-amalgamation Fraïssé class in a finite relational language with finitely many forbidden substructures has finite big Ramsey degrees. The answer is no. [Dobrinen, Problem 6.1](https://arxiv.org/pdf/2110.00655v1#page=18)

Hu previously gave a counterexample. This construction uses Hu's guarded marked paths and replaces the directed-cycle obstruction with two independent clique bounds. The least-boundary coloring uses Sauer's method, also used by Hu. [Hu, Theorem 1.5 and §7](https://arxiv.org/html/2610.25715v2#S7) · [Sauer, §10](https://arxiv.org/html/2008.02375v2#S10)

Precisely, there is one finite relational language L of maximum arity 3,
one finite family F of finite irreducible L-structures on 3 or 4 vertices,
one countably infinite Fraïssé limit M of Forb_e(F), and one fixed
singleton isomorphism type delta in M, such that

  for every integer q >= 1 there is c: M_delta -> {0,...,q-1}
  with c[f[M_delta]] = {0,...,q-1}
  for every induced self-embedding f: M -> M.

All induced relations must be preserved and reflected. This statement
implies infinite copy big Ramsey degree of delta. For a proposed bound
d choose q=d+1. For a singleton, counting copies and embeddings gives the same degree. The data L, F, M and delta do not depend on q.


## Complete mathematical proof

### 1. Finite local presentation

Use three unary bits, five binary bits, and two ternary bits. Read the
unary bits as a label in 0,...,7, and the ternary bits as a state in
0,...,3. Every bit vector represents a value and every value represents
a bit vector. Relations on ordered tuples, including repeated entries,
are allowed and are part of the induced diagram. For binary bits write
E, N, Q, G_0, G_1. For i=0,1 use label 1+3i for a start, 2+3i
for an interior point, and 3+3i for an end. Call all three labels
path labels of axis i. The next paragraph specifies the loop values used for the singleton type delta. Label seven has no
assigned role. Write s(a,h,v) for the ternary state.

A tuple is guarded if all its elements are distinct and E holds in both
directions on each pair of distinct elements. Require the following
rules for every ordering of the displayed tuple, whenever it is guarded.

(A) On (a,h,v) with h,v of label zero and Q(h,v), require
    s(a,h,v)=0 if a is a start, and =2 if a is an end.

(B) On (a,b,h,v) with a,b path labels on the same axis, h,v label zero,
    N(a,b) and Q(h,v), require
    (s(a,h,v),s(b,h,v)) in {(0,0),(0,1),(1,2),(2,2)}.

(C) On (a,h,v,w) with a interior on axis i, h,v,w label zero,
    Q(h,v), Q(h,w) and G_i(v,w), forbid s(a,h,v)=s(a,h,w)=1.

For each rule take all labelled diagrams on its three- or four-vertex
domain that violate it, including all possible values of unused bits
and all values on tuples containing repetitions. F is the union of
these finite lists. Every member is guarded, hence irreducible since
every pair co-occurs in a true binary relation. A diagram is legal iff
it omits F under induced embeddings. The definition gives an exact
finite forbidden family without a bound that depends on q.

Delta is the singleton with label zero, all five binary loop bits false,
and ternary self-state zero. Denote its realization set by M_delta.
Other vertices of label zero may have different singleton types and the
coloring argument never counts them as delta.

### 2. Free amalgamation, existence, and the exact extension property

After moving two finite diagrams to sets whose intersection is exactly
their common induced subdiagram, take their union. Keep every value on
tuples wholly contained in either side and assign all-zero values to
all other tuples. The values agree on the overlap. A tuple using
vertices proper to opposite sides lacks E between that pair and is
unguarded. Any violation of a rule would therefore be a violation in
one of the original sides. This proves free amalgamation, hence strong
amalgamation, and joint embedding over the empty diagram. The class is
hereditary, countable up to isomorphism, and has arbitrarily large
all-zero diagrams.

For a direct construction of M, build an infinite chain of finite legal
diagrams on prefixes of the natural numbers. Run a fair schedule of all
pairs consisting of a finite subset A of natural numbers and a table on
A plus a fresh symbol. Each pair occurs arbitrarily late. Process it
whenever A is in the current prefix and the table is legal and agrees
on A. Freely amalgamate that extension with the current prefix, giving
the new vertex the next number. At other stages add an isolated all-zero
vertex by free amalgamation over the empty diagram. Define M by the
compatible tables on the stages. Every violation would already appear
in a finite stage. Every legal one-vertex extension of a finite induced
subdiagram of M is realized by a fresh vertex, by fairness of the
schedule. This is the extension property used below. Iteration realizes
every finite legal diagram. The standard back-and-forth, alternately
adding the least omitted left and right vertex by this same property,
extends each finite partial isomorphism to an automorphism. Thus M is
the Fraïssé limit of the specified class.

### 3. Two clique bounds in a realization set

For positive integers p_0,p_1 form the boundary A(p_0,p_1) of two
disjoint labelled directed paths. On axis i the vertices a_i(j) have
j=0,...,p_i+1. The endpoints have the start and end labels, respectively,
and the interior vertices have the axis's interior label. All pairs
of distinct boundary vertices are E-linked in both directions. The
only nonzero binary bits besides E are the N arcs from a_i(j) to
a_i(j+1). All ternary values are zero. Every loop bit is false.

The pointed table t is this boundary and one new delta vertex x.
Give x both E links to every boundary vertex. All other binary bits
and all states on mixed tuples are zero. These data are legal because
there are fewer than two label-zero vertices. After embedding A, define
P_A to be all x outside A whose induced pointed table is t. Once the set
A is fixed, membership in P_A is independent of the parametrization of
its paths: the mixed requirements refer symmetrically to every member
of A. This independence matters when two witness boundaries receive
the same rank in step 5.

If h,v in P_A have h != v, both mutual E links, and Q(h,v), then for each
axis i the sequence s(a_i(j),h,v) starts at 0, ends at 2, and has the
allowed consecutive pairs in (B). It has exactly one 1, at an index
j in 1,...,p_i. Indeed, before the first 1 the only possible state is
0, the successor of 1 is 2, and the only successor of 2 is 2. The
transition directly from 0 to 2 is absent. This index is the mark of v
at hub h on axis i.

Let W(r_0,r_1) be the finite diagram of a hub h and two disjoint groups
V_0,V_1 of sizes r_0,r_1. Give every vertex type delta, E-link every
distinct pair in both directions, give h a Q arc to each group vertex,
and make G_i a directed clique on distinct vertices in V_i (both arc
directions). Set all other data zero. If an induced W(r_0,r_1) is in
P_A, rule (C) gives different marks to the different vertices in V_i.
Thus r_i <= p_i on both axes.

Conversely, whenever r_i <= p_i on both axes, attach W to A by giving
every W vertex the prescribed pointed table and meeting the following
mixed ternary rule. For (a_i(j),h,v) assign state 0 before, 1 at, and
2 after a mark from 1,...,p_i. For vertices in V_i choose distinct marks
on axis i, for example their enumerated indices. For vertices outside
V_i choose mark 1 on that axis. These assignments only involve the
hub and a distinct group vertex. Use state zero on every other mixed
tuple. Every activated rule (A) uses the designated hub and a group
vertex and obeys the endpoints. Every activated (B) is along one
of the paths and obeys the four transitions. Every activated (C) is
within V_i and is satisfied by the distinct marks. This is a legal
extension of A, so by step 2 it embeds into M fixing A. Consequently
W(r_0,r_1) embeds in P_A iff r_i <= p_i for both axes.

For q colors use capacities p_0(i)=i+1 and p_1(i)=q-i, for
i=0,...,q-1, and witnesses W_i=W(p_0(i),p_1(i)). The pairs form an
antichain. Thus W_i appears in every realization set for a boundary
of label i, and in no realization set of a different label.

### 4. Constructive finite Ramsey witnesses inside the realization set

Fix a boundary A and its pointed type t. All diagrams in this step
extend A and every vertex outside A has type t over A. Call those
vertices additional vertices. We prove the following finite extension
claim for any red target R and blue target D of this form, with a
specified ordering of the additional vertices of R. If its first k
additional vertices form the actual finite diagram X over A, there is
a finite legal extension C of X such that every red/blue coloring of
the additional vertices of C that colors the additional vertices of X
red contains either a red copy of R or a blue copy of D, fixing A.
The red copy need not use the designated prefix.

Induct lexicographically on (the number of additional vertices of D,
the number of unplaced additional vertices of R). If D has no additional
vertices then its blue copy is vacuous. If R has no unplaced vertex then
X is a red R. Otherwise delete one additional vertex d of D, leaving D'.
By induction on the first coordinate, there is a finite diagram T over
A with the claimed red R / blue D' property, using empty prescribed
prefix for R (so X is not needed to construct T). Freely amalgamate T
and X over A. A red R in T already wins.

For each induced copy Y of D' in T over A, choose an embedding onto Y
and add a distinct new point z_Y. Attach z_Y to X by the pointed table of the next vertex of R over its
prescribed prefix, and to Y by the pointed table of d over D'. Keep
all existing tables on the base and put zero on all other tuples
involving z_Y. The two prescribed tables agree on A and z_Y by type t.
A guarded tuple containing z_Y has its other entries in X or Y, because
X and Y have no E across their parts outside A and z_Y has no E links
elsewhere. Thus the enlarged diagram is legal. For each Y, use induction
on the second coordinate for the prefix enlarged by z_Y. Freely glue
its promised red R / blue D extension over exactly that enlarged prefix.
All these finitely many gluings preserve every previous table.

For an arbitrary coloring with X red, either T contains a red copy of
R or it contains a blue copy Y of D'. If z_Y is blue, Y and z_Y give a
blue D. If z_Y is red, the extension attached to the enlarged red
prefix gives a red R or a blue D. This closes the finite recursion.
If D' has zero additional vertices, the unique image over A has no additional vertices.

With empty prescribed prefix this gives a finite red R / blue D
witness. For any fixed diagram W over A, recursively construct a
finite witness for k colors. One color uses W itself. Given a witness
C_k for k colors, apply the two-color construction with red target W
and blue target C_k. In a (k+1)-coloring, the first color is red and
the other k are blue. A blue C_k supplies a monochromatic W by its
defining property. This construction uses only finite lists and
guarded table operations. No appeal to compactness or to a finite
numeric experiment is needed.

Embed the resulting witness into M over A by the extension property.
It proves that every finite coloring of P_A gives a monochromatic
copy of W, whenever W with its required pointed tables is legal.
For any induced self-embedding f of M, pulling a coloring back along f
proves the same for the transported pattern in f[P_A].

### 5. Least-boundary coloring and persistence

Fix q. For each delta vertex x and each label i, call a finite
boundary B a candidate if it has the boundary diagram of capacities
p_0(i),p_1(i) and x belongs to its realization set. Give finite sets
the injective integer rank w(B)=sum_{b in B} 2^b, using the natural
number vertex names of M. The largest element in a symmetric
difference certifies injectivity: the sum of all strictly smaller
powers is less than its power. If x has candidates choose a label of
some least-rank candidate, breaking ties by the least label. Give
vertices without candidates an arbitrary color.

Fix f and i, and choose a copy of A_i in M. On its transported
realization set f[P_{A_i}], every point has a candidate of label i and
rank w(f[A_i]). Thus the pair consisting of the chosen label and the
minimum candidate rank takes finitely many values there. Step 4 produces
an induced W_i in this transported set on which that pair is constant,
say (j,k). All its vertices lie in the realization set of a SINGLE
label-j boundary, since rank is injective and the realization set only
depends on the boundary as a set. Step 3 forces j=i. Therefore f[M_delta]
contains a vertex colored i, for every i. This proves the displayed
statement, with no bound on q.

## Verification map

Run the exact symbolic checker with Python 3.12 from this directory.

```sh
python3.12 -B verify_local.py
```

The checker enumerates the possible ordered roles of every guarded rule tuple. It represents the variable positions and sizes by integer difference constraints. Each constraint conjunction is feasible exactly when its weighted constraint graph has no negative cycle. This checks all path lengths and clique sizes in the construction, since the constraints range over unbounded integers. It verifies the local rules for attached witnesses, the restrictions to boundary and pointed tables, and the rule activations used in the clique upper bound. A finite automaton comparison checks the trail language for every length. A finite membership-profile computation checks the two guard arguments for free gluing and one-point attachments.

`ExactCore.lean` verifies the unique mark on each path, the induced clique capacity bound, the witness trails, the antichain of capacity pairs, and the guard containment step. Its least-boundary theorem proves persistence once supplied with the monochromatic-witness and exclusion properties. The written proof above supplies those properties, the generic limit construction, and their application to the concrete diagrams. The symbolic verifier and Lean file together check the finite and discrete ingredients of that written proof. They leave the construction of the generic limit and the finite Ramsey induction in the written proof.
