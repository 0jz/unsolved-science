# Projections onto the edges and faces of a polyhedron

Florentin Smarandache's Open Problems 1.1 and 1.2 ask for three-dimensional counterparts of a polygon identity. In the polygon, the sum of the squared distances from each edge foot to the start of its oriented edge equals the corresponding sum to the ends. In a polyhedron there are many boundary walks. Each closed walk gives such an equality, and each step can use either an edge foot or a face foot. [Problem statement, p. 1](https://arxiv.org/pdf/1003.2153v4#page=1)

## The identities

Fix a point $M$ in Euclidean three-space. Take a sequence of polyhedron vertices $V_0,\ldots,V_s$. For step $i$, use either of these constructions.

- **Edge projection (1.1).** If $V_{i-1}V_i$ is an edge, project $M$ orthogonally to its supporting line to obtain $H_i$.
- **Face projection (1.2).** If $V_{i-1}$ and $V_i$ lie on the same face, project $M$ orthogonally to that face's supporting plane to obtain $H_i$. The step may join nonadjacent vertices of that face.

Then

$$
\sum_{i=1}^s \bigl(|H_i-V_{i-1}|^2-|H_i-V_i|^2\bigr)
=|M-V_0|^2-|M-V_s|^2.
$$

When $V_s=V_0$, the right side vanishes. Thus the sum over starts equals the sum over ends. The feet may come from different faces at successive steps. In particular, for adjacent faces with feet $H$ and $K$ and shared edge $AB$,

$$
|H-A|^2-|H-B|^2=|K-A|^2-|K-B|^2.
$$

These formulas allow projections outside the bounded face or edge. If the construction requires a foot on the bounded feature, the same proof applies to every step where the perpendicular meets it. A nearest-point projection clamped to an endpoint has a different perpendicularity condition.

## Proof

Write $A=V_{i-1}$ and $B=V_i$. In either construction $M-H_i$ is perpendicular to $B-A$. Expanding the two squared-distance differences gives

$$
(|M-A|^2-|M-B|^2)-(|H_i-A|^2-|H_i-B|^2)
=2(M-H_i)\mathbin{\cdot}(B-A)=0.
$$

Hence each step contributes precisely the drop in the vertex function $V\mapsto |M-V|^2$. Adding cancels every intermediate value, including at repeated vertices. Applying the same step formula to each face at a shared edge proves the two-face identity.

## Which weighted sums vanish for every source point?

Assign real weights $w_j$ to any finite collection of allowed directed steps. At each vertex $v$ let $b_v$ be the total weight leaving $v$ minus the total weight arriving there. The weighted sum of the left-hand differences is exactly

$$
\sum_v b_v|M-v|^2
=\sum_v b_v |v|^2-2 M\mathbin{\cdot}\sum_v b_v v .
$$

The $|M|^2$ term cancels because each step contributes its weight once with each sign. Thus the necessary and sufficient conditions for the sum to vanish for every $M$ are $\sum_v b_v v=0$ and $\sum_v b_v|v|^2=0$. Necessity follows by evaluating at the origin and then at the three coordinate unit vectors. Balanced weights ($b_v=0$ at every vertex) work for every embedding. The two displayed conditions also detect extra identities that depend on a particular embedding.

Using every edge once with arbitrary orientations can give a nonzero sum. For the unit cube with vertices in $\{0,1\}^3$, orient each edge toward its increasing coordinate and take $M=(0,0,0)$. Every step contributes $-1$, giving $-12$.

## Verification

The Lean file proves the squared-distance identity in real Cartesian coordinates from the perpendicularity equation, its two-face consequence, the path formula for every finite list of steps, and the closed-walk equality. The weighted characterization is proved above by collecting coefficients. [Lean source](ProjectionWalk.lean)
