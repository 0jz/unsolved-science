# Ellipsoid-circumscribed polyhedra reduce exactly to sphere-circumscribed ones

## Target and scope

**Open Problem 2.5** of F. Smarandache, *Nine Solved and Nine Open Problems in Elementary Geometry*, arXiv:1003.2153v4, p. 2 (<https://arxiv.org/pdf/1003.2153v4#page=2>), verbatim:

> **Problem 2.** Let's consider a polygon (which has at least 4 sides) circumscribed to a circle, and D the set of its diagonals and the lines joining the points of contact of two non-adjacent sides. Then D contains at least 3 concurrent lines.
>
> **2.4.** What about generalizing this problem in a 3D-space: a sphere and a polyhedron circumscribed to it?
>
> **2.5.** Or instead of a sphere to consider an ellipsoid and a polyhedron ellipsoido-scribed to it?

**Result:** 2.5 is exactly equivalent to 2.4. One invertible affine map carries every sphere configuration to an ellipsoid configuration and back, and it preserves every incidence the problem can ask about. This is a reduction by standard affine geometry, the three-dimensional counterpart of the affine reduction of 2.3. It does not answer 2.4, and it says nothing about 2.1 or 2.2.

## Conventions

S is the unit sphere and B the closed unit ball. A non-degenerate ellipsoid is E = {y : (y−o)ᵀQ(y−o) = 1}, with Q symmetric positive definite and solid K (≤ 1).

A polyhedron P is **circumscribed** about S (resp. E) if it is a bounded convex polyhedron containing B (resp. K) whose face planes each meet S (resp. E) in exactly one point. A plane section of an ellipsoid is empty, a point or an ellipse, so this is ordinary tangency. Containment must be required, because tangent face planes alone also allow an exsphere-like position. It also puts each contact point in its face, since the point lies in K ∩ H ⊂ P ∩ H.

2.4 does not say which lines replace D in space. To fix ideas, D(P) consists of the following lines, each counted once:

- lines through two vertices not joined by an edge;
- lines through the contact points of two faces with no common edge.

The proof uses only how D(P) is built, so it applies unchanged to any family of lines or planes defined from vertices, edges, faces, adjacency and contact points by joining points and intersecting planes. That covers space diagonals only, "non-adjacent" read as "no common vertex", and the planes mentioned on p. 3. The **concurrence profile** of P consists of the count m_P(X) of lines of D(P) through each point X, together with the partition of D(P) into parallel classes.

## Statement

Let E be a non-degenerate ellipsoid. Some invertible affine map φ(x) = o + Mx has φ(S) = E, and every such φ satisfies the following.

1. P ↦ φ(P) is a bijection from the polyhedra circumscribed about S onto those circumscribed about E. It preserves the combinatorial type and sends the contact point of each face F to that of φ(F).
2. D(φ(P)) = {φ(L) : L ∈ D(P)}, and L ↦ φ(L) is injective.
3. m_{φ(P)}(φ(X)) = m_P(X) for every point X. Two members are parallel, meet or are skew exactly when their images are.

So for every combinatorial type, the profiles attainable about E are exactly the transports m_P ∘ φ⁻¹ of those attainable about S. The possible concurrence counts, their maximum, and whether three lines are concurrent are therefore independent of the ellipsoid's centre, axes and axis ratios. Any answer to 2.4 is an answer to 2.5, and conversely.

## Proof

**Ellipsoids are affine images of spheres.** By the spectral theorem, write Q = RΛRᵀ with R orthogonal and Λ = diag(λᵢ), λᵢ > 0, and set M = RΛ^(−1/2). Then (Mx)ᵀQ(Mx) = xᵀx, so φ(S) = E and φ(B) = K. Conversely, for any invertible M, φ(S) = {y : |M⁻¹(y−o)| = 1}; the Lean file writes this as |adj(M)(y−o)|² = det(M)².

**What φ preserves.** φ is a bijection whose inverse y ↦ M⁻¹(y−o) is also affine.

- It maps lines and planes to lines and planes; n·x + s = 0 goes to (M⁻ᵀn)·(y−o) + s = 0.
- It maps closed half-spaces to closed half-spaces.
- It preserves affine combinations, and hence segments, convexity and affine dimension.
- It is a homeomorphism, and it multiplies directions by M.
- Being a bijection, it satisfies X ∈ L ⇔ φ(X) ∈ φ(L) and φ(A ∩ A′) = φ(A) ∩ φ(A′).

**Faces.** φ(P) is a bounded convex polyhedron. A face F = P ∩ H, with P on one side of H, goes to φ(F) = φ(P) ∩ φ(H), with φ(P) on one side of φ(H), and dim φ(F) = dim F. The same argument for φ⁻¹ shows that F ↦ φ(F) is an inclusion-preserving bijection of face lattices, so vertices, edges, faces, incidences and adjacencies all correspond.

**Tangency.** Since φ(H ∩ S) = φ(H) ∩ E, a plane H meets S exactly in t if and only if φ(H) meets E exactly in φ(t). Also B ⊂ P ⇔ K ⊂ φ(P). Hence P is circumscribed about S iff φ(P) is circumscribed about E, with contact points corresponding, and every P′ circumscribed about E equals φ(φ⁻¹(P′)). In coordinates, the tangent plane t·x = 1 at t ∈ S goes to (M⁻ᵀt)·(y−o) = 1. Because Q(φ(t)−o) = (MMᵀ)⁻¹Mt = M⁻ᵀt, this is (φ(t)−o)ᵀQ(y−o) = 1, the classical tangent (polar) plane of E at φ(t).

**Lines.** Each member of D(P) is the line through two vertices or two contact points, selected by a face-lattice condition. φ maps the line pq onto φ(p)φ(q) and preserves the face lattice, the vertices and the contact points, so D(φ(P)) = φ(D(P)). φ is injective on lines, so coincident constructions stay coincident and distinct ones stay distinct. Since every point is some φ(X), the equivalence X ∈ L ⇔ φ(X) ∈ φ(L) gives m_{φ(P)}(φ(X)) = m_P(X). Meeting and parallelism are preserved, and therefore so is skewness. Families of planes built the same way behave the same way. ∎

## What the Lean file checks, and what is proved only in writing

`EllipsoidConcurrence.lean` imports only `Mathlib`. It works in coordinates with an arbitrary real 3×3 matrix M, det M ≠ 0, entered entry by entry, with its adjugate written out. It proves:

- the inverse of φ and its bijectivity;
- the incidence certificate eval(mapPlane h, φ(u)) = det(M)·eval(h, u), with mapPlane h exactly φ(h), and eval(pullPlane h, u) = eval(h, φ(u)) for preimages;
- preservation of concurrence, in both directions and member by member, for arbitrary indexed families of planes, of lines given as pairs of planes, and of lines through two points, and preservation of proportional directions;
- that x² + y² + z² = 1 iff φ(x, y, z) satisfies |adj(M)(v−o)|² = det(M)², and that this ellipsoid is exactly φ(S);
- the transfer of "meets in exactly one point" from S to E (image planes) and from E to S (preimage planes), and that t·x = 1 meets S only at t;
- that the image of t·x = 1 is, up to the factor det M, the polar plane of E at φ(t). An expansion identity shows that the polar normal is half the gradient, and the polar plane contains its base point when that point lies on E;
- the diagonal case M = diag(a, b, c) in the familiar forms ((x−o_x)/a)² + ((y−o_y)/b)² + ((z−o_z)/c)² = 1 and u(x−o_x)/a + v(y−o_y)/b + w(z−o_z)/c = 1.

Proved only in writing:

- that every non-degenerate ellipsoid is φ(S);
- the polyhedral layer: convexity, faces, the face-lattice bijection and containment;
- the definition of D(P), and how its profile reduces to the incidence statements.

## Not claimed

- No answer to 2.4: nothing about how many lines of D(P) are concurrent for a polyhedron circumscribed about a sphere, or whether three always are.
- Nothing about 2.1 or 2.2, the planar circle questions, and nothing new about 2.3.

## Checks run

These checks were run locally with Lean 4.33.1 and Mathlib v4.33.1:

- `lake env lean EllipsoidConcurrence.lean` exits 0 with no output, so there are no errors and no warnings.
- On a temporary copy, `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` for all 39 theorems.

The site's Lean 4.36.0 / Mathlib v4.36.0 is not installed here, so the file has not been run against that version.
