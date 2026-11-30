# Ellipse tangency and concurrence reduce exactly to the circle

## Target and scope

This addresses **Open Problem 2.3** in Florentin Smarandache, *Nine Solved and Nine Open Problems in Elementary Geometry*, arXiv:1003.2153v4, p. 2. The source asks for the ellipse analogue of its concurrent-line construction for a polygon circumscribed about a circle. The answer is an exact equivalence: for a fixed number of sides, all attainable concurrence counts are unchanged by replacing the circle with any nondegenerate ellipse.

Source: <https://arxiv.org/pdf/1003.2153v4#page=2>.

This is a reduction using standard affine geometry, explicitly credited as such. It does not claim new answers to the separate circle optimization questions 2.1 and 2.2, and does not address the sphere or ellipsoid questions 2.4 and 2.5.

## Precise statement

Let E be any nondegenerate ellipse. Let P be a bounded convex polygon with n>=4 sides, each supporting E and tangent to it. For P, form the collection D(P) consisting of:

1. the lines through pairs of nonadjacent polygon vertices (diagonal lines); and
2. the lines joining contact points of two nonadjacent polygon sides.

Treat D(P) as a set of geometric lines: coincident constructions count once. Let m_P(X) be the number of distinct lines of D(P) through a finite point X.

There exists an invertible affine map T sending the unit circle to E. Its inverse sends P to a polygon Q circumscribed about the unit circle, and

    D(P) = { T(L) : L in D(Q) },
    m_P(T(X)) = m_Q(X) for every finite point X.        (1)

Conversely, every circle configuration Q produces an ellipse configuration P=T(Q) with (1). Consequently, for each n, the set of possible concurrence profiles and the possible maximum concurrence counts is independent of the ellipse's center, orientation, and axis ratio. In particular, the source's lower bound of three concurrent lines transfers from its circle case to ellipses with exactly the same nondegeneracy conventions.

## Proof

After choosing principal coordinates, write

    T(u,v) = (ox+a*u, oy+b*v),       a,b>0.

Its inverse is ((x-ox)/a,(y-oy)/b), so T is a bijection of the affine plane. It sends the unit circle onto E, sends lines onto lines, and preserves incidence, intersections, parallelism, collinearity, convex combinations, and bounded convex polygons. In particular, vertices, sides, and adjacency are transported without change.

For clarity, tangency is not being inferred from preservation of angles. The circle tangent at U=(u,v) with u^2+v^2=1 has equation

    u*r+v*s=1.

Substitution of T^{-1} gives the image line

    u*(x-ox)/a + v*(y-oy)/b = 1.                     (2)

At A=T(U), (2) is precisely the tangent to

    (x-ox)^2/a^2+(y-oy)^2/b^2=1.

One can also see uniqueness and support directly: T maps the closed unit disk to the closed elliptical disk, and a circle support line meeting that disk only at U maps to a support line meeting the elliptical disk only at T(U). Thus contacts correspond exactly.

Every diagonal line is determined by its endpoint vertices, and every allowed contact chord is determined by two contact points of the same nonadjacent side pair. Both constructions therefore commute with T. Its inverse proves the correspondence is onto. It is one-to-one on geometric lines: T(L1)=T(L2) implies L1=L2 after applying T^{-1}. In particular, duplicate constructions, distinct-line counts, and parallel-line exceptions are all preserved.

Finally, X belongs to L if and only if T(X) belongs to T(L). Applying this to each distinct line proves (1), in both directions. Taking maxima over all points and then over configurations gives the stated count equivalence. This proves the ellipse reduction without needing an unsupported formula for the circle maximum.

## Algebraic certificate

For a line L with coefficients (p,q,r), let eval(L,(u,v))=p*u+q*v+r. A coefficient representative for its image under T is

    mapLine(L) = (b*p, a*q, a*b*r-b*p*ox-a*q*oy).

For every point U, exact expansion gives

    eval(mapLine(L),T(U)) = a*b*eval(L,U).             (3)

Because a*b is nonzero, (3) proves incidence equivalence. `EllipseConcurrence.lean` kernel-checks the map and inverse, the exact certificate (3), the corresponding tangent equation, and concurrence equivalence for an arbitrary indexed family of lines. The geometric interpretation of a supporting polygon and the collection D(P) is supplied by the proof above. The exact rational checker additionally compares the complete distinct-line concurrence profiles of sample polygons and their affine images.

This submission concerns only Problem 2.3. The existing sphere-locus result (9.2), the pending projection identities (1.1/1.2), and the pending two-ellipse locus (9.1) are different questions.

## Checks run

With the repository's pinned Lean 4.36.0/Mathlib environment:

    python3.11 tools/lean_check.py --require-compile submissions/solutions/ARXM-30156/artifacts/raidwaleed-ellipse-concurrence/EllipseConcurrence.lean
    python3.11 submissions/solutions/ARXM-30156/artifacts/raidwaleed-ellipse-concurrence/check.py
    python3.11 scripts/verify_submissions.py submissions/solutions/ARXM-30156/raidwaleed-ellipse-concurrence.json

Lean compilation and the allowed-axiom audit passed on 48 declarations. The exact rational checker passed 2,000 incidence-and-inverse cases, 2,000 tangency-and-ellipse-membership cases, and 18 full concurrence-profile comparisons on polygons with 4 through 9 sides. It rejects singular maps and preserves a nonconcurrent triple as a negative control. These finite checks support reproducibility; the proof above establishes the universal geometric claim.
