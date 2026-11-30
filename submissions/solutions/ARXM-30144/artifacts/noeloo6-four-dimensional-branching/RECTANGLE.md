# Rectangular maximal-distance minimizers at and above the inradius

Let Q=[−a,a]×[−b,b], a≥b>0. A competitor is a nonempty compact connected planar set S, of length measured by one-dimensional Hausdorff measure, whose closed r-neighborhood contains the target. We classify every minimizer for the four vertices at every r≥0 and, for the boundary or the whole filled rectangle, at every r≥b. The Sofia collection names the rectangle boundary in Question 3.3. Cherkashin, Gordeev, Strukov and Teplitskaya studied the small-radius boundary regime. [Source question](https://arxiv.org/pdf/2611.03403#page=5) · [Small-radius result](https://arxiv.org/abs/2106.00809)

Write R=√(a²+b²), r₀=2b/√3 and J=a−b/√3. For a>b the four-vertex optimizer is unique below R and given by the following table.

| Radius | Network | Length |
| --- | --- | --- |
| 0≤r<r₀ | Spine from (−J,0) to (J,0) with four straight leaves towards the corners, each of length r₀−r | 2a+2√3 b−4r |
| r₀≤r<R | Horizontal segment with endpoints (±[a−√(r²−b²)],0) | 2[a−√(r²−b²)] |
| r≥R | Any singleton belonging to all four closed corner disks | 0 |

When a=b there are exactly two optimizers below R, the displayed network and its quarter turn. At r=R the unique singleton is the center. The same table, restricted to r≥b, gives all optimizers for the boundary and the filled rectangle. For r<b the four-vertex bound is strict for both continuum targets.

## Reduction to three pairings

For each corner P choose a contact point in its disk D(P,r). A finite-length continuum joining four chosen points contains a subtree joining them: successively join a new point by an injective rectifiable arc, stopping at its first encounter with the existing tree. Existence of such arcs in a finite-length continuum follows, for example, from Alberti and Ottolini, Proposition 3.4. After pruning and suppressing degree-two vertices, the tree admits a four-leaf binary shape with two junctions X,Y and one of the three pairings of the labels. Contacts on internal edges can be attached as zero-length leaves; a degree-four junction splits into two coincident junctions. This also covers repeated contacts. For pairing P₁P₂ | P₃P₄ its length is bounded below by

    F(X,Y)=|X−Y|+dist(X,D₁)+dist(X,D₂)+dist(Y,D₃)+dist(Y,D₄).

Conversely the segment XY and four shortest contact segments realize a connected competitor of length at most F for the four corners. Thus the least length is the least of three convex minimizations. Equality forces straight arcs between their endpoints and nearest contacts, including zero-length leaves. A finite-length continuum containing an extra point outside this compact tree would incur positive additional length. [Arc theorem](https://cvgmt.sns.it/media/doc/paper/3362/alberti-ottolini-Golab-v4.4.pdf)

For the left-pair/right-pair topology, average a minimizer under the horizontal reflection and the vertical reflection accompanied by interchanging X and Y. Convexity gives an axial representative with X=(−x,0), Y=(x,0), 0≤x≤a (clipping to this interval can only help). With t=a−x, the resulting minimum is

    H(a,b)=2 min_{0≤t≤a} [a−t+2(√(t²+b²)−r)₊].

For the top-pair/bottom-pair topology it is H(b,a). For the diagonal pairs central inversion fixes the labels of each pair as a set; averaging sends both junctions to zero, giving 4(R−r)₊.

## Minimization and topology comparison

For r<R the untruncated branch of the scalar objective has derivative −1+2t/√(t²+b²). The clipped branch has slope −1. The minimizing t for H(a,b) is b/√3 below r₀ and √(r²−b²) above it. At r₀ they coincide. For H(b,a) the same prescription holds with a,b exchanged and the answer for t clipped above at b. The horizontal value is strictly below the diagonal value for r<R, since at t=a its differentiable objective has derivative −1+2a/R>0.

If a>b and b≤a/√3 the vertical optimizer collapses at zero and equals the diagonal value. Otherwise R>2a/√3. In the two linear regimes the vertical minus horizontal difference is 2(√3−1)(a−b)>0. Here “two linear regimes” means radii up to 2b/√3, when both lengths are linear. When both are segments, set u=√(r²−a²), t=√(r²−b²). Then

    (t−u)/(a−b)=(a+b)/(t+u)>1

because t<a and u<b. Hence the horizontal segment is shorter. In the intermediate range 2b/√3≤r≤2a/√3 the derivative of the vertical minus horizontal difference is −4+2r/√(r²−b²)≤0. Its value at the upper endpoint is positive by the segment comparison. For a=b the axial topologies tie and both beat the diagonal topology.

## Uniqueness within an axial topology

At a proposed right junction Y the unit gradients of the two active corner distances point from the corners toward Y. Their vertical parts cancel. In the four-leaf case their horizontal components are both −1/2. In the segment case the two distances to disks vanish at their boundaries, and their subgradients may be scaled by λ=r/(2t)∈(0,1]. This again gives horizontal component −1/2. With opposite signs at the left junction, these supporting linear functions cancel the derivative of the positive-length spine. Any other minimizer must attain equality in every supporting inequality. Equality for a corner forces the same junction to lie on its supporting line through that corner: project the Euclidean distance onto its unit gradient, then take the positive part and the factor λ. For 0<λ<1 equality at the disk boundary additionally forces the displacement in that normal direction to vanish. The two nonparallel corner lines on each side intersect only at the prescribed junction (t>0 and b>0). This fixes both junctions. The equality rule for straight contact arcs then gives precisely the network in the table. At or above R, any zero-length continuum is a singleton, and convexity of a disk reduces covering Q to covering its corners.

## Coverage and the sharp inradius transition

For b≤r<r₀, the r-neighborhood of the spine covers its middle rectangular slab. In the upper-right endcap [J,a]×[0,b], the capsule about the upper-right leaf contains all four vertices of that cap. The two vertices on x=J are within b of the junction, the point (a,0) is within b/√3 of it, and the corner (a,b) is at distance r from the leaf tip. The capsule is convex, so it contains the whole cap. Reflection covers the other caps. For r≥r₀ a segment or singleton plus a closed disk is convex and contains the four corners, and so contains Q.

For r<b the top midpoint (0,b) is farther than r from the spine. Among reflected leaves its nearest distance is attained on an upper leaf. Points on the upper-right leaf have coordinates (a−s/2,b−√3 s/2) with r≤s≤r₀. Their squared distance from that midpoint is a²−as+s². If s≥a this is at least a²>r². If s<a it is s²+a(a−s)>r². For the vertical square optimizer use the right-side midpoint instead. Every four-vertex optimizer therefore fails to cover even the boundary for r<b; existence of continuum minimizers gives a strict gap whenever the optimum is finite. For the filled target with r=0 the length is infinite.

The interval b≤r<R includes nondegenerate four-leaf networks, their exact transition to a segment, and the complete set of square symmetries. Determining boundary minimizers at all radii below the inradius would require additional work. `Rectangle.lean` checks the midpoint obstruction and the strict comparison for the two segment orientations.
