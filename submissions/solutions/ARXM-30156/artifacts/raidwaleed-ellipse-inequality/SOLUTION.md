# An ellipse version of Smarandache's vector-sum inequality

## Target and scope

This answers **Open Problem 8** in Florentin Smarandache, *Nine Solved and Nine Open Problems in Elementary Geometry*, arXiv:1003.2153v4, p. 10. The source proves a circle inequality and asks for a corresponding statement for an ellipse. The result below is an elementary reduction to that circle argument, with the semiaxis factor made explicit. It is not a claim to resolve the other questions in the anthology, or a claim that the affine-normalization method is new mathematics.

Source: <https://arxiv.org/pdf/1003.2153v4#page=10>.

## Statement

Let an ellipse have center O, perpendicular unit principal directions e1,e2, and semiaxes a >= b > 0. Let A1,...,An be n >= 2 distinct points on it. There exist distinct i,j such that

    |(Ai-O) + (Aj-O)| >= 2 b cos(pi/n).                 (1)

Here a,b are **semiaxes**, not full axis lengths. The same bound applies after any rigid motion of the ellipse. If the full minor-axis length is B=2b, the right side is B cos(pi/n).

A stronger statement retains both axes. Write Ai-O = xi e1 + yi e2. Some distinct i,j satisfy

    (xi+xj)^2/a^2 + (yi+yj)^2/b^2 >= 4 cos^2(pi/n).    (2)

The constant in (2) is sharp for every fixed ellipse and every n: it cannot be increased uniformly over configurations. The Euclidean corollary (1) is not asserted to be the optimal bound for each fixed noncircular ellipse.

## Proof

Normalize each ellipse point to Ui=(xi/a,yi/b), a point on the unit circle. The points remain distinct because a,b are nonzero. Choose their angular parameters in increasing order,

    0 <= theta1 < ... < thetan < 2pi,

and use cyclic notation theta(n+1)=theta1+2pi. The n positive consecutive gaps sum to 2pi. At least one gap delta therefore satisfies 0 < delta <= 2pi/n <= pi. Its endpoints are two distinct original points, including when it is the wraparound gap.

For this pair, the cosine addition identities give

    |Ui+Uj|^2 = 2+2cos(delta) >= 2+2cos(2pi/n)
              = 4cos^2(pi/n).

This proves (2). Equivalently, its normalized midpoint is at least cos(pi/n) from the center. The inverse normalization is D=diag(a,b), so for every vector v,

    |Dv|^2 = a^2 vx^2 + b^2 vy^2 >= b^2(vx^2+vy^2).

Apply this to v=Ui+Uj and take nonnegative square roots. Since n>=2, cos(pi/n)>=0, giving (1). When a=b=R this is exactly the circle bound in the source. For n=2 the right side is zero and the inequality remains valid; an antipodal pair attains it.

## Sharpness of the normalized inequality

For any n>=2 take Ui=(cos(2pi i/n),sin(2pi i/n)), i=0,...,n-1, and Ai-O=D Ui. These are distinct points on the given ellipse. The smaller circular angle between any two distinct Ui,Uj is at least 2pi/n. Hence |Ui+Uj|<=2cos(pi/n) for every pair, and neighboring pairs give equality. Thus the largest normalized vector sum in this configuration equals the right side of (2), proving sharpness for every a,b.

This does not prove Euclidean sharpness when a>b. No maximum, minimum, or equality classification for that stronger optimization problem is claimed.

## Verification and attribution

The complete mathematical argument is the proof above. `EllipseInequality.lean` kernel-checks the finite-gap pigeonhole theorem, the trigonometric pair identity and monotonicity estimate, the lower-semiaxis transport, and their combined cyclic ellipse estimate for arbitrary n>=2. That final theorem takes an explicit cyclic angular encoding; existence of that encoding for arbitrary distinct ellipse points, and normalized sharpness, are proved in the written argument rather than formalized in Lean.

The accompanying checker uses exact rational arithmetic for affine transport and tests the analytic formula over varied configurations. Numerical checks are regression evidence, not a proof of the universal theorem. The circle pigeonhole argument and the circle inequality are explicitly credited to the source; the submitted contribution is their precise ellipse reduction.

Checks run with the repository's pinned Lean 4.36.0/Mathlib environment:

    python3.11 tools/lean_check.py --require-compile submissions/solutions/ARXM-30156/artifacts/raidwaleed-ellipse-inequality/EllipseInequality.lean
    python3.11 submissions/solutions/ARXM-30156/artifacts/raidwaleed-ellipse-inequality/check.py
    python3.11 scripts/verify_submissions.py submissions/solutions/ARXM-30156/raidwaleed-ellipse-inequality.json

The Lean compilation and allowed-axiom audit passed on 8 declarations. Regression checks passed on 2,000 exact rational transport cases, 400 exact rational configurations, 1,000 floating-point gap cases, and 65 normalized sharpness examples. Two false strengthenings are rejected by exact rational witnesses. The submission validator passed; scientific acceptance remains a maintainer decision.

Submission category: `reduction`, because the contribution answers a named question in a larger anthology by a reversible normalization and a lower singular-value bound.
