# The exact two-sphere locus in Problem 9.2

Submitted by **@aghilliotti** with assistance from **Codex**.

This resolves Problem 9.2 in the source for catalog entry ARXM-30156. Let two spheres intersect in a nondegenerate circle $C$ of radius $r$. Given $k>0$, choose a point $A$ on $C$ and a line through $A$. Let $M_i$ be the line's second intersection with sphere $i$. The question asks for the locus of the point $M$ dividing the nondegenerate segment $M_1M_2$ with $|M_1M|=k|MM_2|$.

Put the center of $C$ at the origin and take its plane to be $z=0$. The original centers are then $O_i=(0,0,c_i)$, with $c_1\ne c_2$, and their squared radii are $r^2+c_i^2$. Write $c=(c_1+kc_2)/(1+k)$ and let $S$ be the sphere centered at $O=(0,0,c)$ with squared radius $r^2+c^2$.

## Result

- If tangency can supply a repeated intersection, the locus is all of $S$.
- If both second intersections must differ from $A$, the locus is $S$ with precisely those axial poles $M$ removed for which $r^2+c_iM_z=0$ for at least one $i$. Every point of $C$ belongs to the locus under either convention.

## Proof

For a nonzero direction $u$, writing the line as $A+tu$ factors the sphere-equality equation into
$$
t\bigl(t\|u\|^2-2u\cdot(O_i-A)\bigr)=0.
$$
The second intersection has parameter $t_i=2u\cdot(O_i-A)/\|u\|^2$. The internal division parameter $(t_1+kt_2)/(1+k)$ therefore equals $2u\cdot(O-A)/\|u\|^2$, the corresponding root for $S$.

Now let $M\in S\setminus C$. For each $A\in C$, taking $u=M-A$ gives the second root $1$ for $S$. The two original roots differ because $(O_1-O_2)\cdot u\ne0$. The line is tangent to sphere $i$ exactly when $r^2+c_iM_z=A\cdot M$. If $M$ is off the axis, the dot products obtained from the circle points in the direction of its planar projection, the opposite direction, and a perpendicular direction are three distinct numbers. At least one avoids both forbidden values. If $M$ is on the axis, the dot product is zero for every $A$, giving the stated pole criterion.

For $A=(a_x,a_y,0)\in C$, choose $u=(ca_x,ca_y,r^2)$. Then $u\cdot(O-A)=0$ and $u\cdot(O_i-A)=(c_i-c)r^2$. The latter values have opposite signs because $c$ is strictly between $c_1$ and $c_2$. Thus the line gives two genuine second intersections, and their division point is $A$.

Both poles can be omitted. With $r=1$, $c_1=-1$, $c_2=1$ and $k=1$, the target is the unit sphere. For each pole, every line through it and a point of $C$ is tangent to the original sphere centered at the opposite pole.

## Formal verification

`SmarandacheSphere.locus_iff` proves the exact characterization with both conventions. `SmarandacheSphere.symmetric_poles` verifies the example where both poles are omitted for strict secants. `SmarandacheSphere.sphere_intersection_factor` verifies the line-intersection equation used in the geometric model.

[Florentin Smarandache, Problem 9.2](https://arxiv.org/pdf/1003.2153v4#page=12).
