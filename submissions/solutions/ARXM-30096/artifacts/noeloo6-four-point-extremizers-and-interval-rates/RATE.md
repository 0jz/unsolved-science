# Finite error bounds for Banakh’s interval symmetry constants

Let $L_r$ denote the continuous blurred symmetry number on $[0,1]$. It equals the ordinary measurable coloring infimum by Banakh’s Theorem 6.2. Write $b_r(n)$ and $m_r(n)$ for the blurred and ordinary discrete optima in counting measure. Then
$$0\le b_r(n)-nL_r\le \frac{13}{3r},\qquad
0\le m_r(n)-nL_r\le \frac{13}{3r}+\frac14+\sqrt{n\log(4nr)}.$$
The lower inequalities are the infimum relations of the cited theorem. They can also be obtained by extending a discrete coloring to unit cells. The continuous convolution interpolates linearly between successive discrete overlaps. The new upper estimate for the blurred discretization uses positive band-limited smoothing and exact sampling. Independent random rounding between discrete blurred and ordinary optima is an earlier method. [Banakh, Theorem 6.2 and Problem 6.6](https://arxiv.org/abs/1111.1015) · [Earlier finite random-rounding method](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r52)

## Positive sampling with bounded boundary loss

Scale the continuous interval to $[0,n]$. Pick measurable colors $f_i\ge0$ summing to one there, extend by zero, and choose them such that $\|f_i*f_i\|_\infty\le nL_r+\eta$ for each color. Here $*$ is ordinary convolution and the arbitrary $\eta>0$ avoids an attainment assumption. Use $\operatorname{sinc}(x)=\sin(\pi x)/(\pi x)$ and the kernel
$$ K(x)=\tfrac3{10}\operatorname{sinc}(x/5)^4.$$
It is nonnegative, integrates to one and has Fourier transform supported in $[-2/5,2/5]$ in cycles per unit. Indeed the transform of $\operatorname{sinc}$ is the unit-width interval indicator, so the transform of its square is the unit tent. Plancherel gives $\int\operatorname{sinc}(x)^4dx=\int_{-1}^1(1-|u|)^2du=2/3$. Fourfold convolution and scaling give the stated support.

Put $g_i=f_i*K$ and $t=\sum_i g_i=\mathbf1_{[0,n]}*K$. These functions take values in $[0,1]$, and $g_i*g_i=(f_i*f_i)*(K*K)$ retains the same supremum bound. For every integer $s$,
$$\sum_{j\in\mathbb Z}g_i(j+1/2)g_i(s-j-1/2)=(g_i*g_i)(s).$$
To verify this sampling identity, periodize $h(x)=g_i(x)g_i(s-x)$. Each smoothed factor decays as $O((1+|x|)^{-4})$ for fixed $s,n$. The sum of translates converges uniformly on $[0,1]$. Its Fourier coefficients are $\widehat h(k)$, $k\in\mathbb Z$, by integration over translates. The product has Fourier support in $[-4/5,4/5]$, hence every nonconstant coefficient vanishes. The continuous periodization equals its constant term $\int h$ everywhere, in particular at $1/2$.

At the $n$ retained half-integer sites $x_j=j+1/2$, $j=0,\ldots,n-1$, put
$$\beta_i(j)=g_i(x_j)+(1-t(x_j))/r.$$
The new colors sum to one. The total deficit $D=\sum_j(1-t(x_j))$ is at most $1/2+\int |y|K(y)dy$. For a shift $y$, the number of retained sites with $x_j-y$ outside $[0,n]$ is bounded by $|y|+1/2$. Integrate this count against $K$. With $a=5/\pi$, split at $a$ and bound $K(y)\le(3/10)\min(1,a^4/|y|^4)$. This gives
$$\int |y|K(y)dy\le 2(3/10)a^2<5/3,\qquad D\le13/6.$$
Here $\pi>3$ suffices for the displayed strict bound. At each reflection, cutting the full sampled sum to retained pairs can only decrease it. For each retained pair the increase when passing from $g_i(x_j)g_i(x_k)$ to $\beta_i(j)\beta_i(k)$ is at most $((1-t(x_j))+(1-t(x_k)))/r$, by telescoping the product of two numbers in $[0,1]$. The total increase is at most $2D/r$. The reflection sums of the half-integer sites are integers, so the sampling identity applies at every discrete reflection. Letting $\eta$ tend to zero proves the blurred upper estimate.

## Ordinary colors and rational approximation

Independently color each site according to its probabilities in a minimizing discrete blurred coloring (the finite feasible domain is compact). For one reflection and color, the overlap is a sum of independent variables, one for each two-point orbit, of range length two, plus at most one fixed-point indicator of range length one. Its expectation exceeds the blurred overlap by at most $1/4$ since $p-p^2\le1/4$ at the fixed point. The sum of squared range lengths is at most $2n$. Hoeffding’s inequality bounds the probability of exceeding the expectation by $u$ by $\exp(-u^2/n)$. Taking $u=\sqrt{n\log(4nr)}$ and a union bound over $r(2n-1)$ color/center pairs gives a probability below one. This proves the ordinary estimate.

The result gives an effective two-sided approximation for $L_r$. Restrict the $n$ probability vectors to multiples of $1/Q$ and minimize over this finite set, obtaining raw optimum $B$. Each vector in the simplex can be rounded to the grid with coordinate errors at most $1/Q$ by rounding down and allocating the missing units to the largest remainders. Each normalized convolution changes by at most $2/Q$. Consequently
$$B/n-2/Q-13/(3rn)\le L_r\le B/n.$$
Enumeration is finite and can be costly. The displayed accuracy uses no assumption on a continuous minimizer.

For a separate explicit upper bound at $r=2$, take the first twelve red probabilities, in thousandths, to be $500,466,552,491,492,500,805,811,837,772,737,762$. Complete a 24-cell coloring by reflection and complementation. The largest raw convolution numerator is $4{,}987{,}766$ over a denominator of $10^6$, giving $L_2\le 2{,}493{,}883/12{,}000{,}000<5/24$. This is a feasible bound for the continuous problem and for the infimum with congruent color profiles, using the interval extension and the congruent-color theorem. It does not certify the 24-cell optimum. [Congruent-color theorem 5.9](https://admjournal.luguniv.edu.ua/index.php/adm/article/view/975)
