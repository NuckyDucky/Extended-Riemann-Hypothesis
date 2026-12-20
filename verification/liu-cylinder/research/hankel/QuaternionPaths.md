# Recovering crossings and measuring area on the cylinder

The signed contribution of all interior prime powers can be recovered
from two values of the curve. The observation points are determined by
the interval and the scales. For one specified subinterval, four values
give the mass with linear end weights. The last two sections give a
second way to integrate the same coordinates and account for curvature
between consecutive prime powers.

## Two coordinates at a crossing

Let $x$ be the centered identity reading and $y$ the centered reading at one of
the two inverse three-cycles. The two combinations measured by the triangles
in [ThreeLabels](ThreeLabels.lean) are

$$P=x+2y,\qquad U=2(y-x).$$

Thus $x=(P-U)/3$ and $y=(2P+U)/6$. The sign test $x\le 0$ is exactly
$P\le U$. If a row has to work for several groups, the same row must be
used throughout. The theorem `marking` preserves that order of choice.
For a path of interpolation errors these identities apply to the errors.
Using the sign test for the full readings still requires an arithmetic estimate.

On $P=0$ the two coordinates are $(-U/3,U/6)$. Write $a=-2\mathbf j+\mathbf k$
and consider $0,ta,ua,0$ with $0<t<u$. The product of the three factors
$1+w d$ for successive increments $d$ is

$$1+5(t^2+u^2-tu)w^2+5tu(u-t)a w^3.$$

Reversing the walk changes the cubic sign. The two products coincide modulo
$w^N$ exactly when $N\le 3$. Exchanging just the first two increments leaves
the product unchanged at every order because the factors commute on this line.
See [CancellationOrder](CancellationOrder.lean).

## The total signed weight from two samples

Use $s\in[0,1]$ for position in a fixed interval and
$k_v(s)=\min(s,v)-sv$ for a tent with its corner at $v$.
For the corrected ellipse counts in `ThreeLabels.prime_window`,
write $m_i$ for the mark of Frobenius at $p_i$ **after** raising it
to the exponent of $p_i$ in the sample. In the order identity,
transposition, three-cycle the marks are $-2,0,1$. The coefficients
$h_i$ may have either sign. The two ordinates $x,y$ have the same
subtracted center, so that

$$U(s)=2(y(s)-x(s))=\sum_i h_i m_i k_{v_i}(s).$$

Suppose $0<b\le v_i\le c<1$ for every term. Then

$$\boxed{\frac{U(b)}b+\frac{U(c)}{1-c}=\sum_i h_i m_i.}$$

Indeed, the two factors contributed by each tent are $1-v_i$ and
$v_i$. [WindowPaint](WindowPaint.lean) proves the identity in
`all_powers` as twice the $w^2\mathbf i$ coefficient of a single
closed walk. Its successive vertices, with $p_s=(x(s),y(s))$ and
$D(t)=(t,t)$, are

$$0,\ D(1/b),\ p_b,\ 0,\ D(1/(1-c)),\ p_c,\ 0.$$

To choose the samples in advance let $R$ be a nonempty finite set
of positive scales. Each term has $v=(n-rX)/(rH)$ for $r\in R$,
$H>0$ and an integer $rX<n<r(X+H)$. Use

$$b=\min\left(\tfrac12,\min_{r\in R}
 \frac{\lfloor rX\rfloor+1-rX}{rH}\right),$$

$$1-c=\min\left(\tfrac12,\min_{r\in R}
 \frac{r(X+H)-\lceil r(X+H)\rceil+1}{rH}\right).$$

The first and last possible integers give the required inequalities.
At an integer endpoint we move one full integer inward. A term exactly
at an endpoint has an identically zero tent and is excluded from the sum.
See `grid`, `inner` and `preset`. On the progression $n=a+dj$, $d>0$,
$j\ge0$, apply the same rule to $(rX-a)/d$ and $rH/d$. This can move
the observations further into the interval. The special case for odd
prime powers is `odd_power`.

If each measured $U$ has absolute error at most $\epsilon$, the total
has error at most $\epsilon(1/b+1/(1-c))$. This factor can grow as
the end gaps shrink. Computing either ordinate still requires its
arithmetic input. The identity controls the reconstruction error.
Proving a small value of the arithmetic sum is a separate problem.

## A subinterval and a single mark

For $a<b\le c<d$ use the difference of slopes

$$\frac{U(b)-U(a)}{b-a}-\frac{U(d)-U(c)}{d-c}.$$

Each $h_i m_i$ receives weight one on $[b,c]$, zero outside $(a,d)$
and linear weights on $[a,b]$ and $[c,d]$. If the open ends $(a,b)$ and
$(c,d)$ contain no positions, this gives exactly the total on $[b,c]$.
Two adjacent tests that use the same middle slope add to the wider
test. This also holds when that slope passes through several corners.
See `prime_mass`, `interior` and `adjacent`.

With the middle positions identified, write $a<b<c$ for the three
remaining abscissae and $\ell=b-a,\ r=c-b$. In [LocalPaint](LocalPaint.lean)
the walk

$$0,\ p_a,\ D(r),\ p_b,\ D(-\ell),\ p_c,\ 0$$

has $w^2\mathbf i$ coefficient $Q$ satisfying

$$2Q=r(U(b)-U(a))-\ell(U(c)-U(b)).$$

If the only position in $(a,c)$ is $v_i=b$ and $h_i\ne0$, then
$2Q/(\ell r h_i)=m_i$. A zero mark can be read at a known candidate
even if it creates no corner. After squaring, a transposition and the
identity both give the identity mark.

For the two translated rows the physical location is

$$Y=p^m(41/39)^{2d}(221/200)^e.$$

When $p>3$ its valuations at 2 and 3 are $-3e$ and $-2d$.
These determine both scale indices. Dividing out the scales leaves
$p^m$, which determines $p,m$ for $m>0$. `no_collision` and `offset`
prove uniqueness before and after rescaling to the observation interval.

## Recovering the order of the visits

[HeightPaint](HeightPaint.lean) records a sample $(s,z)$ by the unit quaternion

$$q=\frac{\mathbf i+s\mathbf j+z\mathbf k}{\sqrt{1+s^2+z^2}}.$$

The coefficient list of $\prod_i(1+wq_i)\bmod w^N$ recovers every sample
in order when the length is less than $N$. In particular, use $(s,z)=(\theta,U)$
for the position and signed reading of a crossing. Repeated visits are allowed.
The order $N$ grows with the number of visits.

## Rotation and area

Close a planar polygon at the origin, write $p_i$ for its vertices in the
$\mathbf j,\mathbf k$ plane and $d_i=p_{i+1}-p_i$. Put

$$D_i=\det(p_i,p_{i+1}),\quad A=\sum_i D_i,\quad V=\sum_i |D_i|,\quad L=\sum_i |d_i|.$$

Here $A$ is signed double area and $V$ sums the absolute double areas of the
triangles based at the origin. [PolygonPaint](PolygonPaint.lean) computes the
quadratic and cubic terms for both linear and exponential strokes. On a line
the exponential walk closes exactly through degree three. The linear walk can
retain a cubic term from its increments even when the area vanishes.

For real strength $t$ let $G(t)=\prod_i \exp(t d_i)$ in traversal order.
[RotationArea](RotationArea.lean) proves

$$\|G(t)-1\|\le t^2 V,\qquad
|\operatorname{Im}_{\mathbf i}G(t)-t^2A|\le t^4 L^2V/4.$$

To measure turns of both signs, form the rotation for each triangle
$0,p_i,p_{i+1},0$. Conjugate each rotation whose $\mathbf i$ component
is negative and multiply the resulting rotations in order to get $B(t)$.
For $t\ne 0$ and $|t|L\le 1/2$, `capture` gives

$$\frac78 V\le \frac{\|B(t)-1\|}{t^2}\le V.$$

The estimate holds for any number of vertices. One admissible strength is
$t=1/(2(1+L))$.

## Recovering area at integer multiples of a fixed strength

For $t\ne 0$ write $Y(t)=\operatorname{Im}_{\mathbf i}G(t)/t^2$.
Two measurements give

$$\left|A-\frac{4Y(t)-Y(2t)}{3}\right|\le \frac{V(|t|L)^4}{18}.$$

For unsigned area, perform this calculation on each oriented triangle,
take the absolute value of the result for that triangle and add. Taking
absolute values only at the end would allow opposite turns to cancel.
If $|t|L\le 1/2$, the error of the sum is at most $V/288$.

In general set $c_m=\binom{2m}{m}$ and use $m\ge 1$ positive indices.

$$E_m(t)=\frac{2}{c_m}\sum_{k=1}^m(-1)^{k+1}\binom{2m}{m-k}Y(kt).$$

[AreaSamples](AreaSamples.lean) uses the equivalent centered difference,
with a zero placeholder at index zero. The error bound is

$$|A-E_m(t)|\le V\,\frac{(|t|L)^{2m}}{(m+1)c_m}.$$

The very same bound holds for the **sum of the absolute local errors**
when the formula is applied triangle by triangle. Each triangle has
perimeter at most $L$. Both reconstructions converge for any fixed
$t\ne0$ with $|t|L\le 2$, including equality.

Here is the role of the zero index in the proof. For $k\ne0$ take
$Q(k)=(G(kt)-1)/k^2$ and temporarily fill $Q(0)=t^2 A\mathbf i$.
The forward difference of a single spin multiplies it by the spin
increment minus one. The product rule for differences, followed by
integration along the edges and in the strength, gives

$$\|\Delta^n Q(k)\|\le\frac{2|t|^{n+2}L^n V}{n+2}.$$

At $n=2m$ and $k=-m$ the coefficient of the filled value is
$(-1)^m c_m$. Isolating it and using the evenness of the normal
component yields the estimator. Every input to $E_m$ has nonzero
strength. The limits concern increasing numbers of measurements of a
fixed polygon. The distribution of primes over later windows remains
a separate question.

## Signed area from ordered pairs

Write $P(s)=C(s)+\sum_i h_i k_{v_i}(s)$ and
$U(s)=\sum_i h_i m_i k_{v_i}(s)$. In the prime application only
identity and three-cycle positions enter these sums. The transposition
has zero contribution to both. At a three-cycle, the individual $y$
coordinate carries half its class weight.

For a continuous piecewise smooth $C$, the determinant in $x,y$
coordinates is $(PU'-UP')/6$. Integration by parts uses $U(0)=U(1)=0$,
giving signed double area $\int_0^1 P U'/3$. Define
$M_C(v)=\int_0^v C(s)\,ds-v\int_0^1 C(s)\,ds$. Then

$$\frac13\int_0^1 P U' =
 \frac13\sum_i h_i m_i M_C(v_i)
 +\frac16\sum_{v_i<v_j} h_i h_j(m_j-m_i)v_i(1-v_j)(v_j-v_i).$$

[PrimePairArea](PrimePairArea.lean) proves the integral formula using
the explicit piecewise constant velocity and verifies its primitive.
Equal marks cancel in pairs. In increasing order of position, the four
running sums of $h_i v_i^r$ and $m_i h_i v_i^r$ for $r=1,2$ suffice
to evaluate the pair term. Equal positions may be grouped together.
See `area_formula`, `scan` and `primitive`.

## Curvature between successive positions

On each smooth piece rescale the parameter to $[0,1]$. The function
$U$ is affine. Write $\overline P$ for the integral of $P$ on this
unit interval. In $(P,U)$ coordinates introduce the auxiliary point

$$P_*=2\overline P-(P_0+P_1)/2,\qquad U_*=(U_0+U_1)/2.$$

Convert it to $(x,y)$ using the formulas above. It need not be on
the curve. The two edges through this point give exactly the signed
double area of the arc relative to the origin. The correction to the
single chord is

$$\frac{U_1-U_0}{3}\left(\overline P-\frac{P_0+P_1}{2}\right).$$

For absolute area, `Piece.OneSign` in [ArcArea](ArcArea.lean)
requires the determinant rate and the two edge determinants to have
the same weak sign on each piece. Check this after subdividing at any
changes of direction. Under that hypothesis `total_unsigned` and
`recover_unsigned` transfer the polygon calculations to the arcs.
The perimeter in the strength bound is that of the constructed polygon.

All ten files belong to the [quaternion-paths group](../../../lean437/scopes/quaternion-paths.json)
in the [Lean 4.37 verification guide](../../../lean437/README.md).
