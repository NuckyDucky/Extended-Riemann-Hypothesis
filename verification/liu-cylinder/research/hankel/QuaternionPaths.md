# Recovering crossings and measuring area on the cylinder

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

All six files belong to the [quaternion-paths group](../../../lean437/scopes/quaternion-paths.json)
in the [Lean 4.37 verification guide](../../../lean437/README.md).
