# Cancellation of ordered quaternion sums

31 December. Private working proof for the continuous paper.

Take the upper quartet roots $u_n$ in their original order starting at zero. Write
$t_n=-2\log|u_n|$, $a=1/\pi$, $b=1/e$, $\theta_n=(a-b)t_n$, $k=(a+b)/(b-a)$.
Normalize the two measured factors separately and take the limiting product
$Q_n=e^{Iat_n}e^{Jbt_n}$. Use arbitrary nonnegative real masses of sum one.
The results concern the first prefix on which some such choice vanishes.
The masses can be zero outside the indicated support.

For $Q_n=w+Ix+Jy+Kz$, direct multiplication gives
$$
(w+z,x-y,w-z,-x-y)=(\cos\theta_n,\sin\theta_n,\cos k\theta_n,\sin k\theta_n).
$$
The map multiplies squared lengths by two. Left multiplication by $e^{I\phi}$
changes the difference of the two signed coordinates to $\sin(\theta_n+\phi)$.
On a prefix ending at $m$ of phase span below $\pi$, set
$\phi=(\pi-\theta_0-\theta_m)/2$. The sum of the squares of those two
coordinates is then at least $\cos^2((\theta_m-\theta_0)/2)/2$.
The same multiplier works after summation if the full sum was retained.

## Two signed coordinates

FirstFailure.py encloses the first failure at length 22,882,223,698,192.
For the preceding length $n$, put $u=\theta_0$, $v=\theta_{n-1}$,
$\rho=(\sin ku-\sin kv)/(\sin u-\sin v)$ and $H=\rho\sin u-\sin ku$.
Then $\rho\sin x-\sin kx\ge H>0$ at every preceding node.
Isolate index zero. On $[.18,\pi-.18]$ use the sine chord and $\rho>8.99$.
On $[\pi-.18,\pi]$, $13\pi+.1\le kx\le14\pi-.1$.
On $[\pi,v]$ the function decreases. The phases increase strictly.
Projection on the endpoint chord gives $H^2/(2(1+\rho^2))$.
At indices $0,3,n$ the three cyclic minors all have the same strict sign,
so their normalization gives exact cancellation of the two signed coordinates.
The full squared norm there is about 0.570001523589.

## Four coordinates

The first full cancellation occurs at length **382,168,939,937,894**.
Put $N=382168939937893$, $J_0=23432169134926$, $X_i=\theta_i-\theta_0$ and
$V(x)=(\cos x,\sin x,\cos kx,\sin kx)$. Centering rotates the two planes
orthogonally. Solve $D\cdot V(X_i)=h$ on $i=0,15,J_0,N-1$ with $D_2=1$
(second coordinate). Full.py certifies invertibility and $h>0$.

Write $F(x)=D\cdot V(x)$. On 3,331 closed intervals of length .001,
interval arithmetic verifies that $F$ increases up to .05 and decreases
from 3.28 to 3.331. It is strictly convex on $[.24,.30]$ and $[3.01,3.09]$.
Each convex interval contains the designated interior node and its two
immediate neighbors, both strictly above $h$. Monotonicity of secant slopes
excludes every other sampled point there. On the three intervening ranges
$F>h$ throughout. This proves the support inequality for all $i<N$.

For masses of sum one the minimum squared quaternion norm is exactly
$h^2/(2\|D\|^2)=3.253055667236999\ldots\,10^{-33}$. Cauchy gives the lower
bound. Solving for $hD/\|D\|^2$ in the four contact vectors gives strictly
positive coefficients. Dotting with $D$ shows they sum to one.
Adjoining $N$, solving for zero with an extra row of ones gives five strictly
positive coefficients. These are exact defining systems. The decimal
approximations are never used as exact weights.

A unit functional $d=(d_0,d_1,d_2,d_3)$ on quaternion coordinates equals
the $I$ coordinate of $(d_1+Id_0+Jd_3-Kd_2)Q$. Apply this to the normalized
transpose pullback of $D$. One common unit quaternion, fixed before the
masses, therefore realizes the sharp lower bound on the two squared signed
coordinates. At the next index no common left multiplier can undo the zero.

## Evidence

Run python -B FirstFailure.py and python -B Full.py with python-flint 0.9.0.
Both reproduce their JSON at two precisions. Root bisection uses the increasing
quartet level and the unique upper roots. Quartets31B.log.json records the
successful shared Lean check of Quartets31.lean including strict phase order,
the two-coordinate support implication and the finite-height signed harmonic
theorem. The four-coordinate extremum is a written proof with Arb certificates.
No full dependency audit or arithmetic upper estimate is claimed. The local
results at 23 are in ../Compare31 and ../Turn31. PrimeExample.py and
TwoReadings.py concern the prime clock with known labels, separately.
