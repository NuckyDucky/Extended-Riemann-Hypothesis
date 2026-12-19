# What survives a closed path?

*Nick Scott · 19 December 2026*

A stroke out and the same stroke back give zero displacement. In the ordered product I still get
$$
 (1+w\mathbf i)(1-w\mathbf i)=1+w^2.
$$
Which terms survive depends on the order of truncation. In this note I keep the second and third coefficients and apply them to the old prime cylinder and to the Dottie fixed pairs.

## 1. A mark that follows the actual iteration

Use Hamilton units with $\mathbf i\mathbf j=\mathbf k$ and $\mathbf i\mathbf j\mathbf k=-1$. Write $[t,x]=tx-xt$. For a central $\varepsilon$ with $\varepsilon^2=0$, define
$$
 D_t(x)=x+\varepsilon[t,x]=(1+\varepsilon t)x(1-\varepsilon t).
$$
This map preserves products, negation and the genuine exponential in the dual quaternion algebra. For $L=Y\mathbf i$ with $Y\ne0$ take $t=\mathbf k/(2Y)$. Then $D_t(L)=L+\varepsilon\mathbf j$, and the $\mathbf i$-coordinate of the marked coefficient of $x$ is $-x_{\mathbf j}/Y$.

The [recursive identity](DottieRecursive.lean) applies when both the parameter and starting state are marked. After any number of steps of
$$
 (P,Q)\longmapsto (\exp(LQ),\exp(-LP)),
$$
the output is the mark of the ordinary iterate. The mark recovers a signed transverse coordinate at every step. This statement needs no inverse to the exponential. For the [squared colors](Frame.md) of the two transverse coordinates a single sign suffices, chosen on the coordinate with larger absolute value.

## 2. A radial rule in arbitrary transverse dimension

For a quaternion pair make the change of coordinates
$$
 \begin{aligned}
 A&=Y(P_0,P_{\mathbf i},(P_{\mathbf j},P_{\mathbf k})),\\
 B&=Y(Q_0,-Q_{\mathbf i},(-Q_{\mathbf k},Q_{\mathbf j})).
 \end{aligned}
$$
In these frames the update is $(T(B),T(A))$, with
$$
 T(x,y,v)=Y e^y\left(\cos r,\frac{\sin r}{r}x,\frac{\sin r}{r}v\right),
 \qquad r^2=x^2+\|v\|^2 .
$$
The last two entries vanish at $r=0$. [The conjugacy](DottieDimensions.lean) holds for all iterates. The right-hand side makes sense for $v\in\mathbb R^d$ and commutes with every linear isometry of the transverse space. Hamilton multiplication gives the original $d=2$ case. Higher dimensions use this radial formula.

For each $Y>0$ and $d\ge1$ there are arbitrarily large $r$ with
$$
 a=r\cot r,\quad Y=\frac r{\sin r}e^{-a},\qquad \|v\|^2=r^2-a^2>0 .
$$
The whole sphere of pairs $((a,a,v),(a,a,v))$ consists of fixed points. The angle may depend on $Y$. [The sphere proof](DottieSphere.lean) also gives a finite recovery procedure. Record the $d$ squares, choose a largest one at $k$, and retain its sign. Its square is at least $\|v\|^2/d$. For each other coordinate retain one green reading $G_{ki}=(v_k+\sqrt3v_i)^2/4$. When $v_k\ne0$,
$$
 v_i=\frac{4G_{ki}-v_k^2-3v_i^2}{2\sqrt3\,v_k}.
$$
If the largest square vanishes all coordinates vanish. This choice of $d-1$ mixed readings is adaptive.

At the Dottie setting $\delta=\cos\delta$, $0<\delta<\pi/2$, $Y=e^{-\sin\delta}$, the [angle calculation](DottieLobes.lean) works in every half wave. For each $n\ge0$ there is $t\in(\pi/4,\pi/2)$ such that with $r=t+n\pi$ and $a=r\cot t$ we have $Y=r e^{-a}/\sin t$. With $\sigma=(-1)^n$ and $\|v\|^2=r^2-a^2$ the [paired faces](DottieAlternating.lean) are $(\sigma a,a,v)$ and $(\sigma a,a,\sigma v)$. The sign of the transverse relation alternates.

## 3. The second coefficient is the planimeter

Use two commuting central marks $\varepsilon_1,\varepsilon_2$ with square zero. Their sum $w$ has $w^2=2\varepsilon_1\varepsilon_2\ne0$ and $w^3=0$. The [product law](PaintSecond.lean) keeps quaternion factors in order. For a polygon let $q_l=\Delta x_l\mathbf j+\Delta y_l\mathbf k$, including the final chord back to the start. Then
$$
 \prod_l(1+wq_l)
 =1+w^2\left(\frac{E}{2}+2\mathbf i\,\mathcal A\right),\qquad
 E=\sum_l |q_l|^2 .
$$
Here $\mathcal A$ is exactly the cylinder's signed [closed area](PaintPath.lean). Closure kills the linear sum. Expanding its squared length gives the real coefficient. The imaginary coefficient is the sum of the signed cross products over pairs of steps. A path that retraces itself can give $\mathcal A=0$ and $E>0$.

For a real variable $t$ put $F(t)=\prod_l(1+tq_l)$. The [two-sided limit](PaintLimit.lean) satisfies
$$
 \lim_{t\to0}\frac{F(t)-1}{t^2}=\frac E2+2\mathbf i\,\mathcal A,\qquad
 \lim_{t\to0}\frac{\operatorname{Im}_{\mathbf i}(F(t)-1)}{\operatorname{Re}(F(t)-1)}
 =\frac{4\mathcal A}{E}\quad(E>0).
$$
Opposite real approaches have the same limit here. The sign information lies in a coefficient.

## 4. Why the third coefficient matters

In [the matrix model](PaintOrders.lean), $W_N$ has unit entries on the first superdiagonal of an $N\times N$ matrix. Constant quaternions act diagonally. Then $W_N^k=0$ precisely when $k\ge N$. If $\xi^k=-1$, then $(W_N\xi)^k=-W_N^k$. Size $k+1$ is the first size at which that sign is visible.

Take three successive strokes $u,v,w$ in the $\mathbf j,\mathbf k$ plane, each obtained from the previous one by a positive third of a turn. Their common length is $r$. [Expanding the product](PaintTriangle.lean) gives
$$
 (1+tu)(1+tv)(1+tw)=1+t^2 r^2\left(\tfrac32+\tfrac{\sqrt3}2\mathbf i\right)-t^3 r^2 v .
$$
The third coefficient $C=-r^2v$ has norm $r^3$. It determines $r$ and, if nonzero, the middle direction. A rotation back by one third of a turn gives $u$. At zero there is just the zero vector. [The cubic proof](PaintCubic.lean) verifies injectivity and recovers the original Dottie fixed pair when the shared real coordinate is supplied.

The real part of this planar cubic is zero. Its value records a direction. For three arbitrary pure quaternion vectors $u,v,w$ the real part is $-\det(u,v,w)$. A nonzero signed three-dimensional volume needs a third independent direction.

## Verification

The `recursive-paint` scope on Lean 4.37 checked 78 modules and 2,348 declarations locally, with 1,068 public theorems. These are identities and reconstruction theorems for finite data and iterates. They assign no rate of cancellation to a sum over distinct primes.
