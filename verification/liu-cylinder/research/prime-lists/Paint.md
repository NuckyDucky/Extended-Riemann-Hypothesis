# Painting the oscillations lost by the positive average

I start with the even probability density $g$ from [the three-class comparison](PositiveAverage.md). Write

$$
F(z)=\int_{\mathbb R} e^{-zv}g(v)\,dv=G(1/2+z),\qquad M=F(1/2)>1.
$$

An oscillation $e^{zx}$ passing through $g$ is multiplied by $F(z)$. Every nontrivial zero of the field zeta function, in centered coordinates, makes $F(z)=0$. The first average gives a genuine sign but loses exactly the modes at issue.

## The new paint

I give each offset $v$ two orientations, $e^{v/4}$ and $e^{-v/4}$. Squaring the difference and normalizing gives the density

$$
\boxed{w(v)=\frac{(e^{v/4}-e^{-v/4})^2}{2(M-1)}g(v)
=\frac{\cosh(v/2)-1}{M-1}g(v).}
$$

This paint is nonnegative, even, and of mass one. It vanishes at the center. It is separate from the $(-2,0,1)$ character paint and from the arithmetic correction for prime squares. It is applied to the *whole* centered expression, including the main term. If $W(z)=\int e^{-zv}w(v)\,dv$, then

$$
2(M-1)W(z)=F(z+1/2)+F(z-1/2)-2F(z).
$$

**Every growing mode lost at a zero survives this paint.** More precisely, at any $z=\sigma+i\gamma$ with $\sigma>0$ and $F(z)=0$,

$$
|W(z)|\ \ge\
\frac{|F(z+1/2)|}{M-1}
\frac{\min(1/2,2\sigma)}{1/2+2\sigma}>0.
$$

The claim concerns growing modes. I make no assertion that every central frequency survives or that the multiplier is bounded below uniformly in frequency.

### The shifted product

This uses the shifted-product comparison familiar from [Lagarias, *Zero Spacing Distributions for Differenced L-Functions*](https://arxiv.org/abs/math/0601653). I include the argument here for this product.

The three completed factors of $F$ are entire of order at most one, even in centered coordinates and real on the real axis. The product is nonzero on the real axis by positivity of the three densities. The Euler products and reflection put every zero $a+ib$ in $|a|\le1/2$. The growth bound also follows directly by integrating the double-exponential tail against $e^{|zv|}$. In the Hadamard product, group opposite roots first, so that the canonical exponential factors cancel. Evenness removes the residual linear exponential. Group conjugates as well. The resulting finite groups have convergent product since $\sum_{\rho}|\rho|^{-2}<\infty$ with multiplicity.

Set $h=1/2$, $z=x+iy$, $x>0$. At a fixed ordinate $b$ match $a+ib$ in the numerator with $-a+ib$ in the denominator. The difference of the two squared distances is

$$
|z+h-(a+ib)|^2-|z-h-(-a+ib)|^2=4x(h-a)\ge0.
$$

This compares $F(z+h)$ against $F(z-h)$, with the normalizations paired since the two roots have equal modulus. The first quantity is nonzero by absolute convergence to the right of $1$. At a root $z=\sigma+i\gamma$ the pair $z,-\overline z$ alone supplies

$$
\left|\frac{F(z-h)}{F(z+h)}\right|
\le \frac{|h-2\sigma|}{h+2\sigma}<1 .
$$

Every other factor in the ratio has modulus at most one. The reverse triangle inequality proves the claimed lower bound. Multiple zeros cause no exception.

## What to measure for Liu

Let $L$ be the splitting field, let $\mathcal K_c$ denote the **unsmoothed** full prime-power kernel with $p>K$ from [the comparison](PositiveAverage.md), and take $K\ge23$. Use

$$
J_c(x)=(w*\mathcal K_c)(x),\qquad
R_c^{\rm lost}(x)=\mathcal K_c(x)-(g*\mathcal K_c)(x).
$$

$R_c^{\rm lost}$ is the exact remainder. $J_c$ is a different measurement designed to see growth in it. The all-prime turn is useful for displaying the change because its $g$-average vanishes identically. The **identity** is the channel to use for detection, since it counts all field factors with positive multiplicities.

For a single first-power window put $V=w*H$ and $m_V=\int e^{v/2}V(v)\,dv=B W(1/2)$. Then

$$
D(x)=
\sum_{\substack{p>K\\p\text{ splits completely in }L}}
\frac{\log p}{\sqrt p}V(x-\log p)-\frac{m_V}{6}e^{x/2}.
$$

As $x\to+\infty$, $J_e(x)=D(x)+2\kappa/3+o(1)$. Indeed the back-facing train and its main term tend to zero, the prime squares contribute $\kappa\nu(e)=2\kappa/3$ by [the square calculation](PrimeLists.md), and higher powers tend to zero by absolute summability. Convolution with $w$ preserves the constant and the limits.

Write $\alpha_L=\sup_{\zeta_L(\rho)=0,\ 0<\Re\rho<1}(\Re\rho-1/2)$. I get

$$
\boxed{\limsup_{x\to\infty}\frac{\log(1+D(x)_+)}x
=\alpha_L
=\limsup_{T\to\infty}\frac{\log(1+C(T))}{T}.}
$$

For this field the standard Artin factor is entire by the classical weight-one identification, and the quadratic factor is entire. In particular a one-sided bound $D(x)\le C_\epsilon e^{\epsilon x}$ for every $\epsilon>0$ suffices for $C(T)=O(1)$ by the analytic argument of [Liu, Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42). No general line or height theorem is used to supply that bound.

### A quantitative obstruction

Take any actual right-half zero $\rho=1/2+z$ of $\zeta_L$ with $z=\sigma+i\gamma$, $\sigma>0$, and multiplicity $m$. Let $\widehat H(z)=\int e^{-zv}H(v)\,dv$. Then

$$
\limsup_{x\to\infty}e^{-\sigma x}D(x)
\ \ge\ \frac m6|W(z)\widehat H(z)|,\qquad
\liminf_{x\to\infty}e^{-\sigma x}D(x)
\ \le\ -\frac m6|W(z)\widehat H(z)|.
$$

Indeed, for $\Re u>1/2$ the two-sided transform of the forward train of all identity powers against $V$ is

$$
W(u)\widehat H(u)\left(-\frac16\frac{\zeta_L'}{\zeta_L}(1/2+u)
-\text{the local terms at }p\le K\right).
$$

At an unramified prime of residue degree $f_p$ the coefficient is $\mathbf1_{f_p\mid j}$. The local terms are holomorphic for $\Re u>0$. Passing to integration over $x\ge0$ subtracts an entire function by the rapid left tail. Subtracting the forward main term cancels the pole at $u=1/2$. Removing the square and higher-power contributions changes the transform by a function holomorphic for $\Re u>0$. Thus the Laplace transform of $D$ has no positive real singularity and its residue at $z$ is $-mW(z)\widehat H(z)/6$. The pulse transform is the product of $\int_0^\beta e^{(-1/2\pm z)v}\,dv$, nonzero in $|\Re z|<1/2$. The shifted-product bound ensures the residue is nonzero.

If $D(x)\le C e^{\sigma x}$ on a tail, apply the positivity argument of [Liu, Lemma 7.1](https://arxiv.org/pdf/2612.28560#page=26) to $C e^{\sigma x}-D(x)$ there. The Laplace transform converges to the right of $\sigma$, since a larger abscissa would be a real singularity. At $u=\sigma+\delta+i\gamma$ its modulus is bounded by its value at $\sigma+\delta$. Multiply by $\delta$ and let $\delta\downarrow0$. As $\gamma\ne0$, this bounds the residue modulus by $C$. Apply the same argument to $-D$ for the second assertion. Taking the supremum gives the lower growth bound. The upper bound follows from the unconditioned explicit formula in the proof of Theorem 12.2, applied to the identity pair. The absolute sum of the pulse weights over zeros converges and convolution against $w$ has all exponential moments.

## What is still missing

The paint proves that an off-line growing oscillation cannot hide from the identity test. Its multiplier can be very small. I have no independent subexponential upper bound for $D$ and no bounded inverse recovering all sharp windows from these averages. The equality of exponents alone does not compare two finite values of $C$.

The [numerical calculation](paint_data.py) uses prime powers through two million, six-point interpolation and two grids. The [Checks and scope](Checks.md) records the truncation comparison. It shows the signed change for the turn, without identifying any off-line zero. The related [Checks and scope](Checks.md) includes the ramified prime with inertia averaging. All these samples are floating point. The detection and residue arguments above are written proofs.
