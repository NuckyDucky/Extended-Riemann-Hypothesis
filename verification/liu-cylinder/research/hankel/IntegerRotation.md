# Removing every higher prime power from the rotation test

*Nick Scott · 19 December 2026*

I use the integer cells of the prime cylinder in the splitting field $W$ of $X^3-X-1$. This test has **no prime squares in the input**. The estimate allowing me to discard them holds for arbitrarily large cutoffs. It leaves a specific bound on the first powers open.

## 1. A reading on the original cells

Let $Y=e^T,\ T\ge9,\ R=\sqrt T/2,\ d=\lfloor R^4\rfloor$ as in [the rotation proof](Rotation.md). For a positive integer $m$ set
$$
 c_m=1-6\mathbf1_{\{m\text{ prime and } X^3-X-1\text{ has three distinct roots modulo }m\}}\log m .
$$
Equivalently on unramified primes the weight subtracted after multiplication by $\log m$ is $1+\operatorname{sgn}(g_m)-2c(g_m)$ with my quaternion scalar $c=(-2,0,1)$. At 23 use zero for that weight. The dyadic sum of $c_m$ is exactly the numerator of [the centered cell reading](../prime-lists/ShortWindows.md).

For $t\ge0$ put
$$
 \begin{aligned}
 h_0(t)&=\frac{e^{-(1/2+R)t}}{2R},\\
 h_k(t)&=\frac{e^{-(1/2+R)t}}{4R}
 \sum_{l=1}^k(-1)^{k-l}\binom{k-1}{l-1}\frac{(2Rt)^l}{l!}\qquad (k\ge1).
 \end{aligned}
$$
My finite statistic is
$$
 \boxed{\displaystyle
 \mathcal S(T)=4^{-d}\sum_{k=-d}^d\binom{2d}{d+k}
 \left(\sum_{m\le Y}c_m h_{|k|}(\log m)\right)^2 .}
\tag{1}
$$
A term with $m=Y$ is included. There are just $d+1$ different real readings. The unbounded-height comparison is
$$
 \left|\sqrt{\mathcal S(T)}-\sqrt{\mathcal E_W(T)}\right|=O(T^{-1/2}).
\tag{2}
$$
More precisely the vectors before taking lengths differ by $O(T^{-1/2})$ in the same coordinates. All estimates proving (2) are arithmetic or elementary integral estimates. They use neither a critical-line hypothesis nor a bound on the locations of zeros.

It follows from [the growth calculation](Rotation.md) and [Liu's Corollary 12.4](https://arxiv.org/pdf/2612.28560#page=45) that
$$
 \lim_{T\to\infty}\sqrt{\frac{\log(1+\mathcal S(T))}{T}}
 =\alpha_W
 =\lim_{T\to\infty}\frac{\log(1+C(T))}{T}.
\tag{3}
$$
The zero-rate alternative here gives $\mathcal S(T)\to0$. Thus in this field $C(T)=o(T)$ if and only if $\mathcal S(T)\le1$ at arbitrarily large $T$, even if only dyadic cutoffs are used. This last assertion uses the known Artin holomorphy for $W/\mathbb Q$ and [Theorem 12.2](https://arxiv.org/pdf/2612.28560#page=42). Neither that theorem nor (3) alone would justify inferring sublinear growth from exponent zero for arbitrary extensions.

## 2. How the weights arise

For a series in $Z$ let $\mathcal L$ denote the linear map taking its first $d+1$ coefficients to the vector in (4) of [Rotation](Rotation.md), with the square roots of the binomial weights included and odd positions zero. Put $x=R^2(1-Z)$ and
$$
 K(t)=\mathcal L\left(\frac{e^{-(1/2+\sqrt x)t}}{2\sqrt x}\right).
$$
Then $\mathcal S(T)$ is the squared length of $\sum_{m\le Y}c_m K(\log m)$. To check this use the rotation identity (5) there. In the vertical integral (11), write $z=\sigma+iy$. The rotation polynomial at $R^2/(R^2-z^2)$ equals
$$
 \frac12\left[\left(\frac{R+z}{R-z}\right)^k+
                  \left(\frac{R-z}{R+z}\right)^k\right].
$$
For $k=0$ the integral is $h_0$. For $k\ge1$ only the first summand has a pole on the right after multiplication by $1/(R^2-z^2)$. With $w=R-z$ the answer is $e^{-(1/2+R)t}[w^k]\big((2R-w)^{k-1}e^{wt}\big)/2$, exactly $h_k(t)$. The large semicircle also vanishes at $t=0$. Thus (1) reads the signed integer cells with elementary weights.

## 3. A bound for many powers at once

I need one gain over the estimate obtained by taking absolute values at each ordinate. Let $v_d$ be (6) of [Rotation](Rotation.md), $P$ the projection onto even coordinates and $q=y-i\sigma$. For a measurable scalar function $A$ put
$$
 J_\sigma(A)=\frac1{2\pi}\int_{\mathbb R}
        \frac{P v_d(q)}{R^2+q^2}A(y)\,dy,\qquad 0\le\sigma\le1 .
$$
I use this notation when the integral converges absolutely. For bounded inputs, uniformly on that interval, I obtain
$$
 \|J_\sigma(A)\|
 \ll \frac{e^{2\sigma^2 R^2}}{R^2}\|A\|_\infty .
\tag{4}
$$
The same bound with $R^{-1}$ in place of $R^{-2}$ follows by the triangle inequality. That would lose the needed decay on the prime squares.

To prove (4) move $P$ outside the integral and discard it after using its norm bound. Take the squared norm of the unprojected integral. The absolute Hermitian inner product of the two vectors at $q=y-i\sigma$ and $q'=y'-i\sigma$ divided by their lengths is precisely
$$
 \left(1-\frac{R^2(y-y')^2}
 {(R^2+y^2+\sigma^2)(R^2+y'^2+\sigma^2)}\right)^d.
\tag{5}
$$
This is the binomial theorem followed by the determinant identity for two columns $(R,q),(R,q')$. With $\theta=\arctan(y/R)$ and likewise $\theta'$, the fraction subtracted in (5) is at least $\frac14\sin^2(\theta-\theta')$. Each measure $dy/|R^2+q^2|$ is at most $2\,d\theta/R$, since $R\ge3/2$. Both lengths are at most a constant times $e^{2\sigma^2R^2}$ by (7) and (10) there. Finally
$$
 \int_{-\pi/2}^{\pi/2}\exp\big(-d\sin^2(\theta-\theta')/4\big)\,d\theta'
 \ll d^{-1/2}
$$
by periodicity and $|\sin u|\ge2|u|/\pi$ on that interval. Take square roots and use $d^{-1/4}\ll R^{-1}$ to obtain (4). All double integrals here converge absolutely.

For a prime-power term of rational norm $p^h$ the total log weight is at most $6\log p$. The terms at $h=1$ are exactly the split-prime weights $6\log p$ except for the fixed ramified prime. At $\sigma=1/R$ all the terms with $h\ge2$, over **any subset** of the powers, have
$$
 \|A\|_\infty
 \le6\sum_p\sum_{h\ge2}\frac{\log p}{p^{h(1/2+1/R)}}
 \ll \sum_p\frac{\log p}{p^{1+2/R}} \ll R.
$$
The last estimate is partial summation from the elementary Chebyshev bound. The extra term at 23 is bounded independently of $R$. By (11) of [Rotation](Rotation.md) and (4), their total vector is $O(1/R)$. In particular even the square correction can be removed, uniformly in the truncation. This is a property of the weighted vector in (1). It does not justify ignoring squares in Liu's original unsmoothed correlation.

## 4. Replacing the pole and gamma terms by the integers

The pole term has an exact decomposition
$$
 \mathcal L\left(\frac1{x-1/4}\right)
 =\int_0^\infty(e^t+1)K(t)\,dt.
\tag{6}
$$
Integrate in $t$ before extracting coefficients. This is legitimate since $\Re\sqrt{x}>1/2$ near $Z=0$. The part with density 1 is $O(R^{-2})$ by (4) at $\sigma=0$, since $\int_0^\infty e^{-t/2}dt=2$. The $e^t$ part beyond $T$ is $O(R^{-2})$ by (4) at $\sigma=1$, since $\int_T^\infty e^{-t/2}dt=2e^{-T/2}$ and $T=4R^2$.

To replace the remaining continuous density by every integer through $Y$, use $\sigma=0$. The scalar function for the difference is
$$
 A_Y(y)=\sum_{m\le Y}m^{-1/2-iy}-\int_1^Y u^{-1/2-iy}\,du .
$$
Uniformly in $Y$ we have $|A_Y(y)|\ll\sqrt{1+|y|}$. Up to $1+|y|$ this follows by adding absolute values. Above that point compare each unit cell with its integral, at cost at most a constant times $(1+|y|)\int_{1+|y|}^\infty u^{-3/2}du$ plus the two endpoint terms. Now restrict first to $|y|\le R^2$. The supremum there is $O(R)$, so (4) gives $O(1/R)$. On the complement use $\|v_d(y)\|=1$ and
$$
 \int_{|y|>R^2}\frac{\sqrt{1+|y|}}{R^2+y^2}\,dy\ll1/R .
$$

Finally write $D(s)$ for the logarithmic derivative in $s$ of the discriminant and gamma factor. For $W$,
$$
 D(s)=\tfrac32\log23-3\log(2\pi)+3\psi(s)
$$
with $\psi=\Gamma'/\Gamma$. For $\Re s\ge1/2$ this is $O(\log(2+|s|))$. For instance split the series for $\psi(s)+\gamma_E=\sum_{j\ge0}(1/(j+1)-1/(j+s))$ at $2|s|+2$ and bound the tail by a constant times $\sum (|s|+1)/j^2$. Closing on the right as in (11), with no gamma poles in that half-plane, gives
$$
 \mathcal L\left(\frac{g'_W}{g_W}(x)\right)
   =J_0\bigl(y\mapsto D(1/2+iy)\bigr).
$$
The large arc contributes $O(\log B/B)$ for radius $B$. The same split at $R^2$ as above bounds the vector by $O((\log R)/R^2)$. Together with (6) and Section 3 this proves (2).

## 5. The remaining estimate

It suffices to prove that for every integer $n_0$ there is an integer $n\ge\max(13,n_0)$ such that, with $T=n\log 2$ and the choices in (1),
$$
 \sum_{k=-d}^d\binom{2d}{d+k}
 \left(\sum_{m=1}^{2^n} c_m h_{|k|}(\log m)\right)^2\le 4^d.
$$
The comparison controls the change in the length of the vector at every large cutoff. Taking absolute values of the retained first-power weights would still cost exponential growth. I have not proved the displayed inequality cofinally.
