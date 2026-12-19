# Measuring zeros in the recovery crescent

*Research note · 19 December 2026 · Nick Scott*

The [earlier area proof](LiuTurnCrescent.lean) fixes a box and a strength before sending the polynomial degree to infinity. I wanted to let all three move. The issue is that a multiple zero can separate into several zeros of a truncation. The strength can increase much faster than the separation decreases.

I follow the **sum** of the moving roots. Its derivative at zero is the total multiplicity, including when the roots are close together. This gives an exact weighted area formula and a lower bound for the ordinary area, uniform in all sufficiently large boxes, strengths and truncation indices.

## 1. A finite polynomial

Take a nonconstant complex polynomial $P$. Write $U=P/P'$ as a reduced rational map. Fix a disk $D=B(s,R)$ containing $m\ge1$ roots counted with multiplicity, of which $q$ are distinct. Suppose

$$
 |P(z)|>r|P'(z)| \quad(z\in\partial D),\qquad r>0.
 \tag{1}
$$

For $C>0$ my [recovery region](LiuTurnCylinder.lean) inside this disk is

$$
 \Omega_C=\{z\in D: P(z)\ne0,\ -2C<\Re(P'(z)/P(z))<-C\}.
$$

The variable $t=U(z)$ belongs to the crescent

$$
 H_C=\{t\ne0:-2C<\Re(1/t)<-C\}.
$$

Up to boundaries this is the disk centered at $-1/(2C)$ of radius $1/(2C)$ minus the disk centered at $-1/(4C)$ of radius $1/(4C)$. Its area is $a_C=3\pi/(16C^2)$ and $|t|<1/C$. All integrals use ordinary planar area $dA$. For $C>1/r$ I obtain

$$
\boxed{\quad
\int_{\Omega_C}|U'(z)|^2\,dA=q a_C,\qquad
\int_{\Omega_C}\overline{U'(z)}\,dA=B_C.\quad}
\tag{2}
$$

Here $S(t)$ denotes the sum with multiplicities of the roots in $D$ of $P-tP'$, and

$$
 B_C=\frac{\pi}{16C^2}\left(4S'(-1/(2C))-S'(-1/(4C))\right).
$$

The ordinary area has the exact decomposition

$$
\boxed{\quad
 |\Omega_C|=\frac{|B_C|^2}{q a_C}+
  \int_{\Omega_C}\left|1-\frac{B_C}{q a_C}U'(z)\right|^2\,dA .
 \quad}\tag{3}
$$

The first term is determined by the root motion. The other is a nonnegative squared error.

### Why these identities hold

For $|t|\le r$, Rouché's theorem and (1) keep exactly $m$ roots inside the disk. Their unordered sum is holomorphic in a neighborhood of $|t|\le r$ by the contour formula

$$
 S(t)=\frac{1}{2\pi i}\int_{\partial D} z\,
     \frac{P'(z)-tP''(z)}{P(z)-tP'(z)}\,dz .
$$

Differentiate with respect to $t$ and integrate by parts along the circle. This gives

$$
 S'(t)=\frac{1}{2\pi i}\int_{\partial D}
       \frac{P'(z)}{P(z)-tP'(z)}\,dz,\qquad S'(0)=m.
 \tag{4}
$$

At a root of multiplicity $h$ the common divisor of $P,P'$ has multiplicity $h-1$. It therefore contributes $m-q$ fixed roots inside the disk. For each regular nonzero $t$ in the crescent, the remaining $q$ roots are simple solutions of $U(z)=t$. Their velocities are $1/U'(z)$. The fixed roots contribute zero velocity. Critical values form a finite set, which has area zero.

Apply planar change of variables on inverse branches. To see that branch labels are unnecessary, remove the critical values, cover by countably many disks of regular values and make the disks disjoint as measurable pieces in order. On each piece sum the ordinary changes of variables over all inverse branches in $D$. The real Jacobian of $U$ is $|U'|^2$. Thus integrating this Jacobian counts the $q$ moving branches. For the second integral the integrand after substitution, summed over the branches, is

$$
 \sum_{U(z)=t,\ z\in D}\frac{\overline{U'(z)}}{|U'(z)|^2}
 =\sum_{U(z)=t,\ z\in D}\frac{1}{U'(z)}=S'(t).
$$

The first formula and bounded area imply absolute integrability in the second. The disk mean-value formula for $S'$ on the two disks now yields (2). Expand the square to obtain (3).

On the **whole plane** the same identities hold at every $C>0$, with $m=\deg P$ and $q$ the number of distinct roots. In this case the sum of all roots of $P-tP'$ is $S(0)+mt$ by the leading two coefficients. Thus $B_C=ma_C$ and $|\Omega_C|\ge (m^2/q)a_C$. At $P(z)=(z-s)^m$ equality holds because $U(z)=(z-s)/m$. Simple and repeated roots are counted differently by the two integrals.

## 2. An estimate independent of root separation

The bound $|S(t)-ms|\le mR$ for $|t|\le r$ is immediate from the location of the roots. By Cauchy's coefficient bound and (4), for $|t|\le r/2$,

$$
 |S'(t)-m|\le \frac{mR|t|}{r^2}
  \sum_{k\ge2} k (1/2)^{k-2}
 =\frac{6mR|t|}{r^2}.
$$

Hence for every $C\ge\max(2/r,24R/r^2)$ one has $\Re S'(t)\ge3m/4$ on $H_C$. Use $B_C=\int_{H_C}S'(t)\,dA$ before taking real parts. By (3),

$$
\boxed{\quad |\Omega_C|\ \ge\ \frac{27\pi m^2}{256q C^2}
 \ \ge\ \frac{27\pi m}{256 C^2}
 \ >\ \frac{\pi}{16 C^2} .\quad}\tag{5}
$$

The only data in the strength threshold are the radius and the boundary comparison. Neither the distance between roots nor an estimate of each individual velocity occurs.

## 3. Counting multiplicity by rotating the test

There is an exact variant without a large-strength approximation. Use the annulus $A_C=\{1/(2C)<|t|<1/C\}$ and $E_C=D\cap U^{-1}(A_C)$ with $C>1/r$. Its two disks are centered at zero. Thus

$$
 \int_{E_C}|U'|^2\,dA=q\,|A_C|,\qquad
 \int_{E_C}\overline{U'}\,dA=m\,|A_C|,\qquad
 |A_C|=\frac{3\pi}{4C^2}.
$$

Here the second identity is the mean-value property applied at $t=0$, where $S'(0)=m$. The same multiplicity is obtained by averaging the second reading in (2) over all rotations of $H_C$ and dividing by $a_C$. This follows by integrating $S'(e^{i\theta}t)$ first in $\theta$. The annulus and the angular average have different normalizations. The original one-direction recovery test uses (5).

This measurement uses precisely the first-order part of the reciprocal logarithmic derivative. In the square-zero algebra $\varepsilon^2=0$,

$$
 U(z+\varepsilon)=U(z)+\varepsilon
 \left(1-\frac{P(z)P''(z)}{P'(z)^2}\right).
$$

It is defined throughout the observed open band. If $N(z)=z-P(z)/P'(z)$ is the Newton iteration, the coefficient is $1-N'(z)$. This derivative of a Newton iteration has a different role from the Newton sums in the moment test.

## 4. A moving Dottie test for a number field

Let $F$ be the [entire mixed-theta reading](../../../../validation/dottie-score/dedekind-mixed-theta/DedekindFiniteStripCounts.lean) of a fixed number field $K$. In the open strip the [completion identity](../../../../validation/dottie-score/dedekind-mixed-theta/DedekindMixedTheta.lean) identifies it with $s(1-s)$ times the completed field zeta. The [paired truncation](../LiuAreaEven.lean) $P_j$ keeps the centered even terms of degrees $0,2,\ldots,2j-2$. Both the functions and their derivatives converge locally uniformly to $F,F'$. The box $B_b$ is the [closed rectangle](../../../../stable-ports/lean-ideal73/StripCover.lean) with

$$
 \tfrac12+\tfrac1{b+5}\le\Re z\le1-\tfrac1{b+5},\qquad
 |\Im z|\le b.
$$

Write $V(b,C,j)$ for the area of [the recovering set](RecoveryJet.lean) of $P_j$ in this box. Away from its zeros, [recovering_iff](LiuTurnCylinder.lean) identifies the band with $-2C<\Re(P_j'/P_j)<-C$. At a zero the strict test fails. Multiplying $P_j$ by a constant different from zero leaves the region unchanged.

**Simultaneous failure.** If the critical-line statement fails for $K$, there are $b_0,j_0,C_0>0$ such that

$$
 b\ge b_0,\quad j\ge j_0,\quad C\ge C_0
 \quad\Longrightarrow\quad
 V(b,C,j)>\frac{\pi}{16 C^2}.
 \tag{6}
$$

Indeed reflection gives a zero in the open right half of the strip. Put a closed disk about that zero inside this half-strip, with no zero of $F$ on the boundary. It is contained in all sufficiently large boxes. Uniform convergence on the boundary gives the same positive root count for all late $P_j$ by Rouché's theorem. Their moduli have a uniform positive lower bound there and their derivatives a uniform finite upper bound. Pick a **single** $r>0$ satisfying (1) for every late $j$. Now (5) holds for the same disk, every such $j$ and every sufficiently large $C$. This proves (6), even if $C$ is chosen after inspecting the truncation.

Conversely, under the field condition, every fixed $B_b$ is zero-free for $F$. For all late $j$ the logarithmic derivatives are uniformly bounded on this box, and sufficiently large $C$ makes the recovery set empty. These two directions prove the sharpened criterion

$$
\boxed{\quad
 \mathrm{RH}(\zeta_K)\quad\Longleftrightarrow\quad
 \forall R\in\mathbb N\ \exists b,j\ge R,\ C\ge R+1:
 \ V(b,C,j)\le\frac{\pi}{16C^2}.
 \quad}
$$

One can even choose $b=R$ and $C=j+1$ in this last equivalence. The cutoff $j\ge R$ is still free. A [specific growing sequence](MovingBoxes.md) gives a further version.

## 5. Newton sums of the weighted region

For the whole plane let $G=\gcd(P,P')$, and let $M_k(t)$ be the sum of the $k$th powers of the roots of $(P-tP')/G$, counted with multiplicity, with $M_0=q$. These are polynomials in $t$ by the Newton identities, since the leading coefficient is constant. Change variables in (2) with the additional factor $z^k$ and use the mean value formula again. This yields, for $k\ge0$,

$$
 \int_{\Omega_C} z^k |U'(z)|^2\,dA
 =\frac{\pi}{16 C^2}\left[4 M_k(-1/(2C))-M_k(-1/(4C))\right].
$$

For rational $P,C$ all these moments divided by $\pi$ are rational. The identity is sensitive to the weighting. For example the integral for $k=0$ counts distinct roots with the Jacobian weight, while ordinary area also includes the squared error in (3). No inference of a small ordinary area follows from the weighted count alone.

**Verification.** [RecoveryMeasure](RecoveryMeasure.lean) checks the real and imaginary projection, the area decomposition given the integral identities, and the constants in the derivative and strict area estimates. [RecoveryJet](RecoveryJet.lean) checks the pointwise recovery band. The contour argument, inverse-branch integrals and their uniform application are written analysis. The open step is to obtain the small-area estimates for unbounded requirements independently.
