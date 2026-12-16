# What the ring sees before a prime average

[Prime target](README.md#the-exact-target) · [The fixed circle](Spire.md) · [Kernel replay](Replay.txt)

The Dottie construction supplies an exact measurement. A split label and a nonsplit label can look identical in the complex coordinates and remain distinguishable through the Gaussian average. The arithmetic question is how often the resulting average exceeds its center. **The target rate is still open in this replacement route.**

## 1. Paint before averaging

Use the Hamilton rule with the parameter multiplying on the left. On a fixed circle, let $u$ and $v$ denote two different transverse vectors of equal length. Give a nonsplit prime $u$ and a completely split prime $v$. Each label denotes a full fixed pair with the same complex projection. The [signed dual probe](DottieMarks.lean) adds $wj$ to the common parameter, where $w$ commutes with the quaternion coefficients and $w^2=0$. The Hamilton unit itself satisfies $j^2=-1$. Taking the second signed reading and the negative of the first recovers the two transverse coordinates.

Write $a_p$ for the actual Gaussian prime weight including the logarithm, $N$ for nonsplit mass, $S$ for split mass and $A=N+S$. [LiuRingPaint](LiuRingPaint.lean) and [LiuRingChord](LiuRingChord.lean) give the following three readings for the tagged sum $Z$.

$$
Z=Nu+Sv,\qquad
\frac{A^2\|u\|^2-\|Z\|^2}{\|u-v\|^2}=NS,\qquad
\frac{2\langle u-v,Z\rangle}{\|u-v\|^2}=N-S .
$$

Here the length loss alone is symmetric in $N,S$. The last reading decides their order. Both readings use the same window. Even opposite points work. Coincident points have no usable chord. Only aggregate masses are recovered from these data.

For a **single signed coordinate** take $u=(R,0)$ and $v=R(1-\theta,\sqrt{1-(1-\theta)^2})$, with $\theta=\sqrt{2}/4$. Divide the first coordinate by $R>0$ to obtain $A-\theta S$ directly. [LiuRingCylinder](LiuRingCylinder.lean) checks both labels on the circle. For each finite Galois field, a single integral generator supplies a polynomial. For sufficiently late windows, divisibility by $p$ of the product of its absolute values at consecutive integers selects the color. The same product works for all shifts at that scale. This uses [Kummer–Dedekind](LiuAverageSplit.lean) and [the uniform cutoff](LiuAverageProduct.lean).

## 2. A reference resolves the ambiguity, even at degree two

[LiuRingAnchor](LiuRingAnchor.lean) adds two units in the known nonsplit direction to the vector before measuring its length. There are no additional primes. With the total mass retained, the translated measurement gives

$$
G=\frac{(A+2)^2\|u\|^2-\|Z+2u\|^2}{\|u-v\|^2}=(A+2-S)S .
$$

As an example, at total mass one, interchanging split shares $0.2$ and $0.8$ gives the same raw product $0.16$. The translated products are $0.56$ and $1.76$. The reference must enter while the direction is available. Adding it to the final scalar length would require information already discarded.

For $0\le S,T\le A\le1.02$, the difference of the two translated products is $(S-T)(A+2-S-T)$. Its absolute value lies between $0.98|S-T|$ and $3.02|S-T|$. The bound compares **normalized** losses. Very short chords can amplify errors in the raw squared lengths. The total bound follows uniformly from [the existing prime estimate](LiuAverageGaussian.lean) as soon as $\delta^2 T/10^{12}\ge10000$ and $0<\delta\le1/16$, where $T$ now denotes the window scale.

## 3. The exact one-sided estimate

Put $c=1-\theta/[K:\mathbb Q]$, $D=A-\theta S-c$, $E=\exp((-1/2+3\delta)T)$ and $B(c,A)=(A-c)(c-(1-\theta)A)$. The original question asks for $D\le C E$. Lean checks the same quantifiers throughout. For arbitrarily small positive $\delta$ there must be a constant and arbitrarily large common scales $T$ covering **every** permitted shift at once.

* [Without a reference](LiuRingLoss.lean), for degree at least three, it is equivalent to require $B(c,A)-\theta^2NS\le C E$ only when $N\ge S$. If $S>N$, the original test already passes at late scales. The two transfer constants are $25|C|$ and $4|C|$. This only needs the coarse upper bound on $A$ above. A lower bound on the cross product independent of the order would also suffice.
* The identity behind this is $B(c,A)-\theta^2NS=D(D+2c-(2-\theta)A)$. At degree two with $A=1$ and $S=1/2-h$ it reduces to $(\theta h)^2$. A first-order deficit becomes a second-order change in squared length.
* [With the reference](LiuRingAnchor.lean), every degree has the equivalent test $B(c+2,A+2)-\theta^2G\le C E$ with no order condition. The left side is $D(c+2\theta-S-(1-\theta)N)$. The second factor lies between $1/5$ and $2$ at late scales. This preserves the rate in both directions. Proving this lower bound on $G$ still requires arithmetic control of the split primes.

The signed formulation is related to [Liu's total, identity and complement calculation](Frobenius.md) in the long paper, §§4.1–5, equation (9). The chord, translation and particular Gaussian bounds here are project deductions. The [earlier conditional dyadic count](../formal-target-integration/local/liu-step5/LiuDyadicSplitCount.lean) supplies a much coarser lower count on another window. It does not supply this centered product estimate.

## 4. Where the rate stands

**Single-prime terms.** For any real multipliers satisfying $|f_p|\le1$, [LiuRingDiagonal](LiuRingDiagonal.lean) proves

$$
\sum_p(a_pf_p)^2\le 2e^{(-1+2\delta)T}
$$

on every allowed shift once $\delta^2T/10^{12}\ge100$. The square root beats the target scale. It measures a sum of squares. The square of the sum also contains products between different primes.

**Different primes.** In [LiuRingPairs](LiuRingPairs.lean) take two commuting square-zero symbols. A single pure tag multiplied by another copy vanishes. Two distinct symbols retain their mixed coefficient. In the product of factors $1+u b_p+w b_p$ this coefficient is $\sum_{p\ne q}b_p b_q$ over ordered pairs. Here $b_p=a_p$ for nonsplit primes and $b_p=(1-\theta)a_p$ for split primes. An upper bound $c^2+CE$ on that mixed coefficient is equivalent to the original question. It differs from the lower bound on the product of the two colors in §3.

**Actual field.** [LiuAverageCharacter](LiuAverageCharacter.lean), [LiuAverageQuadratic](LiuAverageQuadratic.lean), [LiuAverageStrip](LiuAverageStrip.lean) and [LiuAverageHeight](LiuAverageHeight.lean) give an unconditional signed estimate for the quadratic subfield of discriminant $-23$. For every fixed $M>0$, for all sufficiently small positive $\delta$, some $C$ works at every sufficiently large $T$ for every allowed shift, with error $C\exp(-M\delta^2 T)$. [LiuRingRates](LiuRingRates.lean) transfers this to the signed paint and [masked23_multiple](LiuRingCylinder.lean) uses the actual polynomial $X^2+23$. The quantifiers choose $M$ before $\delta$. They do not allow setting $M=(1/2-3\delta)/\delta^2$.

## 5. Back to the degree-24 over degree-eight cylinder

This is a **different partition**. Now $A$ is the mass split in the degree-eight base, $S$ the mass split upstairs, and $N=A-S$. [LiuReturn](LiuReturn.lean) identifies the relative score as $R=8A-24S$ for primes above 23. [LiuRingShell](LiuRingShell.lean) checks the identity

$$
576(2A^2/9-NS)=R^2+8AR .
$$

The earlier [ratio test](../formal-target-integration/local/prime-pairs/SignedPrimePairRatio.lean) uses $B=C$ times the sum of squared signed log weights in each dyadic shell. For $B\ge0$ it asks whether $\max(R,0)^2\le B$. This is equivalent to requiring

$$
NS\ge 2A^2/9 - A\sqrt B/72 - B/576
\quad\text{whenever } N\ge S .
$$

The other order passes automatically. On the actual dyadic shells the old positive area bound $\sqrt C\,32V(V-U)$ follows with the **same** $C$ if every cell of $[U,V]$ passes. The [archived finite ranges](../formal-target-integration/local/prime-pairs/README.md) concern dyadic cells and have separate limits for the form calculation and the field comparison. We have not extrapolated them to a cofinal family of Gaussian windows. The [earlier suffix method](../formal-target-integration/local/liu-step5/LiuStepFive.lean) gives another route to an upper bound on the shell score when its common signed suffix hypothesis is supplied.

## 6. What the Dottie height actually selects

Keep the parameter $L$ separate from its two states. At the archived vertical coordinate $y_0=0.509892982511772$ the original horizontal offsets are $\pm b$ with $b=0.00000004749479070945369$. The [marked theorem](../../lean-ideal73/DottieMarkedHeight.lean) uses two primitive 320-step scalar returns with cap capture and specified winding. Those returns give a primitive 640-step ordered clock. The scalar height formula itself needs only the arrow modulus and the chosen period and winding. A height calculation alone does not certify a cycle.

* **Original flanks.** [DottieFlank](DottieFlank.lean) and [DottieShell](DottieShell.lean) prove that every quaternion pair returning after 640 steps at either sign, for every offset within $10^{-12}$ of $b$, lies in the original complex plane. Even a freely chosen starting state cannot add transverse depth to those returns. At $x=0,y=y_0$ a fixed circle exists. Its one-turn increment is zero. This centerline is close to the original fold $Y\approx0.509863605523$ but distinct from it.
* **Keep the old ruler.** Extend the arrow length to $L=(x,y_0,j,k)$ but keep the denominator $y_0^{320}$. The whole sphere $x^2+j^2+k^2=b^2$ has exactly the archived height. This extension uses three real offsets at fixed $y_0$. The set of offsets at the chosen length is a two-dimensional sphere. [DottieTilt](DottieTilt.lean) transports fixed circles to every point of its pure imaginary equator by conjugation.
* **Test against the parameter's own plane.** A quaternion in this plane commutes with $L$. [DottieSlice](DottieSlice.lean) proves that a pair outside this plane returns at step 640 somewhere in state space **if and only if** $x=0$ on this sphere. The exhibited pairs are fixed at step one. They supply no primitive 640 certificate. Every iterate of the original cap, and [every converging subsequence](DottieReference.lean), stays in the appropriate plane. The additional family is accessible by choosing its states directly.
* **Let the ruler turn.** Replace the reference length by $\sqrt{y_0^2+j^2+k^2}$. [DottieReference](DottieReference.lean) proves that only the two original poles of this sphere still read the archived height. On its equator the relative increment vanishes, so no finite height produces one turn. A zero returned by totalized division at that input has no one-turn interpretation.

The old image's [iteration depth](../dottie-returns/DEPTH.md) counts how far a path was followed. Transverse depth measures a state's distance from the selected plane. Rotating the parameter can move that plane. Neither operation enlarges the analytic domain below.

## 7. Height and depth in the prime estimate

[LiuDottieDepth](LiuDottieDepth.lean) proves that a common nonzero height in the unwrapped phase and its inverse gives the **same integer row for every starting cut**. The height cancels. A separate analytic argument uses a vertical cutoff $H$ and a leftward contour depth $r$. For $0<r\le1$ and $0<\delta\le1/16$ its two edge inequalities at the required exponent hold exactly when

$$
1/2-3\delta\le(1-\delta)r-\delta^2r^2/(2\cdot 10^{12}),
\qquad 10^{12}(1-6\delta)<(\delta H)^2 .
$$

No height in the archived band $H_0\pm10^8$ meets that second condition when $0<\delta\le10^{-7}$. This limitation belongs to this contour estimate. The inverse flank formula selects a smaller positive offset giving $H=10^6/\delta$. With $r=1/2-5\delta/2$ both size conditions pass. At $\delta=10^{-7}$ the selected offset is about $3.19528\cdot10^{-8}$. This is a scalar selection outside the archived band.

**Hypothesis for the analytic route.** For arbitrarily small positive $\delta$, the regularized combined series for the field must have a differentiable extension on the closed rectangle with real bounds $-(1/2-5\delta/2),\delta$ and imaginary bounds $\pm10^6/\delta$. [painted_at_selected](LiuRingRates.lean) applies that hypothesis at the selected height. The geometry does not prove the extension.

## Reproduction

[check.py](check.py) registers the Lean files. Run [check_ring.py](check_ring.py) with Python and mpmath for a separate 100-digit check. It evaluates 48 tilted fixed pairs with a quaternion Taylor series and 12 pairs of labels on 53 small primes, including 26 selected by the quadratic polynomial. The maximum residuals were below $10^{-98}$. The example uses a broad illustrative Gaussian to exercise both colors. The rate statements concern the actual mesh in Lean.
