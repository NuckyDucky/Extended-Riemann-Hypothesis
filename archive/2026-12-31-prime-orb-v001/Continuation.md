# Recovery of an erased root from two surviving roots

*Nick Scott · Manuscript continuation · 31 December 2026*

I use the same integer readings for all the upper roots. I increase the radius of the circle on which I take the mean. This has two advantages. The difference of consecutive means isolates a root amplitude, and any analytic term in the observation gives the same mean on both circles. In particular I may change any finite number of the readings by arbitrary amounts.

## Circle averages

Let $u_j$ be the upper right quadrant roots in their original order, starting at $j=0$. I use the principal logarithm and put

$$
q_j=\exp(2i\operatorname{Log}u_j), \qquad c_j=u_j^{-1/2},\qquad
M_r(K)=\frac1{2\pi}\int_0^{2\pi} K(re^{it})\,dt .
$$

The moduli $|q_j|=\exp(-2\arg u_j)$ increase strictly to one. The [unit-coupling Mellin calculation](ellipse-research31/review-session/growing/Cylinder.md) gives a meromorphic continuation $H$ of the generating function of the integer readings. At $q_j$ its singular term is $c_j/(1-q/q_j)$.

**Theorem 1.** There exists one strictly increasing sequence of radii $0<R_j<1$ tending to one such that for every meromorphic continuation $K$ on the open disk with the measured germ at zero and every $j\ge0$,

$$
u_j=\big(M_{R_j}(K)-M_{R_{j+1}}(K)\big)^{-2}.
$$

**Proof.** Choose $R_0$ below the first pole radius and $R_{j+1}$ strictly between $|q_j|$ and $|q_{j+1}|$. The disks are nested. The mean of $1/(1-q/q_j)$ is one inside the pole radius and zero outside. On any closed subdisk with boundary avoiding the poles I subtract the finitely many singular terms there. The remainder is analytic and contributes its value at zero to both means. The only term whose mean changes between the two circles is the term at $q_j$. The difference is $c_j$, which proves the assertion. The identity theorem gives the same conclusion for every continuation of the germ. $\square$

The original definitions and the simultaneous choice of radii appear in [Join31.lean](ellipse-research31/review-session/growing/join/Join31.lean).

## Unknown calibration

Suppose that the measured continuation is $Y=AH+B$, where $A,B$ are analytic on the open unit disk. A finite change in the coefficient list adds a polynomial to $B$. With both circles off the pole levels put

$$
J_0=M_s(Y)-M_t(Y),\qquad J_1=M_s(qY)-M_t(qY),\qquad 0<s<t<1.
$$

Multiplication by $q$ shifts the measured list one place. At a pole I subtract $c_j A(q_j)/(1-q/q_j)$. The difference is analytic there. The preceding calculation gives

$$
J_0=\sum_{s<|q_j|<t}c_j A(q_j),\qquad
J_1=\sum_{s<|q_j|<t}q_j c_j A(q_j).
$$

If the band contains exactly one surviving site, then $q_j=J_1/J_0$. The band may contain any number of erased sites. The condition $J_0\ne0$ alone does not count the survivors.

I recover $u_j$ from the radius by the [radial inverse](ellipse-research31/review-session/growing/radial/Radial31.lean). Put $\phi=-\tfrac12\log|q_j|$ and solve

$$
\frac{\cosh y}{y}\sqrt{1-(y/\sinh y)^2}=\cot\phi,\qquad u_j=y(\cot\phi+i).
$$

The positive solution is unique. The strip $\pi(j+1/2)<\Re u_j<\pi(j+1)$ gives the original label. Thus $A(q_j)=J_0\sqrt{u_j}$ is known.

**Theorem 2.** Suppose $A(q)=\alpha+\beta q$, $\beta\ne0$. Suppose two bands each contain one surviving site and the two survivors are distinct. The observations determine whether the filter erased a root and recover that root whenever it did.

**Proof.** Let $v,w$ denote the two sites and $a_v,a_w$ the recovered values. Then

$$
A(q)=\frac{(w-q)a_v+(q-v)a_w}{w-v},\qquad
q_*=\frac{v a_w-w a_v}{a_w-a_v}.
$$

The only possible erased site is the zero $q_*$ of this line. For the radial candidate $z$ require

$$
\Re z\ge0,\qquad \Im z>0,\qquad \cos^2z=z^2,\qquad
q_*=\exp(2i\operatorname{Log}z).
$$

The first three conditions place $z$ on the classified root list. The fourth identifies its complex site. Conversely a genuine erased site satisfies all four conditions and the radial inverse gives its root. $\square$

The [checked theorem](ellipse-research31/review-session/growing/lost/Lost31.lean) and [dependency record](ellipse-research31/matrix/missing-signal-audit.json) use two distinct single-survivor bands. For the same radius the two candidates $q_j$ and $-q_j$ yield the same cosine root. Only $q_j$ passes the phase condition.

## Blind recovery

I used the filter $(2+i)(1-q/q_*)$ and added $10^6((k+1)+i(1-k))$ at heights $0,1,5,11$. The estimator received the modified list without the filter coefficients or the missing label. The table uses one-based labels.

| Erased root | Survivors | Absolute error through height 320 |
|---|---|---:|
| First | Second and third | $2.44\cdot10^{-53}$ |
| Second | First and third | $3.96\cdot10^{-54}$ |
| Third | First and second | $1.57\cdot10^{-80}$ |

The [ten comparisons](ellipse-research31/review-session/growing/reverse-test/Report.md) used heights 203 and 320, three erasures, two opposite-site controls and two working precisions of 640 and 760 digits. Both controls passed the cosine check and failed the phase check. The exact theorems use the continued infinite germ. An arbitrary polynomial can change any prescribed finite prefix, so the finite errors apply to the tested model.

## Ordered quaternion sums

Once $u_j$ is known I can form $t_j=-2\log|u_j|$ and the ordered product $Q_j=\exp(It_j/\pi)\exp(Jt_j/e)$. Recovering an erased root supplies its phase. It supplies no unknown external weight. For nonnegative masses summing to one, the [separate extremal calculation](orb-lean31/Mixed31/Mixed.md) gives first cancellation at length 22,882,223,698,192 for the two signed coordinates and 382,168,939,937,894 for the full product sum. At the first two-coordinate cancellation the exhibited sum still has squared norm $0.570001523589\ldots$.

The circle calculation uses the ordered quartet roots. Applying these conclusions to a signed prime estimate would require a proved relation between the quartet observations and the prime weights. The [prime example](orb-lean31/Mixed31/PrimeExample.py) uses the prime logarithms directly.
