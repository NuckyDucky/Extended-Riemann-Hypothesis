# The growing cylinder

Nick Scott · Sections 127–128 · [Paper, pp. 270–273](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/main/docs/preprints/2026-12-31-integrated/ThePrimeOrb.pdf#page=270)

I start with the readings $F(k)$ at every nonnegative integer height. Write

$$
H(q)=\sum_{k\ge0} F(k)q^k,\qquad
M_R(K)=\frac1{2\pi}\int_0^{2\pi}K(Re^{it})\,dt.
$$

The series defines $H$ near zero. I use its meromorphic continuation in the open unit disk. In the coordinate $q=\exp(-\pi+2v+2ix)$ with $x$ taken modulo $\pi$, the height ranges from $0$ to $(\pi+\log R)/2$. As I increase $R$ I retain the entire preceding cylinder.

## A calculation with two radii

![Figure 9. The new annulus contains the second pole. The first is inside both circles and the third is outside both.](GrowingCylinder.png)

The first three pole radii are $0.28423049$, $0.44121632$ and $0.53453224$ to eight decimal places. The middle radius alone lies between $2/5$ and $1/2$. Thus

$$
M_{2/5}(H)-M_{1/2}(H)\simeq0.38711880404557-0.08031035939938i.
$$

Taking the inverse square gives $u_1\simeq5.86956037734761+2.54488576688571i$. I number the roots from zero.

## Theorem 127.1

Let $u_j$ be the upper quadrant roots of $\cos^2 z=z^2$ in increasing order of their real parts. Put $q_j=\exp(2i\log u_j)$ with the principal logarithm and $c_j=u_j^{-1/2}$. There is **one strictly increasing sequence** $0<R_0<R_1<\cdots$ tending to one such that for every meromorphic continuation $K$ of the given series in the open disk and every $j\ge0$,

$$
u_j=\big(M_{R_j}(K)-M_{R_{j+1}}(K)\big)^{-2}.
$$

Indeed, the mean of $(1-q/q_j)^{-1}$ is one inside the pole radius and zero outside it. Hence $F(0)-M_R(H)$ is the sum of the $c_j$ with $|q_j|<R$. Choose $e^{-\pi}<R_0<|q_0|$ and $|q_j|<R_{j+1}<|q_{j+1}|$. Each difference gives exactly one $c_j$. Changing finitely many readings adds a polynomial. Its mean on every circle is its constant coefficient, which cancels in the difference.

[Circle means and continuation](../archive/2026-12-31-prime-orb-v001/ellipse-research31/review-session/growing/Cylinder.md) · [Lean statement and proof](../archive/2026-12-31-prime-orb-v001/ellipse-research31/review-session/growing/join/Join31.lean#L71) · [Computed radii](../archive/2026-12-31-prime-orb-v001/ellipse-research31/review-session/growing/Verified.json)

## Theorem 128.2

Suppose $Y=AH+B$, where $A(q)=\alpha+\beta q$, $\beta\ne0$, and $B$ is analytic in the disk. Take two bands avoiding poles on their boundaries. Each must contain exactly one surviving pole, and the two survivors must be distinct.

In a band $s<|q|<t$, put $J_\ell=M_s(q^\ell Y)-M_t(q^\ell Y)$. If the survivor is $v=q_j$, then

$$
v=J_1/J_0,\qquad A(v)=J_0\sqrt{u_j}.
$$

The [radial inverse](../archive/2026-12-31-prime-orb-v001/ellipse-research31/review-session/growing/Recovery.md) recovers $u_j$ from $|v|$. Interpolation from the two distinct sites $v,w$ gives the unique zero

$$
q_* = \frac{vA(w)-wA(v)}{A(w)-A(v)}.
$$

I check the proposed root against both the cosine equation and the phase $q_*=\exp(2i\log u_j)$. Replacing $q_j$ by $-q_j$ preserves its modulus and fails the phase test.

[Lean proof](../archive/2026-12-31-prime-orb-v001/ellipse-research31/review-session/growing/lost/Lost31.lean#L72) · [Dependency audit](../archive/2026-12-31-prime-orb-v001/ellipse-research31/matrix/missing-signal-audit.json) · [Lean verification index](../archive/2026-12-31-prime-orb-v001/ellipse-research31/index/README.md)

## Blind experiment

I erased each of the first three roots separately and altered the four readings at heights 0, 1, 5 and 11. The estimator received only the altered coefficient list.

| Erased root | Surviving roots | Absolute error through height 203 | Absolute error through height 320 |
|---|---|---:|---:|
| First | Second and third | $2.22\times10^{-33}$ | $2.44\times10^{-53}$ |
| Second | First and third | $6.41\times10^{-34}$ | $3.96\times10^{-54}$ |
| Third | First and second | $3.43\times10^{-51}$ | $1.57\times10^{-80}$ |

Both false candidates passed the cosine test and failed the phase test at both heights. The exact theorem uses the continued infinite series. With unrestricted analytic background, a polynomial can change any prescribed finite prefix. These errors describe the ten trials under the stated calibration model.

[Experimental design and results](../archive/2026-12-31-prime-orb-v001/ellipse-research31/review-session/growing/reverse-test/Report.md) · [Blind estimator](../archive/2026-12-31-prime-orb-v001/ellipse-research31/review-session/growing/reverse-test/Blind.py) · [Ten checked comparisons](../archive/2026-12-31-prime-orb-v001/ellipse-research31/review-session/growing/reverse-test/Checked.json) · [Research archive](../archive/2026-12-31-prime-orb-v001/README.md)
