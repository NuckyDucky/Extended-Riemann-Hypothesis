# Quaternion paint on the Dottie Spire

[Open the interactive orbit atlas](https://nuckyducky.github.io/Extended-Riemann-Hypothesis/widgets/dottie-spire/paint/) · [Sirius](https://nuckyducky.github.io/Extended-Riemann-Hypothesis/widgets/dottie-spire/paint/#sirius) · [Two-clock construction](README.md)

At one Spire parameter, 32 cycles have the same period and the same two linear return gains. A scalar obtained from an ordered product of quaternion rotations distinguishes all 32. It also separates every reverse traversal from every forward traversal. Reversing a list is an order control. The experiment has 32 dynamical orbits and 64 readings.

## A reproducible test

Use the [parent verification instructions](README.md#repeat-the-checks). The following command recomputes the interval comparisons, including the Sirius tests, and checks the rounded table in the viewer.

~~~sh
python verification/dottie-returns/paint_study.py
~~~

[Lean proofs](QuaternionPaint.lean) cover the paint algebra, cyclic invariance, the determinant identity, common derivatives and odd lift. [Python-FLINT](orbit_paint.py) checks the sample-specific inequalities, including the separation of traces. [Sirius disk tests](sirius_orbits.py) use interval enclosures and the contraction argument below. These numerical tests run outside the Lean kernel. The renderer reads rounded values after the comparisons. No bounded sample test proves that the paint distinguishes arbitrary cycles.

## The 32-cycle experiment

The convention is $F_L(P,Q)=(e^{LQ},e^{-LP})$. Use the stored sample at column 2163, row 379. We keep the binary64 value of $L$ specified by the atlas grid. It is approximately $0.007861328125+0.7190928510395899i$. Each of the two lifted exponent boxes contains the limiting phase by the contracting first-return tests. These give the scalar lengths $32,64$ in that order. Vary the second phase by $t=0,\ldots,31$ while holding the first fixed. Orbit numbers in the viewer are $t+1$.

For each simultaneous pair, form

$$ U=LQ,\quad V=-LP,\quad u=(U-V)/(2i),\quad v=(U+V)/2,\quad H=u+\bar v\,\mathbf j . $$

This uses the original Sirius paint coordinates. The new experiment uses simultaneous coordinates rather than the intermediate scalar step. For $S=|u|^2+|v|^2$ the direction of $H\mathbf i H^*$ is

$$ N=\frac{1}{S}\left(|u|^2-|v|^2,\ 2\Im(u\bar v),\ -2\Re(u\bar v)\right). $$

Treat this unit vector as a pure imaginary quaternion. Our additional choice of rotation is $R=(1+N)/\sqrt 2$. For each orbit we take the scalar part

$$ T=\Re(R_0 R_1\cdots R_{127}). $$

The formula uses no shift or orbit number as an input. The scalar part is half the complex matrix trace. The real part of $AB$ equals that of $BA$, so moving any prefix to the end leaves $T$ unchanged. The minimum absolute gap among all 64 interval readings exceeds $0.0000811$. The nearest pair is orbits 2 and 11 forward. Reversal changes each reading by more than $0.02115$. These comparisons use all 2,016 unordered pairs, before any display rounding.

The experiment includes two controls.

* Even the mean of a single component of $N$ separates the 32 forward cycles here. Its value survives reversal. The same is true of the inverse-square mean below. The ordered trace additionally detects reversal.
* By the [phase partition](Classes.lean), two updates increment both scalar phases. The pair after 128 updates has derivative given by the two scalar derivatives after 64 scalar updates. Rotating either scalar cycle permutes its derivative factors. Both derivatives are identical across the 32 choices by the Lean theorem `same_gains`. Both have modulus below one by the interval tests. This says nothing about the basin sizes.

For numerical stability write $P=e^a,Q=e^b$ and factor out the exponential with larger real part whenever a comparison is decisive. Simultaneously multiplying $u,v$ by a common complex scalar leaves $N$ unchanged. When the real parts of the logarithms differ by over 900, each component of the small ratio is enclosed by $\pm10^{-300}$. The missing scale in $u^{-2}$ is restored separately. The two precision passes use 1,152 and 1,536 bits and give identical rounded tables.

## Super Zeta and the moving pair

The [unit Super Zeta spectrum](../../lean/SuperZeta/UnitSpectrum.lean) uses squared roots of $\cos^2 u-u^2=0$. The logarithmic lift gives an identity **at every phase**, including away from the roots. Put $(P',Q')=F_L(P,Q)$ and $m=UV=-L^2PQ=u^2+v^2$. Then

$$ \cos^2 u-u^2 = (1-m)\cos^2u + \frac{L(QP'-PQ')}{2e^v}(v\cos u+u\sin u). $$

Indeed $L(QP'-PQ')=Ue^U+Ve^V=2e^v(v\cos u-u\sin u)$. Multiplying the two signed trigonometric factors and using $\cos^2u+\sin^2u=1$ gives the identity. At a fixed pair the alternating product vanishes. At a multiplier-one fixed pair the first term also vanishes, recovering the squared cosine equation. The separate terms can cancel elsewhere. At a moving point $m$ is a product of lift coordinates, not in general the scalar return derivative.

The paint gives $S(1+N_x)=2|u|^2$, so its scale and first direction recover $|u^{-2}|$ for $u\ne 0$. Evaluate the analogous finite moment

$$ M_t=\frac{1}{128}\sum_{n=0}^{127}u_{t,n}^{-2}. $$

This is an orbit diagnostic inspired by the summand at $s=1$. The cycle phases do not automatically belong to the Super Zeta root list. Orbit 1 has $\log_{10}|M_0|\approx305017960.59548$. In phase 127 the two tiny returns align. This single term has magnitude above $10^{305017962}$ while the magnitude of the sum of all earlier terms is below $10^6$. Every other orbit has $|M_t|<81$. The moment reacts to synchronization even when the period and both stability multipliers agree.

## Sirius

Use the exact printed decimal $L_0=-0.005678126889597915+0.5468711144034041i$. Write $A(z)=e^{Lz}$ and $B(z)=e^{-Lz}$. Put $g=A\circ B$ and $h=B\circ A$. Newton iteration seeded by the average of five visits locates a candidate for $g^{19}(z)=z$. The subsequent interval test is independent of how the candidate was found.

| Scalar return | Marked center at $L_0$ (rounded) | Multiplier modulus at $L_0$ | Over $\lvert L-L_0\rvert\le 10^{-10}$ |
|---|---|---|---|
| $g^{95}$ | $1.357634915688+1.107583795678i$ | $1.39638509\times10^{-6}$ | below $0.0000021$ |
| $g^{19}$ | $1.357479405135+1.107650892490i$ | $2.42180799$ | above $2.4$ |
| $h$ | $1.946364644713-0.823950669121i$ | $0.98113122$ | below $0.982$ |

The scalar sink's 95 sheet values repeat five identical 19-entry blocks. Each block has sheet 1 at zero-based position 14 and sheet 0 elsewhere. The five marked starts all lie within 0.0031 of the same marked point of the scalar repeller at $L_0$. The five paint traces use the original intermediate convention $(P,B(P))$. They are pairwise separated, despite equal sheet words.

| Start | Complex distance to the repeller's marked point | Gain over 19 scalar steps | Block trace |
|---:|---:|---:|---:|
| 0 | 0.000169368 | 1.56184 | 0.348235 |
| 19 | 0.000315424 | 18.31757 | 0.327265 |
| 38 | 0.002470517 | 0.000000002281 | 0.468026 |
| 57 | 0.000340066 | 23.13724 | 0.340452 |
| 76 | 0.003084464 | 0.92492 | 0.326425 |

The full cap starts at $(1,1)$. Its two scalar limits have periods 95 and 1. The paired sink has period 190 with gains approximately $1.39638509\times10^{-6}$ and $0.16370951$ at $L_0$. The 19-cycle gives a separate paired source. If $z$ is its marked scalar point, start at $(z,B(g^9z))$. One update advances the scalar index by 10 modulo 19. The pair has primitive period 19 by the odd lift. After 38 paired updates both diagonal derivatives have modulus about $2.421808$, by the intermediate derivative identity and cyclic invariance. This source is a different initial condition. The proximity of the five visits alone does not establish a bifurcation mechanism.

### Why the interval disks work

Use state disks of radius $10^{-6}$ for the parameter neighborhood and $10^{-85}$ at its center. The script works at 640 bits. For $|L-L_0|\le\delta$ and $|x-c|\le r$, the exponent error of a half-step is bounded by

$$ e=|L_0|r+\delta(|c|+r). $$

An exponential with nominal value $y$ thus has output radius at most $|y|(\exp(e)-1)$. The interval implementation carries rounding errors in the centers. For long capture runs it explicitly recenters and adds the rounding radius. The nominal derivative $D$ of a scalar lap of length $n$ is a product of $2n$ half-step derivatives. Its absolute error is bounded by

$$ E=|D|\left((1+\delta/|L_0|)^{2n}\exp(\sum e)-1\right). $$

This follows by expanding the product of perturbed factors and bounding each relative perturbation by its absolute value. For the sinks the return disk lies strictly inside the starting disk and $|D|+E<1$. The two seed captures use 145 and 1,500 scalar steps respectively. For the source use the fixed linear correction $T(x)=x-(g^n(x)-x)/(D-1)$. If $b$ bounds $|g^n(c)-c|$ uniformly in the parameter disk, then $b < r(|D-1|-E)$ proves contraction and strict return for $T$. Also $|D|-E>1$ proves repulsion for the actual scalar lap. All proper divisor returns are excluded by disjoint disk tests. These are sufficient disk bounds, not estimates of the largest possible neighborhood.
