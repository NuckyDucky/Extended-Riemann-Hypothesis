# Three quaternion corners and the discriminant −23 prime box

Take the splitting field of $T^3-T-1$. The signed box at cutoff $x$ uses $x/2\le p<x$ and omits the ramified prime 23. There are two ways to read this box. The painted triangle keeps the direction of each labeled move. A classical weight-one modular form gives the scalar contribution at every prime. The second calculation below uses the modular form at integer indices and recovers the box without looking up its primes.

## What the three corners measure together

Use the integral marks $A=i-j$, $B=j+k$, $C=-k-i$, and write $N=i+j-k$. Their squared lengths are 2, every off-diagonal dot product is $-1$, and $A\times B=B\times C=C\times A=-N$. For a permutation $g$ of the marked corners define

$$
H(g)=-\tfrac13\bigl(g(A)\overline A+g(B)\overline B+g(C)\overline C\bigr).
$$

The scalar part of each product before the minus sign is a dot product. Its imaginary part is the cross product of the incoming and outgoing marks. A fixed triangle gives $-2$. A swap gives zero because its fixed corner contributes 2, its moving corners contribute $-1$ each, and their cross products cancel. On a turn the three cross products point in the same direction.

| Labeled move | $H(g)$ | Scalar box coefficient |
| --- | --- | --- |
| All three fixed | $-2$ | $-2$ |
| $A\mapsto B\mapsto C\mapsto A$ | $1+N$ | $+1$ |
| $A\mapsto C\mapsto B\mapsto A$ | $1-N$ | $+1$ |
| Any swap | $0$ | $0$ |

To read which swap occurred, fix the reference swap $s=(B\ C)$ and keep $H(gs)$ as well, applying $s$ first. The second reading vanishes on the three even moves. On $s,(A\ B),(A\ C)$ it takes the values $-2,1+N,1-N$, respectively. The ordered pair distinguishes all six labeled moves. Choosing the opposite orientation of the labels exchanges the two directions. A Frobenius conjugacy class determines the scalar at a rational prime. Reading its direction uses a choice of labels and place. [Integral corners and their words](../../validation/prime-cylinder/CylinderQuaternionCorners.lean) · [Existing directed sextic reading](../../validation/prime-cylinder/PrimeHornPhaseCylinders.lean)

Write $c(g)=\Re H(g)$. A second identity explains what two moves contribute to a squared box score. On the plane of the corners the standard matrix $G$ of $g$ has trace $-c(g)$. For the matrix $D$ of another move $h$, Cayley–Hamilton gives $D+\det(D)D^{-1}=\mathrm{tr}(D)I$. Multiplying by $G$ and taking the trace gives

$$
c(g)c(h)=-c(gh)-\mathrm{sgn}(h)c(gh^{-1}).
$$

Two forward turns and a forward and backward turn both give a scalar product of $+1$. In the two readings on the right, the identity changes places with the nontrivial turn. A swap is its own inverse and has negative sign, so its two terms cancel. These statements concern the total three-corner motion at each prime. They use no choice of continuous path between primes.

## An integer-coefficient calculation of the box

For $q=e^{2\pi i\tau}$ write

$$
f(\tau)=\eta(\tau)\eta(23\tau)
=q\prod_{n\ge1}(1-q^n)(1-q^{23n})=\sum_{n\ge1}a_nq^n.
$$

Van der Blij's formula and its Frobenius interpretation give $a_p=\#\{t\bmod p:t^3-t-1=0\}-1$. In this cylinder $c(g_p)=-a_p$ for $p\ne23$. The archive already used twice the eta product in the fixed-band calculation and the three quadratic forms of discriminant $-23$ to obtain the class factor. Here the normalization is $a_1=1$. [Serre, §5.3 and its notes](https://www.math.mcgill.ca/goren/SeminarOnCohomology/Serre.pdf#page=6) · [Zagier, Proposition 14, crediting van der Blij](https://www.its.caltech.edu/~matilde/Zagier123ModularForms.pdf#page=43) · [Archived eta calculation](../../validation/dottie-score/dedekind-mixed-theta/check_character_fixed_bands.py#L221) · [Archived class decomposition](../../archive/2026-11-20-dedekind-phase-v001/README.md#L123)

Define $b_f(n)$ by the triangular recursion

$$
\sum_{d\mid n}a_d\,b_f(n/d)=a_n\log n.
$$

These are the coefficients of $-L_f'/L_f$ in the half-plane of absolute convergence, with $L_f(s)=\sum a_n n^{-s}$. At an unramified prime power $p^r$, $b_f(p^r)=\mathrm{tr}(g_p^r)\log p$. At integers with two distinct prime factors it vanishes. The scalar box uses only the first powers.

To extract those powers exactly, let $\chi$ denote the character of the standard two-dimensional representation and let $\epsilon$ denote the sign character. The three possible prime actions have orders 1, 2 and 3. The function $g\mapsto\chi(g^m)$ therefore has just four cases.

| $\gcd(m,6)$ | Character $g\mapsto\chi(g^m)$ | Corresponding log-derivative coefficients $b^{[m]}$ away from 23 |
| --- | --- | --- |
| 1 | $\chi$ | $b_f$ |
| 2 | $\chi+1-\epsilon$ | $b_f+b_{\rm triv}-b_\epsilon$ |
| 3 | $1+\epsilon$ | $b_{\rm triv}+b_\epsilon$ |
| 6 | $2$ | $2b_{\rm triv}$ |

Here $b_{\rm triv}$ comes from the same divisor recursion with $a_n=1$. For $23\nmid n$, $b_\epsilon(n)=(\frac{n}{23})b_{\rm triv}(n)$. For $23\nmid n$ set

$$
t(n)=-\sum_{m\ge1,\ v\ge2:\ v^m=n}\mu(m)b^{[m]}(v),\qquad
S(x)=\sum_{x/2\le n<x}t(n).
$$

Set $t(n)=0$ when $23\mid n$. At $n=p^r$ every term before the Möbius weight has the same value $\chi(g_p^r)\log p$. The factor $\sum_{m\mid r}\mu(m)$ keeps $r=1$ and removes every higher power. This proves the displayed formula for the actual signed box. The archive proves the corresponding power law for the actual sextic Euler coefficients. [Prime-power inversion](../../validation/dottie-score/dedekind-mixed-theta/Discriminant23PrimePowerMoebius.lean#L33)

The script evaluates $\exp(t(n))$ by rational arithmetic. Its ordinary evaluation uses integer coefficients and divisors. The optional check separately counts cubic roots at primes. At $x=60$ it gives $\exp S(60)=59737/3481=31\cdot41\cdot47/59^2$. From $x=829$ to $x=830$ the quotient is exactly $1/829^2$ and the raw score changes from approximately $11.601763$ to $-1.838677$. At the exact entry cutoff 829 the new prime is still excluded. [Analysis script](../../validation/prime-cylinder/corner_interactions.py) · [Archived sign change at 829](../../validation/dottie-score/dedekind-mixed-theta/PrimeHornFlip829.lean#L90)

## Which estimate survives keeping all prime powers?

There is a simpler analytic target if the aim is the bound on arbitrarily late windows. Use $S_f(x)=-\sum_{x/2\le n<x,\;23\nmid n} b_f(n)$ directly. Each discarded power $p^r$, $r\ge2$, has coefficient of absolute value at most $2\log p$. For $x\ge2$ there are at most $\sqrt{x}$ candidate bases for each exponent, and at most $\log x/\log 2$ exponents. Thus

$$
\frac{|S_f(x)-S(x)|}{\sqrt{x}}\le \frac{2(\log x)^2}{\log 2}.
$$

Let $g(u)=e^{-u/2}S(e^u)$, define $g_f$ the same way using $S_f$, and write $M(g;I)=\min(\int_I(g)_+,\int_I(-g)_+)$. Each of the two volumes changes by at most $\int_I|g-g_f|$, since $|v_+-w_+|\le|v-w|$. The same bound holds for their minimum. On $I=[U,(1+\delta)U]$ with $U\ge\log 2$, this gives the unconditional comparison

$$
|M(g;I)-M(g_f;I)|
\le \frac{2((1+\delta)^3-1)}{3\log 2}\,U^3.
$$

The cofinal budget for every positive $\kappa<1/2$ is equivalent for these two functions. In either direction choose good windows for $\kappa/2$. Their fixed width determines the constant multiplying $U^3$, and $e^{\kappa U/2}+C_\delta U^3\le e^{\kappa U}$ for all sufficiently large $U$. The remaining estimate can therefore be studied on sums of $-b_f(n)$ over all integers in a box. These coefficients are determined by the one level-23 series. Establishing the small volume on cofinal windows still requires control of their signed sums. [All-rank area identity](../../validation/prime-cylinder/PrimeHornAllRanks.lean#L94) · [Cofinal field criterion](../../validation/prime-cylinder/FieldResults.lean)

## Four sums approximate every late volume with vanishing absolute error

For $m=1,2,3,6$ let $B_m(x)$ be the sum of $b^{[m]}(v)$ over integers $v\ge2$ with $x/2\le v^m<x$ and $23\nmid v$. Form the raw reading

$$
S_4(x)=-B_1(x)+B_2(x)+B_3(x)-B_6(x).
$$

At a particular $p^r$ the coefficient in $S_4$ is $-\chi(g_p^r)\log p$ times $1-\mathbf1_{2\mid r}-\mathbf1_{3\mid r}+\mathbf1_{6\mid r}$. This keeps every prime exactly. The first possible extra exponent is five. Every surviving exponent is coprime to six, so $\chi(g_p^r)=\chi(g_p)$ and the surviving copy carries the original scalar sign. Counting the candidate bases gives

$$
\frac{|S_4(x)-S(x)|}{\sqrt x}
\le \frac{2}{\log 2}\,x^{-3/10}(\log x)^2\qquad(x\ge2).
$$

Set $g_4(u)=e^{-u/2}S_4(e^u)$ and $\lambda=3/10$. For every $V\ge U\ge\log2$, integrating the last bound all the way to infinity gives

$$
|M(g;[U,V])-M(g_4;[U,V])|
\le \frac{2e^{-\lambda U}}{\log2}
\left(\frac{U^2}{\lambda}+\frac{2U}{\lambda^2}+\frac{2}{\lambda^3}\right).
$$

This tends to zero independently of the right endpoint and of how many green blocks lie inside. The bound controls the error in the four-sum representation. The size of $M(g_4;[U,V])$ itself is the arithmetic question.

For the entire cutoff interval $821\le x\le853$, the four sums give the *exact* score. A surviving extra index would be an integer power $v^r$ between 411 and 852 with $v\ge2$, $r\ge5$, and $\gcd(r,6)=1$. For $v\ge4$ the fifth power already exceeds 852. For $v=3$, the only power in range is $3^6$; for $v=2$ it is $2^9$. Both are removed. The positive and negative volumes on this interval evaluate to approximately $0.003347185254$ and $0.001809581061$. The smaller volume is the full join because each side of 829 separately has smaller volume zero. For comparison, the earlier interval $[59,94]$ does see a surviving copy at $2^5=32$, which leaves the box just after cutoff 64. [Sign and join at 829](../../validation/dottie-score/dedekind-mixed-theta/PrimeHornFlip829.lean#L127) · [Coefficient and volume calculation](../../validation/prime-cylinder/corner_interactions.py)

## Pair contributions to the square integral

For a second-moment calculation, put $I=[\log X,\log Y]$ and $E=\int_Ig(u)^2\,du$. Expanding the square assigns the pair $p,q$ the factor

$$
\log p\log q\;c(g_p)c(g_q)
\left(\frac{1}{\max(X,p,q)}-\frac{1}{\min(Y,2p,2q)}\right)_+ .
$$

This is an ordered double sum over unramified primes. The two-product trace identity above computes its coefficient. With $D=\int_Ig$ and $\ell=\log(Y/X)$, Cauchy–Schwarz gives $4M(M+|D|)\le\ell E-D^2$. This supplies a sufficient upper test from the variation of the centered score. The eta comparison above gives an equivalence for the cofinal budget independently of this stronger second-moment test.

The quaternion formulas and the all-index comparison in this note are written derivations. The script checks all six moves, all 36 ordered pairs, and every primitive coefficient through the requested cutoff. Its event positions and signs are exact. Its printed volumes are numerical evaluations of the cell integrals.

```sh
python validation/prime-cylinder/corner_interactions.py 59 60 829 830 --window 821 853 --check 10000
```

## Unit paint on the moving corners

Divide the original three marks by their common length $\sqrt 2$ to obtain $q,r,s$. In the replay the positive rail axis corresponds to the oriented unit normal $(-i-j+k)/\sqrt 3$, and the initial A corner corresponds to $q$. This fixes a single frame for both orders. All three marks rotate together and $q+r+s=0$ throughout. For real weights and $Q=a_1q+b_1r+c_1s$,

$$
\|Q\|^2=\tfrac12\big((a_1-b_1)^2+(b_1-c_1)^2+(c_1-a_1)^2\big).
$$

The three pairwise inner products stay at $-1/2$ under rotation. Equal weights erase the input before either probe acts. Unequal fixed weights retain direction while the input length stays fixed.

For Hamilton axes and $Q=w+xi+yj+zk$, the half-sum of $iQj$ and $jQi$ is $-yi-xj$. Their half-difference is $z+wk$. Applied to the existing arithmetic quaternion in `CylinderPaintedPrimeWindows`, the latter's $k$ coefficient recovers the scalar score with its original sign. Applying the same probes to an individual corner uses $w=0$. To recover the unnormalized arithmetic scale after normalizing an arithmetic quaternion one must also retain its norm (and handle zero separately).

The replay also compares scaled probes $I=i,J=j/\sqrt 2$ (with $K=k/\sqrt 3$), the previously defined cubic and square roots of $-i$, and a seven-cycle. In the last case $I^3=J^2=IJ^{-1}$ forces $J=I^{-2}$ and $I^7=1$ in any group. The replay uses $I=\exp(2\pi i/7)$ and $J=I^{-2}$. These probes commute with each other, though either can fail to commute with the intervening paint. The historical pair instead has $I^3=J^2=-i$. A bound on the arithmetic endpoint scores on cofinally late windows remains open. [Lean identities](../../verification/cylinder-painting-research/CylinderUnitCornerPaint.lean) · [Arithmetic window at 829](../../verification/cylinder-painting-research/CylinderPaintedPrimeWindows.lean)

## What survives on the late windows

The arithmetic shell uses $x/2<p\le x$, restricted to $p\equiv1\pmod {12}$. Let $S$ be its signed log score, and let $D$ sum $8\log p$ with the archived cubic orientation sign over its turns. With $Q=S+D(i+j-k)$, record $M=\|Q\|$ and $O=\|(IQJ-JQI)/2\|$. For the axial probes $I=e^{i\alpha},J=e^{i\beta}$ put $g=|\sin(\alpha-\beta)|$. The two probes have gains $|\sin(6\pi/7)|$ and $\sin(\pi/12)$. In this fixed frame both recover the same quantity $O/g=\sqrt2|D|$. Consequently

$$
\left(\frac{S}{\sqrt{x}}\right)^2=\frac{M^2-3(O/g)^2/2}{x}.
$$

For a rigidly transported input, $O/g$ measures the length of the imaginary component perpendicular to the probe axis. Each route gives $|S|/\sqrt x\le\sqrt{M^2-(O/g)^2}/\sqrt x$. Take the smaller upper bound at a common cutoff. At $33{,}561{,}161$ the magnitude alone gives about $7.3870$, the ascending route gives $3.66484$, and the measured absolute score is $3.66470$. These geometry readings use floating-point rotations. The fixed-frame score and signed-direction sums have outward integer bounds.

We scanned the 32-event block endpoints of $[t^4,t^5]$ for $t=36,40,48$, the five trajectory excerpts (left, focus, right), and the final fixed-prime witness. The arithmetic scan recomputed the shell in ascending and descending prime order at 102,102 distinct cutoffs. The transported comparison uses the actual independently seeded blended routes at the 15 excerpt positions. At $119{,}477{,}234$, $S/\sqrt x$ reaches about $12.39549$ while the two raw odd norms are only $12.42947$ and $7.41439$. At $254{,}803{,}669$ a fixed prime changes $S$ by $-16\log p$ and leaves both fixed-frame odd readings exactly unchanged. The identity would give an a priori cofinal estimate from an independent upper bound on the normalized residual energy. Computing $M$ from the same shell already uses $S$. [Endpoint measurements](../../verification/formal-target-integration/evidence/liu-step5-20261210/late-cycle-paint.json) · [Both moving trails](../../verification/formal-target-integration/evidence/liu-step5-20261210/late-paint-trails.json)
## Dual paint across consecutive green markers

The [Dottie fixed-pair calculation](../../verification/liu-cylinder/Spire.md#where-the-square-zero-paint-acts) uses the same central tag before projection. One shared direction applied to both ordered slots recovers the two signed transverse components. The ordinary log lengths are unchanged.

Use a central square-zero tag $w$ in the dual quaternion extension, so a reading has the form $Q+wR$. The existing rotors still act on $Q$. A nonzero Hamilton quaternion cannot itself square to zero. In the arithmetic phase plane add a constant raw tag to the second coordinate. At a prime entry $p$ write $m_p=c_p\log p$ for its signed restricted contribution and $n_p$ for its oriented increment. Across the straight jump, take the normalized endpoints $(S,D+w)/\sqrt p$ and $(S+m_p,D+n_p+w)/\sqrt p$. The coefficient of $w$ in their oriented Green edge is $-m_p/(2p)$, independent of the incoming $S,D$. This is an open-edge measurement. The computation below uses entries of primes in the active shell and excludes the polygon closing chord and the separate expiration events. [Lean edge identity and finite summation](../../verification/cylinder-painting-research/CylinderDualPlanimeter.lean)

At cutoff $x$ define $a=x/2$ and $B(t)=\sum_{t<p\le x}m_p/p$. The exact finite identity

$$
S(x)=a B(a)+\int_a^x B(t)\,dt
$$

follows by counting each term over its length $p-a$. In particular $|S(x)|/\sqrt{x}\le\sqrt{x}\sup_{a\le t\le x}|B(t)|$. The numerical test builds $B$ solely from cycle classes, logs and prime positions. Minimum and maximum suffix sums on 1, 8 or 64 equal panels enclose the integral. All signed bounds use outward integer rounding. The direct shell score enters only the final cross-check. The enclosure uses all marks through $x$. A uniform estimate for unseen future marks remains a separate requirement.

The 64-panel enclosure certified the sign at all 16 nested endpoints in four bands, compared with nine signs using one panel. From the first to the 65th green marker in each band the four sequences cover 1,520 prime arrivals and 256 green-to-green gaps. All four visited every permutation of the three labels. In 77 gaps the ascending slot assignment agreed at both ends. Every green endpoint had zero longitudinal lead of each corner relative to the triangle center. At the last band, C accumulated about 27.32 display units of retrograde travel in ascending order and 25.70 in descending order. Retrograde travel is midpoint quadrature of the negative part of velocity; the file records the grid refinement changes. [Full consecutive sequences and enclosure receipts](../../verification/formal-target-integration/evidence/liu-step5-20261210/dual-green-windows.json)

### Forecasts using only the prefix

After a 16-gap warmup per band, an expanding historical analogue predicted the next green-to-green raw score change from the longest matching suffix of at most six observed prime moves. The 192 retrospective forecasts had mean absolute error 182.95, compared with 135.39 for the expanding mean and 126.25 for a zero-change forecast. All methods made their estimate before revealing the next green position or its score. [Forecast protocol and predictions](../../verification/formal-target-integration/evidence/liu-step5-20261210/green-cycle-forecast.json)

A separate 1,024-window test fixes the forward horizon at 64 cutoff units. Every prime already in the shell has a known exit at twice its position. Applying the scheduled exits reduced the raw change error from 101.16 to 75.95. Previous slope and curvature gave 172.79 and 313.48. The remaining error is exactly the signed weight of future arrivals. All 1,024 final scores retained their starting sign. [Fixed-horizon receipt](../../verification/formal-target-integration/evidence/liu-step5-20261210/green-exit-forecast.json)

The November Hurwitz holdout fixed its seeds, cutoff and tolerance before continuation. Its quadratic extrapolation predicted the landing later identified with the eleventh Riemann zero to about 0.000307. A separate Dottie harmonic missed both inherited test intervals. For the restricted prime box, the relevant analytic transform involves the logarithmic derivative of the relative Dedekind zeta quotient and a higher-prime-power correction. Transferring a zero forecast would require a prediction for that spectrum with an error bound in this shell. [Hurwitz holdout](../../archive/2026-11-19-dottie-plane-atlas-v001/holdout/README.md) · [Dottie harmonic comparison](../../archive/2026-11-17-quartet-angle-v001/README.md) · [Relative transform](../../validation/dottie-score/dedekind-mixed-theta/DedekindRelativePrimeArea.lean)

In the previously identified crossing neighborhood from 1,000,000 to 1,065,536, all 32,768 steps ending at even cutoffs had their full change determined by the prefix. A prime cannot enter at an even cutoff in this range. Three of the four observed sign changes occurred at such steps. At cutoff 1,041,218 the known departure of 520,609 changes the raw score from about −64.65332 to +145.95075. This checks a causal one-step rule exhaustively within a selected neighborhood. A signed-box crossing is a discrete change of sign and can jump over zero.
