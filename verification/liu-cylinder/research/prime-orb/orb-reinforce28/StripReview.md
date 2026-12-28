# Extension strips with a moving left cutoff

**Written derivations, 2026-12-28.** The source lemmas and their evidence are listed below. None of the improvements on this page has been built or checked by Lean. I use the hypotheses of [Windows.extend_strong](../orb-arithmetic27/RateStrip.lean#L83) and keep the actual sensors, original signal family, field, scales and Frobenius elements. No Sharp estimate enters the argument.

Put $E=C\sqrt{\log s.m}$, $X=B.\mathrm{logLength}/d$, $G=X-E$. All logs are natural. The extension fee in the source is $n e^{-\tau}/2$, with the division **outside** the exponential.

| Route | Sufficient $G$ at the start | What changes |
|---|---|---|
| Recorded RateStrip | $\tau+4d+13$ | Baseline |
| Finite dyadic shifts | $\tau+3+\log(64d)$ | Same strips, same selector, same per-step fee target |
| Finite finer shifts | $\tau+2+\log(16d)$ | Also spend $1/64$ of density slack and sum a faster geometric series |
| Adjustable physical width | $\tau+2+\log d+o(1)$ as $d\to\infty$ | Explicit finite formula below, physical width $4h$ |

Multiply $E+G$ by $d$ for the required log length. For $d=1$ the old additive term 17 becomes $3+\log64\approx7.159$ or $2+\log16\approx4.773$. For $d=100$ the three values are 413, 11.764 and 9.378.

The conclusion is the original one for every real target. There exist a finite family $W$, band $D$ and natural $J$ with `Preserves S W`, `Backs W z D J`, $\mathrm{target}<D.\mathrm{logLength}/d$ and $W.\mathrm{bar}\le T.\mathrm{bar}+n e^{-\tau}/2$ at the same view and price. In particular $d,n>0$, $\tau\ge0$, `Thermal`, the product formula, `Sensors.Law`, finite nonempty signal domain, `Base` for $g$, `Density` for the identity, nonnegative height, width bounds, `Eligible`, preservation, initial `Backs` at index 0 and the strict location below $1/s.b$ remain in force. No uniform rate of density or bound on the successive charges is assumed.

## 1. One physical batch, many price comparisons

At stage $j$ keep the source [strip and batch](../orb-arithmetic27/OrbStrip.lean#L94). Write $s_j=(1+e^{-j})/8$, $a=e^{-4d-j}b/32$, with $0<a<b$. The common profile and exact maximum are

$$
w(y)=\min(s_j y-a,-s_j y+b),\qquad P=(b-a)/2.
$$

For the fixed old family and fixed new batch let $F(t)$ be the bar after lowering only that batch by $t$. Let the old family have charge $U\ge0$. Assume the original gain on $[a,9b]$ at height plus $r$, $r\ge1$. For $0\le t\le v\le P$, choose **any** left cutoff $D_t\ge a$ satisfying $s_jD_t<a+t$. Then

$$
F(t)-F(v)\le(v-t)\left(U+4n e^{-(r-1)}/D_t\right). \tag{1}
$$

Here is how to obtain (1) from the actual types.

1. On the lowered profile $f(D_t)-t<0$, and $2s_jD_t<2(a+t)\le a+b$, so $f(D_t)<g(D_t)$. Also $D_t<(a+P)/s_j\le8b<9b$ and $g(9b)-t<0$. The original $b$ is still a strict peak bound. These are precisely the [Window fields](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/Window.lean#L16). **Do not** set the strict window peak to the attained value $P$ at $t=0$.
2. Apply [Level.gains_at](../orb-arithmetic27/OrbActive.lean#L38), then restrict [Gains](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/Statement.lean#L34) to $[D_t,9b]$. Keep the witnesses $\rho,\delta$, places, levels and tags. For the tag predicate use `Bose.VTag.mono` and interval inclusion a second time on the nearby point. Restriction changes neither signal nor old family.
3. Apply [Level.lower_price](../orb-arithmetic27/OrbLowerPrice.lean#L138) to the batch already lowered by $t$, with vertical shift $v-t$, upper window $9b$ and peak bound $b$. Width is unchanged. Compare the double lowering with $F(v)$ by `bar_append_mono` and `Tent.W_lower` exactly as in [Level.shifted](../orb-arithmetic27/OrbActive.lean#L73). Sum over `Fin n`. At $P$ the batch is everywhere nonpositive, hence $F(P)\le T.\mathrm{bar}$ by `bar_append_le`.

The family being installed is still the original unlowered batch. These comparisons do not append extra bands, consume additional signals or require charges for the intermediate lowerings. This is the useful difference from using [variable_peak](../orb-arithmetic27/OrbVariablePeak.lean#L62) with a fixed left endpoint throughout.

## 2. Short finite proof with unchanged geometry and selector

Take $r_j=1+\tau+\log(64d)+4j$. Each appended strip increases $X$ by exactly 4, so the required invariant is $X_j\ge E+r_j+2$. Choose $U$ from `exists_charged` first. Set

$$
w_*=(r_j-8d-20-4j)/2,\qquad U_*=4U e^{\tau-w_*}.
$$

Use [select_strip](../orb-arithmetic27/OrbStripCost.lean#L73) with its own parameter $\tau'=w_*$, $N=n$ and input $U_*$. Its statement allows negative $w_*$. It supplies the original gain by [back_gain](../orb-arithmetic27/OrbBack.lean#L82), and $bU\le n e^{-\tau-j}/32$. The actual charge passed to (1) is $U$. Thus $PU\le n e^{-\tau-j}/64$. This uses no division by $U$ and also covers $U=0$.

For $K=8d+2j+5$ take $t_k=\min(P,(2^k-1)a)$ from $k=0$ through $K$. Indeed $(P+a)/a=16e^{4d+j}+1/2\le2^K$ by $e<4$. Each step satisfies $t_{k+1}-t_k\le a+t_k$. Use $D_t=7(a+t)/2$ in (1), valid since $s_j\le1/4$. Telescoping gives

$$
F(0)-T.\mathrm{bar}\le PU+\tfrac87 K n e^{-(r_j-1)}
\le \left(\tfrac1{64}+\tfrac{13}{56}\right)n e^{-\tau-j}
=\tfrac{111}{448} n e^{-\tau-j}<\tfrac14 n e^{-\tau-j}.
$$

The only growth estimate used is $K\le13d+2j\le13d e^{3j}$. Reuse `append_below`, `Backs.extend`, the strict location argument and the fee induction in [RateStrip](../orb-arithmetic27/RateStrip.lean#L83). For the target take any natural $J$ with $X+4J>\mathrm{target}$. The proof uses finite shifts only.

## 3. Tighter fully finite number

[Base](../../L37/revision-work/verification/cylinder-channels/comparison/axis/source/AxisGrowth.lean#L107) loses one after multiplying by $s.m$. [Density](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Schedule.lean#L38) permits any strictly positive loss $\epsilon$. In the selector replace $B.\mathrm{logLength}/d-1$ by $B.\mathrm{logLength}/d-\epsilon$ and the length allowance 2 by $1+\epsilon$. All other neighborhood and cutoff choices still work. The limit $\epsilon=0$ is not a valid density invocation.

Use $\epsilon=1/64$, $r_j=1+\tau+\log(16d)+4j-\epsilon$ and $U_*=8Ue^{\tau+2j-w_*}$ with the same formula for $w_*$. Then $r_j\ge1$ and $PU\le n e^{-\tau-3j}/128$. Set
$$
K=64(4d+j+3),\quad t_k=\min(P,a(e^{k/64}-1)),\quad D_t=\tfrac{63}{16}(a+t).
$$

Since $e^3>16.5$, $t_K=P$. Since $e^{1/64}\le64/63$ by $1-1/64\le e^{-1/64}$, every increment is at most $(a+t_k)/63$. Therefore (1) charges at most
$$
n e^{-\tau-3j}
\left[\tfrac1{128}+\tfrac7{16}\left(\tfrac{64}{63}\right)^3\right]
<\tfrac{15}{32} n e^{-\tau-3j}.
$$
Here $4d+j+3\le7d e^j$. The bracket is $2132873/4572288$, leaving $10387/4572288$ of slack. Since $e^{-3}\le1/16$, induction with accumulated fee $n e^{-\tau}(1-e^{-3J})/2$ suffices. The elementary exponential bounds are available in [Mathlib](../../L37/stable/.lake/packages/mathlib/Mathlib/Analysis/Complex/ExponentialBounds.lean#L37).

## 4. Explicit envelope and physical width

The same finite argument yields the tighter coefficient
$$
F(0)-T.\mathrm{bar}\le PU+4n e^{-(r-1)}s_j\log((a+P)/a). \tag{2}
$$
For an elementary proof take equally spaced vertical levels with mesh at most $\delta a$ and $D_t=(a+t)/(s_j(1+\delta))$ for $0<\delta\le1$. Each quotient $(v-t)/D_t$ is at most $s_j(1+\delta)^2\log((a+v)/(a+t))$ by $\log(1+u)\ge u/(1+u)$. Telescope and send $\delta$ to zero for the **same** fixed batch. No continuity of the price or common choice of future witnesses is needed.

Take any integer $h>0$ and replace the physical width $4d$ by $L=4h$. [Backs.extend](../orb-arithmetic27/OrbBack.lean#L59) already accepts this separate index. Use $a=e^{-L-j}b/32$ and normalize log length throughout by the true $d$. The selector needs the cut at $h$ instead of $d$, available by the same neighborhood proof since it supplies every positive point below a common cutoff. Put
$$
q_*=e^{-L/d},\quad A=L+\log(16+e^{-L}/2),\quad
M(d,L)=\tfrac12\sum_{v\in\{q_*,q_*/e\}}\left(\frac A{1-v}+\frac{v}{(1-v)^2}\right).
$$

A sufficient finite condition is $G\ge\tau+2+\log(2M(d,L))$. Indeed $r_j=G+jL/d-1-\epsilon$ and $\log((a+P)/a)\le A+j$. In (2) the new-sensor coefficients sum to at most $n e^{2+\epsilon-G}M(d,L)$. Choose a finite $J$ with $X+JL/d>\mathrm{target}$ first. The partial sum through $J-1$ is strictly smaller than the infinite expression. This gives room even at equality to choose $\epsilon>0$ with $r_0\ge1$, then allocate a positive old-charge budget per step and choose each $b$ after its own $U$. $J=0$ needs no purchase. One cannot set every $bU$ to zero or pass to an infinite installed family.

For $h=\lceil d^{2/3}/4\rceil$ one gets $2M=d+O(d^{2/3})$, since $(1-q_*)^{-1}=d/L+O(1)$ and $(1-q_*/e)^{-1}=O(1)$. This gives $\tau+2+\log d+O(d^{-1/3})$. At $d=100$, the finite example $h=6$ gives an additive term about 7.198.

There is a useful limit on this **particular accounting method**. For a single common tent backing $[\ell,u]$ at slope $\beta\ge1/8$, any admissible left cutoff of the profile lowered by $t\le\beta u$ satisfies $D_t<\max(\ell,t/\beta)$. Otherwise the strictly negative increasing branch there would contradict backing. Exhaustion requires $P\ge\beta u$. The left-endpoint sum of $(v-t)/D_t$ is consequently at least $\beta(1+\log(u/\ell))$ by integrating the decreasing lower bound. When using only $r_j\le G-1+\sum_{i<j}L_i/d$ from the two given estimates, the accumulated **right sides** of (1) cost at least
$$
\tfrac n2 e^{2-G}\sum_j L_j e^{-\sum_{i<j}L_i/d}
\ \ge\ \tfrac{nd}2 e^{2-G}(1-e^{-\sum_j L_j/d}).
$$
Thus the leading $\tau+2+\log d$ is approached within this one-tent lowering calculation for arbitrarily long targets. This is a limitation of the upper-bound calculation only. It gives no lower bound for the actual bar.

## 5. Direct comparison with the variable tilt and the coefficient 64

In the notation of [OrbStripLaw](OrbStripLaw.lean), let $q_*=e^{-x}$, $L=2dx$ and $r_j=R+2jx$. The symmetric [Shape](StripShape.lean) has $a=e^{-L}q_*^j(1-q_*)b/16$. Even a single call to `variable_peak` can use $p=b/2$ and $D=3a$ by the same window and gain restriction. The total new-sensor coefficient 64 on $e^{1-R}e^L/(1-q_*)^2$ drops to $32/3$. Taking $D$ just below $a/s_j$ gives the limiting coefficient $4(1+1/(1+q_*))$ by summing the two geometric series. Here $s_j=(1+q_*^j)/8$. Equality in the left cutoff would violate strict negativity. Old charges still need positive room.

A different one-call design exploits the crossing point. With current backing slope $s$, next slope $t<s$, strip ratio $\rho=e^{-L}<t/s$, and reciprocal drop $\Delta=1/t-1/s$, one can approach $p/D=(e^L-1)/\Delta$. Expand the strip to $[\ell,u]=[\rho b/\lambda,\lambda b]$ for $\lambda>1$ close to 1. Choose $tu<P<su$ and $P/s<c<u$. Use the ascending line through $(\ell,t\ell),(c,P)$ and descending line through $(c,P),(u,tu)$. Their minimum backs $ty$ on the expanded interval. The ascending intercept is negative, its zero is $D_0=\ell(P-tc)/(P-t\ell)$, and the slopes have the required strict signs. Choose $0<D<D_0$, a right endpoint strictly beyond the descending zero and $p>P$. On the rising part $sy-W(y)$ is affine with positive endpoint values at $D,c$, and on the falling part it increases. Its positive minimum gives uniform tag slack on the window. The selector must cover that possibly much wider right endpoint, still a fixed multiple of $b$ after fixing the dimensionless shape. Send $\lambda$ to 1, $P/b$ to $t$, $c/b$ to $t/s$ and $D$ to $D_0$ from below. This yields the stated ratio. In particular no zero descending slope is used.

Choose $s_j=1/(8-4q_*^j)$, so $\Delta_j=4(1-q_*)q_*^j$ and $\rho=q_*^{2d}<q_*<s_{j+1}/s_j$. The slopes start at $1/4$ and stay strictly above $1/8$ for every finite stage, permitting conversion to `Backs` at a sufficiently large index. With the same margins the limiting **total** new charge is $n e^{1-R}(e^L-1)/(1-q_*)^2$. Finite truncation again pays for strict choices. This requires new shape and backing lemmas. The moving-cut proof above uses the existing shapes and gives a better leading order.

Finally, replacing the unit surplus in [penalty_bound](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/Variation.lean#L232) by $z\in(0,r]$ would change the new-sensor factor to $4 e^{-r} e^z/z$ in the same argument. Since $e^{z-1}\ge z$, unit surplus is already optimal there for $r\ge1$. The old-charge term can be suppressed separately by scale selection.

## Evidence and scope

I matched the source, object and log hashes in [Rate receipts](../orb-arithmetic27/rate/receipts) for OrbActive, OrbLowerPrice, OrbVariablePeak, OrbStrip, OrbBack, OrbStripCost and RateStrip. See [axioms.tsv](../orb-arithmetic27/rate/axioms.tsv#L534) and [ReplayRate.log](../orb-arithmetic27/ReplayRate.log#L6). The engine identified `live437` revision `6c6c7ba1b2ac4c67177182e89e60d77738c57b0b845447ba709240e37f4c7d35`. The project walk of `OrbArithmetic.Windows.extend_strong` reaches `Level.lower_price`, `select_strip` and `back_gain`. The full walk reached 66,231 names, zero missing, no truncation, standard three axioms, and excluded `OrbArithmetic.Sharp.chebotarev`, `OrbArithmetic.Windows.signed_core` and `sorryAx`. These are checks on the recorded inputs. The new inequalities still require Lean integration. [RateSupply](../orb-arithmetic27/RateSupply.lean#L19) currently hardcodes the old length, so no subsequent threshold is changed by this review.

## 6. What can actually be minimized

**Second review, written mathematics only.** Let $\beta$ be the lower slope required for the entire final band. Use $\beta=1/8$ for [Backs](../orb-arithmetic27/OrbBack.lean#L30). With the different interface [Width.Stored and at_site](../orb-arithmetic27/WidthTerminal.lean#L27), the construction also works with $\beta=1/100$ and [Width.tilt](../orb-arithmetic27/WidthRamp.lean#L21). This changes the output certificate. A broad terminal tent itself has maximum ratio $(b-a)/(100(a+b))$ when $0<a<b$, approaching $1/100$ for large $b/a$.

At the start put $A=s.m\,(s.core.\mathrm{logLength}/d)+B.\mathrm{logLength}/d-h$ in [Rungs.available](StripDensity.lean#L40). The two density statements give the gain at every strict level below $A$ at sufficiently small scale. With the original `Base` estimate alone on the first weight, use the guaranteed $A=G-1$ of §3. Do not deduct this one twice. At a later step the credit for already installed extension bands of usable log length $Y_j$ is $Y_j/d$. Use a single prior band and a single certified gain per purchased tent, as in [Rungs.step](StripExtend.lean#L31), with arbitrary horizontal cutoffs as the same tent is lowered.

For one lane put $I_j=\int_0^{P_j} dz/f_j^{-1}(z)$ where $P_j>0$ is the attained peak and $f_j$ the ascending branch. This is the infimum of the moving left sums when the gain covers the requisite windows. More restrictive cutoffs only increase the sum. Normalize the full quoted new-sensor price by writing
$$
\mathcal F=\sum_j e^{-Y_j/d}I_j/\beta,\qquad
\mathrm{price}=4n\beta e^{1-A}\mathcal F .
$$
The normalization displays the price for the common schedule used on all $n$ lanes. This is a limit of **right sides** of (1), including the limit of positive density slack. It gives no converse about the actual bar, gains from additional prime information, or schemes that recertify a different band separately at every vertical level. The old-charge allowance can approach zero for each finite extension, as in §4.

For a given class of schedules write $\mathcal F^*_d=\sup_{T>0}\inf \mathcal F$, the infimum taken over finite schedules adding log length at least $T$. Thus a limiting margin to pay $ne^{-\tau}/2$ in this calculation is
$$
A_{\rm crit}=1+\tau+\log(8\beta\mathcal F^*_d).
$$
Also require $r\ge1$ and positive slack for the actual suppliers. A strict margin above both thresholds suffices. Equality from an explicit infinite upper series can be used when each finite prefix leaves a strictly positive tail. No infinite sensor family is required.

There are two distinct ways to keep track of old slopes. Write $m=\log d$ here only. As $d\to\infty$ I get the following bounds.

| Use of each old physical interval | Full normalized cost |
|---|---|
| One promised slope on its whole length, allowing arbitrary widths and skips | $d+\sqrt{2dm}+\sqrt{d/(2m)}+o(\sqrt{d/m})$ |
| May use stronger slopes on smaller portions when the installed profiles actually supply them | $d+\sqrt{d(m+\log m+O(1))}$ |

In particular the leading coefficient $d$ is sharp for both. The second row changes the next term. Using only the one stored slope for each strip would miss that possibility.

### A reusable finite inequality

Let one tent guarantee $W(y)\ge t y$ on a set of log length $L>0$, with endpoints $\ell,u$ of its span. Its ratio is bounded above by $s>t$ and put $g=1-t/s$. Then
$$
 I/t\ \ge\ L+H+\int_{\rm assigned}\left(\frac{W(y)}{t y}-1\right)\,d\log y,\qquad
 H=\max\{1,\log((1-e^{-L})/g)\}. \tag{3}
$$
It suffices that $W\le sy$ wherever positive. The finite maxima in [Tent](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Sensor/Tent.lean#L62) give a convex strictly increasing $f$, a strictly decreasing $g_{\rm fall}$, and a unique crossing $c$ with $P=f(c)=g_{\rm fall}(c)$. The ratio $W(y)/y$ rises to $P/c$ and then decreases while positive. Thus the whole span is backed. Layer integration gives
$$
I=P/c+\int_0^c f(y)_+\,dy/y^2
\ \ge\ t+\int_0^\ell f(y)_+\,dy/y^2+
     \int_{\ell}^{u} W(y)\,dy/y^2
$$
when $c\ge\ell$. Indeed if $u\ge c$ the remaining tail allowance is at least $P/u\ge t$, and if $u<c$ use $P/c\ge t$. For $c\le\ell$, the same estimate without the integral below $\ell$ follows from $W\le P$ and $P/u\ge t$. Then $c\ge tu/s$ implies $g\ge1-\ell/u$, so $H=1$.

If $c>\ell$, the head attaining $f(\ell)$ has slope at most $B=(sc-t\ell)/(c-\ell)$. Hence $f(y)\ge t\ell-B(\ell-y)$ for $0<y<\ell$. Its positive part contributes at least $B\log(B/(B-t))-t$ to the integral. Now $B/(B-t)=(1-(t/s)\ell/c)/g\ge(1-\ell/u)/g$ since $c\ge tu/s$. This proves (3), including for a disconnected assigned set. Finite strict left sums dominate $I$ by monotonicity. For disjoint strips add (3) tent by tent. Overlap cannot be counted twice in the available length.

Even discarding all slope information beyond $\beta$, let $S_j=\sum_{i<j} L_i$ and allow $Y_j\le S_j$. Taking $v>0$ defined uniquely by $e^v=1+v+1/d$ gives
$$
 \mathcal F\ \ge\ d e^v(1-e^{-S_{\rm end}/d}),\qquad
 d e^v=d+\sqrt{2d}+2/3+O(d^{-1/2}).
$$
This follows by minimizing $(1+L)/(1-e^{-L/d})$ over $L>0$ and telescoping. It applies to every ordering for which the stated length constraint holds.

### A floor even if the boost band is chosen anew at every vertical level

There is a more robust leading bound that permits auxiliary low-slope strips and charges for **all** their useful portions. At slope $v>0$ let $L_i(v)$ be the full log length of $\{y>0:W_i(y)\ge vy\}$ and put $Y_{<j}(v)=\sum_{i<j} L_i(v)$ in installation order. This generously allows overlap. There is no restriction to the final nominal intervals. Assume the gain quoted from the two densities at a level $z$ is at most $A+Y_{<j}(R_j(z))/d$, where
$$
 R_j(z)=\max_{y>0}\frac{W_j(y)-z}{y}=\frac{P_j-z}{c_j},\qquad 0\le z<P_j.
$$
This is the price calculation using the available old linear backing. At the crossing $c_j$ the old tents must supply at least this ratio under the rescaled identity tag argument. The formula for the maximum follows from the negative head intercepts and decreasing right branch. The charge estimate is a limit on using those density allowances, even if the selected old band varies between levels. It is no upper bound on actual prime weights.

For each $t\ge0$ there is a tail inequality, suppressing $j$ in the notation,
$$
 \int_{\{z:R(z)\ge t\}}\frac{dz}{f^{-1}(z)}
 \ \ge\ \int_0^\infty (W(y)-ty)_+\frac{dy}{y^2}
 \ =\ \int_t^\infty L(v)\,dv .
$$
Indeed $W(y)-ty>z\ge0$ implies both $R(z)>t$ and $y>f^{-1}(z)$. Integrate $dy/y^2$ on the latter half-line and then integrate in $z$. The equality follows by integrating first in $v$ with measure $d\log y$. Multiply the tail comparison by increasing step weights, then approximate any nonnegative bounded nondecreasing weight. In particular $a_j(v)=\exp(-Y_{<j}(v)/d)$ is nondecreasing. Therefore the normalized moving price, allowing those changing credits, satisfies
$$
 \mathcal F_{\rm adaptive}
 \ \ge\ \frac1\beta\sum_j\int_0^{P_j} a_j(R_j(z))\frac{dz}{f_j^{-1}(z)}
 \ \ge\ \frac1\beta\int_0^\infty\sum_j a_j(v)L_j(v)\,dv
 \ \ge\ \frac d\beta\int_0^\infty (1-e^{-\sum_j L_j(v)/d})\,dv .
$$
The last bound telescopes at each slope. It also holds for finite steps since both $a_j(R_j(z))$ and $1/f_j^{-1}(z)$ decrease in $z$. If the final new log length $T$ is backed at slope $\beta$, the integral over $0<v<\beta$ alone yields **$d(1-e^{-T/d})$**. Together with §7 this proves $\mathcal F^*_{\rm adaptive}/d\to1$ for arbitrarily large targets and $d\to\infty$. This proof needs neither ordered slopes nor a common physical width nor an assumption that every intermediate strip reaches $\beta$. The subleading terms below concern the fixed gain per tent model.

### Common estimates for both sharper bounds

For a lower bound sort in decreasing order of the slopes specified below, allowing all eligible earlier pieces even if some were physically installed later. Index from zero. Set
$$
w_j=e^{-S_j/d},\quad z_j=1-w_j,\quad p_j=1-e^{-L_j/d},\quad
D_j=L_j-dp_j\ge d p_j^2/2,\quad Q_j=S_j-Y_j\ge0.
$$
Here $Y_j$ can be enlarged to the amount available in this relaxation. Since $e^{Q_j/d}\ge1+Q_j/d$, (3) implies
$$
 \Delta:=\mathcal F-d z_{\rm end}
 \ \ge\ \sum_j w_j(D_j+H_j+L_j Q_j/d)+C. \tag{4}
$$
$C$ is the aggregate weighted excess from slopes, specified in each proof. Choose $S_{\rm end}\ge d\log d$ so $d(1-z_{\rm end})\le1$. It suffices to treat $\Delta=O(\sqrt{dm})$ by the explicit upper bounds below.

Use only the indices with $m^{-2}\le z_j\le1-m^{-2}$, $L_j\ge\sqrt d/m^2$, $Q_j\le d/m^4$. Their total mass $\sum w_j p_j$ is $1-o(1/m)$. Indeed $w_jp_j=z_{j+1}-z_j$ has maximum $O((m/d)^{1/4})$ by $D_j$, the omitted small widths cost at most $\Delta/(\sqrt d\,m^2)$ in mass by $H_j\ge1$, and the large deficits at most $m^4\Delta/d$. The two end intervals and the maximal mesh make up the rest.

## 7. Whole intervals with one promised slope each

Let $t_j\ge\beta$ be the output slope promised over the interval and $s_j>t_j$ the input cap. A previous interval can supply length only if $t_i\ge s_j$. Sort by nonincreasing $t_j$. All usable intervals form part of a prefix of length $k_j\le j$, so allow $Y_j=S_{k_j}$. Set
$$
A_j=t_j/\beta-1,\quad \mu_i=A_{i-1}-A_i\quad(i\ge1),\qquad
C=\sum_j w_j L_j A_j\ge\sum_{i\ge1} d z_i\mu_i.
$$
The last inequality follows by summing the earlier lengths with $L_j\ge d p_j$. Use (3) with $t=t_j$ to obtain (4). For retained indices $k_j>0$, and $g_j=1-t_j/s_j\le\sum_{i=k_j}^j\mu_i$.

The following weighted estimate prevents a succession of skipped intervals from using the same slope drop many times for free. Split retained indices into two classes. For $L_j\ge\sqrt d\,m^{1/4}$ use $b=\sqrt d\,m^{1/4}$ and $\pi=1-1/m$. For the remaining indices use $b=\sqrt d/m^2$ and $\pi=1/m$. Put
$$
\alpha_j=\pi(1-e^{-b^2/d})e^{-b Q_j/d},\qquad
h_j=d z_{k_j}\alpha_j/w_j.
$$
For fixed $i$, within one class, the indices satisfying $k_j\le i\le j$ have $Q_j\ge b$ times the number of earlier such indices. Hence their $\alpha_j$ sum to at most $\pi$. Since $z_{k_j}\le z_i$ this proves $\sum_{\rm retained} w_j h_j g_j\le C$.

Insert $-\log g_j\ge1+\log h_j-h_jg_j$ in (3) and (4). The term $L_j Q_j/d$ covers $bQ_j/d$. Uniformly $z_{k_j}/z_j=1+O(m^{-2})$ and $e^{-L_j}=o(1)$ on retained indices. Each retained contribution after using $C$ is at least
$$
 w_j[D_j+m+1+\log(z_j/(1-z_j))+\log(\pi(1-e^{-b^2/d}))+o(1)] .
$$
In the larger class the last logarithm is $o(1)$. Apply the arithmetic-geometric mean inequality to $d p_j^2/2$ and the rest of the bracket. In the smaller class the logarithmic loss is $O(\log m)$ but $p_j\sqrt{dm}=O(m^{3/4})$. Thus both classes give at least
$$
 w_jp_j\sqrt{2d(m+1+\log(z_j/(1-z_j))+o(1))}.
$$
The mass-weighted integral of $\log(z/(1-z))$ tends to zero. The endpoint singularities are integrable, the derivative on the retained range is $O(m^2)$, and omitted interior mass times $O(\log m)$ tends to zero. Uniform Taylor expansion under the square root therefore proves the lower bound in the first row of §6.

**Matching finite construction.** Put $L=\sqrt{2dm}$, $q=e^{-L/d}$, $w_j=q^j$ and define
$$
\gamma_j=\frac{w_{j+1}}{d(1-w_{j+1})},\quad B_j=\sum_{k\ge j}\gamma_k,\quad
s_j=\beta(1+B_j),\qquad t_j=s_{j+1}.
$$
By integral comparison $B_0=O(m/L)$, so for sufficiently large $d$ we can weaken `Backs 0` to $s_0\le1/4$. In any finite prefix the final slope is strictly above $\beta$, allowing conversion to the appropriate index as in [lower_to_backs](StripShape.lean#L99).

Use $\ell=e^{-L}b$, $\lambda=1+1/L$, $a=(s_j-t_j)\ell/\lambda$ and $B'=(s_j+t_j)\lambda b$. The tent $\min(s_j y-a,B'-s_j y)$ backs $t_j y$ on $[\ell/\lambda,\lambda b]$, has the required upper slack $a$, and vanishes to the right before $4b$ for large $d$. Select $b$ after the charge as in [choose](StripDensity.lean#L52), with this positive left cutoff in place of its old formula. The same neighborhood supplies every sufficiently small positive point. Use the minimum of the old log radius and $\log\lambda$. Equation (2) yields
$$
 I_j/\beta\le(1+B_j)\,[L+\log(1/\gamma_j)+\log(1+B_j)+2\log\lambda].
$$
Indeed $P+a=(B'+a)/2\le s_j\lambda b$. The infinite sum bounds each finite prefix. With $M=(1-q)^{-1}$ we have $LM=d+L/2+O(m)$ and
$$
 L\sum w_j B_j=\frac{Lq}{d(1-q)^2}=(1+o(1))d/L,\qquad
 \sum w_j\log(1/\gamma_j)=M(m+o(1)).
$$
For the latter identity average $\log(1-w_{j+1})-\log w_{j+1}$ with masses $(1-q)w_j$. The first term is a right-endpoint sum for $\int_0^1\log z\,dz=-1$ with integrable endpoint, the second contributes $(L/d)/(1-q)\to1$. The other errors are $o(M)$ since $B_0 m\to0$. The result is $\mathcal F\le d+L/2+(m+1)d/L+o(d/L)$ as claimed.

## 8. Reusing stronger subintervals of the same installed tents

This version keeps a final band and reconstructs a separate finite boost band for each new tent. [Density](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Schedule.lean#L38) applies to each fixed band. [back_gain](../orb-arithmetic27/OrbBack.lean#L82) uses a neighborhood certificate only for the band selected for that step. Thus the method needs stronger local witness bookkeeping and no new density theorem.

Let $L_*=\sqrt{d(m+\log m)}$ and $M_*=d/L_*$. For a fixed gain band per tent, allowing arbitrary ordered slopes, widths and portions, I obtain
$$
1\ \le\ \liminf_{d\to\infty}\frac{\mathcal F^*_d-d-L_*}{M_*}
\ \le\ \limsup_{d\to\infty}\frac{\mathcal F^*_d-d-L_*}{M_*}
\ \le\ 3-\log 2 . \tag{5}
$$
The constant between these bounds remains undetermined. Both the leading correction and the $\log\log d$ inside it agree.

**Lower bound.** Use the actual maximum ratio $s_j=P_j/c_j$ of each tent. Any uniform linear backing cap for all its positive values is at least this large. Assign each point outside the initial band where some installed tent reaches $\beta$ to a tent with largest $W(y)/y$. Ties may be resolved arbitrarily. Sort by decreasing $s_j$. Length supplying $s_j$ must lie earlier in the sorted list up to sets of length zero, since a positive maximum ratio occurs only at its crossing. This even allows the best owner to have been installed later. Ignore tents with zero assigned length in this relaxation. Write $A_j=s_j/\beta-1$. Use (3) with $t=\beta$ and
$$
 C=\sum_i w_i\int_{E_i}
       (W_i(y)/(\beta y)-1)\,d\log y.
$$
Here $E_i$ denotes the set assigned to tent $i$. Let $M_C(a)$ be the corresponding weighted length with excess ratio at least $a$, so $C=\int_0^\infty M_C(a)\,da$. All but $Q_j$ of the earlier unweighted length can meet threshold $A_j$, giving $M_C(A_j)\ge d z_j-Q_j$. On retained indices this implies $A_j\le 2 C m^2/d$.

For each threshold $a$ take the last retained $j$ with $A_j\ge a$, if any. Then
$$
 M_C(a)\ge \sum_{i\ {\rm retained},\ A_i\ge a} w_i L_i-Q_j-w_jL_j .
$$
Here $w_j L_j\le d w_j p_j+\Delta=o(d/m^4)$. Integrating this inequality for $0<a\le2Cm^2/d$ proves $C\ge\sum_{\rm retained}w_j L_j A_j-o(M_*)$, since $C=O(\sqrt{dm})$. In (4), $g_j=A_j/(1+A_j)\le A_j$, so $H_j+L_j A_j\ge 1+\log L_j-o(1)$ by $\log v\le v-1$. For $u=d p_j$,
$$
 (D_j+1+\log L_j)/p_j\ \ge\ u/2+d(1+\log u)/u .
$$
On the retained range $u\ge\sqrt d/(2m^2)$ this has its minimum at the large root $u^2=2d\log u$, namely $u=L_*+o(M_*)$. The value is $u+d/u$. Multiply by the retained mass $1-o(1/m)$ to obtain the lower bound in (5).

**Upper bound.** Use common width $L=L_*$, $q=e^{-L/d}$, $\lambda=1+1/L$ and $s_i=\beta(1+A_i)$ with $A_i=2q^i/L$. For nominal interval $[\ell_i,b_i]$ with $\ell_i=e^{-L}b_i$, install
$$
 W_i(y)=\min(s_i y-a_i,\ 2s_i\lambda b_i-s_i y),
 \qquad a_i=\beta A_i\ell_i/\lambda .
$$
Its entire nominal interval backs strictly more than $\beta$, even on the neighborhood of log radius $(\log\lambda)/2$. Every finite final union has a common positive excess. When paying for $j>i$, the smaller interval
$$
 [\ell_i/(1-q^{j-i}),\, b_i]
$$
backs $s_j$ with log radius $\log\lambda$. To check this use $s_i-s_j=\beta A_i(1-q^{j-i})$ on the rising side. The falling side exceeds $s_i y$ up to $\lambda b_i$. The interval is nonempty for large $d$ since $-\log(1-q)<L$. Rebuild this finite union by appending the restricted intervals in their original order below the initial band. Select the next scale below **all** old intervals, including the unused portions, and keep the same actual old family. The boost loses
$$
 Q_j=\sum_{k=1}^j -\log(1-q^k)=O(d/L)
$$
uniformly by comparison with the integral of $-\log(1-e^{-x})$. Thus $Y_j=jL-Q_j\ge0$. The margin is chosen strictly below $A+Y_j/d$. From (2)
$$
 I_i/\beta\le(1+A_i)\,[L+\log L-\log2+iL/d+o(1)],
$$
where the error is uniform by the formulas for $a_i,\lambda$. Sum with the weights $q^j e^{Q_j/d}$. The length term is $d+L/2+O(m)$, the excess slope contributes $(1+o(1))d/L$, and the logarithmic terms contribute $(\log L-\log2+1+o(1))d/L$. The linear term in the expansion of $e^{Q_j/d}$ adds
$$
 (L/d)\sum_j q^j Q_j
 =\frac{L/d}{1-q}\sum_{k\ge1}q^k[-\log(1-q^k)]
 =(1+o(1))d/L
$$
since $\int_0^\infty e^{-x}[-\log(1-e^{-x})]\,dx=1$. All products of the small corrections and the quadratic remainder are $o(d/L)$ by the uniform bound on $Q_j/d$. Now $2\log L=m+\log m+o(1)$, proving (5).

The distinction is operational. Keeping just the least slope of an interval loses most of the reusable length for the next, slightly steeper demand. The exact installed profile certifies the shorter interval above. One must actually pass that interval to the weight and place arguments. The old single `Held` assertion alone does not produce it.

## 9. Short routes into the actual local interfaces

### Reuse the existing subdivision theorem

[Width.subdivide](../orb-arithmetic27/WidthSum.lean#L21) needs only a scalar step and a stopping bound. For (2) take its endpoints $a,a+P$, $t(x)=\min(P,\max(0,x-a))$, $v(x)=F(t(x))+Ut(x)$, stop $T.\mathrm{bar}+UP$ and coefficient $4n e^{1-r}(s_j+\epsilon)$. In the step with $x>0,\ c\ge1$ the case $x\ge a+P$ is constant. Otherwise $t(cx)-t(x)\le x(c-1)\le(a+t(x))(c-1)$, including $x<a$. Apply (1) with $D=(a+t(x))/(s_j+\epsilon)$ for small positive $\epsilon$, then send $\epsilon$ down to zero for the fixed batch. The empty family can be discharged directly. This bypasses any new real integration theorem in the Lean upper proof.

For [StripShape](StripShape.lean#L34) itself put $q=e^{-x}$, $L=2dx$ and $A_0=L+\log(8/(1-q)+e^{-L}/2)>1$. The new term in step $j$ is at most
$$
 n e^{1-R}q^{2j}(1+q^j)(A_0+jx)/2
 \le n\,\frac{e^{1-R}A_0}{1-q}\,\mathrm{drop}(x,j).
$$
Use $e^{jx}\ge1+jx$. This substitutes directly into the induction in [StripExtend](StripExtend.lean#L75). The sharper full sum coefficient after removing $ne^{1-R}$ is bounded by
$$
 \frac12\sum_{v\in\{q^2,q^3\}}\left(\frac{A_0}{1-v}+\frac{xv}{(1-v)^2}\right).
$$
The old choice $x=\log(1+1/d)$ would leave order $d\log d$. Choosing $x=d^{-1/2}$ already gives order $d$. Sections 7 and 8 optimize with changed slopes. [OrbStripMin](OrbStripMin.lean#L53) addresses the older fixed-window bill.

### Initial cells and the high-point reserve

[ArcCenter.center_cost](../orb-arithmetic27/ArcCenter.lean#L74) has a fixed physical old charge $n\,\mathrm{budget}(s)$. Its centers cannot be shrunk after the fact. For [blockOf](../orb-arithmetic27/OrbWindow.lean#L35) each [first-stage depth](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Batch.lean#L66) is $1/2$. Write $w=r.\mathrm{outer}\in(0,1/4]$, $C_0=4/w$, $M=e^v$ for a chosen hot point $v$. The [shape](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Tents.lean#L33) is [exactly](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Near.lean#L38)
$$
 W(y)=y/2-C_0|y-M|,\quad P=M/2,\quad f(y)=(C_0+1/2)y-C_0M .
$$
For the original hot points at height $E+r_0$, $r_0\ge1$, and the same other hypotheses, the following bound pays for installation.
$$
 n\left[\frac1{2s.b^{39}}+K\lceil N\rceil e^{1-r_0}\right],\qquad
 K=2+w/4\le33/16 . \tag{6}
$$
Indeed, in `variable_peak` use strict bounds $(1/2+\epsilon)M$, common $(1/2+\epsilon)\mathrm{hi}(s)$, and cutoff $C_0 M/(C_0+1/2+\epsilon)$. It lies in the original [center_gain](../orb-arithmetic27/ArcCenter.lean#L39) window since $C_0(e^w-1)\ge4$. Restrict the gain once, retain the true charge and use $\mathrm{hi}(s)\,\mathrm{budget}(s)=s.b^{-39}$. Let $\epsilon\downarrow0$ for that same installation. The historical reserve makes the second term at most $(33/128)e^{-\tau}$ per lane.

The moving version gives $K=4(C_0+1/2)\log(1+w/8)\le2+w/4$. Its cutoff at level $z\le P$ is $(C_0M+z)/(C_0+1/2+\epsilon)<M$. For unequal centers, take a common mesh containing every peak and keep indices with $P_i>z$ at the left endpoint. The proof of [covered](../orb-arithmetic27/OrbActive.lean#L59) works with $W\le P_i$ for dropping exhausted tents. This needs a non-strict variant of that lemma. The actual active `Window` bounds stay strict. Use `shifted` and `lower_price` on this active subfamily and refine with mesh smaller than $\epsilon\min_i C_0 M_i$. The old charge accrues to $\max P_i$ only once. If there are no indices use `bar_append_le`.

A larger gain comes from matching the cell size to this same shape. [Tiles.select](../orb-arithmetic27/RateCells.lean#L80) accepts every $\delta>0$. Use $\delta=w/17$ instead of $r.\mathrm{inner}/2=w/2000$. We have $\delta<\log(1+w/16)$ by $\log(1+u)\ge u/(1+u)$. On the cell and the additional positive log buffer $\eta=\log(1+w/16)-\delta$, the ratio $|y-M|/y$ is at most $w/16$. Thus $W(y)\ge y/4$ as required for `Backs 0`. The whole cell lies in the original window, so the strict location proof of [CoversCells.below](../orb-arithmetic27/RateBack.lean#L45) still applies. Replace the radius in that cover and its backing proof. The original pointwise prime test, center gain and installation all survive.

For physical log area $W_0>0$ use $N=W_0/\delta$ and reserve $r_0=1+\tau+\log(K(N+1))$ with $K=33/16$. Equation (6) then pays at most $e^{-\tau}$ per lane for the new part. The only gain floor used here is 1. With the fine radius $w=e^{-2\,\mathrm{depth}}$ this replaces 16000 in the bound of [StripBound.bill](StripBound.lean#L31) by **36**, since $K(17W_0+w)\le36(W_0+1)$. This needs a generalization of `center_cost` to the new reserve. It cannot be inferred by feeding weaker hot points to the old theorem.

### An alternative initial tent with a tighter cost per unit length

With the same [Tube](../orb-arithmetic27/ArcTube.lean#L24) one can choose new physical tents inside each fixed hot window. Put $w'=31w/32$, $\delta=15w/16$ and use the straight tent through $(M e^{-w'},0),(M,M/2),(M e^{w'},0)$ with the two affine sides continued. It has strictly negative endpoints on the original window. Its ratio to $y$ is at most $1/2$, so the original tag $3y/4$ leaves uniform slack $Me^{-w}/4$. The place selection in `center_gain` is unchanged. The peak is still $M/2$ and the moving coefficient is $K=2w'/(1-e^{-w'})\le16/7$, by $1-e^{-w'}\ge w'(1-w'/2)$. Its exact $y/4$ backing interval is
$$
 [2M/(1+e^{w'}),\,2M/(1+e^{-w'})]
$$
of log length $w'$. Trim both log ends by $(w'-\delta)/2$, leaving a positive neighborhood buffer.

Choose $k=\lceil W_0/\delta\rceil$ hot points more than $\delta$ apart. The spike set is bounded above by $\log(s.b/s.X)$. Pick $\epsilon>0$ with $(k-1)(\delta+\epsilon)<W_0$. Each time choose a point $v$ within $\epsilon$ of the supremum of the remainder, then remove $[v-\delta,v+\epsilon]$. After fewer than $k$ choices these intervals cannot cover the set by outer measure. Every remaining point is below $v-\delta$. Thus the trimmed translated intervals are strictly disjoint, form a band of length $k\delta\ge W_0$, and lie inside the original hot windows. This is a new selection proof, distinct from the coarser [packing_volume](../orb-arithmetic27/ArcCover.lean#L63). With $K=16/7$ we have $K(16W_0/15+w)\le(5/2)(W_0+1)$. Hence **$5/2$** can replace 16000 with this changed installation and the moving coefficient.

For perspective, if a single positive tent is supported inside the fixed window, has crossing $c$, peak $P$ and backs slope $t$ somewhere, put $k=P/c>t$. Convexity of both branches bounds them by their chords to the endpoints $l=M e^{-w},u=M e^w$. Its backed length is at most
$$
 \log\left[\frac{u}{l}\frac{k-t+t l/c}{k-t+t u/c}\right]
 \le\log(1+(1-t/k)(e^{2w}-1)).
$$
Since $I\ge k$, the ratio of the quoted coefficient $4I$ to this length is at least $16t/(e^{2w}-1)$ by minimizing $k^2/(k-t)$. The same construction with peak $2tM$ for $t=1/4$ and $w',\delta$ tending to $w$ approaches the leading $8t/w$ as $w\downarrow0$. This explains the small-radius efficiency of the changed cell. It does not remove the radius dependence.

### Terminal probes

[Windows.terminal](../orb-arithmetic27/OrbTerminal.lean#L56) assumes `Gain.Law`, while (1) needs `Gain.Thermal`. Here are two separate conclusions. Write $t\ge1$ for the terminal accuracy, $N\ge1$ and $u=\log N+2t$.

* **With the original law and original height** $h+2u$, apply [choose_width](../orb-arithmetic27/OrbPrice.lean#L27) with $99U$ and $x=n$. The actual old charge remains $U$. Restrict [backed_terminal](../orb-arithmetic27/OrbTerminal.lean#L27) to $[99a,200b]$. The [broad tent](../orb-arithmetic27/OrbRead.lean#L26) has rising branch negative at $99a$, and the strict peak bound $b/2$ is valid because $a>0$. The supplied fee is $b(99U+4e^{-u}n/a)\le5e^{-t}n$. The [activation law](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/Statement.lean#L47) therefore gives a bar increment at most $5e^{-t}n/(198u)$. This preserves the actual broad probes and required ratio. The same restriction works for [Width.finish](../orb-arithmetic27/WidthTerminal.lean#L56) using `at_site`.
* **With Thermal**, it suffices to have the smaller height $h+r$, where $r=1+t+\log(1+\log N+t)\le2u$. Use `choose_width` with $250U$, $x=n$ and this eventual height. The returned inequalities imply $bU\le5e^{-t}n/250$ and $b/a\le(5/4)N e^t$. The public conclusion only specifies $Na\le e^{-t}b$, not equality. For $P=(b-a)/2$ we have $\log((a+P)/a)\le\log N+t$ using $Ne^t\ge e$. Apply (2) with rising slope $1/100$, upper cutoff $200b$ and the same probe. This gives $PU+4n e^{1-r}\log((a+P)/a)/100\le ne^{-t}/20$. The selector actually forces $a<b$ by the size inequality.

The second argument applies where `Gain.thermal` is supplied explicitly in [RateInstall](../orb-arithmetic27/RateInstall.lean#L60) and [StripInstall](StripInstall.lean#L70). Use the final height $h$ and $N=\mathrm{nodes}(K,h)$, independently of the initial narrower height. At the receiver level there is a still shorter option. Given strict $F>\mathrm{fee}$, invoke `assemble` with $F'=(F+\mathrm{fee})/2$ and $t'\ge t$ large enough that $5e^{-t'}\le F-F'$. The [Receiver fields](../orb-arithmetic27/OrbReceiver.lean#L27) allow weakening `size` to $t$ and `paid` to the original $F$ with no separate terminal term. This works for each finite requested $t$. [StripCeiling.cap](StripCeiling.lean#L41) already eliminates terminal and query allowances on the scalar bound by taking an infimum. Smaller probe fees help finite implementations. For that cap the changes that persist are the extension coefficient, initial charge, and initial cell reserve.

## Additional evidence

I checked source, object and log hashes against [Rate receipts](../orb-arithmetic27/rate/receipts) for ArcCenter, ArcTube, ArcCover, OrbWindow, OrbTerminal, OrbPrice, OrbReceiver, OrbRead, OrbStartPrice, RateCells, RateBack and RateInstall, and local `.obj` receipts for WidthSum and WidthTerminal. At the working revision above the four full engine walks returned the following.

| Root in OrbArithmetic | Reached | Missing |
|---|---:|---:|
| Points.center_cost | 66,072 | 0 |
| Windows.terminal | 52,606 | 0 |
| Width.subdivide | 43,077 | 0 |
| Width.finish | 52,607 | 0 |

All four graphs were complete, reported `propext`, `Classical.choice` and `Quot.sound`, and excluded `OrbArithmetic.Sharp.chebotarev`, `OrbArithmetic.Windows.signed_core` and `sorryAx`. Local [StripShape](StripShape.receipt.json), [StripDensity](StripDensity.receipt.json), [StripExtend](StripExtend.receipt.json), [StripArea](StripArea.receipt.json), [StripInstall](StripInstall.receipt.json), [StripCeiling](StripCeiling.receipt.json) and [OrbStripMin](OrbStripMin.receipt.json) had matching source and log hashes and exit 0. These checks concern the existing suppliers. Sections 6–9 are independent written deductions, with no new Lean build or replay.
