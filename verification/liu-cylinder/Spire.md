# How the Dottie ring retains its direction

[How this affects the marked height and the Gaussian prime sum](Depth.md)

[Rotate the family offline](experiments/dottie-spire.html) · [Full surface](experiments/dottie-spire-full.png) · [Numerical experiments](experiments/README.md) · [Kernel replay](Replay.txt)

![The gold ring at the fold, with signed j and k paint on the two ordered states](experiments/dottie-spire.png)

Select **Dottie fold** and compare 118° with 298°. The colored surface shows the input family. The table shows what can be recovered from the record. With **Keep w·j before projection** off, both input angles give the same table. With it on, the transverse columns reverse sign. The gold ring consists of different fixed states. Moving the slider selects a different state. A fixed state does not travel around the ring under iteration.

## The ordered extension

Use Hamilton quaternions and multiply on the left. The ordered update sends $P,Q$ to $e^{LQ}, e^{-LP}$ with $L=iY$. [DottieWords](DottieWords.lean) checks that this restricts exactly to the [original complex rule](../../lean/SuperZeta/Reciprocal.lean). For two proposed exponents $U,V$, the common parameter condition is $Ue^{-V}=-Ve^{-U}=L$. Imposing $V=-U$ at nonzero $L$ forces equal outputs with square one. Reordering the terms of an additive sum preserves it. Reordering factors inside a term can change it.

The first slot returns after the chronological signs `-+`, the second after `+-`. At a nonzero purely imaginary lift a single three-letter word cannot fix an off-plane state. This covers all eight words, including `+--` and `-++`. It leaves longer returns open. The [chronological order result](../../docs/proofs/chronological-order.md) concerns the cap at a positive real lift, a different condition.

## One circle at the fold

For $\pi/4<r<\pi/2$, take $a=r\cot r$, $Y=(r/\sin r)e^{-a}$ and $b^2+c^2=r^2-a^2$. In coordinate order $1,i,j,k$, the explicit pair is

$$
P=(a,a,b,c)/Y,\qquad Q=(a,-a,c,-b)/Y.
$$

The first exponent has coordinates $(a,a,b,c)$ and the second $(a,-a,c,-b)$. Each has imaginary length $r$. The exponential multiplies each of these vectors by $1/Y$, proving fixedness. At the ordinary fold $d=\cos d$, the value $Y=e^{-\sin d}$ lies in this family's range. [DottieCircle](DottieCircle.lean) proves existence, positive radius, distinct points, invariance of the planar cap and impossibility of convergence from that cap to a member of this circle.

[DottieFrame](DottieFrame.lean) gives the inverse. Three real readings $(P_{\mathrm{re}},P_j,P_k)$ recover $P$ because $P_i=P_{\mathrm{re}}$, and then $Q=-iP$. Multiplying the first coordinate by $\sqrt2$ gives equal metric scales for the state space of $P$. In the offline viewer the vertical coordinate is instead the setting $Y$, stretched so the neighborhood of the fold is visible. The axis records the zero transverse components of the cap. The cap and the center of a ring can have different real and $i$ coordinates.

At fixed $r$ there is one free angle. Varying $r$ sweeps out a surface in a three-dimensional subspace of the four-dimensional state space of $P$. This construction gives no basin of attraction or classification of every fixed state.

## What the complex record keeps

Write $p,q$ for the complex projections of the two states. For any **fixed** quaternion pair with complex left parameter $L$, [DottieShadow](DottieShadow.lean) proves

$$
|e^{Lq}|^2-|p|^2=P_j^2+P_k^2,\qquad
|e^{-Lp}|^2-|q|^2=Q_j^2+Q_k^2.
$$

The real part of each exponent survives projection because the left parameter is complex. Its exponential therefore has the same length after projection. Subtracting the squared length of the projected state gives the lost squared radius. In particular, the projected pair is itself a complex fixed pair exactly when both original states were planar.

At $Y\approx0.509863605523013$, the ordinary Dottie state has first complex reading $(1.44957421,1.32116123)$. The ring projects to $(1.53141813,1.53141813)$ for every angle. One ordinary complex update of the projected pair gives $(1.55085071,1.53669792)$. The increase in squared length is about $0.07609546$, giving radius $0.27585406$. The displacement between the two complex points is a different quantity.

[DottieHistory](DottieHistory.lean) exhibits two fixed states with identical projected histories for every iterate and the same signed $P_j$, yet opposite nonzero $Q_j$. This rules out any decoder of $Q_j$ based on those data alone. In particular, time spent observing the original complex record cannot supply a missing orientation.

## Where the square-zero paint acts

The [dual cylinder paint](../../docs/proofs/cylinder-corner-interactions.md#dual-paint-across-consecutive-green-markers) writes a reading as $A+wB$ with a central $w$ and $w^2=0$. In [CylinderDualPlanimeter](../cylinder-painting-research/CylinderDualPlanimeter.lean) the symbol is $\varepsilon$. The Hamilton unit $j$ still has square $-1$. Their product $wj$ is a nonzero square-zero direction in the extension.

[DottieMarks](DottieMarks.lean) uses a single physical direction on both slots. Mark the common left lift with $L+wj$ **before** projection. Apply $\log\lVert e^x\rVert=\Re x$ first, so only a dual multiplication is required. The ordinary pair of log lengths is unchanged. The coefficients of $w$ in order are

$$
m_P=-Q_j,\qquad m_Q=P_j.
$$

Since $Q_j=P_k$ on the explicit family, the signed vector of $P$ is $(m_Q,-m_P)$. The real reading completes the pair. The angle is undefined at the zero-radius opening. There is also an exact finite test. Start twice from the same full state and use $L$ and $L+tj$, for any nonzero real $t$. Subtract the first pair of log lengths from the second and divide by $t$. This gives the same two signed readings with no limiting argument. An experiment on already flattened data cannot reproduce the erased angle.

[DottieRotor](DottieRotor.lean) checks this axis against the original project axis and proves a separate inverse for **any** quaternion. Apply the [ordered rotor mark](LiuRotor.lean) with the project's $J$, then retain the complex projection of each coefficient. For an input $(x,y,j_0,k_0)$ the recorded readings are $(x,-y)$ and $(-j_0,k_0)$. Thus the two complex readings determine the entire input. No prime estimate is used by either inverse.

## Two distinct thresholds

[DottieGain](DottieGain.lean) proves an exact two-step scalar action on the transverse vector and a limiting gain $\tan^2 u$ at the planar fixed pair. At the fold the planar multiplier is one and the transverse gain is about $0.83067423$. At $u=\pi/4$ the transverse gain equals one and the circle has zero radius in the limiting parametrization. These are local calculations at the planar pair. The [numerical work](experiments/README.md) treats the cap and seeded circles separately.

Run `python check_spire.py` with mpmath for a 100-digit Taylor evaluation independent of the trigonometric exponential used to build the pairs. The check covers 16 angles at the fold and three finite probes per angle. The worst recovery error in the two quaternions was below $6\cdot10^{-98}$. The exact claims above are Lean theorems. The printed decimals are numerical evaluations.
