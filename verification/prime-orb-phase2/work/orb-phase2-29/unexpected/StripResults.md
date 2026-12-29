# Dottie marked convergence, rates and nearby parameters

**GREAT NEWS.** The ordered cap converges to a fixed pair throughout the entire closed horizontal strip between the central tips. The sharp asymptotic worst error in the larger of the two absolute coordinate errors is \(4.288086983\ldots/n\) after \(n\) simultaneous updates. Outside the strip near a tip, marked capture still holds away from a cusp of order \(H^{3/2}\) in the excess height \(H\).

| Result | Evidence |
|---|---|
| [Whole closed strip and exact tip limit](MarkedStrip.md) | Computer-assisted proof using [integer interval certificate](StripCheck.py) and log. [Independent review](../review/Strip.md) also used a different interval implementation. |
| [Sharp uniform constant and transition profile](StripRate.md) | Written deduction from the disk estimate. Nearly maximizing parameters lie at distance \(o(n^{-2})\) from the nearest tip, and conversely. |
| [Marked capture just outside the strip](BeyondTip.md) | Written argument with a compensated cross ratio. The sufficient constant is existential. It does not settle capture up to the exact neutral arcs. |
| Six transition profiles and six exterior calculations | [Floating-point consistency tests](RateCheck.py), separate from the proofs. The exterior sample constants 2 and 10 are examples and are not certified uniform constants. |

## Why the strip is optimal

The earlier centerline result suffices. Here are the details in the current normalization. For \(L=iy,\ y>0\), the pair remains conjugate and \(z_{n+1}=iy e^{\bar z_n}\). If the pair converges, so does \(z_n\). A limiting fixed point \(z=a+it\) of modulus at most one would satisfy
\[
t=y e^a\cos t>0,\quad |z|=t/\cos t,\quad a=t\tan t.
\]
Thus \(t\le d\) and \(y=t\sec t\, e^{-t\tan t}\le\rho\), since the logarithmic derivative is \(1/t-t\sec^2t\ge0\) up to \(d\). Hence any limiting point at \(y>\rho\) has modulus greater than one. The differential of the anti-holomorphic update there is a similarity of scale \(|z|>1\). An orbit converging to it must land exactly after finitely many steps.

For each \(n\), the difference \(z_{n+1}-z_n\) is real analytic in \(y\) and has a nonzero term of order \(n+1\) at zero. This follows from \(z_1-z_0=iy\) and the recurrence, since taking the difference of the two exponentials preserves the first nonzero term up to conjugation. Its zero set on the real axis is discrete. Only countably many heights above \(\rho\) can therefore converge to a fixed pair. No wider horizontal strip centered on the real axis has convergence to a fixed pair at every parameter.

## Evidence and scope

The [original capOrbit](../../../../../lean/SuperZeta/Reciprocal.lean#L104) uses the [ordered complex step](../../../../../lean/SuperZeta/Reciprocal.lean#L18). This agrees with the [quaternion restriction](../../../../liu-cylinder/DottieWords.lean#L19). The cylinder library source map, prior fixed-pair computation, earlier center segment and strip question distinguish fixed-point stability from marked capture. MCP identifies Cap.center_segment in the joint 4.37.0 pin, with MarkedCap.olean hash prefix 96d8b7bf. DottieWords.olean has prefix 7cd62021 and verified shared identity as recorded in [SpireShift](SpireShift.md#source-checks). No new Lean replay is claimed.

The independent review covered MarkedStrip.md and StripCheck.py. The later uniform rate and exterior cusp deductions are additional written results. All claims are about the complex marked cap. A nonplanar seed has different dynamics.
