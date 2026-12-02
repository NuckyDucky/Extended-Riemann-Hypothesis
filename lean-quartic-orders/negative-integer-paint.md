# Negative-integer marks on Dottie orbits

At the exact Dottie fold, the reciprocal update $F_L(P,Q)=(e^{LQ},e^{-LP})$ has a fixed pair whose scalar return multiplier is one. Its lifted exponent $V=-LP$ is nonzero. For each chosen positive integer $n$, the horizontal mark $(-nV)/V$ then recovers $-n$. At the separate centerline pair with parameter $u=\pi/4$, the full marked lattice has coordinates $(aV+bU)/V=a+bi$, where $U=LQ$ and $a,b\in\mathbb Z$. The marked exponents supply the coordinates. The integer $n$ is supplied by the mark. [Lattice at $u=\pi/4$](NegativeIntegerPaint.lean#L148) · [Horizontal mark at the exact fold](NegativeIntegerPaint.lean#L198)

## What the paint retains

At the spectral input $s=-n$ for $n\ge1$, $J(s;1)$, $\zeta(2s)$, and $\mathcal Z(s;1)$ each vanish. Packing the correction in the first complex slot and a supplied $b\in\mathbb C$ in the second gives $q=0+bj$. Each individual ordered turn $jqk$ and $kqj$ has second complex coefficient $-i\overline b$, from which the same operation recovers $b$. Their difference is zero for every $b$. Supplying the same mark at two negative integers gives identical tagged quaternions. [Integer values and turn recovery](NegativeIntegerPaint.lean#L21) · [The quaternion pack and turns](QuarticOrderedTurns.lean#L9)

The combined theorem evaluates $J$ at the normalized horizontal mark of the $u=\pi/4$ pair and decodes the supplied quaternion paint there. The certified inverse spectral chart recovers inputs in $15/64\le\Re s\le17/64$, $\Im s\ge101$, and its raw value $\mathcal Z(s;1)$ is nonzero. Negative real $s$ lie outside the chart. Selecting a canonical spectral input from the unmarked orbit remains a separate problem. [Paint at the normalized mark](NegativeIntegerPaint.lean#L221) · [Chart bounds and nonvanishing](NegativeIntegerPaint.lean#L55)

There are also actual reciprocal fixed pairs at negative real values of $L$. The resonant labels $m\in\mathbb Z$ index another family, with $L=m\pi i$; in that family the cap reaches $((-1)^m,(-1)^m)$ after one update and stays there. The period-640 clock uses a nonzero real scale $\Delta$ and a phase $e^{iT\Delta}$. Its complexified return $e^{\Delta z}=1$ forces $\Re z=0$. These are statements about the map and its clock coordinates. [Real slice, resonance, and clock](NegativeIntegerPaint.lean#L81) · [Marked orbit and height](../verification/dottie-height/README.md)

## Replay

Use Python 3.11 or later, elan, and the exact Mathlib lockfile and Lean 4.19.0 toolchain in the repository's core Lean package. From the repository root run

~~~sh
python lean-quartic-orders/replay.py --fetch-cache --negative-integer-paint
~~~

The runner stages the module and its local source dependencies, uses the pinned Mathlib cache, and checks all 16 named transitive axiom reports against the standard three. The receipt records the initial replay against the archived compiled inputs and the fresh replay that rebuilt 78 local imports from the publication worktree and checked the same source hash and all 16 reports. [Both replay receipts](negative-integer-paint-replay.txt) · [Runner](replay.py)
