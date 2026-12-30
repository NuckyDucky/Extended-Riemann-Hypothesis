# Can the cyclic readings certify one shared mark?

**Yes, on every coordinate relevant to the linear tests.** This is a verification and recovery procedure for measured walks. It assumes access to the cyclic readings for putative marks. It does not provide a mark for an arbitrary list.

Use the [original Quad, read, target and Separates](../../../../liu-cylinder/research/prime-orb/comparison/CylinderRelation.lean#L20), [calibration](../../../../orb-cylinder/proofs/PrimeOrbQuaternionProduct29.lean#L84) and [common-mark test](../simultaneous/quaternion/PrimeOrbQuaternionTest29.lean#L19). The labels have one known order. Let \(g_i\) be one integer row, column or target reading and \(f_i\) that row's proposed integer mark. No cross-row agreement is assumed. Put \(L=\sum g_i|f_i|,\ F=\sum g_i f_i\).

## One calibrated walk per reading

Use
\[
R(2g_1,f_1)\cdots R(2g_n,f_n)K,\qquad K=R(1,1)R(1,-1).
\]
The horizontal readings are doubled and the mark is unchanged. The quadratic coefficient has \(\mathbf j,\mathbf k\) coordinates \(-2(L+1),2sF\), where \(s=\sqrt3\). Thus \(L,F\) are known, and the same linear vanishing tests apply. For each sample subtract the fourth \(\mathbf i\) coefficient at the next complete boundary from the one at its start, wrapping the same cyclic walk. The last such boundary is just before \(K\). By the supplement swap formula,
\[
d_i=\frac{(\Delta_4)_{\mathbf i}}{8s}
=(L+1)g_i f_i-Fg_i |f_i| .
\]
One swaps the single rectangle with all remaining factors, including \(K\). The contribution from the rectangle itself cancels. This takes only the two quadratic numbers and \(n+1\) fourth scalar readings. The total \(\sum d_i=F\) permits omitting the last scalar. No cubic or fifth degree data are required.

* For a passing **signed column**, \(F=0\). Since \(|f_i|\equiv f_i\pmod 2\), \(L\equiv F\pmod2\) is even, so \(L+1\ne0\). At \(g_i\ne0\), recover \(f_i=d_i/((L+1)g_i)\).
* For the **nonnegative target**, \(L\ge|F|\). At \(g_i>0\), \(d_i\) has the sign of \(f_i\), including zero. Recover \(f_i=d_i/[g_i(L+1-\mathop{\mathrm{sgn}}\nolimits(d_i)F)]\). This is strictly monotone as a forward score in \(f_i\) when the two measured totals are held fixed. Require \(F\ne0\).

Direct coefficient errors strictly below \(1,s\) in the two quadratic components and \(2s\) in each fourth scalar allow exact rounding of the totals and of each adjacent integer \(d_i\). This bound uses all \(n+1\) scalars. It assumes absolute accuracy at those coefficients, without interpolation error from evaluating a polynomial elsewhere.

## Sharing and its precise limitation

For the target and all listed columns, first check the required total \(F\), then the integral and height requirements on the recovered active coordinates. Compare the recovered values on every overlap of the supports \(g_i\ne0\). If they agree, take the common value at each such index and zero outside the union. Every linear pairing is unchanged and the same pointwise height bound holds. Conversely any common mark realizing those active values must pass the overlap test. An original separator produces such compatible calibrated observations on every row. These assertions also apply to a single row with no active marked entries.

This guarantees a common separator realizing the **active** marks. It cannot certify equality of the physical marks at invisible coordinates. If \(g_i=0\), \(R(0,f_i)=1+f_i^2T^2\) is scalar and even in \(f_i\). Even the entire polynomial at every complete boundary loses that sign. A workflow requiring a complete common mark on all indices can additionally use a positive reference reading, for example \(g_i=1\) everywhere, and compare its recovered values on each active support. Hidden inactive signs in the individual experiments remain unobservable. The reference is extra access.

The data count can still be large since \(|\mathrm{Quad}(w)|=2^{4w}\). The argument uses integer rows and exact chronological conventions. Arbitrary independent marks in the two moving blocks of [the width-one failure](../simultaneous/quaternion/PrimeOrbQuaternionTwo29.lean#L34) do not meet these hypotheses. An annihilation must hold for each linear score total. A product with some other vanishing term is insufficient.

## Sharpness and two alternative observations

Degree three cannot suffice in general. Take \(g=(1,1)\) and marks \((1,-1),(-1,1)\). Both give \(F=0\) and differ only in the order of the two rectangles. Every complete cyclic cut agrees through degree three.

The original **undoubled** single calibrated scan can have \(L=-2,\ F=0\), killing all fourth differences. For example take
\[
g=(-1,-1,-1,-1,1,1),\quad
f=(1,-1,-1,1,1,-1),\quad
h=(-1,1,1,-1,1,-1).
\]
The two walks begin with \(AB,BA\) respectively, where \(A=R(-1,1)R(-1,-1)\) and \(B\) interchanges those factors. Their difference starts at degree four, so \(AB-BA\) starts at six. The common quadratic is scalar and the common cubic is parallel to \(\mathbf k\). The fifth difference across each rectangle, \([R_{i,2},H_3]\), therefore sees only \(g_i|f_i|\), unchanged between the lists. Thus all corresponding complete cuts agree through five. [Exact multiplication](CheckWalk.py) confirms the first discrepancy at six and checks 125 small integer examples of recovery after doubling. See the log. This example concerns arbitrary signed integer inputs.

If changing horizontal scale is undesirable, move the **same calibration** through the linear list. Compare \(U R_i K V\) with \(U K R_i V\) for adjacent gaps, where \(U,V\) are the untouched earlier and later factors and \(R_i=R(g_i,f_i)\). Their fourth difference is exactly \(4s g_i f_i\mathbf i\), as earlier terms cancel and the surrounding constant terms are one. Equivalently use two cyclic readings at each cut, one with \(K\) in its original gap and one with \(K\) appended after the cyclically rotated samples. The difference of their fourth scalars, appended minus original, gives the partial sum \(4s\sum_{j<i}g_j f_j\) at cut \(i\). Adjacent subtraction recovers the entries without a parity condition. Moving a calibration through different gaps requires different walks.

## Evidence

[SharedMark.lean](../../../../orb-cylinder/proofs/SharedMark.lean) imports the actual product via `WalkPin.json`. The [Lean 4.37.0 log](../../../reports/orb-phase2-29/unexpected/SharedMark.log) reports only propext, Classical.choice and Quot.sound. Specifically [turn_score](../../../../orb-cylinder/proofs/SharedMark.lean#L25) proves the fourth difference for any two remainder pieces with their specified quadratic readings around the actual calibration. Those readings follow for the lists by [closed_ordered](../../../../orb-cylinder/proofs/PrimeOrbQuaternionProduct29.lean#L69). The [parity and row result](../../../../orb-cylinder/proofs/SharedMark.lean#L42), [target bound and strict monotonicity](../../../../orb-cylinder/proofs/SharedMark.lean#L62), and [glue](../../../../orb-cylinder/proofs/SharedMark.lean#L88) check the recovery ingredients and the pointwise assembly with unchanged pairings. The application to the four-site family, rounding bounds, sharp examples and alternative moving calibration above are written deductions. This does not assert that sufficiently many readings or qualifying marks exist for any prescribed list.
