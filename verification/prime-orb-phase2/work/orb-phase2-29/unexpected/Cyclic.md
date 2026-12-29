# Recovering individual rectangles from cyclic observations

**GOOD NEWS.** Even when both aggregate mixed areas vanish, moving the starting corner of the original walk recovers each sample whose horizontal side is nonzero. The first useful coefficient in that case is cubic. The sharp degree for recovery is five. If either mixed area survives the sharp degree drops to four.

The [boundary-only extension](Boundary.md) uses fewer kinds of cuts. It includes a sharp degree-seven result for constant positive horizontal sides and a square-root error bound for distinct positive horizontal sides. The [shared-mark application](SharedMark.md) needs only degree four and the supplement's calibration.

## Measurements

Use the supplement, [PaintBlock](../../../../liu-cylinder/research/hankel/PaintBlock.lean#L13) and the [actual Hamilton polynomials](../../../../orb-cylinder/proofs/PrimeOrbQuaternionProduct29.lean#L43). With \(s=\sqrt3\), let \(A=x\mathbf i,\ C=(sy\mathbf j+|y|\mathbf k)/2\), \(e_z=1+zT\) and \(R(x,y)=e_Ae_Ce_{-A}e_{-C}\). All samples are finite real pairs in a known order. Weights are absorbed into both coordinates by their square roots. The observation at a cut is the polynomial product of the same circular edge list starting at that cut. No edge is reversed. The locations of the cuts are known. An ordinary single product does not supply these other observations.

For a list with at least one active sample \(xy\ne0\), measure at the beginning of each rectangle, after its first edge, and after its second edge. Write \(P,Q,W,P'\) for these three products and the beginning of the next rectangle. Let \(P_j=[T^j]P\). Choose \(d=2\) if \(P_2\) has a nonzero \(\mathbf j,\mathbf k\) projection, otherwise \(d=3\). Put \(H=P_d\), \(U=H_{\mathbf j}\), \(V=H_{\mathbf k}\) and \(r=U^2+V^2\).

**Why this works even at zero area.** Every rectangle closes. Its second coefficient is \(x^2+y^2-x|y|\mathbf j+sxy\mathbf k\) and its third is \(2y^2A-2x^2C\) by expanding the four factors. Both degrees add under concatenation. In particular
\[
(P_3)_{\mathbf k}=-\sum_i x_i^2 |y_i|.
\]
The cubic component is strictly negative on the stated support. Thus \(r>0\) and all coefficients below \(d\) are central. The proof of the cubic \(\mathbf k\) identity and this choice of degree is [Lean checked](../../../../orb-cylinder/proofs/Walk.lean#L97).

**Reading the cut.** The relation \(P e_A=e_A Q\) implies \(P_j=Q_j\) through \(d\), followed by \(P_{d+1}-Q_{d+1}=[A,H]\). The same holds across \(C\). Across the whole rectangle \(P R=R P'\), the first linear term of \(R\) vanishes. Hence
\[
D_A=P_{d+1}-Q_{d+1}=[A,H],\quad
D_C=Q_{d+1}-W_{d+1}=[C,H],\quad
D_R=P_{d+2}-P'_{d+2}=[R_2,H].
\]
See [edge_cut](../../../../orb-cylinder/proofs/Walk.lean#L35) and [tile_cut](../../../../orb-cylinder/proofs/Walk.lean#L68). The two independent projections of the vertical edge are supplied by \(C\) and by the imaginary part of \(R_2= x^2+y^2+2AC\). The explicit inverse is
\[
x=\frac{U(D_A)_{\mathbf k}-V(D_A)_{\mathbf j}}{2r},
\qquad
y=\frac{2x V(D_C)_{\mathbf i}-U(D_R)_{\mathbf i}}{2xs r}\quad (x\ne0).
\]
This is [decode and localize](../../../../orb-cylinder/proofs/Walk.lean#L192) for the actual ordered product at any chosen rectangle start. Reapply it after cyclically relabeling the list. Only \(x\ne0\) is needed at the chosen rectangle. The opposite side \(y\) can vanish. The formulas do not assert a uniform conditioning bound as \(x\) or \(r\) tends to zero.

## Sharpness, written

* With horizontal sides one, the lists of ordinates \((1,-1,2,-2)\) and \((-1,1,2,-2)\) have identical complete products through degree three because those coefficients add. Here \(P_2\) points along \(\mathbf j\) in its imaginary part. Every single-edge shift through degree three sees only \(|y|\) on the vertical side and the fixed horizontal length. Thus the two walks agree through degree three at **all** matched corners. Degree four distinguishes them.
* Write \(B(t)=R(1,t)R(-1,t)\) for \(t>0\). Compare \(B(1)B(2)B(3)\) and \(B(2)B(1)B(3)\). Each block begins with scalar coefficients through degree two, so swapping whole blocks preserves the initial product through degree four. Their common cubic is parallel to \(C(1)\). The vertical edges all commute with it, while corresponding horizontal edges agree. Successive single-edge shifts therefore preserve equality through degree four at every matched corner. Degree five distinguishes them.
* If no sample is active, the method can fail at all orders. Set all \(y_i=0\). All factors lie in the same commutative plane, and all cuts give \(\prod_i(1+x_i^2T^2)\), which loses the signs and order.

[CheckWalk.py](CheckWalk.py) independently multiplies edges over \(\mathbb Z[\sqrt3]\) after substituting \(2T\). Its log records the first coefficient differences. These finite checks supplement the written proofs.

## Local verification

[Walk.lean](../../../../orb-cylinder/proofs/Walk.lean) imported PrimeOrbQuaternionProduct29 via ordered `WalkPin.json` libraries for quaternion-8e018f585a at revision 98abf22afd63451104e5d48e6a81afe7201a2fa7789ed01801f46245fc752956. The Walk.lean source SHA-256 is 1f34625fb68072a84d69e08aacf9ca9eba6133e4a41f27d9583f718e84055495. The [shared Lean 4.37.0 log](../../../reports/orb-phase2-29/unexpected/Walk.log) lists only propext, Classical.choice and Quot.sound for the reported roots. The imported product, QuaternionOrder, PaintBlock and PaintSecond objects had SHA-256 prefixes a12437d4, ff67074e, 084c1314 and 15b6389a with matching file identities in the immutable object store. This is a checked local application using the loaded profile. No transitive replay was attempted.

The [matrix overview](../../../../liu-cylinder/Matrices.html#L45) and [ranking](../../../../liu-cylinder/research/prime-orb/Ranking.md#L3) motivated separating signal identification from the proof graph. The closest local ingredients used here were the rectangle, ordered product and fourth swap in [the review](ReviewQuaternion.md). The Night prior, loaded search, type and structural search, history, equivalents, project audit and comparison were used for discovery. No historical priority claim is made.
