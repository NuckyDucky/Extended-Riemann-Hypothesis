# Ordered rectangle tests for the four-site list

**Lean checked, local 4.37.0.** The equivalences below keep the original integer height bound on the resulting test. Each uses the actual cylinder definitions. All columns share one choice of data. No theorem here constructs such data for every admissible list at recurring widths.

## Chronological multiplication

The supplement uses a central variable, left-to-right multiplication and \(s=\sqrt 3>0\). I used [QuaternionOrder](../../../../../orb-cylinder/proofs/QuaternionOrder.lean#L18), [PaintBlock](../../../../../liu-cylinder/research/hankel/PaintBlock.lean#L13) and [PaintSecond](../../../../../liu-cylinder/research/hankel/PaintSecond.lean) directly.

[Product](../../../../../orb-cylinder/proofs/PrimeOrbQuaternionProduct29.lean) constructs honest Hamilton polynomials. A sample \((x,y)\) gives the product of the four factors \(1+qT\) for \(q=A,C,-A,-C\), with
\[
 A=x\mathbf i,\qquad C=(sy\mathbf j+|y|\mathbf k)/2.
\]
The theorem `low_ordered` identifies the first three coefficients via the existing jet and ordered integral. Its stored mixed entry doubles the quadratic coefficient. The theorem `coeff_product` identifies actual product coefficients with the chronological sum in QuaternionOrder. Both facts enter the fourth-order conclusion.

For an integer mark \(f\) and an integer reading \(g\), use all samples \((g_i,f_i)\) with unit weights, in the order chosen by `Finset.toList`. The scan \(S_f(g)\) starts with \(1,0,E-L\mathbf j+sF\mathbf k\), where
\[
 E=\sum_i(g_i^2+f_i^2),\quad L=\sum_i g_i|f_i|,\quad F=\langle f,g\rangle=\sum_i f_i g_i.
\]
The calibration \(K=R_{1,1}R_{1,-1}\) has \((E,L,F)=(4,2,0)\). The products \(S_f(g)K\) and \(KS_f(g)\) agree through degree three, and
\[
 [T^4]\big(S_f(g)K-KS_f(g)\big)=4s\langle f,g\rangle\mathbf i .
\]
The sign follows from the displayed order. There is no claim of equality in degrees above four.

[Tests](PrimeOrbQuaternionTest29.lean) applies this to the actual [Quad, read, target and Separates](../../../../../liu-cylinder/research/prime-orb/comparison/CylinderRelation.lean#L20). The theorem `marked_iff` preserves \(f\) pointwise in both directions. Every listed scan must agree with its reversed product through degree four. The target must differ at degree four. The equivalences extend through `Tests` and `Separation`, retaining the original order of quantifiers. From the recurring hypothesis the proof follows `Direct.cannot_buy`, `Four.of_failure` and `Four.pair` to the exact type of `OrbArithmetic.price_pair`. That hypothesis remains explicit.

## Two moving blocks

Use two passes \((h_i g_i,+1)\), then \((h_i g_i,-1)\), to make \(B_h(g)\). Its \(L,F\) entries are \(2\langle h,g\rangle,0\). Both blocks now have horizontal increments linear in the reading. Their full polynomials can have higher powers. The fourth swap is
\[
 4s\langle f,g\rangle\langle h,g\rangle\mathbf i .
\]
Setting \(h=f\) gives the same bounded test by `doubled_iff`. Allowing independent marks in this statement fails even with one fixed pair shared across the entire list.

[Counterexample](PrimeOrbQuaternionTwo29.lean) reuses [Unit.binary, identity and fails](../../../orb-support-triangle29/PrimeOrbUnit29.lean) at \(w=D=1,\ r=2\). The available orientation is
\[
 \delta_{ik}\delta_{jl}=\epsilon_{ij}\epsilon_{kl}+\delta_{il}\delta_{jk},\qquad
 \epsilon_{ij}=j-i,\quad i,j,k,l\in\{0,1\}.
\]
The first mark selects the diagonal input \((00,00)\), the second \((01,01)\). The first mark kills the alternating column and the second kills the swap column. Both read one on the target. The product test passes even though the columns sum exactly to the target, so every common linear separator fails at every height. This example concerns one width.

## Vector arrays and the adjacent cut

[Array](PrimeOrbQuaternionArray29.lean) reads the same two blocks on different inputs. The scalar `ray` is the \(\mathbf i\) component of the fourth swap. For \(g(x,y)=\sum_z L_z(x)R_z(y)\),
\[
 \sum_{a,z}\mathop{\mathrm{ray}}\nolimits(u_a,L_z,v_a,R_z)
 =4s\langle f,g\rangle,\qquad f(x,y)=\sum_a u_a(x)v_a(y).
\]
The sum is signed. Cancellation across \(a,z\) is allowed. The bound \(\sum_a\|u_a\|_\infty\|v_a\|_\infty\le2^{Cw}\) suffices. For actual terms the proof uses `CylinderShop.trace_split` with the two lower labels exchanged. The target uses coordinate vectors. Fixing the left marks to the coordinate vectors makes the right marks exactly the rows of \(f\). This gives `array_iff` with no change in the bound. The number of coordinates may still be large.

## Two values of a scalar quadratic

[Polar](PrimeOrbQuaternionPolar29.lean) corrects the independent-mark issue by measuring along a line through the target \(b\). Define
\[
 P(g)=4s\sum_a\langle u_a,g\rangle\langle v_a,g\rangle,\qquad
 U=\sum_a u_a\langle v_a,b\rangle,\quad V=\sum_a v_a\langle u_a,b\rangle.
\]
Here \(P\) is the signed sum of actual fourth swaps. For any integer \(g\),
\[
 P(b+g)-P(b-g)=8s\langle U+V,g\rangle,\qquad P(b)=4s\langle U,b\rangle=4s\langle V,b\rangle.
\]
Equal scalar readings at \(b+g_j,b-g_j\) for every column, together with \(P(b)\ne0\), supply the integer mark \(U+V\). The coordinate cost is bounded by
\[
 c_{u,v}(i)+c_{v,u}(i),\qquad c_{u,v}(i)=\sum_a |u_a(i)\langle v_a,b\rangle|.
\]
If \(U=V\) at this one target, take \(U\) alone, at cost \(c_{u,v}(i)\). The difference is then \(16s\langle U,g\rangle\). No matrix inversion or determinant estimate occurs.

The criterion with equality at the target is exact even with two rows. Given an original separator \(f\), take the integer point mass \(e\) at the all-zero quadruple, \(m=\langle f,b\rangle\), and
\[
 (u_0,v_0)=(f,e),\qquad (u_1,v_1)=(e,f-me).
\]
Then \(U=V=f\) and \(c_{u,v}(i)=|f(i)|\). The second row of \(v\) can be large but has zero target pairing. The checked height refers to the one-sided local cost and to the reconstructed mark. The auxiliary entries need no uniform smallness assumption. This leaves the substantive problem of finding inexpensive scalar symmetries independently.

### One fixed coordinate and one unknown array

The following corollary is written here. The Lean equivalence above uses two summands.
Let \(e\) be as above. Take a single scalar swap
\[
 P_k(g)=4s\langle e,g\rangle\langle k,g\rangle,\qquad m=\langle k,b\rangle.
\]
The difference at \(b+g,b-g\) is \(8s\langle k+me,g\rangle\) by expansion.
Require equal readings on those two points for every listed column, \(m\ne0\),
and every coordinate of \(k+me\) even and bounded in absolute value by
\(2\cdot2^{Cw}\). Then \((k+me)/2\) is the required integer mark,
with target pairing \(m\). Conversely, from any separator \(f\) put
\(k=2f-\langle f,b\rangle e\). This recovers exactly those conditions.
Only the fixed coordinate can exceed twice the original height in \(k\)
itself. The test reduces there to a parity check and the adjusted bound.
This single scalar requires two evaluations per listed column.

## Evidence

I used the existing shared Lean 4.37.0 gate, with the QuaternionOrder pin and DirectProbe pin. Evidence records compiler, sources, objects, captures, library order and successful logs. The supplement receipt matches the source byte for byte. Its older joint check used the LF-normalized source hash. The normalized digest also matches. Both project manifests agree with the selected objects. I verified object identity against the immutable engine store and digest equality against the separate historical objects. The original PaintBlock and PaintSecond joint provenance records objects only. I used the revision-work source for inspection. The CylinderTest namespace in DirectProbe matches the published CylinderRelation after normalization.

All 46 repeated SuperZeta objects in the joined imports shared file identity and digest. The additional Unit library for the counterexample shared 390 objects with the direct library. All 390 passed both comparisons. I reused the exact Unit capture. The import for the conditional price includes a broad comparison environment. The proof graph distinguishes the declarations actually used.

| Checked root | Declarations including root | OAI matches |
|---|---:|---:|
| separation_iff | 15,179 | 11 |
| doubled_iff | 15,161 | 11 |
| array_iff | 15,315 | 11 |
| `Two.false_positive` | 15,645 | 11 |
| polar_iff | 15,615 | 11 |
| two_sided | 15,198 | 11 |
| conditional price | 88,178 | 3,435 |

The [main walk](PrimeOrbQuaternionAudit29.lean), [two-column walk](PrimeOrbQuaternionTwoAudit29.lean) and [polarization walk](PrimeOrbQuaternionPolarAudit29.lean) inspect both types and values. All found zero missing declarations, only propext, Classical.choice and Quot.sound, and no QuaternionTensor import. The eleven names all belong to the Crossing table interface. The conditional price reaches 114 OAI modules, as expected from the downstream consumer. It avoids the sixteen named exclusions in the main walk, including the supplied direct separators, original price constant and historical compression and failed-patch conclusions checked there.

The supplement matrix identifies the chronological and ink owners. The first complete working snapshot underlies the full order graph, the Crossing check, the comparison and the conditional price graph. Its engine counts exclude the root. The project-only trace gives local paths and stops at the import boundary. All claims above refer to the checked local environments. No fresh independent replay of the imported libraries was performed.

The later eight-module snapshot matched the source and receipts at revision 98abf22afd63451104e5d48e6a81afe7201a2fa7789ed01801f46245fc752956. The full polarization, array and false-positive graphs agree with the local counts after including the root. All three report zero missing names and the checked exclusions absent. This supersedes the pending state shown in Catalogue.json.
