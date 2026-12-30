# Fractional split tests and the exterior transfer

## Check of the upper argument

I checked [Transfer](../simultaneous/matrix/Transfer.md) and [SignedRank](../simultaneous/matrix/SignedRank.md) against [RankPacking](RankPacking.md). The alignment argument and \(124w+328\) for \(w\ge12\) check. I reran [TransferCheck.py](../simultaneous/matrix/TransferCheck.py) through \(w=256\), with all assertions passing. No Lean build.

* The amplified transition between degrees \(h\) and \(k\) preserves the symmetric difference of the basis subset and the extra subset. The indeterminates are unique **within** each such block. Regularity gives a perfect matching. Products of the nonzero determinant polynomials stay nonzero even when different blocks share variables.
* Forward image containment uses exterior multiplication. For the reverse bound the full transpose acts on the complementary contraction operators. This works in characteristic two as well. It only needs the transpose of the amplified map. Chaining identifications transport these two rank statements by simultaneous conjugation.
* The two charges immediately next to the extreme pair cost at most fourteen. A central gap of six occurs only in residue three, where its endpoints cost fourteen as well. The four extremal pairs in a bin use total relative load at most one. Three copies of the inner layers fit with the indicated geometric sum. The empty and total Schur terms vanish under the final projection, so repeated copies cost \(2+(C-2)/t\). Inserting the bin counts gives the displayed residue constants.
* The argument with specialization and generic ranks uses an infinite field. For a finite field of order \(q\), extend to its algebraic closure and use the grid conversion with \(s=q\) for the unrestricted original-field denominator. The factor is \((q/(q-1))^4\). Ranks of matrices already over the original field are unchanged. In characteristic two the signed grid has only two distinct points.

## A better lower bound for every width

Put \(n=2^w\), \(w\ge1\). Restrict \(b,d\) to the same fixed subset with \(k\ell\le n\) elements, split into \(k,\ell\) labels. Use the bit flattening with rows \((a,b_1,d_2)\) and columns \((c,b_2,d_1)\). Its target rank is \(n k\ell\). For a column with widths \(u,v\), rank is at most \(\min(4^v\ell^2,4^u k^2)\) by the two ordinary product decompositions. Dividing by target rank gives at most
\[
 G_t(v)=4^{-|v-t|},\qquad t=\tfrac12\log_2(n k/\ell).
\]
A direct sum can assign arbitrary positive rational weights to these profiles in units of target rank, by clearing denominators with multiplicities. Taking a supremum permits real weights.

For each even \(j\) with \(0\le j<w\), take 15 copies with \(k=2^j,\ \ell=2^{w-j-1}\). This realizes the half point \(t=j+1/2\) at total weight \(15/2\) in units of \(n^2\). On integer \(v\),
\[
 G_{j+1/2}(v)=\tfrac25(G_j(v)+G_{j+1}(v)).
\]
Add one full endpoint flattening at zero, and either one at \(w\) for odd \(w\), or four there for even \(w\). The combined integer profile coefficients are \(4,3,\dots,3,4\), giving rank at most \(5n^2\) on any legal column. Thus for unrestricted or signed entries over any field,
\[
 \sup_{\Psi\ne0}\frac{\mathop{\mathrm{rank}}\nolimits\Psi(X)}{R(\Psi)}
 \ge 1+\frac34 w+\frac3{20}[w\ {\rm odd}].
\]
The restriction to \(n/2\) choices of \(b,d\) in the half steps is essential in this calculation.

## Finer points near the endpoints

For large \(w\), a further refinement gives
\[
 \frac34 w+\frac45\sqrt{19}-\frac94-O(1/w)
 =\frac34 w+1.237119\ldots-O(1/w).
\]
The construction views integer profile coefficients as masses to be supplied at vertices \(0,\ldots,w\). Target masses are \(4/5\) at each endpoint and \(3/5\) elsewhere. These produce the constant response one.

A single profile centered in \([j,j+1]\) can supply any prescribed masses \(x,y\ge0\) at the two vertices. Its weight, measured in units of target rank, is
\[
 P(x,y)=2\sqrt{(x+y/4)(x/4+y)}.
\]
Indeed choose \(s\in[0,1]\) with \(4^{2s-1}=(x/4+y)/(x+y/4)\) when the masses are not both zero. Then \(P(x,y)G_{j+s}\) agrees with \(xG_j+yG_{j+1}\) on the endpoints, hence at all integer arguments. A pair of zero masses needs no profile.

Supply the first and last two vertices separately by this rule. They give weight \(2P(4/5,3/5)=(4/5)\sqrt{19}\). The remaining \(w-3\) vertices each need \(3/5\). For an even number of vertices group consecutive pairs, each supplying weight \(3/2\). For \(2m+1\) remaining vertices, number them from zero. On the two edges incident at odd vertex \(2j+1\), \(0\le j<m\), put masses on the even sides
\[
 \tfrac35(1-j/m),\qquad \tfrac35(j+1)/m,
\]
respectively. On each odd side use \(m/(m+1)\) times the corresponding even mass. These sum to exactly \(3/5\) at every vertex. The resulting weight is
\[
 \tfrac35(m+1)P(1,m/(m+1))
 =\tfrac34(2m+1)-O(1/m),
\]
using Taylor expansion at one. This proves the claimed continuous-profile estimate.

For \(0\le t\le w/2\) choose \(k=\lfloor2^t\rfloor\), \(\ell=\lfloor k 2^{w-2t}\rfloor\). Then \(k\ell\le n\) and the unrounded second size is at least \(\sqrt n/2\). The resulting center differs by \(O(1/\sqrt n)\) uniformly. Reflect the choices for \(t>w/2\). The response increases by at most the common factor \(1+O(1/\sqrt n)\), so the loss in the rank ratio is negligible.

## Optimality of the continuous-profile constant

For \(w\ge5\), put
\[
 p_0=4/\sqrt{19},\quad U=(92/\sqrt{19}-5)/15,\quad
 p_1=U-p_0/4,\quad p_2=1-U/4.
\]
Use the same three weights in reverse order at the other end, and \(3/4\) at all remaining vertices. Write
\[
 L_j=\sum_{i\le j} p_i4^{i-j},\qquad R_j=\sum_{i\ge j}p_i4^{j-i}.
\]
Then \(L_0=p_0,L_1=U,\ L_j=1\) for \(2\le j\le w-3\), and \(R_j=L_{w-j}\). The first arc has \(L_0R_1=1\) since \(R_1=\sqrt{19}/4\). The next has \(L_1R_2=U(5-U)/4\ge1\) since \(1\le U\le4\). By reflection the same holds at the other end. All other arcs have product one. Thus at every real \(t=j+s\) with \(0\le t\le w,\ 0\le s\le1,\ j<w\),
\[
 \sum_i p_i G_t(i)=4^{-s}L_j+4^{s-1}R_{j+1}\ge1 .
\]
Consequently no positive combination of these profiles with response at most one everywhere on the integer grid has total weight above
\[
 \sum_i p_i=\tfrac34 w+\tfrac45\sqrt{19}-\tfrac94 .
\]
This shows asymptotic optimality up to \(O(1/w)\) **for this profile calculation**.

The same ceiling, up to \(O(w/\sqrt n)\), applies to the actual maximum ranks for direct sums of the restricted flattenings described above, even with ternary entries. At saturated widths \(u=w-v\), choose the first and third faces to identify their external labels with their two incident virtual labels bijectively. After regrouping, the output of one flattening is a tensor product of the second and fourth face matrices of sizes \(2^u k\) by \(2^v\ell\) and the transposed sizes, respectively. Indeed the first consumes the \(u\)-label from the first face and the \(v\)-label from the third, and the second consumes the two remaining labels. The profile bound is exactly the product of their two smaller dimensions. Over an infinite field a common generic choice attains full rank simultaneously in any finite family.

For ternary entries draw the two faces independently with independent entries. For each reshaping of size \(s\times l\), \(s\le l\), the expected rank is at least \(s-\sum_{j=0}^{s-1}3^{j-l}\ge s-3^{s-l}/2\). This follows by revealing rows and bounding the ternary points of a \(j\)-dimensional space by \(3^j\) via pivot coordinates. In characteristic two replace three by two and sample uniform binary entries. Since \(sl=n k\ell\ge n\), the relative loss is \(O(1/\sqrt n)\), by separating \(s\ge l/2\) and \(s<l/2\). Independence of the two faces and linearity of expectation give a simultaneous weighted rank lower bound with this relative loss. Thus maximizing the actual denominator cannot improve the preceding asymptotic ceiling for these direct sums.

## A general restriction on the two-product argument

For a map of the form
\[
 \Psi(T)=\sum_{a,b,c,d} T_{abcd}\,|a\rangle\langle c|\otimes Q_{bd},
\]
let \(p,q\) be the two ranks of the block matrix \(Q\), with \(b,d\) or \(d,b\) as the label order and auxiliary rows and columns unchanged. Write \(r=\mathop{\mathrm{rank}}\nolimits\sum_b Q_{bb}\). Then \(r^2\le p q\). To see this, on a first-cut product the output is the ordinary block matrix multiplied on the two sides by label matrices tensored with identities. The second cut uses the reversed block matrix. Apply the [two-product rank barrier](RankBarrier.md) to the same construction with \(Q^{\otimes h}\), using independent tuples as labels. The full trace rank multiplies, giving
\[
 n^h r^h\le 8n^h(pq)^{h/2}.
\]
Take \(h\)-th roots and let \(h\to\infty\). For finite fields this reasoning is applied over an infinite extension and all three ranks stay unchanged.

For \(r>0\), the two-product certificate for normalized legal rank is
\[
 \frac{\min(4^v p,4^{w-v}q)}{n r}
 =\frac{\sqrt{pq}}r G_t(v),\qquad t=\tfrac w2+\tfrac14\log_2(q/p).
\]
Here \(0\le t\le w\), since exchanging two labels increases rank by at most \(n^2\) by slicing. The prefactor is at least one. Hence the dual weights also limit what these two product inequalities alone can certify on any direct sum of such maps, even after capping the profiles at one. An improvement beyond this class would require genuinely stronger rank information at the intermediate widths, or different maps.
