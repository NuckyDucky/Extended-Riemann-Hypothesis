# Sharp occupancy bounds and an improved height estimate

These are written arguments. [CheckProfiles.py](CheckProfiles.py) checks finite instances exactly, with results. No Lean builds were run for this note.

## The sharp supremum

Set \(q=1/4\), \(x_i\in\mathbb N\), \(0\le i\le w\), \(\sum_i x_i\le w\). Use \(F(s)=\sum_i x_i 2^{-|s-2i|}\). Over all widths and such profiles the supremum of \(\min_s F(s)\) is

* \(11/12\) for even integer scales, and also for all integer scales in \([0,2w]\).
* \(\sqrt7/3\) for real scales in the same range, and also for scales \(w\pm\log_2 M\) with any integer \(1\le M\le 2^w\).

### Upper bound

Increase the total to \(w\). A hole means a zero. If a positive run between two holes contains two surplus units beyond its baseline of ones, move one surplus to each bounding hole. On a boundary run move one surplus to its single bounding hole if available. All formerly occupied sites stay occupied. At every surviving hole the mass on each side separately cannot decrease. Indeed all changed positions lie on the same side, and the nearer added unit has at least four times the weight of either removed unit. Iterate until no move is possible. Then boundary runs have no surplus and each internal run has at most one.

At the first hole \(h\) the left contribution \(A\) is at most \(1/3\). In every right prefix of length \(l\) the mass is at most \(l+1\), since doubles are separated by holes. Starting at length \(D\), the distance to the last hole, this becomes \(l\) by counting all interior surpluses against the other holes. Pad by zeros beyond the boundary. Summing prefixes against \((1-q)q^l\) gives
\[
 B\le 7/12-q^D \quad(D\ge1).
\]
For a lone hole both sides cost at most \(1/3\). Thus the first hole gives the even upper bound. These estimates apply to the original profile at this same surviving hole.

For the improved scales reflect if needed so the first hole is at least as far from the midpoint as the last. Then \(P=2^{w-2h}\ge2^D\). If \(h=0\), use its center. Otherwise put \(y_*=\sqrt7/2\), \(M=\lfloor P y_*\rfloor\), \(y=M/P\), \(s=w-\log_2 M=2h-\log_2 y\). This is admissible and \(1\le y<2\). Therefore
\[
 F(s)=Ay+B/y \le \sqrt7/3+
 \frac{(y-y_*)^2/3-4^{-D}}{y}<\sqrt7/3.
\]

### Matching construction

For each positive integer \(K\) put \(L=2K\). Build a finite sequence of integer gaps at least two beginning with \(L\) copies of \(L+2\) and ending with \(L\) copies of two. Require that every length \(2j\le L\) consecutive block has its first and last \(j\) entries summing to within one of each other. Extend on both sides by the corresponding constant gaps.

Here is an elementary construction. Take a prime \(Q>L(L+1)/2\). For integers \(t\) descending from \((L+2)Q\) to \(2Q\), use the periodic word
\[
 d_t(i)=\lfloor(i+1)t/Q\rfloor-\lfloor it/Q\rfloor.
\]
Any two equal-length subwords of one word have sums differing by at most one by telescoping. Adjacent words have a common length-\(L\) block. Choose \(p\in[0,Q-1]\) such that \(\lfloor(jt+p)/Q\rfloor=\lfloor(j(t-1)+p)/Q\rfloor\) for every \(0\le j\le L\). Each \(j\) excludes exactly \(j\) residues. Each word can start at phase \(p\) by invertibility modulo \(Q\), or is constant if \(Q\mid t\) or \(Q\mid t-1\) as appropriate. Join the two words along the common block, leaving at least \(L\) further letters between joins by periodicity. Every block of length at most \(L\) lies in some single periodic word. This proves the requirement.

Write \(h_{i+1}-h_i=d_i\) for these gaps, starting at \(h_0=0\), with the finite part ending at \(h_n\). First use the doubly infinite sequence of ones with a zero at each \(h_i\) and a two at each \(h_i+1\). At the hole \(h_i\), left and right contributions have the form
\[
 A=1/3+a,\quad B=7/12-b,\qquad
 a=(1-q)\sum_{j\ge1}q^{h_i-h_{i-j}-1},\quad
 b=(1-q)\sum_{j\ge1}q^{h_{i+j}-h_i}.
\]
The first \(K\) summands of \(a\) dominate the corresponding ones of \(b\) by the block property. Thus \(b-a\le16^{-K}/20\) and \(b\le1/20\). In particular \(A+B\ge11/12-16^{-K}/20\) and \(AB\ge7/36-16^{-K}/60\), since \(B>1/3\). On either interval from the hole to an adjacent occupied center, the cost is \(Ay+B/y\) for \(1/4\le y\le4\), hence at least \(2\sqrt{AB}\). The midpoint on the left has cost \(2A+B/2\ge23/24-16^{-K}/40\), and on the right the adjacent double alone contributes one. Between occupied centers the two endpoint terms alone give at least one throughout.

For a finite profile use the segment from \(-L\) to \(h_n-1\), then a single central zero at \(h_n\), then the reflected segment. There is one more zero than double, giving total \(w\). Around every left hole, including the center, the finite sequence agrees with the infinite construction within distance \(L\), since the terminal gaps are two. The change to either side contribution is at most \(2\sum_{d>L}q^d=(2/3)16^{-K}\). Reflection covers the rest. The preceding estimates therefore tend to the asserted limits. The example \(1102102012011\) already has minimum even value \(926085/1048576>13/15\).

## Height implications

At scale \(s\) the rectangle equation count divided by the number \(n=NM\) of variables is bounded by \(F(s)\) with \(x_i\) the number of terms with \(v=i\), using \(u+v\le w\). The dyadic result therefore suffices for \(C=33\) with the existing scale lemma. Arbitrary integer subset sizes give \(C=23\) by the same simple interval count.

A stronger written argument gives **\(C=8\) for \(w\ge128\)**. Put \(\rho=\sqrt7/3\), take the integer \(M\) above and reflect the tensor as necessary. Let \(p=2^u,\ z=2^v\). In one column let \(R=\min(z^2,M^2p^2)\), \(c=R/n\). Its rectangular equation matrix \(W\) factors through the intermediate labels \((i,t,b)\) using face 1 first. The first matrix has Frobenius norm at most \(\sqrt{NMpz}\). For the \(z^2\) choice the second matrix uses face 2 repeated over \(t\), with norm at most \(\sqrt{p z^2 M}\). For the \(M^2p^2\) choice it uses face 4 repeated over \(i,b\), with norm at most \(\sqrt{p^2 z M^2}\). The sum of singular values is at most the product of the Frobenius norms by singular vectors and Cauchy–Schwarz. Divide by \(R\). The average singular value is at most \(pM\sqrt{N/z}\) or \(z\sqrt{N/(Mp)}\) respectively. In either case \(pz\le N\) gives the common bound \(N^{3/4}M^{1/4} c^{-3/4}\le N c^{-3/4}\).

Let \(X\) be uniform on the integer box of height \(H=N^8\). The discrete entropy of \(WX\) in bits equals the differential entropy after adding independent uniform unit-cube noise. In left singular coordinates the variances become \((1+H(H+2)\sigma_i^2)/12\). The Gaussian entropy upper bound follows by comparison with the product normal density of those means and variances, integrating \(u\log u-u+1\ge0\). Hence entropy per row is at most
\[
 \log_2\!\left(\sqrt{2\pi e/12}\,(1+(H+1)N c^{-3/4})\right)
 \le (8+1)w+3+\tfrac34\log_2(1/c)
\]
by concavity of log and the singular value bound. Add over terms by entropy subadditivity. Since \(\sum c\le\rho\), appending the slack to make a probability vector bounds \(\sum c\log_2(1/c)\le\log_2(w+1)\) for \(r\le w\). The joint entropy per variable is at most \((9w+3)\rho+\tfrac34\log_2(w+1)<8w\) for \(w\ge128\) (check at 128 and compare derivatives thereafter). Thus two masks collide. Their difference yields the same nonzero integer test by choosing its surviving coordinate. This still covers linear lengths.

## Independent private-residue check

I checked [the argument](../simultaneous/Simultaneous.md) against the triangular order lemma in [the Lean source](../simultaneous/PrimeOrbPrivateResidue29.lean). I found no mathematical error. Off-diagonal inputs are counted in original coordinates and the diagonal vertex labels agree under both cuts. Reversing the acyclic order puts the required zeros above the diagonal modulo the private gcd. The positive modulus proof works for zero divisors. The zero-gcd case uses triangular rank only on nonzero diagonals. The shortest residue walk omits maximum-magnitude generators, so the final correction has its own coordinate. The bound \(mB/b+b-1\le mB\) follows from \((b-1)(mB-b)\ge0\), and the other coefficients together cost at most \(b/g-1\). The graph averaging and correction remain written arguments.

A sharpening is available. Remove zero-weight vertices and all arcs between distinct strongly connected components. In a random order keep each vertex if it precedes all outgoing neighbors **or** all incoming neighbors. A retained directed cycle is impossible because its latest vertex has both an earlier successor and predecessor. The retention probability is
\[
 p_x=(1+d_x^+)^{-1}+(1+d_x^-)^{-1}-(1+|N_x^+\cup N_x^-|)^{-1}.
\]
Thus \(\sum_x p_x w_x\le\lambda R\) within the column. In the weighted Cauchy estimate replace each arc count by \(\sum_x (p_x^{-1}-1)\), which is at most the old count and vanishes for acyclic graphs. This improvement still leaves dense bidirectional cases.
