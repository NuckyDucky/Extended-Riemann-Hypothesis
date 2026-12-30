# Review and a shorter inverse argument for sharp atoms

Written review of [SharpAtoms](../SharpAtoms.md), [Normal](../Normal.md) and [Atoms](../Atoms.md). The atom bound with leading constant \(1/(\sigma\sqrt{2\pi})\), the stated real support result and the constant for the menu all check. For the earlier overlap and local limit arguments see [Matching](Matching.md).

* Centering the phases is exact on integer columns. Uniform convergence on a fixed frequency interval suffices for the sharp upper bound because Hölder integrates both Gaussian majorants with the same \(1/(n\sqrt m)\) scale. The extra exponential errors are uniform even at \(m=n^4\). A real mark can be projected onto a nonzero integer array on the same support while preserving every original zero.
* In the inverse argument \(B\in[1,3/2]\), so \(B+\beta\le4\). The selected intersection retains at least half the original set for \(J\) steps, and \(n^{-\delta J}\le n^{-6}\) forces termination. The Fejér lower bound gives a positive proportion on the order of \(\chi\) of the first \(L\) multiples. The smoothing error \(O_J(\log H/H)\) is below the required Fourier threshold.
* The small integer substitute preserves every needed relation. Equality of frequencies needs coefficients at most \(2H\), and comparing frequency divided by its chosen multiple needs at most \(2LH\). No uniform bound on the original parameter vector is being assumed. Bessel, the bound on denominators of candidate ratios and the divisor count yield at most \(O(n^{o(1)}/(\chi^4\tau L))=n^{\beta+4\delta+o(1)}\) ratios. Counting the substitute vectors is necessary and costs \(n^{O_\delta(1)}\).
* In a fixed rational subspace one can choose the spanning equations first and take one admissible solution conditioned only on them. If the other equations are spanned they must vanish on that chosen solution as well. The \(2^r p_0^{r-k}\) estimate is valid. The last two exponent calculations, including the small-\(b\) refinement, have the claimed strict slack.

## A pair of short arcs

For nonzero integers \(p,q\) define \(E(p,u)=\{t\in\mathbb T:\|pt\|\le u\}\), with \(0<u\le1/2\). Write \(P=|p|/\gcd(p,q)\), \(Q=|q|/\gcd(p,q)\). Then
\[
 |E(p,u)\cap E(q,v)|\le C\left(uv+\min(u/P,v/Q)\right).
 \tag{1}
\]
Cancel the common divisor by measure preservation. The differences between centers \(i/P-j/Q\) run once through the \(PQ\) equally spaced points modulo one. At most \(1+2(Qu+Pv)\) pairs can meet, each on a set of length at most \(2\min(u/P,v/Q)\). This gives (1).

Here is a shorter proof of the main inverse estimate sufficient for the leading real support threshold. Use the notation \(B,D,\beta,\gamma\) of SharpAtoms, including \(r/8\le m\le(\gamma-\eta)r\). The trivial fixed-subspace argument now handles \(P(f)\le n^{-2B+\delta}\), because \(x=m/r\le\gamma-\eta\le1/2\) gives
\[
 Dx-(2B-\delta)(1-x)\le -D\eta+\delta .
\]
Thus for the remaining bins one may use \(\beta\le B-\delta/2\), with the same \(2\delta\) tolerance on their upper endpoints. On the set of frequencies \(T\) of measure at least \(n^{-B-\beta}/2\) where \(D(t)^2\le C\log n/n^2\), all but \(\epsilon m\) coefficients satisfy
\[
 |E(f_i,\Delta)\cap T|\ge 3|T|/4,\qquad
 \Delta=C_\epsilon\sqrt{\log n}\,n^{-B}.
\]
This is the integrated bound of SharpAtoms. For any two such coefficients the common measure is at least \(|T|/2\), and \(\Delta^2=o(|T|)\). Thus (1) bounds the reduced numerator and denominator of their ratio by \(n^{\beta+o(1)}\).

Even choosing all these ratios independently relative to one fixed coefficient costs only \(n^{(2\beta+o(1))m}\) alternatives, with \(\epsilon m+1\) free coordinates including the scale. This suffices since \(x\le1/2\) makes \(2\beta x-\beta\le0\). The remaining error in the counting exponent is \(O(\epsilon+\delta)+o(1)\), absorbed by the \(-D\eta\) term. The main support result and leading constant therefore need only the elementary intersection bound.

One can also attain the better exponent \(\beta\) for this range. If every pairwise ratio in a finite set of nonzero integers has reduced height at most \(H\), choose an extremal pair \(q_1/q_0=A/B'\) with \(A\) of maximal absolute value \(H_0\le H\), reversing if needed. Let \(x/y=q/q_0\) be any other reduced ratio. Set \(u=\gcd(x,A)\) and \(v=\gcd(y,B')\). Then \(\gcd(xB',yA)=uv\) by coprimality in each ratio. By the height bound for \(q/q_1\), one has \(|y|H_0/(uv)\le H_0\). Thus \(|y|/v\le u\), while \(|x|/u\le H_0/u\). At most \(O(H_0)\) ratios are possible for each divisor pair. The whole alphabet has size \(H^{1+o(1)}\) as \(H\to\infty\), with \(O(H^2)\) possible extremal ratios. This explains the stronger counting rate without a bound on the original coefficients. The supplied successive-intersection argument has a broader range, useful above \(x=1/2\).

## A moving anchor for all support sizes

The single-arc proof in [HeightSupport](../HeightSupport.md) gives a uniform estimate with no height assumption. Let \(1\le m\le n^4\), take any primitive integer vector \(f\) of support \(m\), and set \(\sigma=4/9\). Then
\[
 P(f)=\frac{1+o(1)}{\sigma\sqrt{2\pi}\,n\|f\|_2}
       +O\left(\frac1{n^2\sqrt m}\right). \tag{2}
\]
Here \(P(f)\) may be either the zero probability or the largest atom. The uniform relative error in the main term arises from the Gaussian approximation. The additive error bounds the entire contribution of other arcs.

Put \(A=\{t:\|t\|\le1/(2\|f\|_\infty)\}\). For \(0<\Delta\le1/4\), write \(T=\{t:D(t)\le\Delta\}\). Then
\[
 |T\setminus A|\le C\Delta^2/\sqrt m.
\]
Indeed if \(|T|\le K\Delta^2/\sqrt m\), this holds immediately. Otherwise, at every \(t\in T\), at least \(3m/4\) indices satisfy \(\|tf_j\|\le2\Delta/\sqrt m\). Hence at most \(m/2\) indices satisfy this on less than half of \(T\). At **each** such \(t\), choose an index \(j\) satisfying this pointwise and on at least half of \(T\). The choice is allowed to vary.

For each \(i\) on the support write \(f_i/f_j=h/k\) in lowest terms. Since \(E(f_i,\Delta)\) contains all of \(T\), (1) gives
\[
 |h|\ll\Delta/|T|,\qquad |k|\ll\Delta/(\sqrt m\,|T|).
\]
Here the product of the two tolerances is \(2\Delta^2/\sqrt m\), small enough relative to \(|T|\) upon taking \(K\) large. If \(z_i\) denotes the nearest integer to \(tf_i\) in a common lift, then
\[
 |kz_i-hz_j|\le |k|\Delta+2|h|\Delta/\sqrt m
 \ll \Delta^2/(\sqrt m\,|T|)<1.
\]
All nearest integers are proportional to \(f\). Primitivity makes the factor an integer, proving \(\|t\|\le\Delta/\|f\|_2\), so \(T\subset A\).

Integrate the global Gaussian majorant of [Atoms](../Atoms.md) outside \(A\). Writing \(z=c n^2 D(t)^2\), use \(e^{-z}=\int_z^\infty e^{-u}du\). Up to \(u=c n^2/16\), the sublevel estimate gives an integral bounded by
\[
 \frac C{n^2\sqrt m}\int_0^\infty u e^{-u}\,du.
\]
The rest is exponentially small, as are the additive errors of Atoms. On \(A\) one has \(D(t)=\|t\|\|f\|_2\), so the centered scaled interval \(v=2\pi\sigma n\|f\|_2 t\) covers \([-\pi\sigma n,\pi\sigma n]\) and has length at most \(2\pi\sigma n\sqrt m\). The uniform projection estimate in [Normal](../Normal.md) and Gaussian domination there give the main term in (2) both for the integral and for its absolute-value upper bound. Fourier inversion gives (2).

The order of the extra-arc term is necessary at every \(2\le m\le n^4\). Use any \(m\) distinct cells with coefficients \(1,H,\ldots,H\), where \(H>n^2\) can be arbitrarily large. The first cell is bounded by \(n^2\), so its count and the sum of the others must both vanish. For these two sums the joint characteristic bound in [Atoms](../Atoms.md) is
\[
 e^{-cn^2(\|u\|^2+(m-1)\|v\|^2)}+O(e^{-ca}).
\]
Their unit coefficient vectors are orthogonal. Uniform Gaussian projection convergence and integration after scaling by \(2\pi\sigma n\) and \(2\pi\sigma n\sqrt{m-1}\) therefore give joint probability \((1+o(1))/(2\pi\sigma^2 n^2\sqrt{m-1})\). This proof works even if many cells use the same physical labels.

Consequently for any \(m\le M\le n^4\) and \(R=M/m=o(n^2)\), on a fixed \(m\)-support the number of rational directions with \(P(f)\ge c_0/(n\sqrt M)\) is at most
\[
 (C\sqrt R)^m. \tag{3}
\]
Indeed the primitive integer representatives have norm at most \(C\sqrt M\), so [the lattice ball estimate](Menus.md) applies. Here \(C\) can depend on \(c_0>0\).

## Two consequences

1. **Real support with the same precision as ternary support.** For the original \(r\to\infty,\ r\le n\) model, with high probability every nonzero real null has support at least \(\gamma r-O(r/w+1)\). Use the integer reduction on the same support and the small-support exclusion as in SharpAtoms. For \(P(f)\le n^{-B-0.1}\), the original subspace argument applies with fixed \(\delta=\varepsilon=0.001\). Its small-atom exponent is at most \(-1/2+o(1)\). The intermediate exponent with \(x\le\gamma\) has upper bound \(-0.1(1-x)+8\delta+4\varepsilon+o(1)<-0.03\), allowing the specified bins to start with \(\beta\ge0.1\).

   For the remaining atoms group them by \(P(f)\asymp 2^{-t}/(n\sqrt r)\) at integral \(0\le t\le0.1w+1\), with the top constant adjusted using the scalar bound and \(m\ge r/8\). Use (3) at \(M=4^t r\), so \(M/m\le Cn^{0.2}\). There are at most \((C2^{t})^m\) directions on each support. The logarithm of the union probability in base two for this \(t,m\) is at most
   \[
    m(4w-\log_2 r)-r(w+\tfrac12\log_2 r)
      -(r-m)t+O(r).
   \]
   Since \(m\le\gamma r\le r/2\), the \(t\) sum costs a bounded factor. For \(m\le\gamma r-Kr/w\) with sufficiently large fixed \(K\), summing over \(m\) still gives \(o(1)\). The [positive upper construction](Matching.md) proves a corresponding upper bound.

2. **Real menu sizes for much larger lists.** The full lower bound of [LargeMenus](LargeMenus.md), including the \(\tfrac12\log_2(s/r)\) correction, holds for unrestricted real marks as well. Use the tiny-support exclusion there, leaving \(m\ge r/12\). On \(m\le c s\), count the integer directions with \(P(f)\ge1/(n\sqrt s)\) using (3), since \(s/m\le12w/J\). Including supports, the logarithm of the count is at most
   \[
    m\left(\log_2(N/m)+O(1)+\tfrac12\log_2(s/m)\right).
   \]
   Since \(N/s=J2^{J-1}\), this is at most \(rw/2\) for every such \(m\) by choosing \(c\) sufficiently small, using \(x\log(1/x)\to0\). A union bound with \((C/n)^r\) excludes all such integer nulls with high probability. A real null with at least this large an atom projects to an integer one of the same support with at least that atom, preserving every zero. All remaining preselected marks have probability at most \(C/(n\sqrt s)\) per column, either by their smaller atom or by their larger support. This proves the desired menu lower bound.

## Second-order support

The sharper [HeightSupport](../HeightSupport.md) argument for \(r\le n\) checks as written. The single-arc step there is valid already with its fixed anchor in that range. Extending the primitive weighted upper sum to all coefficient vectors after the pointwise probability estimate is legitimate. The Laplace ratio is uniform for \(t\) in a compact interval inside \((1,\infty)\). On the lower construction, maximizing the truncated sum gives \(y\mathbb E j^2=t/2\), the type entropy in the note, and a positive proportion of unit coefficients. A unique target hit of prescribed value fixes scaling. The costs of that prescription and of rounding the type are \(o(r)\) in bits after counting the \(s/n^2\) proportion of supports.

The logarithmic multiplicity cap only adds fixed powers of \(\log s\) in the interpolation radius and preserves the stated relative \(o(1/s)\) estimate. For larger overlaps a fixed coefficient pair repeated \(\gg_K s\) times and one independent pair suffice. The integral-change-of-variables step works for every nonzero determinant because the induced map of tori sends Haar measure to Haar measure. The overlap exponent has upper bound \(-1/4+o(1)\) in the indicated range. Finally the ceiling in the formula matters when \(r/w\) is small, but the log-probability margin is still of order \(\epsilon r\), as needed. No new Lean verification is claimed.
