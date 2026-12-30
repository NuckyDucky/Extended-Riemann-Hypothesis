# Single-center alternatives with signed quaternion integration

These written results change what can be formed **before summing over primes**. The [mesh interpolation theorem](MeshTilt.md) instead uses the original scalar data at multiple centers. The [one-center lower bound](PrimeBarrier.md) has neither extension.

## One early window, simultaneous marks

Let \(t=2^k,\ 1\le r\le k\), and take odd primes \(t/2^r<p\le t\) with \(t<p^2\). Assign arbitrary signed real weights \(x_p\). Set
\[
 b_j(p)=v_p\binom{2^{k-j}}{2^{k-j-1}}=\lfloor t/(2^j p)\rfloor\bmod2,
 \qquad 0\le j<r .
\]
The [carry formula](../../../../liu-cylinder/LiuAveragePhase.lean#L107) makes these the \(r\) bits of the nonzero integer \(\lfloor t/p\rfloor\). Thus \(s_p=\sum b_j(p)\in\{1,\ldots,r\}\). For the full Gaussian support one can take \(t\) the first power of two at least \(e^{c+h}\), then \(r\) the smallest positive integer with \(t/2^r<e^{c-h}\). This costs \(r\le 2h/\log 2+2\) carry positions. The factor-two rounding of \(t\) is within the early range of [the obstruction](PrimeBarrier.md) at late scales.

For \(1\le m\le\lfloor(r+1)/2\rfloor\), use the ordered product of unit quaternions
\[
 U_{m,p}=\prod_{j=0}^{r-1}\exp(\mathbf i\,\pi m b_j(p)/(r+1)),\qquad
 g_{m,p}=\tfrac14\|U_{m,p}\mathbf j-\mathbf j U_{m,p}\|^2
        =\sin^2(\pi m s_p/(r+1)).
\]
All phase factors share an axis, so their order is immaterial. The transverse \(\mathbf j\) supplies the commutator, using \(\mathbf i\mathbf j=-\mathbf j\mathbf i\). A zero word would have zero response for every \(m\).

Use one existing [ordered rectangle product](../../../../orb-cylinder/proofs/PrimeOrbQuaternionProduct29.lean#L69) with horizontal inputs \(g_{m,p}\) and vertical marks \(x_p\), closing each prime's rectangle before the next. Its quadratic coefficient has \(\mathbf k\) coordinate \(\sqrt3 F_m\) with \(F_m=\sum_p g_{m,p}x_p\), by [ink](../../../../liu-cylinder/research/hankel/PaintBlock.lean#L15). Put \(d_m=2\) unless \(2m=r+1\), in which case put \(d_m=1\). Then
\[
 \boxed{\displaystyle\sum_p x_p=\frac{2}{r+1}\sum_{m=1}^{\lfloor(r+1)/2\rfloor}d_m F_m .}
\]
Indeed \(\sum_{m=0}^r e^{2\pi\mathbf i m s/(r+1)}=0\) for \(1\le s\le r\). Taking real parts and pairing opposite frequencies proves the identity. Nonnegative coefficients sum to \(2r/(r+1)<2\), giving error less than \(2\epsilon\) if each measured \(F_m\) has error at most \(\epsilon>0\).

Thus \(\lceil r/2\rceil\) quadratic readings give the exact sum. One can use \(x_p\) equal to the desired signed Gaussian density including the factor \((1-1/p)/2\), or use the original signed row weights and halve the answer with an \(O_\delta(T^{3/2}e^{-0.9T})\) correction. Taking \(F_m\) requires applying all carry bits to the **same prime**. Individual sums of those bits do not supply the commutator masks. The bit and product counts inside a single reading and the cost of accessing all primes are separate from the number of final scalar observations.

## Optimality of the rotation count and degree

Within scalar masks \(g_\alpha(s)=\sin^2(\alpha s)\) with arbitrary real angles, the count \(\lceil r/2\rceil\) is optimal if all counts \(s=1,\ldots,r\) are possible. In fact each fixed linear combination of \(d\) such masks gives a matrix \([g(i-j)]_{0\le i,j\le r}\) of rank at most \(1+2d\). Expand each cosine of a difference into two separated terms, sharing the constant term across all angles. Unit response away from zero and zero response at zero would give the all-ones matrix minus the identity, rank \(r+1\), smallest singular value one. Even error strictly below \(1/r\) at each nonzero count preserves invertibility by the maximum absolute row sum of the symmetric error matrix. This proves the lower bound. For unrestricted signed marks and exact linear observations, any procedure recovering the total on all inputs must have the constant vector in the row span, by the kernel criterion. The same applies along the zero transcript of an exact deterministic adaptive procedure.

There is also a degree cost for **arbitrary** polynomial masks in the \(r\) bits, if each vanishes on the zero word and all nonzero words occur. Every polynomial of degree below \(r\) has zero alternating sum on the Boolean cube, by pairing a missing variable in each monomial. The response one off zero and zero at zero has alternating sum of modulus one. Hence the pointwise worst error is at least \(1/(2^r-1)\). This is sharp, since adding an error of modulus \(1/(2^r-1)\) with alternating signs on all nonzero words cancels the alternating sum and removes the top multilinear coefficient. Quadratic integration in the two rectangle inputs does not imply quadratic dependence on the initial carry bits.

The complete word family really occurs on primes in the full interval \((t/2^r,t]\) for large \(t\) with \(2^r\le t^{1/200}\). Each \(1\le a<2^r\) requires a prime in \((t/(a+1),t/a]\). The length is at least \(t^{0.99}\), and the lower endpoint tends to infinity. The same [short-interval theorem](https://arxiv.org/pdf/2405.20552#page=2) as in [the prime obstruction](PrimeBarrier.md) applies to a subinterval of length the lower endpoint to the power \(0.95\). In a Gaussian support the outer rounded dyadic band can be larger than the actual prime set. For a complete word example use an **inner** dyadic interval contained in that support and labels there. The lower statement concerns the chosen \(r\) bits and complete word hypothesis.

## A fixed analytic tilt without simultaneous products

With larger endpoints, a distinct single-center option is to ask for the original rows with just one changed weight, \(x_p\mapsto(p-1)x_p\). For \(J=\lfloor3T/(2\log2)\rfloor\) use the endpoints \(2^j,\ 1\le j\le J\), and take the weighted sum with coefficients \(2^{-j-1}\). By [binary truncation](MeshTilt.md#proof), the resulting multiplier is \(\tfrac12(p-1)2^{-J}\lfloor2^J/p\rfloor\), within \(p\,2^{-J-1}\) of the desired density \((1-1/p)/2\). With the original absolute Gaussian bounds the error is \(O_\delta(T^{3/2}e^{(-1/2+\delta/20000)T})\). The coefficient sum is below \(1/2\), although the inputs can now be exponentially large, still requiring \(O_\delta(T)\) bits to reach the cylinder tolerance. [MeshTilt.md](MeshTilt.md) dispenses with this change by using other allowed shifts at the same \(T\).

## Source checks

The [ordered-product source](../../../../orb-cylinder/proofs/PrimeOrbQuaternionProduct29.lean#L69) and [Lean log](../../../reports/orb-phase2-29/simultaneous/quaternion/PrimeOrbQuaternionProduct29-2.log) are part of the earlier shared work. The loaded project pin records a loaded build without independent replay. Its PrimeOrbQuaternionProduct29.olean is hardlinked to the object with SHA256 a12437d4af220154c92e7b4549377916453fb401151de98e2c5921586ab036db. The rotations and rank conclusions are written deductions.

## Finite example

For \(t=2^{20},r=5\), the five primes \(524309,349529,209717,116531,61681\) realize the five single-bit words. The prime \(32771\) realizes all five ones. Thus the unweighted carry sums are \((1,1,1,1,1)\) for either list, while the integrated rotations recover totals five and one. The [finite check](PrimeRead.py) verifies primality and bit patterns with integers, then tests the rotation sum on all 31 nonzero words numerically. See the log.
