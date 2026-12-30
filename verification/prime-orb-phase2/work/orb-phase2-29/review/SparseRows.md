# Review of the signed even-row inverse

**Pass.** I checked [OddInverse](../unexpected/OddInverse.md), [SparseTest](../unexpected/SparseTest.md), [LiuPrime.Test](../../../../liu-cylinder/LiuPrime.lean#L33), [LiuAverage](../../../../liu-cylinder/LiuAverage.lean#L92) and reran [OddInverse.py](../unexpected/OddInverse.py). The complete log matched. No new Lean run.

- The two formulas for \(A(m)\) and \(F(m)\) handle odd \(m\) correctly because the next integer is even. The largest odd coordinate entering \(E(n)\) is \(2n-1\) with coefficient one. This proves triangularity and uniqueness over the whole odd-index model. The minimax statement requires unrestricted real marks and the indicated row range.
- For \(k=2su\le K\) one has \(M\ge sL\), so none of that level is lost. When \(4U<L^2\), the spacing of the centers exceeds four, preventing overlaps even after final rounding. The squarefree estimate, leading absolute-weight constant and exponent Möbius inversion follow. The latter assumes complete uncut valuations.
- In the Gaussian specialization \(h=\delta T/20000\), the shift range implies all supported primes have log above \(0.9T\) and the rows lie below each square. The thin window changes the prescribed coefficients only. It never changes the full support or the common selector. The low tail is multiplied by at most the absolute coefficient mass. The resulting exponential deficit dominates all polynomial factors for fixed positive \(\delta\). Both frequency quantifiers, the \(C\) adjustment and the allowed per-row noise agree with the source. This is an observation reduction. It supplies no arithmetic bound.

## Two improvements

Let \(C(t)\) count positive \(k\le t\) whose odd part is squarefree, and \(c_*=\prod_{p\text{ odd prime}}(1-p^{-2})=8/\pi^2\). The number of nonzero rows is at most
\[
 C(R)+C(R/4)=\tfrac54 c_*R+O(\sqrt R).
\]
Only multiples of four can supply a second row, since \(k=2u\) has \(s=1\) and remainder zero. Summing the odd squarefree estimate at \(t/2^j\) gives \(C(t)=c_*t+O(\sqrt t)\). Under \(4U<L^2\), disjointness also gives a lower bound \(C(K)\). These are counts for the full odd-index formula.

In the Gaussian application one may use the smaller cutoff \(J=\sigma H\) for any fixed \(0<\sigma\le1\) depending on \(\delta\) with
\[
 \sigma>2\delta/10^6+\sqrt{1-6\delta+4\delta^2/10^{12}}.
\]
Indeed the tail exponent becomes \(-\sigma^2/2+2\sigma\delta/10^6<-1/2+3\delta\), so both directions still hold. For instance \(\sigma=1-(3-2/10^6)\delta\) works by expansion. The number of queries then has exponential coefficient \(2\sigma\delta/10^6\) instead of \(2\delta/10^6\).
