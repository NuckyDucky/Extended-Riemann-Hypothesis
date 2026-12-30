# Fixed summaries versus fresh row queries

These are written proofs extending [the Gaussian construction](Gaussian.md) and using the [checked even row identity](../../../../orb-cylinder/proofs/EarlyBand.lean#L20). A fixed observation budget and a chosen query have different quantifiers. The distinction persists even when the observations are nonlinear and adaptively chosen within a dyadic band.

## A deterministic obstruction

For every \(n\ge1\), prescribe any deterministic procedure on binary prime labels from \(2^n<p\le2^{n+1}\) whose entire record has at most \(2^{B(n)}\) possible outcomes, with \(B(n)\) polynomially bounded. The procedures may differ arbitrarily by band. The record includes all information retained about that band, including any answers that determine adaptive choices. Each procedure reads its own band only.

**Claim.** There are two fixed assignments producing identical records in every band and agreeing on at most \(O(\sqrt X\,(1+\log X)^C)\) primes through \(X\), for some fixed \(C\). Their original Gaussian readings still differ by \(O(J_\delta(T))\) simultaneously on every allowed shift and every \(T\) with \(v\ge1\), in the notation of [Gaussian.md](Gaussian.md). Thus deterministic band-local summaries using polynomially many **total bits per band** cannot guarantee a robust inverse for arbitrary binary inputs or correctly answer all possible adjacent queries chosen after storage. The number of summaries alone is insufficient for this bound. A single unrestricted binary fraction can hold every bit of a finite band. The pair may depend on the prescribed procedures. The result places no such restriction on a continuum of new exact measurements, a mark supplied from an external template, or joint procedures that span multiple bands.

### A large record class has two nearly opposite words

Let \(F\subset\{0,1\}^N\) have size at least \(2^{N-b}\). Then two members have Hamming distance at least
\[
N-\sqrt{2Nb\log2}.
\]
For a self-contained proof, sample a uniform member \(X\) of \(F\) one coordinate at a time. Let \(p_j\) be the conditional probability of a one after the preceding bits. The product of the selected conditional probabilities is \(1/|F|\), so taking negative logarithms and averaging gives
\[
\sum_j \mathbb E[-p_j\log p_j-(1-p_j)\log(1-p_j)]=\log |F|.
\]
Use \(0\log0=0\). The deficit from \(\log2\) at a coordinate is at least \(2(p_j-1/2)^2\), by the second derivative \(1/[p(1-p)]\ge4\) and continuity at the endpoints. Generate \(X_j=\mathbf 1_{U_j<p_j}\) with independent uniform \(U_j\). Compared with \(Z_j=\mathbf1_{U_j<1/2}\), the expected number of disagreements is \(\sum_j\mathbb E|p_j-1/2|\le\sqrt{Nb\log2/2}\). Generate a second member \(Y\) by the same sequential rule with \(1-U_j\) in place of \(U_j\), using the conditional probabilities for its own prefix. It obeys the same bound relative to the complement of \(Z\). The triangle inequality proves the claim in expectation, hence for at least one pair.

### Include the Gaussian approximation in the record

In band \(n\), divide the log interval \((n\log2,(n+1)\log2]\) into \(n\) equal cells. Pair consecutive primes within each cell and assign one bit zero and one bit one to each pair. Let the \(N\) available pair orientations be the coordinates of a word. Fix any leftover singleton bits, for example alternating globally between singletons. There are at most \(n\) singletons per band.

Set \(M=4096(n+1),\,Q=2^M\). Append to each word's prescribed record, for every cell and \(0\le k<M\), the integer
\[
\left\lfloor Q\sum_{p\ \mathrm{in\ cell}} b(p)(\log p-n\log2)^k\right\rfloor .
\]
Each coordinate is bounded by \(Q\,2^{n+1}\), since the displacement is in \([0,1]\). This adds only \(O(n^3)\) bits to the record. Some class has size at least \(2^{N-B(n)-O(n^3)}\). The word estimate shows that in that class two assignments agree on at most
\[
n+O\big(\sqrt{2^n(B(n)+n^3)}\big)
\]
prime labels. For \(N=0\) use identical assignments. Summing over all bands meeting \([1,X]\), including the last possibly incomplete band, gives the asserted exceptional count. Use either common label at 2.

In a complete cell each signed moment difference is at most \(1/Q\). The absolute power-series estimate of [Gaussian.md](Gaussian.md#complete-cells) applies with expansion point \(n\log2\). The tail at \(0\le z\le\log2\) costs at most \(D2^{-M}\) per prime, with \(D\le 2e^8(n\log2+2)2^{-n}\). Thus the cell contributes \(O((n+1)2^{-M})\) before the common Gaussian normalization. For any cell intersecting the support, \(n\log2\ge0.9T\), so the complete cells are negligible compared with the prescribed jump size. In each cut cell complete pairs still have opposite differences or both zero. Its width is \((\log2)/n\le1/(n\log2)\). The [same variation bound](Gaussian.md#the-two-boundary-cells) applies exactly. The implied estimate is independent of the particular procedures.

## Fresh row queries detect a fixed disagreement

Now fix two assignments as in the claim **before** drawing the queries. In a dyadic band \(X<p\le2X\) with \(X\) large, there are \(\gg X/\log X\) primes by the elementary argument below. The exceptional bound just proved is \(o(X/\log X)\), so at least \(cX/\log X\) of those bits differ for an absolute \(c>0\) and all sufficiently large \(X\).

For \(P\) the band and \(x_q\) a binary label, let \(R_x\) denote the original decoded row with that mark. Pick \(n\) uniformly in \(0,\ldots,X-1\) and compare the two streams' contrasts \(R_x(n+1)-R_x(n)\). If \(X<2n+1\le2X\) is prime, the contrast is its label. In every other position it is zero, because the only possible newly entering even prime would be 2, outside the band. Thus each comparison detects disagreement with probability at least \(c/\log X\). No oracle for picking a random prime is required. Independent repetitions give failure probability at most \(\exp(-kc/\log X)\) after \(k\) queries. Per-stream contrast error below \(1/4\) is enough to compare at threshold \(1/2\). This is a test of two streams or one stream against a known reference. It does not reconstruct every label. A whole dyadic band can be chosen inside any sufficiently late log window since \(2h\ge2\log2\) for \(v\ge1\).

### Elementary lower count

The central binomial coefficient \(C_X\) has \(\log C_X\ge X\log4-\log(2X+1)\). Each prime at most \(\sqrt{2X}\) contributes at most \(\log(2X)\), by counting at most one carry for each prime power in the factorial valuation. Primes larger than that but at most \(2X/3\) contribute in total at most \((2X/3)\log4\) by the [existing psi bound](../../../../liu-cylinder/LiuAverageFactorial.lean#L60). Primes \(2X/3<p\le X\) contribute zero since \(\lfloor2X/p\rfloor=2\) and \(\lfloor X/p\rfloor=1\) for large \(X\). The remaining log contribution is at least \(X\log4/3-\sqrt{2X}\log(2X)-\log(2X+1)\). Dividing by \(\log(2X)\) gives the stated lower count.

The deterministic theorem fixes the procedures first and constructs an adverse pair. The random test fixes the pair first and samples fresh positions. Its query count and output precision do not bound the cost of computing a decoded row.
