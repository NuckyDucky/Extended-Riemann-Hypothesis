# An exact but unstable inverse for the moving Gaussian window

The **closed cutoff** in the original cylinder window carries an individual label at every prime. Exact observations over real scales recover the labels by taking right limits. Yet a single pair of artificial binary labelings disagrees on almost every prime and stays within a constant times the size of one cutoff jump on **every** late window. Both the exponential rate and the power of \(T\) in this obstruction are sharp.

[Checked edge and inverse](../../../../orb-cylinder/proofs/GaussianEdge.lean) · [Checked balancing lemma](../../../../orb-cylinder/proofs/GaussianBalance.lean) · [Edge log](../../../reports/orb-phase2-29/unexpected/GaussianEdge.log) · [Balancing log](../../../reports/orb-phase2-29/unexpected/GaussianBalance.log)

## Statement

Use the [original shift and support](../../../../liu-cylinder/LiuAverage.lean#L17), [Gaussian](../../../../liu-cylinder/LiuPrime.lean#L31) and [single-prime term](../../../../liu-cylinder/LiuDifference.lean#L12). Write

\[
0<\delta\le1/16,\quad T>0,\quad i\in\mathbb N,\quad i/T\le\delta T,\quad
c=T-i/T,\quad v=\delta^2 T/10^{12},\quad h=\delta T/20000.
\]
\[
W_f(T,i)=\frac1{\sqrt{2\pi v}}
\sum_{|\log p-c|\le h} f(p)\,\log p\, (p^{-1}-p^{-2})
  e^{-(\log p-c)^2/(2v)}.
\]
Define
\[
\alpha=1-\delta-\delta/20000,\qquad
J_\delta(T)=\frac{T}{\sqrt{2\pi v}}e^{-(1250+\alpha)T}.
\]
Here \(h^2/(2v)=1250T\) and \(c-h\ge\alpha T\). For fixed \(\delta\) the order of \(J_\delta\) is \(\sqrt T\,e^{-(1251-\delta-\delta/20000)T}\).

1. **Exact inverse.** For each fixed permitted \(\delta\), all \(W_f(T,i)\) determine every real label \(f(p)\). Data for all sufficiently large real \(T\) determine every sufficiently late label.
2. **Necessary precision.** If \(f\) is the difference of two binary labelings that disagree infinitely often, then
\[
\limsup_{T\to\infty}\max_{0\le i\le\delta T^2}
\frac{|W_f(T,i)|}{J_\delta(T)}\ \ge\ \frac\alpha2 .
\]
3. **Matching upper bound.** There exist two fixed binary labelings \(b,b'\), independent of all the parameters, that agree at most \(O(1+\log^4 X)\) times on primes up to \(X\). Yet for every permitted \(\delta,T,i\) with \(v\ge1\),
\[
|W_b(T,i)-W_{b'}(T,i)|\le C J_\delta(T)
\]
with one absolute constant. The same pair and bound work for the weight with \(p^{-1}\) in place of \(p^{-1}-p^{-2}\), before the fixed degree normalization of [kernel](../../../../liu-cylinder/LiuAverage.lean#L22).

These are statements about the information in the observations for arbitrary binary inputs. They do not assert that either assignment arises from a number field. The lower bound uses observations on a continuum of scales, including the exact value at a boundary. It need not hold on a prescribed subsequence or for one-sided inequalities alone.

## Recovering a label and proving the lower bound

**Lean checks the exact hit, support change, jump, continuous error bound and zero-kernel theorem.** The limiting comparison to \(J_\delta\) below is written.

Put \(L_i(T)=c-h,\ U_i(T)=c+h\). Both increase strictly. For \(x=\log p\) put \(X=x/\alpha,\ i=\lfloor\delta X^2\rfloor,\ \beta=1-\delta/20000\), and
\[
T=\frac{x+\sqrt{x^2+4\beta i}}{2\beta}.
\]
Then \(x=L_i(T)\). The identity
\[
0\le\delta X^2-i=(X-T)(\beta T+\delta X)<1
\]
gives \(T\le X\), \(0\le x-\alpha T<1/T\) and \(i/T\le\delta T\). This index stays legal immediately to the right. Also \(T\ge x/\beta\), so these hits go to infinity with the primes. See [hit](../../../../orb-cylinder/proofs/GaussianEdge.lean#L110).

At the hit, \(p\) belongs to the window. For all sufficiently small \(s>0\) the only change to the finite support is loss of \(p\). In particular a simultaneous prime at the upper edge already belongs at \(T\) and remains at \(T+s\). No exclusion of coincidences is needed. Local finiteness and continuity of every surviving term give [the checked jump](../../../../orb-cylinder/proofs/GaussianEdge.lean#L85)
\[
W_f(T,i)-\lim_{s\downarrow0} W_f(T+s,i)
=\frac{ f(p)\,x (e^{-x}-e^{-2x})\, e^{-1250T}}{\sqrt{2\pi v}}.
\]
The coefficient of \(f(p)\) is positive. This proves exact recovery. [visible](../../../../orb-cylinder/proofs/GaussianEdge.lean#L160) bounds this jump by twice any continuous absolute error envelope valid at the hit and to its right. At a discrepancy prime, the absolute jump divided by \(J_\delta(T)\) equals
\[
(x/T)(1-e^{-x})e^{-(x-\alpha T)}\ \longrightarrow\ \alpha.
\]
At least one side has absolute value at least half the jump. The right limit can be approximated by legal observations with arbitrarily small change in \(J_\delta\). This proves the limsup.

## Building one pair of almost indistinguishable assignments

**Lean checks the finite sign lemma.** The simultaneous construction over all shells and the analytic estimates are written proofs.

For a finite list of \(N\) vectors in \([-1,1]^M\) and a positive integer \(Q\), [moment_signs](../../../../orb-cylinder/proofs/GaussianBalance.lean#L83) gives disjoint index sets \(A,B\) of equal size with
\[
\left|\sum_{a\in A}v_{a,k}-\sum_{b\in B}v_{b,k}\right|
\le N/Q\quad(0\le k<M),\qquad
2^{N-|A|-|B|}\le (2NQ+1)^{M+1}.
\]
It rounds shifted coordinates and counts subset sums, adding a constant coordinate for the sizes. A collision gives opposite signs after removing the intersection. Repeating on the unused indices leaves at most the displayed number of unsigned positions. The combinatorial proof is [partial_signs](../../../../orb-cylinder/proofs/GaussianBalance.lean#L10).

For every integer \(n\ge1\), divide \(n\le\log p<n+1\) into \(n\) half-open cells of length \(1/n\). Pair consecutive primes within each cell, leaving at most one singleton. For a pair with logarithms \(t<t'\), use the vector
\[
v_k=(t-n)^k-(t'-n)^k,\qquad 0\le k<M,\qquad M=4096n,\quad Q=2^M .
\]
Apply the lemma separately to every cell. For its \(A\) pairs give \(b\) the bits \(1,0\) and \(b'\) the bits \(0,1\). Reverse these on \(B\). Give any remaining pair the same bits \(1,0\) in both assignments. Give all singletons, including any initial primes with \(\log p<1\), common bits alternating in global order. This fixes the assignments before choosing any observation.

There are \(N\le e^{n+1}\) pairs per cell, hence \(O(n^2)\) unused pairs there. Summing \(O(n^3)\) exceptional primes per shell gives \(O(1+\log^4 X)\) exceptions up to \(X\). The proportion among primes tends to zero by an elementary bound. Each prime contributes at most \(2k\) to \(\binom{2k}{k}\), since each prime power contributes at most one carry in the factorial valuation formula. Thus \((2k)^{\pi(2k)}\ge\binom{2k}{k}\ge 4^k/(2k+1)\).

### Complete cells

Ignore \(1/\sqrt{2\pi v}\) until the last step. Write
\[
F(t)=t(e^{-t}-e^{-2t})e^{-(t-c)^2/(2v)},\qquad
F(n+z)=\sum_{k\ge0}d_k z^k .
\]
The weighted absolute coefficient sum \(D=\sum_k 2^k|d_k|\) is submultiplicative under products of series. Expanding the exponential factors gives
\[
D\le(n+2)(e^{-n+2}+e^{-2n+4})
 \exp\left(\frac{-(n-c)^2/2+2|n-c|+2}{v}\right)
\le 2e^8(n+2)e^{-n}.
\]
The exponent in the first bound is at most \(4/v\le4\). This argument also covers the kernel with the second exponential deleted. On \(0\le z<1\) the tail from degree \(M\) costs at most \(D2^{-M}\). By the signed moments, a fully observed cell contributes at most
\[
D(N/Q+2N2^{-M})\le6e^9(n+2)2^{-4096n}.
\]
Whenever \(v\ge1\) in the stated range, \(T\ge100\) and a cell meeting the support has \(0.9T\le n\le 2T\). Summing over \(O(T^2)\) cells costs \(O(T^3 2^{-4096(0.9T)})\), which is \(o(T e^{-1251T})\) since \(\log 2>1/2\).

### The two boundary cells

At most two cells are cut. On each observed piece, \(|F'/F|\le 3+h/v\le3+T\) by logarithmic differentiation. Multiplying by the length \(1/n\) gives a bound below 2. At the edge itself \(F\le 2T e^{-(1250+\alpha)T}\). Thus the supremum and total variation on that piece are both bounded by an absolute constant times this edge scale. Every fully observed pair contributes at most the total variation between its two logarithms, because the signs are opposite or both zero. These intervals are disjoint. At most two cut pairs contribute a single endpoint each. Together the boundary pieces cost \(O(T e^{-(1250+\alpha)T})\). Restoring \(1/\sqrt{2\pi v}\) proves the upper bound for the same assignments over the entire family.

## What happens to the ring readings

This consequence is written. Let \(A=W_1,\ S=W_b,\ S'=W_{b'}\). Each of the two sign sequences \(2b-1\) and \(2b'-1\) has bounded prefix sums, since complete pairs cancel and the singletons alternate. On the full support \(F\) is unimodal as its logarithmic derivative is decreasing. Its supremum is \(O(T e^{-\alpha T})\). Summation by parts gives
\[
A-S-S'=O\big((T/\sqrt v)e^{-\alpha T}\big).
\]
The two ring products in [Depth](../../../../liu-cylinder/Depth.md#L21) and [shift_product](../../../../liu-cylinder/LiuRingAnchor.lean#L15) therefore behave differently on this same pair.
\[
S(A-S)-S'(A-S')=(S-S')(A-S-S'),
\]
\[
S(A+2-S)-S'(A+2-S')=(S-S')(2+A-S-S').
\]
The first difference is \(O((T^2/v)e^{-(1250+2\alpha)T})\). The anchored difference is \((2+o(1))(S-S')\), so it preserves the sharp order \(J_\delta\) along a sequence. The anchor fixes the loss of first-order sensitivity near half mass. It does not remove the instability already present in the underlying Gaussian observations.

## Verification scope

The actual Gaussian, term, support and [support existence](../../../../liu-cylinder/LiuAverageField.lean#L14) were inspected through the loaded erh437 profile, its source, related declarations and the private prior index. `Pin.json` records the ordered hardlinked project libraries for the 4.37.0 shared checker. The LiuPrime and LiuAverage source hashes agree between the worktree at fe4b594f and the local loaded source paths. Their compiled objects have SHA-256 prefixes e4ae6a06a4795411 and de3e4ec98547405f. Single-file checks use the original objects in place. No full replay of imported projects is claimed.
