# Sparse signed rows for the original Gaussian test

**Written reduction.** The [odd-index inverse](OddInverse.md) converts the original Gaussian prime sum test into an equivalent test of a fixed signed combination of the painted even rows. One common selector still works for every shift. At fixed \(0<\delta\le1/16\) and sufficiently large \(T\), the number of readings per shift is
\[
 O\big(\exp(2\delta T/10^6)\big)
\]
with \(O_\delta(T)\) bits per reading. This is a count of queries given access to the specified rows. It leaves the arithmetic inequality, the cost of computing each row, the size of the selector and the phase precision for decoding individual binomial coefficients separate. The signed combination loses the positivity of [box averaging](../../../../liu-cylinder/LiuAverage.lean#L136).

## Data and statement

Fix a number field \(K\) of degree \(d\), an allowed mesh shift \(i\ge0\) integral with \(i/T\le\delta T\), and put
\[
 c=T-i/T,\quad v=\delta^2 T/10^{12},\quad H=\delta T/10^6,\quad h=50H,\quad
 \varepsilon=\exp((-1/2+3\delta)T).
\]
Take the **full** prime support \(P=\{p:|\log p-c|\le h\}\), and any \(D\) for which \(p\mid D\) exactly at the splitting primes of this set. The [selector_spec](../../../../liu-cylinder/LiuAverage.lean#L206) construction works for all shifts simultaneously. With \(\theta=\sqrt2/4\), put
\[
 x_p=\frac{1-\theta\,{\bf1}_{p\mid D}}{1-\theta/d}\frac{\log p}{p}
         \frac{\exp(-(\log p-c)^2/(2v))}{\sqrt{2\pi v}},\qquad
 M=\frac12\sum_{p\in P}x_p(1-1/p).
\]
These are precisely [coeff and mass_eq](../../../../liu-cylinder/LiuAverage.lean#L92). Write \(E(n)\) for [paintRow](../../../../liu-cylinder/LiuAverage.lean#L25) at the original \(d,D,\delta,T,i,P\). For all the rows used here, [paint_eq](../../../../liu-cylinder/LiuAverage.lean#L122) identifies this with \(\sum_{p\in P}x_p v_p\binom{2n}{n}\). In fact \(\log p>0.9T\) throughout the full support while \(2n\le e^{c+h}+1<e^{1.1T}\) for large \(T\).

For \(J=H\) or \(J=h\), let \(L_J\) be the smallest odd integer at least \(e^{c-J}\), \(U_J=\lfloor e^{c+J}\rfloor\). Use the weights of [the inverse](OddInverse.md#explicit-rows-and-cost) at \(L_J,U_J\) and put
\[
 Z_J=\tfrac12\sum_n w_n E(n).
\]
Only the row numbers and coefficients depend on these smaller endpoints. The input to every reading retains the full prime set \(P\), including the low tail.

* For \(J=h\), \(2 Z_h=\sum_{p\in P}x_p\) **exactly**. In particular \(0\le Z_h-M\le e^{-0.9T} Z_h\).
* For \(J=H\), \(\lvert Z_H-M\rvert=o_\delta(\varepsilon)\) uniformly in the shift, degree, field and valid selector. The same absolute error conclusion holds for the full choice \(J=h\).
* The [original Test](../../../../liu-cylinder/LiuPrime.lean#L33) is therefore equivalent, for each field, to
\[
 \exists^{\rm freq}\delta\to0^+,\quad \exists C,\quad
 \exists^{\rm freq} T\to\infty,\quad
 \exists D,\quad \forall i\in\mathbb N,\quad i/T\le\delta T
 \ \Longrightarrow\
 \exists P\ {\rm with\ full\ support\ and\ valid}\ D,\qquad
 Z_H\le\tfrac12+C\varepsilon .
\]
Here one may impose \(0<\delta\le1/16\) and a sufficiently large lower cutoff on \(T\) depending on \(\delta\). One can fix \(D\) to the displayed selector function and drop its existential quantifier. The coefficient list is prescribed by \(\delta,T,i\). In both directions increase \(C\) by one after discarding a bounded initial interval of \(T\). No simultaneous choice of \(T\) across different \(\delta\) is used.

## Tail proof and precision

For either choice of \(J\), the ratio \(R=\lfloor(U_J-1)/(L_J-1)\rfloor\le2 e^{2J}\) at late scales. Thus the number of queries is \(\le3e^{2J}\) and the coefficient sum \(W=\sum |w_n|\) is \(O((1+J)e^{2J})\). All row indices are at most \(\lceil U_J/2\rceil\). They are far below the original [box length](../../../../liu-cylinder/LiuAverage.lean#L16) \(\lceil8 e^{3T/2}\rceil\).

Since the splitting multiplier ratio is at most two, \(\log p\le1.1T\) and \(\sum_{m\le e^{1.1T}}1/m\le1+1.1T\), we have
\[
 \sum_{p\in P}|x_p|=O_\delta(T^{3/2}),\quad
 \sum_{\substack{p\in P\\|\log p-c|>H}}|x_p|=O_\delta(T^{3/2}e^{-T/2}).
\]
The exponent follows from \(H^2/(2v)=T/2\). The same bounds hold for arbitrary complex marks replacing the multiplier ratio with a function of modulus at most two, with \(M\) then defined from those marks. All carry entries have absolute value at most one by [carry_eq](../../../../liu-cylinder/LiuAveragePhase.lean#L107). On primes in \([L_H,U_H]\) the signed combination of entries is exactly one. On all other primes it has modulus at most \(W\). Consequently
\[
 |Z_H-M|\le \tfrac12(1+W)\sum_{|\log p-c|>H,\ p\in P}|x_p|
       +\tfrac12 e^{-0.9T}\sum_{p\in P}|x_p|
 =O_\delta(T^{5/2}e^{(-1/2+2\delta/10^6)T}+T^{3/2}e^{-0.9T}).
\]
Both terms are \(o_\delta(\varepsilon)\). For the full support the first term is absent and exact recovery of the undivided sum follows. No estimate on the distribution of primes is used.

If each input has absolute error \(\le\varepsilon/(1+W)\), the error in \(Z_J\) is at most \(\varepsilon/2\). Each row has modulus \(O_\delta(T^{3/2})\), so ordinary fixed-point inputs can use at most
\[
 ((1/2-3\delta)T+2J)/\log 2+O_\delta(\log T)
\]
bits each, including the integer part. Integer coefficients and a final division by two permit exact accumulation of the rounded values. The equivalence persists for any fixed admissible rounding rule. At most \(1+\delta T^2\) shifts are required. The total query count for fixed \(\delta\) still has an exponential upper bound. For any prescribed \(\eta>0\), restricting to a small enough neighborhood of \(0^+\) allows an \(e^{\eta T}\) total bit budget for the row readings on the selected meshes. The represented integer \(D\) and the cost of providing measurements are outside that budget.

## Evidence and scope

The [existing target](../../../../liu-cylinder/LiuAverage.lean#L225) uses a positive average with an existential start for each shift. [LiuParity.recovery](../../../../liu-cylinder/LiuParity.lean#L80) uses all endpoint parities. [LiuChecksum.primeWindow](../../../../liu-cylinder/LiuChecksum.lean#L71) uses differences including odd neighbors. [sieve_factor](../../../../liu-cylinder/LiuAverageAngularSieve.lean#L30) changes the factorial object to remove small primes. The signed inverse here keeps the input objects and allows negative coefficients. The result identifies the finite observations needed by a prescribed test, while [the finite transcript obstruction](Records.md) has arbitrary later queries on unknown labels.

The checked interface comes from the shared erh437 pin at revision d5ae7949103f0147ef65308906aa8228525d6e9a524d36320c08011b0071d2fb. The two source copies of [LiuAverage](../../../../liu-cylinder/LiuAverage.lean) and [the release version](../../../../liu-cylinder/LiuAverage.lean) have SHA256 3408cfcf8ba0f59053a3810f0b16d66d47d41b1d5dc875218b4edae106dc804c. The pinned file in joint-project20/lib and the revision-audit counterpart are the same hardlink identity, SHA256 de3e4ec98547405f63bdd4feab20efa16a35e5b472218b6136ddd4c3d731bf48. MCP loaded occurrence 2559229 identifies paint_eq. Its bounded full traversal truncated, so no dependency independence claim is inferred from that traversal. The sparse derivation is a written proof with independent finite integer comparisons. No new Lean build or arithmetic estimate was used.
