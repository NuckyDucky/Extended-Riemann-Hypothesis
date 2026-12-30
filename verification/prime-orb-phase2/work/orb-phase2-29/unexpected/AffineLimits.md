# Sharpness of the two sample counts

**Written constructions.** In [the comparison](AffineProbe.md), the only coefficient input is a uniform log bound. The following obstructions already use real prime positions and the alphabet \(c_p\in\{0,8\log p,-16\log p\}\). The assignment is artificial. No field distribution is asserted. All windows use the convention \(x/2\le p<x\), and
\[
A=\int_{e^U}^{e^V}D(x)_+\,x^{-3/2}\,dx,\qquad
D(x)=\sum_{x/2\le p<x}c_p .
\]
The [elementary count](Records.md#elementary-lower-count) supplies \(\gg X/\log X\) primes in \((X,2X)\) for large integer \(X\).

## Shorter lists can miss exponentially large area

Fix \(0<\beta<1/4\) and choose \(\beta<\gamma<1/4\). We construct a single assignment with large area on every fixed relative width at every sufficiently late start. Yet, for a suitable fixed positive \(\delta\), almost all lists of size at most \(e^{\beta V}\) miss its positive pulses. This applies to uniform points and, under the grid condition below, to the affine rule of [the comparison](AffineProbe.md).

For each sufficiently large \(X=4^n\), partition \((X,2X]\) into \(\lceil X^\gamma\rceil\) intervals of equal length. One interval \(I_X\) contains \(\gg X^{1-\gamma}/\log X\) primes. Choose \(m\gg X^{1-\gamma}/\log X\) with at least \(2m\) such primes. Give its first \(m\) primes the positive mark. Give following primes the negative mark until the cumulative contribution is nonpositive. This takes at most \(m\) more primes because \(16\log X>8\log(2X)\). The final residual has size \(\le16\log(2X)\). All other primes carry zero.

On \(I_X\), the lower boundary sees the preceding empty dyadic band. The upper half of the block of positive primes spans at least \(m/2-O(1)\) units of \(x\), with score \(\gg m\log X\). Thus this one pulse contributes at least
\[
c\,m^2\log X/X^{3/2}\ \gg\ X^{1/2-2\gamma}/\log X .
\]
For any fixed \(\delta>0\), take the largest \(4^n\) with \(2X\le e^V\). Eventually that whole band lies in \([e^U,e^V]\) and \(X>e^V/8\). Thus the positive area has a strictly positive lower exponential rate, even after taking the infimum over fixed positive widths.

Outside the intervals \(I_X\) and \(2I_X\), the shell sees only entire pulses or none. At most two bands can meet the shell, so \(|g(u)|\ll V e^{-U/2}\) there. In \([U,V]\) the exceptional set in log coordinates is a union of \(O(1+H)\) intervals with total length \(O(e^{-\gamma U})\), by the geometric series. Choose \(\delta>0\) so small that \(\beta(1+\delta)<\gamma\). For at most \(e^{\beta V}\) uniform log samples the expected number of exceptional hits tends to zero, with no independence assumption. The same bound holds when the **mean counting measure** of the list equals its size times the uniform log measure.

For the affine square grid the expected number is at most
\[
O\big(q e^{-\gamma U}/H+(1+H)/q\big).
\]
Indeed each grid point occurs in a fraction \(1/q\) of the lists, and counting a mesh interval costs at most one extra grid point. This tends to zero for \(q/(1+H)\to\infty,\ q\le e^{\beta V}\), including every positive exponential sampling rate below \(1/4\) with any fixed polynomial factor after slightly enlarging \(\beta\). For a smaller \(q\) this particular grid estimate may not tend to zero. With the indicated hypotheses, a fraction tending to one has \(Z=o(1)\) and the bounded average \(G\) tends to one. The quarter exponent is therefore sharp in this family. No lower bound is claimed for unrestricted algorithms or probes that encode a whole interval.

## A deterministic positive-part oracle can need the square-root count

Here the task is to estimate one band's area from point queries of \(g_+\). Take \([U,V]=[\log X,\log(2X)]\). The coefficient bound gives an upper estimate from the \(O(\sqrt X)\) square-endpoint readings in [the comparison](AffineProbe.md) with \(O(\log X)\) additive loss. For any \(0\le\beta<1/2\), a deterministic procedure with at most \(X^\beta\) queries can receive exactly the same answers on zero data and on data of area \(\gg X^{1/2-\beta}/\log X\).

Follow the all-zero transcript. Its query points partition the band into at most \(1+X^\beta\) gaps. Discard primes exactly at a query. There remain \(\gg X/\log X\) primes. Work from left to right, with every coefficient outside \((X,2X)\) zero, so the shell on this band is just the running prefix. Maintain the cumulative score at gap boundaries in \([-16\log(2X),0]\). In any gap with \(n_j\ge32\) primes, give its first \(m_j=\lfloor n_j/2\rfloor\) primes the positive mark and then use the negative mark until the prefix returns to the designated interval. This is possible by the same comparison as above. The remaining primes and all smaller gaps have zero marks.

Every query receives exactly zero after taking the positive part, so even adaptive choices are consistent. On the latter half of the positive group the prefix is \(\gg m_j\log X\), since the initial deficit is at most \(16\log(2X)\). The span is \(\gg m_j\) by integral spacing. The small gaps cost at most \(32(1+X^\beta)\) primes, so \(\sum m_j\gg X/\log X\). By Cauchy–Schwarz the total contribution is
\[
\gg\frac{\log X}{X^{3/2}}\sum m_j^2
\ \gg\ \frac{\sqrt X}{(1+X^\beta)\log X}.
\]
This last pair of inputs can depend on the band and deterministic procedure. The first construction instead fixes one assignment before sampling and works across infinitely many bands. These are different quantifiers. The deterministic argument uses positive-part observations, since an exact signed value may reveal the small residual.
