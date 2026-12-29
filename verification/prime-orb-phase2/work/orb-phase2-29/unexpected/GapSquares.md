# Positive readings for the cylinder pair recurrence

**Written mathematics.** The same real input rows give two tests. The first approximates the original signed quadratic to smaller error than its specified decrement scale. The second keeps its eventual directions with a sublinear log cutoff. Both are positive semidefinite for *every* real input, including rows supplied with finite precision. No eventual direction for any particular arithmetic input is asserted.

| At stage \(n\) | largest prime power | highest \(a_l\) | number of weighted real squares | guarantee |
|---|---:|---:|---:|---|
| Original [pair](../../../../liu-cylinder/research/hankel/PairGap.md#L17) | \(2^n\) | \(n\) | signed recurrence | \(G_n\) |
| A | \(2^{\lceil n/4\rceil}\) | \(\lceil n/8\rceil\) | \(1+\lfloor 7n/100\rfloor\) | absolute error \(o((15/16)^n)\) |
| B | \(2^{\lceil T/2\rceil}\) | \(\lceil T/4\rceil\) | \(1+\lfloor T/10\rfloor\) | real limit and eventual directions, recovers transverse radius |

In B take \(T=T_n=\lceil4\sqrt{n\lceil\log_2(n+1)\rceil}\rceil\), \(n\ge1\). The rows \(a_l\) themselves use the original stencil up to \(l+3\). All prime powers in the indicated range remain. B changes the rate of growth away from the real axis. It does not approximate that exponential growth to small absolute error. A and B give asymptotic guarantees without an effective onset. No earlier finite numerical range is transferred.

## Data and implementation

Write \(D(X)=1-25X/4+13X^2-9X^3\), and let
\[
 b_j^{[m]}=64^{-j}\sum_{l=0}^j\binom jl(-9/4)^l a_l^{[m]} .
\]
Use the [finite prime generator](../../../../liu-cylinder/research/hankel/PairGap.md#L7) cut at \(2^m\). Equivalently assume the tail estimate (1) proved below. The infinite moments have an absolutely summable realization with masses \(m_z\) at \(|z|\le1/8\), even moments \(b_j=\sum m_z z^{2j}\) real and odd moments zero. Put \(M=\sum |m_z|\), \(b=\sup|\Im z|\) over nonzero masses. Assume \(b\le9/200\). For the [given lift](../../../../liu-cylinder/research/hankel/PairGap.md#L89) this uses only \(|\Re v|\le1/2\). In fact \(z=\pm iv/(8\sqrt{9/4-v^2})\) is real on the imaginary axis. On a horizontal segment at real coordinate \(u\) its derivative has modulus at most \((9/4)/(8(9/4-u^2)^{3/2})\). Integration gives \(b\le1/(16\sqrt2)<9/200\).

For statements about directions assume the [ArrayData conditions](../../../../liu-cylinder/research/hankel/PairGapDirection.lean#L95) after merging coincident sites. In particular real arrays are positive with two distinct positive sites. In the nonreal case a nonzero mass occurs at height \(-b\), since maximal height is attained with its conjugate. For the actual orbit the site square determines the weight, so coinciding nonzero masses add.

For A put \(U=7n/10,\ m=\lceil n/4\rceil,\ J=\lceil n/8\rceil\). For B put \(U=T,\ m=\lceil T/2\rceil,\ J=\lceil T/4\rceil\). Set \(P=\pi/5,\ t_k=10k,\ N=\lfloor U/10\rfloor\). Form
\[
 F_n(t)=\int_{-1}^1(1-s^2)^n\cos(ts)\,ds,\qquad
 S(t)=\sum_{j=0}^J \frac{(-1)^jt^{2j}}{(2j)!} b_j^{[m]} .
\]
The answer is
\[
 H_n=P^{-1}\sum_{k=-N}^N [F_n(t_k)]_+ S(t_k)^2
       +\boldsymbol1_{\rm B}\, S(0)^2/n .
\]
Here \([x]_+=\max(x,0)\). Combine the equal squares at opposite frequencies. The explicit \(1/n\) addition in B gives a guaranteed real decrement without a lower bound on small pair gaps. It only changes the coefficient at frequency zero.

No numerical integration is needed. In \(F_n\) use the cosine polynomial through degree \(4\lceil U\rceil\), integrate termwise and take the positive part. The absolute error is at most \(2(e/4)^{4\lceil U\rceil}\) by real Taylor remainder. Each integral of \(s^{2j}\) against the weight starts at \(F_n(0)=2\prod_{l=1}^n 2l/(2l+1)\) and successive ratios are \((2j-1)/(2n+2j+1)\) going from \(j-1\) to \(j\). Round \(1/P\) and the nonnegative weights with absolute error at most \(2^{-2\lceil U\rceil}\), keeping them nonnegative. The resulting coefficients are rational. These errors are harmless even after multiplying by \(O((1+U)e^{2bU})\). The same conclusions allow each input \(a_l^{[m]}\) absolute error \(2^{-m}\). Its effect on \(S(t)\) is at most \(2^{-m}\exp(\sqrt{13}|t|/16)\) by the binomial formula. These are allowances for the assembled rows. Evaluating their arithmetic constituents is a separate cost.

## Moving the coefficient contour

For an omitted prime power of size \(q\), its analytic contribution before the stencil is a multiple of
\[
 q^{-2}\frac{\exp((\log q)(3-\sqrt{9-4u})/2)}{\sqrt{9-4u}},
\]
with total log weight at most \(C\log q\) at each integer. Write \(R_m(u)\) for the summed omitted contribution with the sign giving finite minus infinite. On the closed disk \(|u+4|\le5\), the real part of the principal square root is at least \(\sqrt5\). Thus \(\sup|R_m|\ll (m+1)2^{-3m/5}=E_m\) up to a fixed constant, by summing \(\log q/q^{1+3/5}\). The series extends to a neighborhood of this disk by the same argument with slightly smaller exponent.

Cauchy's formula for the stencil and binomial change gives
\[
 b_j^{[m]}-b_j=\frac{1}{2\pi i}\oint_{|u+4|=5}
 R_m(u)D(1/u)\left(\frac{1-9/(4u)}{64}\right)^j\frac{du}{u}.
\]
On that circle \(|1-9/(4u)|=5/4\) exactly. Therefore with \(R=\sqrt5/16\)
\[
 |b_j^{[m]}-b_j|\ll E_m R^{2j}. \tag{1}
\]
This changes the old absolute-value radius \(\sqrt{13}/16\) to \(\sqrt5/16\) before any oscillatory sum is evaluated. In particular the change to a Taylor sum \(S(t)\) is \(O(E_m e^{R|t|})\).

**Even without changing the recurrence**, taking \(m=\lceil n/4\rceil\) and all \(n+1\) rows suffices for \(o((15/16)^n)\) accuracy against the infinite reading. Indeed (1)'s contour represents the error moments by a complex measure of variation \(O(E_m)\) on \(|z|=R\), splitting each square root equally between its signs. For any pair here \(|1-(z-w)^2|\le 1+(\Im(z-w))^2\) by [kernel_sq](../../../../liu-cylinder/research/hankel/PairGapGeometry.lean#L16), since \(|z-w|\le 2R\). The two error terms are
\[
 O\big(M E_m(1+(b+R)^2)^n+ E_m^2(1+4R^2)^n\big).
\]
Both bases after substitution are below \(15/16\). This observation alone gives a smaller cutoff for the unchanged quadratic.

## Why the coefficients are positive

For \(n\ge1\), integration by parts gives
\[
 F_n''+(2n+2)F_n'/t+F_n=0,\qquad
 F_{n+1}=-(2n+2)F_n'/t .
\]
For \(0<t\le n\), \(u=t^{n+1}F_n\) satisfies \(u''=(n(n+1)/t^2-1)u\). It begins positive and increasing, and stays so by convexity up to any putative first zero.

On this interval \(y=-F_n'/F_n\) satisfies
\[
 \frac{t}{2n+3}\le y\le\frac tn,\qquad
 F_n(0)e^{-t^2/(2n)}\le F_n(t)\le F_n(0)e^{-t^2/(4n+6)}. \tag{2}
\]
For the lower slope bound integrate the ODE to get \(-F_n'(t)=t^{-2n-2}\int_0^t s^{2n+2}F_n(s)\,ds\). This proves decrease and then the bound by comparison with \(F_n(t)\). For the upper slope bound \(y\) starts with slope \(1/(2n+3)\) and at \(y=t/n\) has derivative \(1-(2n+2)y/t+y^2<0\), so cannot cross upward. More generally for \(t\le a n,\ 0<a<1\), the same argument gives \(y\le c_a t/n\), where \(c_a=1/(1+\sqrt{1-a^2})\), since \(1-2c_a+a^2c_a^2=0\). Integration proves the exponential bounds. Also \(F_n(0)\gg n^{-1/2}\) by integration over \(|s|\le1/\sqrt{2n}\).

The successive weights have an important direction change. Substituting \(F_n(s)/F_n(t)\ge1+(t^2-s^2)/(4n+6)\) into the integral gives
\[
 \frac{F_{n+1}(t)}{F_n(t)}
 \ge \frac{2n+2}{2n+3}
 \left(1+\frac{t^2}{(2n+3)(2n+5)}\right). \tag{3}
\]
In particular the ratio exceeds \(1+1/n\) for \(4\sqrt n\le t\le n\) and all sufficiently large \(n\).

## A short frequency lattice

For \(N_A=\lfloor7n/100\rfloor\) put
\(K_n(s)=(1-s^2)^n\). Uniformly for \(|d|\le1/4,\ |\Im d|\le9/100\),
\[
 \frac1P\sum_{k=-N_A}^{N_A}F_n(10k)e^{10ikd}
       =K_n(d)+O(\eta^n),\qquad \eta<15/16 . \tag{4}
\]
To see this, the finite sum is exactly the integral over \([-1,1]\) of
\[
 \frac{K_n(s)}P
 \frac{\sin((10N_A+5)(s-d))}{\sin(5(s-d))}.
\]
Split the numerator into the two exponentials divided by \(2i\). Move the positive exponential to the upper half of the ellipse \(s=\cos\theta+(2i/5)\sin\theta\) and the negative one to the lower half, both arcs traversed from \(-1\) to \(1\). For nonreal \(d\) the residues give \(K_n(d+jP)\) for every integer \(j\) with \(d+jP\) inside, each with coefficient one. Indeed the exponential and the derivative of the denominator both have sign \((-1)^j\) there and \(5P=\pi\). The sign on the lower arc compensates its clockwise orientation. Continuity covers real \(d\).

Exactly \(j=0,\pm1\) contribute. For the nearest translates \((P+1/4)^2+(0.09/0.4)^2<1\), and \(2P-1/4>1\) excludes the others. Hence the arc denominators are uniformly bounded away from zero by compactness. The two extra residues have base less than \(0.89\), since \(0.378<|\Re(d\pm P)|<0.879\) and \(|\Im d|\le0.09\). For the arcs write \(v=|\sin\theta|\). Then
\[
 |1-s^2|=v\sqrt{4(2/5)^2+(1-(2/5)^2)^2 v^2}\le1.16v .
\]
The oscillation contributes at most \(O(1)\exp((0.7n)(0.09-0.4v))\). The product has base at most \(1.16 e^{-0.217}<15/16\) since \(v e^{-0.28v}\) increases up to one. This proves (4). The two small extra residues make the coarse step of ten possible.

Write \(S_*(t)=\sum m_z e^{itz}\), real and even by the moment hypotheses, with \(|S_*(t)|\le M e^{b|t|}\). Absolute convergence allows application of (4) to \(d=z-w\). Thus the ideal weighted squares with \(N_A,S_*\) approximate
\(G_n^\infty=\sum m_zm_w K_n(z-w)\)
within \(O(M^2\eta^n)\). The signed pair identity for these data is [pair_eq_full](../../../../liu-cylinder/research/hankel/PairGapSeries.lean#L43).

## A. Absolute accuracy

At \(r=|t|/n\le0.7\) the tail after \(J=\lceil n/8\rceil\) even Taylor terms indexed from zero is bounded by \(C M (er/2)^{n/4}\). Indeed omitted degrees exceed \(n/4\), the terms have ratio at most \(0.35\) and \(l!\ge(l/e)^l\). The ideal weight (2) is \(O(e^{-nr^2/4})\) uniformly. In the cross product with \(S_*\) the exponent per \(n\) is at most
\[
 \tfrac14\log(er/2)-r^2/4+0.045r\le -0.103,
\]
and for the square it is at most \(\frac12\log(er/2)-r^2/4\le-0.147\), both maximized at \(r=0.7\). At zero the tail vanishes.

Each remaining error in \(S\) is bounded by \(O((n+1)e^{-cn+D|t|})\). For (1) use \((c,D)=(0.15\log 2,\sqrt5/16)\), for input rounding use \((c,D)=(0.25\log 2,\sqrt{13}/16)\). Completing the square against (2) bounds the cross and square exponents by
\[
 (D+0.045)^2-c,\qquad 4D^2-2c .
\]
Both are strictly below \(\log(15/16)\) for each error. Use the sum of squares bound on the square of the total error. The polynomial factors, including \(2N_A+1\), preserve little-o. Hence \(H_n-G_n^\infty=o((15/16)^n)\). Since [error_limit](../../../../liu-cylinder/research/hankel/PairGapRecurrence.lean#L84) gives the same for the original cutoff under its bounded sequence and dyadic error hypotheses, \(H_n-G_n=o((15/16)^n)\) as well. For the stated prime generator one can also apply the contour bound at \(m=n\) directly. Under the array hypotheses this is exactly the error input of [adjacent_iff](../../../../liu-cylinder/research/hankel/PairGapDirection.lean#L109).

## B. A sublinear log cutoff

For sufficiently large \(n\), \(T_n\le0.7n\), so (2) applies throughout. Replacing the practical B by its ideal version with the same frequencies and zero-frequency addition, exact weights and \(S_*\) costs \(O(e^{-cT_n})\) for some \(c>0\). Indeed the Taylor error is \(O((e/4)^{T/2})\) by the same ratio argument, the contour error is \(O((1+T)e^{-(0.3\log 2-R)T})\), and the input rounding error is \(O(e^{-(0.5\log 2-\sqrt{13}/16)T})\). Each decay exponent exceeds \(b\le0.045\). Hence multiplication by \(S_*\), summation, and weight rounding preserve exponential decay.

**Real case.** By (2) and (4), omitting frequencies above \(T_n\) from A's ideal sum costs at most
\(O(n\exp(-T_n^2/(4n+6)))=O(n^{-3})\)
for real sites. Therefore
\[
 H_n=G_n^\infty+S_*(0)^2/n+O(n^{-3}).
\]
Every term of \(G_n^\infty\) decreases weakly for positive real masses. Since \(S_*(0)>0\), the explicit decrement \(S_*(0)^2/(n(n+1))\) beats the two errors. Thus B eventually strictly decreases and converges to the same positive limit \(\sum m_z^2\) as the original reading, by dominated convergence on the merged atoms.

**Nonreal case.** Fix \(0<\epsilon<1\). For every sufficiently large \(n\) some frequency \((1-\epsilon)T_n\le10k\le T_n\) satisfies
\[
 |S_*(10k)|\ge c_0 e^{10bk},\qquad c_0>0.
\]
Indeed \(e^{-10bk}S_*(10k)=\sum_{\Im z=-b}m_z e^{10ik\Re z}+o(1)\) by dominated convergence. Multiply by the conjugate phase of any one nonzero bottom atom and average over the indicated block. Its length tends to infinity. Distinct bottom sites have distinct phases since \(10|\Re(z-w)|\le2.5<2\pi\). Every other geometric progression averages to zero uniformly in the initial index, and absolute summability justifies passage through the sum. The selected mass survives. This also handles infinitely many extremal sites and needs no effective phase separation.

The ideal B sum at step \(n+1\) retains every old frequency, and new contributions are nonnegative. By (3) all old terms with \(t\ge4\sqrt n\) in absolute frequency increase by at least \(1/n\) times their value. By (2) the selected frequency alone therefore gains at least
\[
 c_1 n^{-3/2}\exp\!\left(2b(1-\epsilon)T_n-T_n^2/(2n)\right).
\]
All possible losses below \(4\sqrt n\), including the zero-frequency addition, total \(O((1+\sqrt n)e^{8b\sqrt n})\). The gain dominates these and the implementation errors because \(T_n/\sqrt n\to\infty\), \(T_n^2/n=O(\log n)\). This proves eventual strict increase without assuming that individual phase samples avoid cancellation.

Finally the same selected term and the trivial upper bound \(O((1+T_n)e^{2bT_n})\) give
\[
 \lim_{n\to\infty}\frac{\log H_n}{2T_n}=b .
\]
Here one sends \(\epsilon\) to zero after taking a lower limit. This also holds for the real case with positive limit. Thus B retains the transverse radius even though it changes the nonreal growth rate.

## A rank check and a finite example

Linear order in A is necessary for uniform quadratic approximation, even on positive real even measures of mass one. Suppose a quadratic in linear measurements agrees with \(G_n^\infty\) to uniform absolute error \(O((15/16)^n)\) there. Set \(a=49/100,\ L=\lfloor an/10\rfloor,\ q=2L+1,\ h=P/q,\ p=\lfloor q/(8P)\rfloor\), and take the real sites \(x_j=jh,\ -p\le j\le p\). By (4) their kernel matrix equals a nonnegative Fourier Gram matrix up to operator error \(O(q\eta^n)\). Keeping just the frequencies \(|k|\le L\), (2) and orthogonality of the \(q\)-point Fourier matrix give the lower eigenvalue bound
\[
 \frac{q}{P}F_n(0)e^{-c_a a^2 n/2}-O(q\eta^n).
\]
Indeed the columns for these sites are distinct modulo \(q\), and \(10L\le an\) permits the refined slope bound following (2). Grouping opposite sites into unit-mass even pairs, including the singleton at zero, loses at most a factor two in the lower bound by the squared Euclidean norm of the embedding. The candidate quadratic on these \(p+1\) measures must be entrywise accurate to \(O((15/16)^n)\) by testing each and each pair's midpoint. Its operator error is thus \(O(q(15/16)^n)\), smaller than that lower bound since \(c_a a^2/2<0.0642<\log(16/15)\). Hence it needs at least \(p+1\sim49n/(800\pi)\) linear measurements. This applies to a uniform approximation problem. It gives no lower bound for one fixed arithmetic array.

The [rational check](GapSquares.py) evaluates A on three artificial two-orbit arrays, including an imaginary extreme and a signed cancellation example. In the run at \(n=320\) all 23 retained weights were positive and the largest absolute error divided by \((15/16)^{320}\) was below \(0.0007\). This tests the polynomial and its normalization on exact full moments. It does not simulate the prime cutoff.

## Evidence and scope

These proofs use the [moment stencil](../../../../liu-cylinder/research/hankel/PrimeComparison.md#L28), [signed lift](../../../../liu-cylinder/research/hankel/PairGapOrbit.lean#L25) and [ladder](../../../../liu-cylinder/research/hankel/PairGapRecurrence.lean#L10) with their displayed normalizations. The general [cylinder reading](../../../../liu-cylinder/Cylinder.md#L5) also distinguishes recovering a weighted observable from proving its arithmetic inequality. Here the inputs are the actual signed moment rows, without an assumption resolving the direction.

The existing Lean 4.37.0 joint replay pin includes joint-project20/lib entries verified by matching file identity and SHA256 to cylinder-thesis-437/check. MCP erh437 records pair_eq_full as 2574889 and finite_criterion as 2574893. Its bounded full audit of the latter gave standard axioms with graph truncated at 4,999 nodes. No independent dependency claim follows. The contour, positivity and shorter cutoffs are written results here. No new Lean build was run.

| Existing module | SHA256 |
|---|---|
| PairGapSeries | a7564626770915eefce827e234151b73b2a4a0a98694b103a9c83628e8034636 |
| PairGapRecurrence | 9ac6363d26534c71b5f7e3b9f58e5eefcde35fc87e426c576a305f1d06ee26be |
| PairGapDirection | ed70bd24dffa233e0c38bf9efbfc5ea4c3f11c8adc6bf256a5fbcef287d3e448 |
| PairGapCut | 7fec0a23ca75f4e269682da30f98f87cf805edb08ab7b9c29e5f3a8719ab3bb3 |
