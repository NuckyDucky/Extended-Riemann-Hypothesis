# The constant in the cost of a preselected list of marks

Keep the independent balanced uniform ternary law of [Menu](Menu.md), with \(r\to\infty\), \(r\le n=2^w\), and \(\sigma=4/9\). Write
\[
 \gamma=\frac{w+\frac12\log_2r}{4w-\log_2r}.
\]
For any fixed desired success probability strictly between zero and one the least menu size satisfies
\[
 \boxed{\displaystyle \frac{M^{1/r}}{n\sqrt r}=\sigma\sqrt{2\pi\gamma}+o(1).}
\]
The lower bound allows real marks. Positive indicators of physical matchings attain the upper bound, with target pairing one. In particular the constant at \(r=n\) is \(4\sqrt\pi/9\). A fixed multiplicative increase in the base above the displayed threshold gives success probability tending to one. A fixed multiplicative decrease forces success probability tending to zero.

## A uniform sharp point estimate

For a nonzero integer mark \(f\) of support size \(m\),
\[
 \sup_z\Pr(\langle f,L\rangle=z)\le\frac{1+o(1)}{\sigma n\sqrt{2\pi m}},
 \tag{1}
\]
uniformly for \(1\le m\le n^4\) and with no coefficient bound. Write \(D(t)^2=\sum_j\|t f_j\|_{\mathbb R/\mathbb Z}^2\), using distances to the nearest integer. In Fourier inversion on \(0\le t<1\), use the centered mod-one vector of phases. This is exact since \(L\) is integral.

Where \(nD(t)\le R\) for fixed \(R\), [uniform projection convergence](Normal.md) gives an upper bound on the absolute integrand of
\((1+o_R(1))\exp(-2\pi^2\sigma^2 n^2D(t)^2)\).
Indeed take the centered vector divided by its norm as the unit coefficient array, and use characteristic convergence on the fixed compact interval. At zero the statement is immediate.

On the complement use [the global square estimate](Atoms.md), bounded by
\(O(e^{-ca})+ e^{-cR^2/2}\exp(-c n^2 D(t)^2/2)\).
For either Gaussian majorant Hölder over the \(m\) nonzero coefficients gives
\[
 \int_0^1 e^{-b n^2D(t)^2}dt
 \le\int_{-1/2}^{1/2}e^{-b n^2m t^2}dt
 \le\frac{\sqrt{\pi/b}}{n\sqrt m}.
\]
Take \(n\to\infty\) and then \(R\to\infty\). This proves (1). It holds for a real mark by projection of its rational span as in [Atoms](Atoms.md). The leading constant is attained by positive matchings by [the local limit calculation](Normal.md).

## The extra issue with real coefficients

There are infinitely many rational directions on any support of at least two cells. We prove the stronger fact
\[
 \Pr(\exists f\in\mathbb R^{n^4}\setminus\{0\},\
     f\perp L_1,\ldots,L_r,\quad
     |\mathop{\mathrm{supp}}\nolimits f|\le(\gamma-\eta)r)=o(1)
 \tag{2}
\]
for every fixed \(0<\eta<1/8\). The condition of a nonzero target pairing has been dropped. The upper bound in [Normal](Normal.md) then identifies the leading minimum support for arbitrary real nulls as well as for integer tests.

Write \(\alpha=\log_n r\), \(B=1+\alpha/2\), \(D=4-\alpha\), so \(B/D=\gamma\le1/2\). We may suppose \(r/8\le m\le(\gamma-\eta)r\) by the tiny-support argument in [Menu](Menu.md). A rational homogeneous system with a real null on a given support has an integer null with the same support, by rational row reduction and avoidance of finitely many proper hyperplanes.

## An inverse estimate by successive intersections

For an integer mark \(f\), let \(P(f)\) be the maximum probability of a zero over the allowed orientations of one column. This number is unchanged by scaling the mark. In this subsection take \(r/8\le m\le r\), \(0<\delta<1/10\), and \(0<\varepsilon<1/10\). Suppose
\[
 P(f)\ge n^{-B-\beta},\qquad 0\le\beta\le B+1.
\]
On the specified support of size \(m\), the possible arrays belong to a union of linear subspaces of dimension at most \(\varepsilon m+O_\delta(1)\). The number of subspaces is bounded by
\[
 2^m n^{O_\delta(1)} \big(n^{\beta+6\delta+o(1)}\big)^m .
 \tag{3}
\]
Here the family includes the choice of unspecified positions. The bound is independent of the heights of \(f\).

Use the global Fourier estimate to obtain a subset \(T\) of the circle of measure at least \(\tau=n^{-B-\beta}/2\), on which \(D(t)^2\le C\log n/n^2\). Indeed choose \(C\) so large that outside this set the absolute characteristic function is less than \(n^{-5}\). Put
\(\Delta=C_{\delta,\varepsilon}\sqrt{\log n}\, n^{-B}\),
and \(E_q=\{t:\|qt\|\le\Delta\}\).
Except at \(\varepsilon m\) positions the event \(E_{f_j}\) holds for at least a fraction \(1-1/(2J)\) of \(T\), where \(J=\lceil 6/\delta\rceil\). This follows by integrating \(D(t)^2\) over \(T\) and increasing \(C_{\delta,\varepsilon}\). Call the other positions exceptional.

Start with the full circle \(S\). While some nonexceptional coefficient \(q\) has \(|S\cap E_q|<\chi |S|\), \(\chi=n^{-\delta}\), intersect \(S\) with \(E_q\).
This stops with fewer than \(J\) conditions. Otherwise their intersection would have measure at most \(\chi^J<\tau/2\), while at least half of \(T\) remains. Thus \(|S|\ge\tau/2\). Write \(p=(p_1,\ldots,p_j)\) for the chosen integers. Let \(\nu\) be normalized measure on \(S\), and \(L=\lfloor1/(4\Delta)\rfloor\). For every nonexceptional \(q\) we have \(\nu(E_q)\ge\chi\). The Fejér kernel
\[
 F_L(x)=L^{-1}\left|\sum_{k=0}^{L-1}e^{2\pi\mathrm i kx}\right|^2
\]
is at least \(cL\) for \(\|x\|\le\Delta\) by projection onto the bisector of the arc of phases. Integrate its Fourier series at \(qt\) against \(\nu\). Since \(L\chi\to\infty\), at least \(c_0\chi L\) distinct \(1\le d\le L\) satisfy
\[
   |\widehat{\mathbf 1_S}(dq)|\ge c_0\chi |S|
   \tag{4}
\]
for an absolute \(c_0>0\). Here every Fourier coefficient of \(\nu\) has modulus at most one.

### Compressing the short relations

It is important to bound both the size of a coefficient alphabet and the number of possible alphabets, since the \(p_i\) have no size bound.

Let \(H=n^{16}\). Smooth the indicator of \(\|x\|\le\Delta\) by convolution with \(F_H\), and call the resulting trigonometric polynomial \(g\). It lies in \([0,1]\) and differs from the indicator by \(O(\log H/H)\) in \(L^1\). Indeed translation by \(y\) costs at most \(4\|y\|\) in this norm and \(F_H(y)\le\min(H,1/(4H\|y\|^2))\) by the geometric series. Thus
\[
  P_p(t)=\prod_{i=1}^j g(p_i t)
\]
differs from the indicator of \(S\) in \(L^1\) by at most \(O_J(\log H/H)\), using integer measure preservation and telescoping. Its Fourier support lies in the sums \(u\cdot p\) with \(\|u\|_\infty\le H\).

Replace \(p\) temporarily by an integer vector \(p'\) of size \(n^{O_\delta(1)}\) preserving exactly the zero relations \(u\cdot p=0\) for \(\|u\|_\infty\le 2LH\). To construct it, take the kernel of a maximal independent sublist of the true relations in this box. The kernel contains \(p\). It has an integer basis over the rationals of polynomial height by solving with minors, since its ambient dimension is bounded. In this basis choose integer coefficients in the range zero to the number of vectors in the box. Each false relation excludes at most one choice for one of the coefficients given the others, so the union cannot exclude the entire grid. In particular no \(p_i'\) vanishes.

Coincidences of the frequencies \(u\cdot p\) are therefore unchanged at \(p'\), with the same Fourier coefficients, including the integral \(I\) of the polynomial. Here \(I=(1+o(1))|S|\), since \(\tau\ge n^{-4}/2\). Form the set \(\Sigma'\) of nonzero frequencies of \(P_{p'}\) with coefficient modulus at least \(c_0\chi I/2\). Its size is at most \(C/(\chi^2\tau)\) by Bessel and \(P_{p'}^2\le P_{p'}\). For each frequency use the lexicographically first representing \(u\) in the box \(\|u\|_\infty\le H\).

For each \(d\) in (4), the original frequency \(dq\) is in the support of \(P_p\) above this threshold and equals some \(u_d\cdot p\). The ratios
\[
 q'=(u_d\cdot p')/d
\]
coincide for all these \(d\), by cross multiplication and preservation of the short relations. Thus \(q'\) is a nonzero rational with at least \(c_0\chi L\) multiples \(d q'\) in \(\Sigma'\) for \(1\le d\le L\). Conversely, for any such \(q'\) the first qualifying \(d\) and representative \(u\) specify the linear form \(u\cdot p/d\) to use. For \(q'\) obtained from a genuine entry this form equals \(q\), again by the reverse direction of short relation preservation.

The reduced denominator of a candidate \(q'\) is at most \(1/(c_0\chi)\), as it divides every qualifying \(d\). Its absolute numerator divides each corresponding nonzero \(|d q'|\). Each of these frequencies is polynomially bounded, so has \(n^{o(1)}\) divisors. For completeness, for any fixed \(\zeta>0\) bound \(k+1\le p^{\zeta k}\) for sufficiently large primes \(p\), allowing a constant per smaller prime. This proves the divisor estimate.

Counting incidences with \(\Sigma'\) now gives at most
\[
 \frac{|\Sigma'|\,n^{o(1)}}{c_0^2\chi^2 L}
 \le n^{\beta+4\delta+o(1)}
\]
candidate linear forms. There are \(n^{O_\delta(1)}\) possible vectors \(p'\), hence at most that many alphabets. Choose the exceptional positions and one linear form per remaining position. Allowing arbitrary values of the \(j\) parameters and of the exceptional entries proves (3).

## Counting the remaining equations

In a fixed subspace of dimension at most \(k\le r\), the probability of a nonzero null with \(P(f)\le p_0\) is at most \(2^r p_0^{r-k}\). Here one may impose any further deterministic conditions on the possible witnesses. On the event in question choose at most \(k\) column equations spanning all the equations restricted to the subspace. For a proposed choice, condition only on those columns. Fix one admissible nonzero solution of them if any. On the event that the choice spans, this particular solution also solves all the remaining equations. Independence bounds the probability by \(p_0^{r-k}\). Sum over the choices. The original random data have finite range, so there is no measurability issue.

For the extremely small atoms \(P(f)\le n^{-2B-1}\) apply this directly with \(k=m\). There are at most \(n^{(D+o(1))m}\) possible supports. Writing \(x=m/r\le\gamma-\eta\le1/2\), the resulting exponent divided by \(r\) in base \(n\) is at most \(Dx-(2B+1)(1-x)+o(1)\le-1/2+o(1)\).

Group the remaining atoms in \(O(1/\delta)\) ranges
\(n^{-B-\beta}\le P(f)\le n^{-B-\beta+2\delta}\)
with \(0\le\beta\le B+1\), using (1) at the top. Apply (3) and the subspace bound. The exponent divided by \(r\) is at most
\[
 Dx+(\beta+6\delta)x-(B+\beta-2\delta)(1-\varepsilon x)+o(1)
 \le -D\eta-\beta(1-x)+8\delta+4\varepsilon+o(1).
\]
Here \(r\to\infty\) absorbs the fixed number of parameters. First take \(\varepsilon=\delta=\eta/20\), then let \(n\to\infty\). This proves (2), including the sum over at most \(r\) support sizes.

The same computation gives a useful refinement. For every fixed \(b>0\) there is \(c_b>0\) such that with high probability there is no integer null of support \((\gamma+c_b)r\) or smaller having \(P(f)\le n^{-B-b}\). For small \(b\) take \(c_b=b/100\) and \(\delta=\varepsilon=b/200\) in the last two bounds.

## Recovering the menu cost

Outside the exceptional event in (2) a successful mark has at least \((\gamma-\eta)r\) cells. For a preselected menu, sum the \(r\)-th powers of (1) over these marks. Any fixed positive success probability forces
\(M^{1/r}/(n\sqrt r)\ge\sigma\sqrt{2\pi(\gamma-\eta)}-o(1)\).
Take \(\eta\) arbitrarily small. The opposite bound is [the positive matching construction](Normal.md), since \(s/r=\gamma+o(1)\) there.

All claims concern the specified random model. In particular (2) controls support, a different requirement from simultaneous height control for every list.
