# The short tables after removing their common zeros

Use [Joint](Joint.md) for a fixed Gevrey-q window and fixed Gevrey switch in the logarithmic variable. Let \(B_i(s)=\sum b_i(n)n^{-s}\) be the **actual short polynomials** for either choice of \(D=(1-d^{1-s})^m\). Set \(L=\log Z,\ h=\log H,\ H\asymp L^{2q}\). For sufficiently large fixed \(C_T\), and then a sufficiently large fixed multiplier in H, take \(T=C_T L^q\). All zeros below are counted with multiplicity. The argument works with [JointTaper](JointTaper.md) as well, by averaging the polynomial approximation used below.

**Result.** Some \(T'\in[T,T+1]\) gives the following census of the zeros of the two finite polynomials in \(\Re s>1/2,\ |\Im s|<T'\).

* At every \(s_k=1+2\pi i k/\log d\) in the rectangle there are m nearby zeros of each row except that at \(s_0=1\) the mass row has \(m-1\). The location error is at most \(Z^{-A-3}\) for prescribed fixed \(A>0\) and sufficiently large constants. Taken with sign row 1 minus row 0, these groups contribute \(Z+O_A(Z^{-A})\) to the sum of \(Z^\rho\widehat W(\rho)\).
* Denote the remaining multisets by \(E_0,E_1\). Each remaining zero satisfies \(\Re\rho\le1-c/h\) with fixed \(c>0\). There are \(O(T\log(2+T))\) zeros in total, with \(\sum_{\rho\in E_0\sqcup E_1}|\widehat W(\rho)|\ll1\).
* The complete centered reading satisfies
\[
 \boxed{\quad
 \sum_n\Delta(n)W(n/Z)-Z
 =\sum_{\rho\in E_1} Z^\rho\widehat W(\rho)
  -\sum_{\rho\in E_0} Z^\rho\widehat W(\rho)+O(\sqrt Z).
 \quad}                                                           \tag{1}
\]
Consequently its size is \(O(Z\exp(-cL/h))\). The same statements apply to \(T_0(Z)-T_1(Z)\) by the transfer in Stationary and Words.

This yields a signed saving for the recombined short tables, while their total variation grows faster than \(Z(\log Z)^A\) for the fixed taper. The saving is of classical zero-free-region strength. The proof uses Euler positivity on the absolute half-plane, polynomial approximation and elementary zero counting. There is no fixed-width zero-free assertion. A separate, stronger estimate on the remaining modes is needed for [Long (5)](../../ellipse30/Long.md).

## Uniform approximation with no logarithmic derivative

Put \(G_i=DF_i\), which is entire. For every requested fixed N we can arrange
\[
 B_i(s)=G_i(s)+O_N(Z^{-N})
 \quad(-6\le\Re s\le14,\ |\Im s|\le 3T+30).                        \tag{2}
\]
Indeed, in the Mellin integral for the cutoff start at \(\Re w=10\) with integrand \(G_i(s+w) H^w\widehat\chi(w)\). By integration by parts,
\[
 \widehat\chi(w)=-\frac1w\int_0^{\log2}
                 \frac{d}{dv}\chi(e^v)e^{wv}\,dv .
\]
The only pole crossed is 0 with residue 1 for the switch. Shift to \(\Re(s+w)=-B,\ B=\lceil\log_2 Z\rceil\). The functional equation estimate of [Finite](Finite.md) bounds the field multiplier there by \(C^B(1+B+T+|\Im w|)^{2B+4}\), absorbing D. The switch costs \(O(1/|w|)\), and after \(j=2B+10\) more integrations by parts at most \(C^{j+1}(j!)^q|w|^{-j-1}\). For \(|\Im w|\le B^q\) use the former bound and for larger heights the latter. This gives a shifted integral at most
\[
 H^{-B+6}\exp(2qB\log B+O_{C_T}(B)).
\]
The horizontal integrals vanish by the same strip growth bounds and arbitrarily many switch derivatives. Increasing the constant in H proves (2). Cauchy's formula gives the derivative version inside slightly smaller rectangles. In the averaged case all cutoffs \(H'\in[H,H^2]\) have the same error as an upper bound.

## Zero counts and a minimum modulus estimate

For \(|t|\le 2T+15\), center disks at \(4+it\). Each \(B_i\) has modulus at least \(1/2\) at the center by the absolute norm bound at 4, and no zeros to the right of 4. On radius 8 its modulus is \(\ll(2+|t|)^C\) by (2) and the fixed-strip polynomial bounds for \(G_i\). Jensen therefore gives \(O(\log(2+|t|))\) zeros in radius 6. In radius 5,
\[
 B_i'/B_i(s)=\sum_{|\rho-(4+it)|\le6}\frac1{s-\rho}
                   +O(\log(2+|t|)).                               \tag{3}
\]
At any point in radius 5 distant at least \(0<r\le1/2\) from the listed zeros,
\[
 |B_i(s)|\ge \exp[-C\log(2+|t|)\log(2/r)].                        \tag{4}
\]
For both estimates divide by the monic polynomial of the listed zeros. The quotient on radius 8 is polynomially bounded since every removed factor has modulus at least 2 there. Its center modulus is bounded below by a negative power of \(2+|t|\). Inside radius 6 take an analytic logarithm with imaginary part at the center between \(-\pi\) and \(\pi\). Borel–Carathéodory and Cauchy on intermediate radii bound its value and derivative on radius 5 by \(O(\log(2+|t|))\). Restoring the factors proves (3) and (4).

## Locating the compulsory groups

At each \(s_k\) through height \(2T+5\), select a radius between \(h^{-4}\) and \(2h^{-4}\) avoiding all listed zeros of both rows by at least \(c_0h^{-5}\) along its circle. This is possible by the \(O(h)\) count and a small fixed \(c_0\). By (4) the lower bound on the circles exceeds \(Z^{-N}\) by a factor tending to infinity, since \(h\log h=o(L)\). Rouché and (2) give at least m zeros of each \(B_i\) inside, except for the mass row at 1 where at least \(m-1\) are guaranteed by the simple pole of \(F_0\). Designate exactly these numbers of zeros temporarily. This step does not presume that the field series are nonzero on \(\Re s=1\).

## A strip for the unassigned zeros

Let \(Q=F_0F_1^2,\ B_*=B_0B_1^2\). By the Euler table \(-Q'/Q\) has nonnegative coefficients. Also \(Q(\sigma)\ge1\) for real \(\sigma>1\) implies \(F_1(1)\ne0\), since \(F_0\) has only a simple pole. Thus near 1, \(-Q'/Q(s)=1/(s-1)+O(1)\). In a fixed sufficiently small disk about 1 the two \(G_i\) have just their compulsory zeros by continuity of the nonvanishing factors. On a smaller fixed boundary Rouché gives the same count for \(B_i\).

Fix small \(a>0\), write \(\eta=1+a/h\). For \(\eta\le\Re s\le4\) the absolutely convergent Euler inverse and \(D^{-1}\) bounds of Joint give \(|G_i(s)|\gg_a h^{-m-1}\). In the height range of (2) no \(B_i\) zeros lie there. On \(\Re s=\eta\), through height \(2T+3\), (2) and its derivative give
\[
 -Q'/Q(s)=-B_*'/B_*(s)+3D'/D(s)+o(1).
\]
Here one may bound \(G_i'\) on this line by its absolutely convergent coefficient norm \(O_a(h^2)\). Take \(t_0>0\) small enough that zeros close to 1 with \(|\Im s|<t_0\) have already been handled by the fixed disk. For \(t_0\le|u|\le2T+3\), at \(s=\eta+iu\) the real part of the last display is bounded above by
\[
 Ch-\sum_{\rho\ {\rm unassigned}}\Re(1/(s-\rho)),                 \tag{5}
\]
where the sum uses the radius-6 list from (3) for \(B_*\), including the multiplicity two from row 1. In detail, outside a fixed small neighborhood of the lattice \(D'/D\) is bounded by periodicity. Near a lattice point \(s_k\), with neighborhood radius less than \(t_0/2\), one has \(k\ne0\) and \(3D'/D=3m/(s-s_k)+O(1)\). Its \(3m\) designated zeros in (3) replace this polar part up to \(O_a(h^{-2})\), since their horizontal distance from the evaluation line is \(\gg_a 1/h\) and their location error is \(O(h^{-4})\). Other designated zero terms can be dropped using their nonnegative reciprocal real parts. All unassigned terms also have nonnegative reciprocal real parts by the absence of zeros at and to the right of \(\eta\). The constant C in (5) can be chosen independently of fixed a once Z is sufficiently large depending on a.

Suppose an unassigned zero \(\beta+it\) has \(t_0\le|t|\le T+1\) and \(\beta\ge1-a/(10h)\). It is on the list for (5) at \(u=t\). Apply \(3+4\cos x+\cos(2x)\ge0\) to the nonnegative log-derivative coefficients at \(\eta,\eta+it,\eta+2it\). This gives
\[
 0\le 3h/a-4/(\eta-\beta)+C' h
    \le \big(3-4/1.1+C'a\big)h/a,
\]
impossible for sufficiently small fixed a. The fixed disk covers the remaining heights. This proves the asserted strip, with \(c=a/10\).

## Precision of the pairing

Select \(T'\in[T,T+1]\) a fixed positive distance from the lattice and at least \(c_1/h\) from the absolute imaginary parts of all zeros in \(0\le\Re s\le4\) in the adjacent unit bands. This is possible by the local counts. For lattice points through \(T'\), the circle of radius \(c/(4h)\) has no unassigned zeros inside or near it by the strip, and all assigned roots for that point are inside. The strip assertion above is needed through \(T+1\) only, so choose \(T'\) in the middle half of its interval. Equations (4) and (2) again give Rouché, now with exactly the known multiplicity \(j=m\) or \(m-1\). On this circle \(|G_i|\ge \exp(-C h\log h)\). Divide by \((s-s_k)^j\). The quotient has no zeros in the closed disk, so the same lower bound, with enlarged C, holds for the quotient inside. At any \(B_i\) zero in this disk equation (2) implies
\[
 |\rho-s_k|^j\ll Z^{-N}\exp(C h\log h)
\]
when \(j>0\). The case \(j=0\) has no roots to locate. Select N sufficiently large in terms of m and A. Since \(\widehat W\) and its derivative are bounded in this strip and there are \(O(T)\) lattice points, the replacement by the lattice in the full residue sum costs \(O_A(Z^{-A})\). Equal multiplicities cancel, leaving \(Z\widehat W(1)=Z\).

## Shifting the short logarithmic derivatives

Mellin inversion at 4 uses \(B_1'/B_1-B_0'/B_0\), giving sign \(+\) for row 1 zeros. Truncating at \(T'\) costs \(O_A(Z^{-A})\) by \(|\widehat W(s)|\ll e^{-c_2|\Im s|^{1/q}}\) in the fixed strip and the uniform inverse and derivative norms at 4. Choose \(C_T\) sufficiently large at the outset. Shift to a vertical line in \([1/10,1/5]\) at distance \(\gg1/(Th)\) from the real parts of all the zeros in the relevant radius-6 lists, using the \(O(Th)\) total count from a unit-spaced cover of the band. Equivalently, count all zeros in \([-2,4]\) up to height \(T'+7\) by the radius-8 Jensen bound with a slightly larger inner radius, say 7. The contour logarithmic derivatives are polynomially bounded in L by (3), the choice of \(T'\), and the left line. The horizontal integrals cost \(O_A(Z^{-A})\) and the left integral is \(O(Z^{1/5}L^C)\). All crossed zeros with real part at most \(1/2\) cost \(O(\sqrt Z)\), since their weighted count is bounded by the convergent sum of \(O(\log(2+j))e^{-c_2j^{1/q}}\) over unit bands. The same weighted count bounds the remaining zeros. The precision of the pairing now proves (1).

A horizontal boundary near a zero with negative real part is harmless here because the contour stays to the right of \(1/10\). A disk of radius 7 rather than 6, if needed for the covering count, still lies strictly inside the radius-8 bound.

## A finite one-sided test

Put \(u(\rho)=\Re(Z^\rho\widehat W(\rho))\). Remove the compulsory groups first. For any partial pairing of the remaining \(E_1\) with \(E_0\), an upper bound for the centered reading up to \(O(\sqrt Z)\) is
\[
 \sum_{\rho\in E_1\ {\rm alone}}u(\rho)_+
 +\sum_{\rho\in E_0\ {\rm alone}}(-u(\rho))_+
 +\sum_{(\rho,\tau)\ {\rm paired}}(u(\rho)-u(\tau))_+ .
\]
A paired term is bounded by \(C(1+L) Z^{\max(\Re\rho,\Re\tau)}|\rho-\tau|\) by the derivative bound in the strip. The criterion is sufficient if the displayed upper bound is \(\ll\sqrt Z\, b^{49}\) uniformly on the required scales. No such pairing of the residual multisets is asserted. The complete removal of the known lattice groups is essential before applying unsigned estimates to these terms.
