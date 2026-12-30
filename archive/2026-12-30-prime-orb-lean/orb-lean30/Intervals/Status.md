# The prime interval criterion

I use the notation of the continuous edition at commit 8c0a563b1111f17ba8d343f4310eec0736c9bdf8. The three points of contact are Bands.tex 51–87, SignedInterval.tex 357–381 and LowerBand.tex 167–260.

## Upper estimate

Write \(f=(s-1)\zeta_K\), \(F=(s-1)\zeta_F\), where \(K\) is the sextic field and \(F\) in a field subscript denotes the quadratic field. For \(\Re s>1\) I use
\[
 {\cal P}(s)=\frac12\frac{\zeta_K'}{\zeta_K}(s)
             -\frac32\frac{\zeta_F'}{\zeta_F}(s).
\]
The residue at 1 is 1. At a rational prime power \(p^j\) the coefficient is \(3\log p\) if \(p\ne23\), the Frobenius has order three and \(3\nmid j\). It vanishes otherwise. At 23 the residue-degree masses are 3 and 1, respectively. Hence \(3/2-3/2=0\) for every \(j\). Both primes 2 and 3 are retained. I use closed integer prefixes. Their Perron contour ends immediately before \(m+1\) for a prefix through \(m\).

Suppose the orders cancel in \(\beta<\Re s<1\). The quotient \(f/F^3\) extends analytically through common zeros with nonzero values. One can bound its logarithmic derivative directly. On a disk centered at \(2+it\), deflate \(F^3\) by the product of the disk factors for its interior zeros. The deflated function has the same modulus on the circle, and its modulus at the center can only increase. Multiplication by the continued quotient gives the corresponding deflation of \(f\). Both functions are zero-free inside, so the disk bound applies twice. This argument only requires equality of the local orders and polynomial growth of the original functions on the larger strip.

Working on fixed lines to the right of the boundary allows an arbitrarily small loss in the exponent. With \(\kappa=1-\beta\), for every \(0<t<\kappa\) this gives an eventual upper error \(e^{-ty}\) in the prime interval of any fixed logarithmic width. This suffices because \(c\) is fixed and \((2J+98+c^2J)\kappa>\theta\). The proof of the first-interval estimate therefore does not require the boundary error \(O(x^\beta\log^2 x)\) used elsewhere in the paper.

## Necessity

For a pole \(\rho\), choose a small \(s>0\) so that
\[
 D=2J+98+2s,\qquad (1-\Re\rho)D<\theta.
\]
Put \(T=D\log b\), \(\alpha=(1-s)/D\), and \(\sigma=s/(2D)\). Translate each of the two logarithmic variables by \(\alpha T\). The identity \(T+2\alpha T=\log X\) gives the required prime argument, while \((\alpha+\sigma)T<\log b\) leaves room for the two end periods for each fixed base.

The shifted Gaussian lower estimate is proved directly for the one mean of interest. The single dominant real term or conjugate pair gives arcs of uniform positive width. I use the exact interval packing theorem to choose a common regularity constant before choosing the base. The earlier proof for many colors uses polynomial approximation. A single mean permits packing the arcs directly.

In the sampling estimate I replace the half-radius by \(R-2Q\), where \(R=\log b\) and \(Q=\log q\). This leaves enough space for the entire period of a lift and for its right endpoint at the next period. One pair of bands works for every dilation. With \(m=b^J\), \(L=X/b^2\), \(U=Xb^2\), choose \(m^3\) cells and trim by \(m^{-32}\) in the logarithmic coordinate. The total loss is at most \(16\sqrt{\log m}\log U/(mb^{49})\). For each fixed \(\xi>0\) this is eventually at most \(b^{-J-49+\xi}\). At the endpoint \(\theta=J+49\) choose \(\xi\) inside the strict exponent margin furnished by the pole.

The sampling argument is one-sided. It proves the estimate used in Theorem 21.1 by a different construction. Lemma 27.1 gives a two-sided estimate with a local denominator, which is a separate result.

## Components and provenance

* OrbPrefix30.lean joins the unramified and ramified computations, the combined series, generalized Perron contour, discrete partial summation, and conversion to the first interval. It incorporates OrbFront30, OrbPerron30, the coefficient calculations and the ramification proof. See OrbPrefix30A.log.
* OrbSelector30.lean uses the older cofinal obstruction and includes the quadratic nonvanishing proof from Quadratic/Quadratic30.lean. The historical exponent \(1/2+51/(2J+100)\) suffices when \(J\) is unbounded. See OrbSelector30B.log.
* OrbDisk30.lean and OrbGrowth30.lean prove the disk deflation and polynomial growth inputs. See OrbDisk30B.log and OrbGrowth30A.log.
* OrbRound30.lean proves the uniform widened sampling and translation estimates. See OrbRound30B.log. OrbDenseSharp30.lean in Round proves the numeric choice and its total cost. OrbShift30.lean proves the shifted Gaussian argument. See OrbShift30A.log.
* The older Gaussian contour, exact mesh, arithmetic layer, and theta arguments remain dependencies. The source comments identify the prior arguments used. Local checks use the common 4.37.0 compiler and the library order in Front.json. The logs refer to specific source revisions. An intermediate successful axiom report inside a failed run is excluded from the accepted list.
