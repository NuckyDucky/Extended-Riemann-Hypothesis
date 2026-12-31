# Independent review of the cutoff and its critical constant

Written mathematics, 31 December 2026. No compiler or engine audit claim. The [cube note](../cube/Endpoint.md) version reviewed has SHA-256 c51c18bc0b8236b7944c7ba840f4a0844c6196452f7e1b8f8df583c959bab9ee. I checked the local tables, positive-log contour proof, concentration and endpoint application. I obtain the same leading and second-order laws. Below I give a separate quantitative contour proof, verify the critical coefficient and derive a finer boundary.

## Premises and scope

Write \(u_0,u_1\) for the absolute coefficients of the mass and signed inverses. Let \(U_{ip}\) be their local polynomials, \(j\in\{1,2\}\), and
\[
 T_{ij}(X,z)=\sum_{\substack{n\le X\\p\mid n\implies p\le z}}
       u_i^{*j}(n)n^{-1/2}.
\]
The prime table and multiplicativity are arithmetic inputs. No arithmetic cancellation hypothesis on primes is assumed. I use the ordinary lattice estimates for both ellipses and positivity at one. This can follow from [Endpoint.md](Endpoint.md) through 31 with the sharp prefix estimate. Independently, unit-square containment gives the constant 7 as in [Residual.md](../cube/Residual.md): the maximum squared norm in a centered square of side one is at most 2, and \((2\pi/\sqrt{23})(2\sqrt2+2)<7\). The finite positivity certificate through 10000 then suffices.

### Review of the leading laws

* \(M=D_m\) and \(H=M D_a\) each have a simple pole at 1. The turn denominator of H is \((1-w)(1-w^3)\), so log-coefficient positivity survives at the troublesome primes. At 23 the respective pole factors are \((1-w)^{-1},(1-w)^{-2}\). Thus the three-term trigonometric inequality is legitimate on the absolute convergence half-plane. Near any fixed \(1+it\), \(t\ne0\), the product of absolute values raised to powers 3,4,1 cannot vanish in the limit from the right. The four zeros in the middle would dominate the three pole factors. The right-semicircle and detour argument is valid because the continuation exists on a neighborhood of each compact imaginary segment in the shifted coordinate. The removable singularity at the origin is after subtracting the stated residue.
* At \(z=C(\log X)^2\) put \(L=\log X\), \(h=\log z\), \(D=j d_i\), with \(d_0=1,d_1=2/3\). The linear terms of the weighted logarithm and mean equal \((2D\sqrt C\,e^{-\lambda}+o(1))L/h\) and \((2D\sqrt C\,e^{-\lambda}+o(1))L\). The quadratic terms cost \(O(h)\) and \(O(h^2)\). The variance is \(O(Lh)\). This verifies the stated piecewise exponent by one-sided tilting. At the join \(2D\sqrt C=1\), take a fixed strictly positive tilt, send \(X\to\infty\), then send the tilt down to zero. No assertion of half the mass at zero tilt is needed.
* At \(z=C L^\kappa,\ \kappa>2\), the tilt around \(1-1/\kappa\) can be negative relative to that center. The absolute exponent still exceeds \(1/2\) for large \(L\). The variance bound makes a window \(L^{3/4}\) sufficient for the lower bound. This yields the second term \(1+\log(D\kappa C^{1/\kappa})\) in units of \(L/h\). The proof in the reviewed version passes, and the argument below gives higher precision. The threshold for subpower loss also follows independently from the elementary interval argument in [Endpoint.md](Endpoint.md), without a quantitative prime theorem.
* The parity comparison is for the cost of a positive sum. For \(p\le z\), \(|b_p^2|_{\rm coeff}=U_{1p}^2\) even at inert and ramified primes. For \(p>z\) the product is \(b_p(T)b_p(-T)\). The extra absolute factors come only at even exponents and are bounded by \((1+T^2)^2\). This proves the lower sandwich by choosing their constant terms and an upper loss at most \((1+\log\sqrt X)^2\) by enlarging the two square-divisor variables independently. Neither conclusion is a lower bound on the signed sum.

## Quantitative prime mean by a direct strip estimate

Here is an alternative to local zero counting. Write \(P=M\) or \(P=M D_a\). For some \(c>0\),
\[
 \sum_{p\le x}u_i(p)\log p=d_i x+O(x\exp[-c(\log x)^{1/21}]).
 \tag{1}
\]
Only a logarithmic saving to arbitrary fixed order is needed below.

Set \(Q=\log T\), \(w=Q^{-20}\), and choose \(t_0>0\) so small that \((s-1)P(s)\) is regular and nonvanishing in the disk of radius \(3t_0\) about one for both choices of P. On
\[
 1-w\le\sigma\le1+w,\qquad t_0\le |t|\le2T
\]
each of \(M,D_a\) is \(O(Q)\) and its derivative is \(O(Q^2)\). Indeed for either coefficient function f with \(\sum_{n\le x}f(n)=r x+E(x), E(x)=O(\sqrt x)\), truncate at \(N=\lfloor T^6\rfloor\). The omitted part is
\[
 rN^{1-s}/(s-1)-E(N)N^{-s}
      +s\int_N^\infty E(x)x^{-s-1}\,dx .
\]
This identity first holds on the right of one, then by continuation. Its derivative and value obey the asserted bounds on the strip, since \(N^w=O(1)\) and \(T N^{-1/2+w}\ll1\). In the partial polynomial use \(|f(n)|\le m(n)\), \(\sum_{n\le N}m(n)/n=O(\log N)\). Thus \(|P|\ll Q^2,\ |P'|\ll Q^3\) there.

At \(\sigma=1+w,\ t_0\le|t|\le T\) the positive-log inequality gives
\[
 |P(1+w+it)|\gg w^{3/4}Q^{-1/2}
\]
because \(P(1+w)=O(1/w)\). The possible change along a horizontal interval of length \(2w\) is \(O(w Q^3)=o(w^{3/4}Q^{-1/2})\). Thus the same lower bound holds throughout the narrower height range of the strip. Consequently \(|P'/P|\ll Q^{19}\) there. For \(|t|\le t_0\) use \(-P'/P=1/(s-1)+O(1)\) wherever \(|\sigma-1|\le w\).

For clarity, the truncation and contour estimates can be made as follows. Take \(x\) a large half-integer, \(b=1+1/\log x\), \(T=\exp((\log x)^{1/21})\); then \(b<1+w\). For the coefficients \(\Lambda_P\) of \(-P'/P\) one has \(0\le\Lambda_P(n)\le4\log n\). The integral of \((-P'/P)(s)x^s/s\) on \(b-iT\) to \(b+iT\), divided by \(2\pi i\), differs from the partial sum by
\[
 O\left(\frac1T\sum_{n\ge2}\frac{(\log n)(x/n)^b}{|\log(x/n)|}\right)
 =O(x\log^2 x/T).
\]
For the scalar kernel \(y^s/s\), close the vertical line to the left if \(y>1\), right if \(y<1\), using a rectangle of growing height and equal horizontal width. The far edge decays exponentially, each horizontal integral is \(O(y^b/(T|\log y|))\) at height T, and the only possible residue is 1. For the displayed sum use \(1/|\log(x/n)|\ll x/|n-x|\) on \([x/2,2x]\) and \(\sum (\log n)n^{-b}\ll(\log x)^2\) elsewhere.

Move to \(1-w\) with the same height. The only crossed singularity is the simple pole of residue \(x\). The horizontal edges cost \(O(xQ^{20}/T)\), and the new vertical line costs \(O(x^{1-w}Q^{21})\) including small heights. Since \(w\log x=Q\), these errors give (1) after adjusting c. Passing to arbitrary \(x\) changes the sum by at most \(O(\log x)\). Remove powers of exponent at least two at \(O(\sqrt x\log x)\). For \(P=M\) this yields \(d_0=1\), and adding the results for the two P gives \(d_1=2/3\) since \(2m(p)+a(p)=3u_1(p)\) including at 23. This argument is confined to the indicated shrinking strip near one.


## The implicit boundary and its expansion

Take \(\kappa>2\) fixed and \(z=C L^\kappa\) with C allowed to vary over a fixed compact subinterval of \((0,\infty)\). Use \(h=\log z\), \(D=j d_i\), and define \(y\) by
\[
       D e^{yh}/y = L,\qquad y=1/\kappa+O(1/h).
\]
The function on the left is strictly increasing for \(yh>1\), and bracketing \(1/\kappa\) by fixed sufficiently large multiples of \(1/h\) on either side proves existence and uniqueness in this range. Put
\[
 \Phi(h)=(1/2-y)L+D\int_2^{e^h}\frac{x^{y-1}}{\log x}\,dx.
\]
Then for a constant \(c_1>0\),
\[
 \boxed{\log T_{ij}(X,z)=\Phi(h)+O(L e^{-c_1 h^{1/21}}).}
 \tag{2}
\]
The logarithm of the optimized **full product** with its Rankin penalty has the same precision, as follows from its upper bound at \(1-y\) and the lower bound for \(T_{ij}\).

To prove (2), let \(\sigma=1-v\), with \(v\) in the indicated \(O(1/h)\) range of \(1/\kappa\). The logarithm of \(W=\prod_{p\le z}U_{ip}(p^{-\sigma})^j\) equals
\[
 D\int_2^{e^h}\frac{x^{v-1}}{\log x}\,dx + O(L e^{-c_2 h^{1/21}})
\]
and the mean of \(Y=\log n\) under its normalized weights is \(D e^{vh}/v+O(L e^{-c_2 h^{1/21}})\). Indeed the local errors from powers \(\ge2\) are bounded uniformly because \(\sigma\) stays separated above \(1/2\). Partial summation in (1) gives these error bounds by splitting at \(e^{h/2}\), since the lower piece is \(O(e^{vh/2}(1+h))\) and the upper one permits the common exponential saving. As in the original proof \(\mathrm{Var}\ Y=O(Lh)\). Evaluate the upper bound at \(v=y\). For the lower bound perturb v so that \(\mathbb E Y=L-L^{3/4}\). This requires only \(O(e^{-c_3 h^{1/21}}/h)\) change for sufficiently small \(c_3>0\), by bracketing with the mean estimate and the derivative of \(D e^{vh}/v\), which is comparable to \(Lh\). The variance puts probability \(1-o(1)\) in \([L-2L^{3/4},L]\). The cost of restoring the weights on this window is \(O(L^{3/4})\) in the log, and changing v in the log majorant costs \(O(L|v-y|)\) by the bound on the mean. This proves (2).

For the expansion put \(t=\kappa/h\), \(r=\log(D\kappa C^{1/\kappa})\), \(y=1/\kappa-\lambda/h\). The saddle then solves
\[
 \lambda=r-\log(1-t\lambda).
\]
Consecutive integrations by parts in the integral for \(\Phi\), or direct integration of \(e^{yv}/v\), show for every fixed \(n\ge0\)
\[
 \frac{h}{L}\left(\log T_{ij}-(1/2-1/\kappa)L\right)
 =\lambda+\sum_{k=0}^{n} k!\left(\frac{t}{1-t\lambda}\right)^k+O_n(t^{n+1}).
 \tag{3}
\]
The integral remainder is uniform by splitting at \(h/2\) and using \(y\) bounded away from zero. The error in (2) is smaller than every fixed power of \(1/h\) in this normalization.

At \(r=-1\) the expansion of the saddle is
\[
 \lambda=-1-t-\tfrac12t^2+\tfrac16t^3+O(t^4).
\]
This follows by substitution and the derivative of \(\lambda+\log(1-t\lambda)\) being bounded away from zero near \(-1\). Since \(t/(1-t\lambda)=t-t^2+O(t^4)\), the right side of (3) becomes \(t^2/2+13t^3/6+O(t^4)\). For \(r+1=O(t^2)\), add \((r+1)(1+t)+O(t^4)\), by implicit differentiation. In particular at
\[
 C=C_*=(eD\kappa)^{-\kappa}
\]
the first surviving correction to \((1/2-1/\kappa)L\) is **positive**, namely
\[
 \frac{\kappa^2}{2}\frac{L}{h^3}+O(L/h^4).
\]
This answers the equality case left open by the second-order law. It pertains to the absolute method.

For the next boundary write \(\ell=\log L\), \(d=\log(eD\kappa)\). Suppose
\[
 C=C_*\exp\left(-\frac{\kappa}{2\ell^2}-\frac{\kappa b_3}{\ell^3}\right)
\]
with \(b_3\) fixed. Then \(t=\ell^{-1}+d\ell^{-2}+O(\ell^{-3})\) and \(r+1=-1/(2\ell^2)-b_3/\ell^3\). The right side of (3) equals
\[
 \boxed{\frac{d+5/3-b_3}{\ell^3}+O(\ell^{-4}).}
\]
Thus the exact first shrinking correction alone still overspends in the mass case \(D=2\). Taking \(b_3>d+5/3\) suffices, and \(b_3<d+5/3\) overspends. Equation (3) supplies every additional fixed order.

There is also a description without a formal expansion. Let \(h_*\) be the solution near \(\kappa\log L+\log C_*\) of \(\Phi(h_*)=(1/2-1/\kappa)L\). Existence follows from (3) at two nearby fixed constants on either side of \(C_*\). For uniqueness, implicit differentiation gives \(y'=-y/(h-1/y)\) and
\[
 \Phi'(h)=L y/h-D\,2^y y'/y\asymp L/h>0 .
\]
By (2) choosing \(h=h_*\pm e^{-c_4 h_*^{1/21}}\) with any sufficiently small fixed \(c_4>0\) respectively overspends and underspends by an unbounded amount in the logarithm. This locates the positive-method boundary to finer accuracy than any fixed inverse power of \(\log L\).

## Application to the coupled shell

For [Long.md](../../ellipse30/Long.md) take \(X=Z,\ L=\log Z,\ \kappa=(2J+102)/(J+2)\), \(J\ge1\) fixed, and \(D=2\) for the mass row. The signed row \(D=4/3\) has strictly more room. At small primes the label-independent coefficient majorant \(U_{ip}^2\) is valid for every joint label since the first factor bounds the small supported inverse pointwise and the second bounds the deletion inverse. The large-prime product has bounded logarithm for the above tilts, and the zero block is majorized by dropping one small factor. The original integral-zero condition must still be used for the mass term. Consequently the budget for this choice of majorant is governed by (3), since \(\sqrt Z\,b^{49}\ge Z^{1-1/\kappa}\), with equality at the upper shell edge. The fixed constant \(C_*\) itself does not suffice at that edge for the positive estimate. The last displayed shrinking choice with \(b_3>\log(2e\kappa)+5/3\) suffices, allowing even periodic label moduli
\[
 M\le\exp\big(\eta L/(h\ell^3)\big),\qquad
 0\le\eta<b_3-\log(2e\kappa)-5/3 .
\]
This only estimates the discarded block and parity-flipped errors. No lower bound on signed error, nor any estimate for the surviving coupled difference, follows merely from the majorant crossing the budget.

At \(z=L^2\), one has \(\beta=4\) for the mass row. The choice \(\sigma=1/2+\log 4/h\) in the reviewed note is legitimate because the quadratic tail in the large-prime logarithm is \(O(\log h)\) by the Euler product for \(\zeta(2\sigma)\), while the small-prime logarithm is \((1+o(1))L/h\). This confirms its enlarged M range and leaves the same coupled obligation.


## Evidence and search scope

[ReviewCheck.py](ReviewCheck.py) independently enumerates both ellipses to 10000. With the constant 7 and exact downward rounding at scale \(10^{12}\) the positivity lower bound is \(228414019171/10^{12}\), agreeing with the reviewed input. The same script checks by rational truncated polynomial arithmetic the coefficients \(-1,-1,-1/2,1/6\) of the critical saddle and \(0,0,1/2,13/6\) of the normalized excess, as well as three perturbations in orders two and three. See [ReviewCheck.json](ReviewCheck.json). No numerical check substitutes for the uniform remainder proof. [QuantitativePrior.json](QuantitativePrior.json), [SaddlePrior.json](SaddlePrior.json) and [PoissonPrior.json](PoissonPrior.json) record additional bounded engine searches. The ordinary weak prime number theorem previews do not themselves identify the logarithmic derivative of the two ellipse products. The prime-number-theorem prior index also returned formulations for arithmetic progressions, which are different inputs from the fixed signed class table. No novelty inference follows.


## Cross-check of the alternate quantitative proof

I also reviewed the Blaschke-factor argument in [cube/Critical.md](../cube/Critical.md), SHA-256 7A9562DA902732DE8250EEDF7380FB5B3F268796D5FFAE84BBA6BA727A9BD739. The radii are consistent. The disk with radius 7/5 stays within the known continuation half-plane, and at heights at least four it excludes the real pole. At radius 11/10 the denominators left after division have uniform positive margin. The zero count follows at the disk center from the lower bound for the Euler product there. The real-part sign in the logarithmic derivative is correct, as are the relative constants 3 and 4 in the positivity contradiction. For the integrated contour the horizontal denominator has size comparable to the squared height, and differencing with a positive step as specified preserves a stretched exponential error. This independently justifies the stronger rate in their (9). Their integral saddle uses the lower endpoint 2 in the derivative equation, while the one above omits that bounded term. This accounts for the small difference in the two derivative formulas and has no effect at the precisions claimed. Their second-order bracket and conclusions agree with (3). The stronger prime estimate in their proof permits replacing the exponent 1/21 in (2) by 1/2 under exactly those checked hypotheses.
