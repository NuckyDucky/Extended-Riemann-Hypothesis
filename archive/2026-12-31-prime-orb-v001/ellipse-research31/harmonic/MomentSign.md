# The first mass-kernel moment is strictly negative

Written proof for the discriminant −23 kernel of [Long](../../ellipse30/Long.md). The sign can be certified with three small norms, without computing Stieltjes constants or summing a long Dirichlet series. A separate inspection of the numerical certificate and the dependence on the kernel is below.

Write \(F=F_0=\sum m(n)n^{-s}\), \(u=s-1\), \(F(1+u)=R/u+C_0+C_1u+C_2u^2+\cdots\). Define \(G(u)=uF(1+u)/R\), \(a_0=C_0/R\), \(\beta=a_0^2-2C_1/R\). The kernel multiplier is \(\Phi=-F'-F(1/u-a_0+\beta u)\), where the second product means the value \(F(1+u)\) times the parenthesis. Since \((\log G)'(u)=a_0-\beta u+O(u^2)\),
\[
 \kappa=\Phi'(1)=-3R[u^3]\log G(u)
 =-3C_2+3C_0C_1/R-C_0^3/R^2.
\]
Here \([u^j]\) denotes a Taylor coefficient, without any further factorial.

## A short analytic sign argument

Set \(a=2\pi/\sqrt{23}\) and \(T(t)=\sum_{n\ge1}m(n)e^{-ant}\). The theta sum \(3/2+T(t)\) is its reciprocal transform multiplied by \(1/t\). Indeed, for each form let H be its Hessian. The matrix \(H/\sqrt{23}\) has determinant one, and its inverse is its conjugate by a quarter turn. The periodization of \(\exp(-\pi t x^\mathsf{T}Hx/\sqrt{23})\) has absolutely convergent Fourier series with coefficients \(t^{-1}\exp(-\pi k^\mathsf{T}(H/\sqrt{23})^{-1}k/t)\), by the Gaussian integral after diagonalizing. Evaluate at zero, take the mass combination and include the origins. Thus Mellin integration on the two sides of 1 gives
\[
 a^{-s}\Gamma(s) F(s)=\frac{3/2}{s(s-1)}
   +\int_1^\infty T(t)(t^{s-1}+t^{-s})\,dt.
\]
In particular \(R=3a/2\). Define
\[
 A(u)=\frac23\int_1^\infty T(t)(t^u+t^{-1-u})\,dt,\qquad A_j=[u^j]A(u).
\]
The decay is exponential, so all the derivatives here converge absolutely. Then
\[
 G(u)=\frac{a^u}{(1+u)\Gamma(1+u)}
       (1+u(1+u)A(u)).
\]
Using \([u^3]\log\Gamma(1+u)=-\zeta(3)/3\) gives
\[
 -\kappa/(3R)=\frac{\zeta(3)-1}{3}
       +(1-A_0)A_1+A_2-A_0^2+A_0^3/3. \tag{1}
\]
For the gamma coefficient, the limit \(N^u\prod_{j=1}^N (1+u/j)^{-1}\to\Gamma(1+u)\) follows by integrating \(t^u(1-t/N)^{N-1}\) on [0,N] by parts and dominated convergence, locally uniformly for \(|u|<1/2\). Taking the cubic coefficient of the logarithm gives the displayed value.

**Upper bound for \(A_0\).** We have \(131/100<a<4/3\) and \(1/4<e^{-a}<27/100\). The first uses \(3.1415<\pi<22/7\) (or the alternating series in \(16\arctan(1/5)-4\arctan(1/239)\)); the exponential bounds follow by summing through degree 7, using a geometric majorant from degree 8 for the upper bound on \(e^{4/3}\). For a variable V with exponential density \(be^{-bv}\), \(b=an\), Cauchy's inequality gives
\[
 \mathbb E[V/(1+V)]\ge(\mathbb E V)^2/\mathbb E[V+V^2]=1/(b+2).
\]
Hence
\[
 \int_1^\infty e^{-bt}(1+t^{-1})dt
 \le e^{-b} b^{-1}(2-1/(b+2)).
\]
The prefactor \(b^{-1}(2-1/(b+2))\) is decreasing (it equals \(3/(2b)+1/(2(b+2))\)). Put \(r=27/100,\ b_n=131n/100\). By direct enumeration \(m(1),m(2),m(3)=1,2,2\), while \(m(n)\le\tau(n)\le n\) for the rest by the prime-power table. Therefore
\[
 0<A_0\le\frac23\left[\sum_{n=1}^3
   \frac{m(n)r^n}{b_n}(2-1/(b_n+2))+
   \frac{2r^4}{b_1(1-r)}\right]<\frac8{25}.
\]

**Lower bounds for \(A_1,A_2\).** Keep only \(n=1\) in both integrals; all discarded terms are nonnegative since \(t\ge1\). Write \(v=t-1\). The inequality \(\log(1+v)\ge 2v/(2+v)\) follows by differentiation. For \(A_1\) it gives the integrand factor \((1-1/t)\log t\ge 2v^2/((1+v)(2+v))\). For \(A_2\) it gives \((1+1/t)(\log t)^2/2\ge 2v^2/(2+v)^2\). Replace \(e^{-at}\) by \(e^{-b t}\) with \(b=4/3\), and then use \(e^{-b}>1/4\). The probability density proportional to \(v^2 e^{-b v}\) has mean \(3/b\), with normalizing integral \(2/b^3\). Both rational functions \(1/((1+v)(2+v))\) and \(1/(2+v)^2\) are convex on \([0,\infty)\) by differentiation. Applying Jensen (equivalently integrate the tangent line at \(3/b\)) gives
\[
 (1-A_0)A_1+A_2\ge
 \frac{2}{3b^3}\left[
 \frac{17/25}{(1+3/b)(2+3/b)}+\frac1{(2+3/b)^2}
 \right]>\frac{147}{5000}.
\]
Finally \(\zeta(3)\ge\sum_{n=1}^6 n^{-3}+1/98>6/5\) by integral comparison, and \(-x^2+x^3/3\) decreases on \([0,8/25]\). Thus (1) is strictly larger than
\[
 1/15+147/5000-(8/25)^2+(8/25)^3/3> 0.0045.
\]
In particular **\(\kappa<0\)**. This proof is independent of any numerical evaluation of the Laurent coefficients.

## Inspection of the independent numerical certificate

I read [Moment.py](../obstruction/Moment.py) and matched the SHA-256 of the version with N=1,150,000 against [Moment.json](../obstruction/Moment.json), namely 81d7709bbbb916da486135590a83ca66da3f40ade6bf23c4d81ebf6cb9608b9c. This is a source and output audit, not a separate replay. The log routine evaluates the degree-49 odd series for twice the inverse hyperbolic tangent at an argument in [0,1/3]. Each new scaled odd power carries less than \(1+(1/9)+(1/9)^2+\dots=9/8\) absolute units of downward rounding error, hence each scaled summand loses less than \(2(9/8)+1<4\) units. Its geometric tail is below one scaled unit by the script's integer check. The final endpoint has the largest binary exponent, so its log-width bound applies to every index. Power errors use the derivative bound \(j14^{j-1}\) on [0,14]. Integer floor errors are bounded separately, including terms of negative sign and the rescaled j=0 terms.

N is divisible by 23. Every ordinary character prefix starting after N has size at most 5, and \((\log t)^j/t\) decreases past N for \(j\le3\). Thus partial summation gives the claimed \(5\cdot14^j/N\) error. For ζ, the sum-minus-integral error past N is at most \(14^j/N\) by the same monotonicity, and subtracting the integral through N uses \((-\log N)^{j+1}/(j+1)\) with the sign in the script. The Laurent multiplication and κ formula match (1). The rational sign assertion uses neither the floating display nor any endpoint rounding to decimal.

## Which kernel changes preserve the sign?

Let W be the common compact smooth probability of Long. The full signed-in-x mass transform is \(\widehat W(s)\Phi(s)\). Its first derivative at 1 is \(\kappa\) for **every** such W since \(\widehat W(1)=1\) and \(\Phi(1)=0\). Multiplication by another Mellin transform of value one has the same invariance, as does replacing the derivative in the Mellin correction by a centered first difference with symbol \(u+O(u^3)\) at zero. Equivalently this includes the centered dilation difference \(\sinh(hu)/h\), provided the dilations are supported sufficiently far from the endpoint of the exact finite identity or the starting Z is enlarged.

Consider instead a separate probability U for the derivative term alone, so that the transform becomes
\[
 \widehat W(s)\Phi(s)+\beta u F(s)(\widehat W(s)-\widehat U(s)).
\]
This is exactly the replacement of \(xW'(x)+W(x)\) by \(xU'(x)+U(x)\). The inverse convolution still leaves a derivative correction supported only at the unit and therefore zero for all sufficiently large Z. The mean remains zero. But the first derivative becomes
\[
 \kappa+\beta R(\mu_W-\mu_U),\qquad
 \mu_W=\int W(x)\log x\,dx .
\]
The conservative decimal intervals in Moment.json imply \(0.0925<\beta R=C_0^2/R-2C_1<0.09451\) and \(3.08<-\kappa/(\beta R)<3.32\). Hence for compact probabilities supported in \((e^{-c},1)\), the sign is still negative for \(c\le3.08\). For \(c>3.32\) a pair of smooth bumps can give either sign or zero: translate symmetric bumps in the negative log variable to prescribe the two means in \((-c,0)\). This changes the outer inverse kernel, although its full convolution against the mass inverse remains the same at the required large scales.

More generally let \(D=-(x\partial_x+1)\), whose Mellin symbol is u. Adding \(\gamma D^2W\) to the mass correction changes the transform by \(\gamma u^2 F\widehat W\), preserving the exact large-scale identity and the zero mean, but changing the derivative by \(\gamma R\). Choosing \(\gamma=-\kappa/R\) kills it even for a narrow support. Higher corrections \(D^j W\) for \(j\ge3\) act triangularly on subsequent Taylor coefficients since \(F=R/u+O(1)\). Thus every fixed finite number of moments can be canceled. This changes the first logarithmic order of the population asymptotic and gives no power bound by itself. A fixed nonzero entire transform cannot vanish to all orders at one point.
