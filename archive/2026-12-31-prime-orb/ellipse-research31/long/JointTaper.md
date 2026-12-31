# A wider taper reduces the absolute cost

[Joint](Joint.md) bounds the variation of the actual fixed-cutoff short tables and shows that every fixed positive taper interval adjacent to H leaves a cost \(\ge Z\exp((m-o(1))L\log h/h)\). Here is a different compression of the same smoothed target, with a smaller provable upper bound. Use the same \(Z,L,H,h,q,\chi,D,m,d\). Fix a smooth nonnegative probability density f supported inside \((0,1)\). For \(1\le w\le h\) replace the switch in the definition of the coefficients **before taking their inverse** by
\[
 \overline\chi(n)=\int_0^1\chi(n/(H e^{wu}))f(u)\,du .
\]
Write \(\bar b_i=c_i\overline\chi,\ \bar\ell_i=\bar b_i^{*-1}*(\bar b_i\log)\), \(\bar\Delta=\bar\ell_0-\bar\ell_1\). For some fixed C, uniformly in w,
\[
 \begin{split}
 \sum_n\bar\Delta(n)W(n/Z)-Z
   &=T_0(Z)-T_1(Z)+O_A(Z^{-A}),\\
 \sum_{n\le Z}|\bar\Delta(n)|
   &\ll h^{m+3} Z
      \exp\!\left(\frac{L}{h}\big[(m+2)\log(h/w)+C\big]\right).
 \end{split}                                                       \tag{1}
\]
The same exponential bound with \(h^{m+1}\) replacing \(h^{m+3}\) applies to \(\sum_{n\le Z}|\bar b_i^{*-1}(n)|\). This controls the accumulation of local unit errors in the stationary recurrence.

For \(w=h/\log h\), the short tables stop at \(2H^{1+1/\log h}\), still \((\log Z)^{2q+o(1)}\). The upper exponent for \(\log(\text{variation}/Z)\) is now \(O(L\log\log h/h)\), strictly smaller in order than the proved original lower bound. For \(w=\delta h\), fixed \(0<\delta\le1\), the upper exponent is \(O_\delta(L/h)\) with table length \(2H^{1+\delta}\). Neither estimate controls the centered difference at the desired power scale.

## Transfer of the actual reading

For the true corrected prime-power table \(\lambda_i^\flat\) of [Stationary](Stationary.md) or [Words](Words.md), the residual
\[
 b_i\log-b_i*\lambda_i^\flat
\]
is linear in the short table. Its smoothed error estimate in Stationary (2) is uniform on replacing H by any \(H'\in[H,H^2]\). For \(x\le H'\) the residual vanishes on \(n\le x\), and for \(x>H'\) the two shift bounds there only improve upon enlarging the lower cutoff H. Average this residual, then take the single inverse \(\bar b_i^{*-1}\). Its norm on the line 4 is still at most two by the same coefficient majorant. The last convolution estimate of Stationary proves the first line of (1), for every requested fixed A with the original sufficiently large H multiplier.

## A ratio estimate in absolute coefficient norm

Use \(\beta=1/h,\ 1/h\le\alpha\le1/4,\ \sigma=1+\alpha+\beta,\ z=\alpha+it\). We claim
\[
 \left\|\frac{D(s-z)F_i(s-z)}{D(s)F_i(s)}\right\|_\sigma
       \ll (1+|z|/\beta)^{m+2}.                                   \tag{2}
\]
The norm is the sum of the absolute Dirichlet coefficients times \(n^{-\sigma}\). The factor with D is a power of
\(1+(1-d^z)d^{1-s}/(1-d^{1-s})\), with norm before powering at most \(1+C|z|/\beta\). For the field ratio use the exponential of its log series. The log series norm is bounded by
\[
 \sum_p a_0(p)p^{-1-\beta}\min(2,|z|\log p)+O(1)
 \ \le\ 2\log(1+|z|/\beta)+O(1).
\]
Indeed the prime powers \(k\ge2\) cost a convergent absolute sum by the degree-two Euler factors. For the first powers split \(\log p\) at \(1/|z|\) and \(1/\beta\). The initial part costs \(O(1)\) by partial summation of \(\sum_{p\le X} a_0(p)\log p\ll X\). The middle part uses the Mertens estimate in [FixedK](FixedK.md), with empty ranges below 2 discarded. The part above \(1/\beta\) costs \(O(1)\) by the same estimate on successive intervals \(2^j/\beta<\log p\le2^{j+1}/\beta\), weighted by \(\exp(-2^j)\). Exponentiating proves (2). The inputs in this argument have an elementary alternative. Positivity and the simple pole of \(F_0\) imply \(\sum_p a_0(p)p^{-1-u}=\log(1/u)+O(1)\) for \(0<u\le1/2\). For \(|z|\le1/2\) the difference with \(u=\beta+|z|\) bounds the middle part up to a constant by partial summation and the elementary upper Chebyshev bound. The displayed proof uses the established estimates directly.

## The averaged tail

Let \(g(x)=1-\overline\chi(e^x)\), \(k(x)=-(d/dx)\chi(e^x)\). Differentiation and integration by parts give the bilateral Laplace transform at \(\Re z=\alpha>0\),
\[
 \widetilde g(z)=\frac{H^{-z}}{z}
       \left(\int_{\mathbb R}k(v)e^{-zv}\,dv\right)
       \left(\int_0^1 f(u)e^{-wzu}\,du\right).
\]
The first integral is bounded since \(k\) is supported in \([0,\log2]\), and the last is \(O_N((1+w|z|)^{-N})\) by integration by parts. Apply Laplace inversion at \(x=\log n\), multiply by \(c_i(n)\), and convolve with \(c_i^{*-1}\). The resulting integral uses precisely the ratio (2). All series are absolutely convergent on their stated lines. With \(M=m+2\), \(N>M+1\), the norm of the residual factor is therefore
\[
 \begin{split}
 \|c_i^{*-1}*(c_i-\bar b_i)\|_\sigma
 &\ll H^{-\alpha}
     \int_{\mathbb R}\frac{(1+h|z|)^M}{|z|(1+w|z|)^N}\,dt\\
 &\ll H^{-\alpha}(h/w)^M .
 \end{split}
\]
To see the last step use \(h|z|\ge1\), then substitute \(v=wt\). The remaining integral of \(|wz|^{M-1}(1+|wz|)^{-N}\) in v is uniformly bounded. Set \(\alpha=[M\log(h/w)+C_0]/h\) with \(C_0\) a sufficiently large fixed constant. This is within the stated range for all large H and makes the residual norm less than \(1/2\). The geometric inverse, the bounds on the full inverse and the differentiated short table in Joint, and Rankin's bound now give (1).

This changes the switch itself. An average of already evaluated logarithmic derivatives would obey a different identity and would not yield the inverse norm in (1).
