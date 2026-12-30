# Every positive Poisson parameter is attained

This addresses integer rounding in [HeightWindow](HeightWindow.md). Fix \(0<\alpha\le1\), \(\lambda>0\), \(0<u<v\), with \(v\le1\) if \(\alpha=1\). Use either sign convention and any cap \(1\le H\le\infty\), possibly depending on the width but held fixed when choosing the list length at that width. For every sufficiently large integer \(w\), one can choose integers
\[
 n=2^w,\quad u n^\alpha\le r_w\le v n^\alpha,\quad s_w/r_w\to
 \gamma_0=\frac{1+\alpha/2}{4-\alpha}
\]
so that \(\Lambda_{s_w}(A)\to\lambda\). The limiting probabilities of a minimum at \(s_w\) and at \(s_w+1\) are therefore \(1-e^{-\lambda}\) and \(e^{-\lambda}\). Using successively shrinking intervals also gives \(r_w/n^\alpha\to c\) for any fixed \(c>0\) with \(c\le1\) when \(\alpha=1\). The exact lengths are chosen within the scale.

Write \(R=n^\alpha\), \(L=\log n\), \(t=r/s\), \(\phi(t)=(\log 2)\Phi_A(t)\) and \(C(t)=C_A\) from [HeightWindow](HeightWindow.md). For real \(r,s\) define
\[
 g(r,s)
 =s(4L-\log s+1+\phi(t))-2L
  -r(L+\tfrac12\log s+\log(\sigma\sqrt{2\pi}))
  +\tfrac12\log\frac{s}{2\pi}+\log\frac{C(t)}{d_A}.
\]
For integers, \(\log\Lambda_s(A)=g(r,s)+o(1)\) uniformly near \(s/r=\gamma_0\). All derivatives of \(\phi,\log C\) through order two are bounded there uniformly in the alphabet. The defining series with any fixed number of derivatives converge uniformly on the compact interval of maximizing parameters. The saddle equation has derivative uniformly separated from zero by [HeightWindow](HeightWindow.md), so one may differentiate implicitly.

For \(uR\le r\le vR\) we have \(\log s=\alpha L+O(1)\) near \(s/r=\gamma_0\), hence \(g_s=(4-\alpha)L+O(1)\) and \(g_r=-(1+\alpha/2)L+O(1)\). Since \(g(r,\gamma_0r)=O(r)\), the equation \(g(r,x(r))=\log\lambda\) defines a unique smooth solution in this neighborhood with \(x(r)/r=\gamma_0+O(1/L)\), \(x'(r)=\gamma_0+O(1/L)\). With \(z=x'(r)\) at \(s=x(r)\),
\[
 g_{rr}+2z g_{rs}+z^2g_{ss}
 =\frac{-z^2-z+t z^2/2+\phi''(t)(1-tz)^2}{s}+O(R^{-2})
 =\frac{-\gamma_0^2-\gamma_0/2+o(1)}{s}.
\]
As \(x''\) is the negative of this expression divided by \(g_s\), there exist constants \(0<c_1<c_2\) with \(c_1/(LR)\le x''(r)\le c_2/(LR)\).

Across the middle third of \([uR,vR]\), the derivative \(x'\) ranges over an interval of length at least \(c_3/L\). Choose an integer \(q\asymp L\) with \(1/q<c_3/L\). Some rational \(p/q\) lies in this interval, so \(x'(r_0)=p/q\) in that middle third. Consider \(f(r)=x(r)-(p/q)r\) at multiples of \(q\) in \([r_0,r_0+B\sqrt{LR}]\), with \(B\) a large fixed constant. The values are nondecreasing. They rise by at least \(c_1B^2/2-o(1)>2\) by integrating the curvature bound twice, since \(f'(r_0)=0\) and the first and last grid points lie within \(q\) of the respective endpoints. Each increment is at most \(C_B q/\sqrt{LR}=o(1/L)\). Some value therefore lies within \(o(1/L)\) of an integer. Since \((p/q)r\) is integral on this grid, there are integers \(r_w,s_w\) with \(|s_w-x(r_w)|=o(1/L)\). Finally \(g_s=O(L)\), so \(g(r_w,s_w)=\log\lambda+o(1)\). Applying the uniform prefactor estimate gives the desired convergence.
