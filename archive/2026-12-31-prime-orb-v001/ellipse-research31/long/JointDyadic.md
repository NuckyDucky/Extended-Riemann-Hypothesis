# The broad taper for the original dyadic square

The conclusion of [JointWidth](JointWidth.md) holds also for the stationary correction \((1-2^{1-s})^2\). Moreover for either correction, if \(w\to\infty,\ B=h/w\to\infty\), then
\[
 m\ \le\ \liminf\frac{\log(\bar V_\pm/Z)}{L\log B/h}
 \ \le\ \limsup\frac{\log(\bar V_\pm/Z)}{L\log B/h}
 \ \le\ m+2 .                                                      \tag{1}
\]
The corresponding stability estimates of [JointStability](JointStability.md) extend in the same way. All statements use the fixed density f of JointTaper. The choice of the prime subinterval in the proof is free and does not change the switch.

## Column expansion

Use the notation of JointWidth with 2 replacing 5. Choose the interval \([a,b]\) so that both f and \(-f'\) are bounded below by positive constants. This is possible for a nonnegative smooth compact probability since it must decrease on some open subinterval of its positive set. Write
\[
 x=2^{-s},\quad y=2x,\quad
 E_i(x)=\frac{(1-y)^2}{P_{i2}(x)},\quad
 C_{p,i}(x)=\sum_{j\ge0}[x^j]E_i(x)\,\bar\chi(p2^j)\,x^j,
 \qquad R_{p,i}=C_{p,i}/E_i.
\]
Here \([x^j]E_i\) denotes the scalar Taylor coefficient. The two columns may differ. Put \(g(v)=\bar\chi(e^v)\), \(v=\log p,\ \lambda=\log2\), and define the common series
\[
 R_p^+(x)=g(v)-\lambda g'(v)\frac{2y}{1-y}
                 +\lambda^2g''(v)\frac{y^2}{(1-y)^2}.
\]
Its coefficients are nonnegative for large H. Indeed for \(u=(v-h)/w\in[a,b]\),
\(-g'(v)=f(u)/w+O(w^{-2})\) and
\(g''(v)=-f'(u)/w^2+O(w^{-3})\), using the convolution formula for the derivative of the switch. At \(\sigma=1+K/h\), for any fixed \(K>0\),
\[
 \|R_{p,i}-R_p^+\|_\sigma
    \ll_K w^{-1}+h w^{-2}+h^2 w^{-3}=o_K(B^2).                    \tag{2}
\]
This is an absolute coefficient norm on powers of 2, and the estimate holds also with K replaced by \(K/2\).

For a proof, put \(\partial=x\,d/dx\). Taylor expand \(g(v+j\lambda)\) through order two. Since \(\|g'''\|_\infty\ll w^{-3}\), the remainder after multiplication by \(E_i^{-1}\) costs \(O_K(h^2w^{-3})\). In fact \([x^j]E_i=O(1+j)\) from the local Euler factors, so the cubic moment is bounded at \(x=2^{-\sigma}\le1/2\) and \(\|E_i^{-1}\|_\sigma=O_K(h^2)\). Then
\[
 \frac{\partial E_i}{E_i}=-\frac{2y}{1-y}+O_{\|\cdot\|}(1),\qquad
 \frac{\partial^2 E_i}{E_i}
       =\frac{2y^2}{(1-y)^2}+O_{\|\cdot\|,K}(h).
\]
These follow by differentiating the factor \((1-y)^2\), since the remaining local series \(1/P_{i2}\), its inverse and its first two derivatives have bounded norms there. This proves (2).

## The truncated small alphabet

Use the S of JointWidth with 2 in place of 5. Put \(V=2\cdot2^{-s}\) as a Dirichlet monomial, \(u(n)=1-\bar\chi(n)\), and \(Du(n)=u(2n)-u(n)\) in this paragraph only. On the restricted twisted series, denoting the underlying field coefficient by a, the removed part of the squared correction is exactly
\[
 (1-V)^2*(u a) -2V(1-V)*((Du)a) + V^2*((D^2u)a).
\]
Expand the three terms at the original index n before the dilations by 2 and 4 to check this identity. The differences are \(O(w^{-1})\) and \(O(w^{-2})\) by the log derivative bounds, and every source term is supported at \(n\ge H/4\). On dividing by the full corrected series, the residual norm for \(B\to\infty\) is
\(O_K((1+B+B^2)B^C e^{-(\log B)^2})=o(1)\)
by the same Rankin bound as in JointWidth. For bounded B the only small prime is 2 and the omitted series costs \(O(h/H)\) before multiplying by the \(O_K(h^2)\) inverse. Thus \(E_i/(J_i A_i)=1+o(1)\) in the earlier norm and with the earlier derivative control.

## Passing to the actual powers

Define \(U^+=\sum_{p\in P}p^{-s}R_p^+(2^{-s})\). Let \(M_i=\sum_{p\in P}p^{-s} C_{p,i}(2^{-s})/A_i(s)\). At \(\sigma=1+K/h\),
\[
 U^+(\sigma)\asymp_K B,\qquad
 \|M_i-U^+J_i\|_\sigma=o_K(B J_0(\sigma)).
\]
The first relation uses \(\sum_{p\in P}p^{-\sigma}\asymp_K 1/B\) and the geometric square in \(R_p^+\). The second follows from (2), the small-alphabet estimate and \(\|J_1\|_\sigma\le J_0(\sigma)\). The corresponding bounds at \(\sigma'=1+K/(2h)\) have comparable reference mass, so derivatives of the error of order j on the original line cost \(o_K(h^j B J_0(\sigma))\) by Cauchy's formula. Taking K sufficiently small gives \(2M_0(\sigma)>2\) even for bounded B because the square component alone contributes \(\gg B/K^2\) for \(K\le1\).

Apply the characteristic-function argument of JointWidth to \(U^+J_0\). The common component now has coefficients bounded below by a fixed multiple of \(y^2/(w^2(1-y)^2)\) at each prime. Its normalized 2-adic distribution is a shift of the sum of two independent geometric variables. It gives variance \(\gg_K h^2\), the same exponential moment bound, and at \(c/h\le |t|\le t_0\) the earlier modulus bound squared. The high-frequency prime-arc estimate is unchanged. The uniform norm and derivative errors just proved transfer the fixed gaps, Taylor bounds and positive variance to the actual \(M_0\); they also give \(|M_1(\sigma+it)|/(2M_0(\sigma))\le1/2+o(1)\). Here the Taylor expansion and power r use the **actual** \(M_0\), retaining all its cumulants to the stated accuracy. The signed local limit and the final comparison of the two signs in JointWidth therefore apply unchanged. The additional factor \(1/A_i\) in JointStability obeys the same central and global bounds since \(1/E_i\) is of order \(h^2\) at the real point and has norm \(O_K(h^2)\).

## Leading lower coefficient when B diverges

For \(B\to\infty\) one may use any fixed \(K>0\). In the dyadic case the geometric square in the positive reference distribution supplies \(1-o(1)\) of its weight because it costs \(\asymp_K B^2\) per p, compared with \(O_K(B+1)\) for the other terms. In the inert case JointWidth (2) and its proof give \(r_{pj}/5^j=f(u)\log5/w+O(w^{-2}+5^{-j}/w)\) for \(j\ge1\). Thus the single geometric distribution likewise supplies all but a vanishing relative error in mass and scaled first moment. The mean prime log is \(h+O(w)=h+o(h)\) and the additional split primes contribute \(O(\log Y)=o(h)\) to the mean by the split prime estimate. The actual mean and the actual tilt in both cases are consequently
\[
 \mu=(1+m/K+o(1))h,\qquad
 \log(2M_0(\sigma))=m\log B-2\log\log B+O_K(1).
\]
Here the mean uses \((\log d)/(d^{K/h}-1)\sim h/K\) per geometric component, and the scale uses \(J_0(\sigma)\asymp B/(\log B)^2\). The lower bound with \(r\) nearest \(L/\mu\) gives \(m/(1+m/K)\) in the liminf of (1). Let fixed K grow. The upper bound is JointTaper. The same calculation gives (1) for the common-error suprema because the extra factor and omitted log weight change the bound by at most polynomial factors in L.
