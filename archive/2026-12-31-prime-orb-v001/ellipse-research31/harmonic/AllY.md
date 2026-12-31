# Negativity of the corrected mass multiplier on the whole right ray

For the normalized, common probability bump and the exact correction of [Long](../../ellipse30/Long.md), the multiplier satisfies
\[
 \boxed{\quad \Phi_0(1+y)<0\quad\text{for every real }y>0.\quad}
\]
In particular \(\widehat K_0(1+y)=\widehat W(1+y)\Phi_0(1+y)<0\) there. This statement is independent of the support width. It need not hold for independently chosen correction bumps. See [MomentSign](MomentSign.md) for a short noncomputational proof of the initial derivative sign. The global proof here is written with a **finite rational certificate** [AllY.py](AllY.py), [results](AllY.json), requiring only standard Python. It also gives
\[
 -0.2952066676<\kappa=\Phi_0'(1)<-0.2952066673.
\]

## 1. An entire-interval test with a removable double zero

Use \(F_0(s)=\zeta(s)L_\varepsilon(s)\), \(\varepsilon\) the quadratic character modulo 23, and write
\[
 G(y)=yF_0(1+y),\qquad a=G_1/G_0,\qquad \beta=a^2-2G_2/G_0,
 \qquad G_j=[y^j]G(y).
\]
Here G is not divided by the residue. Direct differentiation gives
\[
 -\Phi_0(1+y)/y =
 Q(y)=\frac{G'(y)-aG(y)+\beta y G(y)}{y^2}.
\]
The numerator and its first derivative vanish exactly at zero by the definitions of a and β, so that \(Q(0)=-\kappa\). It is important to preserve both cancellations when checking a closed interval reaching zero.

The script constructs a polynomial P with rational coefficients approximating G on the **complex** closed half-unit neighborhood of \([0,2]\), with
\[
 |P-G|<10^{-12}. \tag{1}
\]
The proof of this estimate follows in §§2–3. Write \(a_P,\beta_P,Q_P\) for the corresponding expressions evaluated using P, ensuring the double zero algebraically. The rational checks give
\[
 1.9<P_0<2.1,\quad |P_2|<0.1,\quad
 .155<a_P<.1555,\quad .0472<\beta_P<.048.
\]
Cauchy at zero gives \(|G_j-P_j|\le 2^j10^{-12}\), hence \(|a-a_P|<3\cdot10^{-12}\), \(|\beta-\beta_P|<10^{-11}\) by substitution. The constant term \(Q(0)=3G_3-aG_2+\beta G_1\) differs from \(Q_P(0)\) by less than \(5\cdot10^{-11}\). The certificate checks \(0.2952066674<Q_P(0)<0.2952066675\).

Throughout the quarter-unit neighborhood of the interval, (1) gives \(|G'-P'|\le4\cdot10^{-12}\) and the estimates below give \(|P|\le10^5\). Thus the difference of the two numerators in Q and \(Q_P\) is at most \(10^{-5}\) there by the triangle inequality. On \([0,2]\) its second derivative is at most \(32\cdot10^{-5}\) by Cauchy on disks of radius \(1/4\). Applying real Taylor with the exact double zero yields
\[
 \sup_{0\le y\le2}|Q(y)-Q_P(y)|\le 16\cdot10^{-5}.
\]
Finally \(Q_P(y)=\sum_{j=0}^d q_j y^j\) has \(d=270\). Write \(t=y/2\). Its Bernstein coefficients on this interval are
\[
 b_k=\sum_{j=0}^k\frac{\binom kj}{\binom dj}2^j q_j,\qquad 0\le k\le d,
\]
as seen by expanding \(t^j(t+(1-t))^{d-j}\). The script verifies each \(b_k>108/1000\) exactly. Since \(\binom dk t^k(1-t)^{d-k}\) are nonnegative and sum to one, this proves \(Q(y)>0.107\) on the **whole** interval. No sampling gap is involved.

## 2. Analytic approximants

Use \(N=460,\ s=1+y,\ |\Im y|\le1/2,\ -1/2\le\Re y\le 5/2,\ |y|\le5/2\) as appropriate on the stated complex neighborhood. For the progression starting at \(b=N+r,\ 1\le r\le q,\ q=1\) or 23, Euler summation through order 16 gives
\[
 \sum_{j\ge0}(b+qj)^{-s}
 =\frac{b^{-y}}{qy}+\frac{b^{-y}}{2b}
   +b^{-y}\sum_{\substack{1\le j\le15\\j\ {\rm odd}}}
     \frac{B_{j+1}q^j}{(j+1)!\,b^{j+1}}\prod_{v=1}^j(y+v)
   +R_{q,b}(s).
 \tag{2}
\]
Initially use \(\Re s>1\), then the convergent remainder continues this equality. For detail, the sawtooth \(\{x\}-1/2\) integrated against the first derivative of \((b+qx)^{-s}\) gives on each unit interval the trapezoid sum minus the integral. Repeated integration by parts uses periodic Bernoulli polynomials \(B_j(\{x\})/j!\), with derivative \(B_{j-1}(\{x\})/(j-1)!\) off the integers, matching endpoints for \(j\ge2\), odd endpoint values zero above degree 1. The remainder is bounded by the integral of the absolute sixteenth derivative times \(\sup|B_{16}(\{x\})/16!|\). The nonconstant Fourier coefficients of this polynomial are \(-(2\pi i n)^{-16}\) by integration by parts, with constant zero, hence its sup is at most \(4/6^{16}\). The script computes the endpoint Bernoulli numbers by their usual binomial recurrence. This gives
\[
 |R_{q,b}(s)|\le
 \frac{4}{6^{16}} \prod_{i=0}^{15}(4+i)
 \frac{q^{15} b^{-15-\Re s}}{15+\Re s}
 \le \frac1q\,\frac{4\cdot 22\prod_{i=0}^{15}(4+i)}{120^{16}\cdot15}
 <\frac{10^{-16}}q .
\]
Here \(b\ge20q,\sqrt b<22\).

For \(Z(y)=y\zeta(1+y)\), use the first N terms then \(y\) times (2) at \(q=1\). For \(L(y)=L_\varepsilon(1+y)\), use the first N signed terms then combine all 23 progressions with weights \(\varepsilon(r)\). The numerator of the integral term vanishes at zero, so division by y is removable. Dropping remainders therefore costs at most \(2.5\cdot10^{-16}\) and \(10^{-16}\) respectively.

For the size bounds used in §1, the first N terms before multiplication by y cost at most \(\sum_{n\le N}n^{-1/2}<44\). Each regular part of (2) (half endpoint and higher corrections) costs less than \(1/10\) since \(b^{-1/2}<1/21\) and the coefficient after that factor is at most
\[
 \tfrac12+\sum_{\substack{1\le j\le15\\j\ {\rm odd}}}
 \frac{4}{6^{j+1}}\frac{\prod_{v=1}^j(v+3)}{20^j}<1,
\]
by the same Fourier estimate and a geometric comparison. The integral term costs at most 22 after multiplication by y for Z. For L subtract 1 from each \(b^{-y}\) in the numerator, using \(\sum_r\varepsilon(r)=0\). Then \(|(b^{-y}-1)/y|\le22\log b<154\) by integrating the exponential along the segment. Thus \(|Z|<140,\ |L|<205\), and \(|G|<30000\).

## 3. Rational approximation and rounding

The polynomials in the script use integer coefficients scaled by \(S=10^{100}\), and exact rational arithmetic after forming the product. The log routine for n uses \(k=\lfloor\log_2 n\rfloor\) and the series for \(2\operatorname{arctanh}\) at \(1/3\) and \((n-2^k)/(n+2^k)\). As in MomentSign each odd-power recurrence loses fewer than \(9/8\) scaled units by geometric summation and each summand loses fewer than four. The 120-term tail costs less than one unit since \(2S(9/8)<3^{241}\). Since \(n\le483,\ k\le8\), the resulting log error is below \(5000/S\).

The routine expo generates the polynomial of degree 120 for \(n^{-y}\) by the exponential coefficient recurrence with downward integer rounding. Each exact coefficient has size at most \(e^7<1100\); the scaled coefficient error therefore satisfies \(E_j\le7 E_{j-1}/j+5000\cdot1100+1\), \(E_0=0\). Iteration gives \(E_j<10^{11}\) since the products of denominators in the last h steps are at least \(h!\). On \(|y|\le2.5\) the evaluation error from these rounded coefficients is at most \(10^{11}\cdot 3^{120}/S<10^{-30}\). The Taylor tail is bounded by \(2\cdot18^{121}/121!<10^{-44}\). The same bounds apply to the quotient after subtracting the constant and dividing by y, by bounding the shifted coefficients at radius 2.5. Subsequent scaling rounds each coefficient by less than \(1/S\), costing at most \(3^{135}/S<10^{-35}\) for each polynomial. Integer products and additions are exact. The same coefficient bounds as in §2 for the regular correction polynomials apply to these errors, so even summing fewer than 2000 such contributions and multiplying by 2.5 does not reach \(10^{-25}\). The two approximants therefore have errors below \(3\cdot10^{-16}\) and \(2\cdot10^{-16}\) respectively. Their product P satisfies (1) by §2. No printed floating-point value is used for a sign decision.

## 4. The ray beyond 2

For \(y\ge2\), set \(g(y)=1/y-a+\beta y\). We have \(a<.156,\ \beta>.047\) from §1. The prime-power table gives
\[
 0\le -F_0'/F_0(1+y)\le 2\sum_{n\ge2}\frac{\log n}{n^{1+y}}.
\]
At 2 the right side is at most
\[
 2\left(\frac{\log 2}{8}+\frac{\log 3}{27}
       +\int_3^\infty\frac{\log t}{t^3}\,dt\right)
 =2\left(\frac{\log 2}{8}+\frac{\log 3}{27}+\frac{\log 3}{18}+\frac1{36}\right)
 <.438<g(2).
\]
The last comparison uses \(.69<\log 2<.7,\ \log 3<1.1\), immediate from the same log series. For larger y this sum is at most its value at 2 times \(2^{2-y}\). On \([2,3]\), \(g(y)\ge1/3-.156+3\cdot.047>.318\) by monotonicity of \(1/y+.047y\) there, and \(g'\ge-.25+.047\). For \(y\ge3\), \(g\ge2\sqrt{.047}-.156>.277,\ g'\ge-1/9+.047\). Both estimates give \(g'+(\log 2)g>0\), so \(2^y g(y)\) increases. Hence \(-F_0'/F_0(1+y)<g(y)\) throughout. Since \(F_0(1+y)>0\), this proves the claimed sign.

This proof uses the arithmetic mass identity as a separate input. Its finite calculations are ordinary exact integer and rational arithmetic, not a Lean replay.
