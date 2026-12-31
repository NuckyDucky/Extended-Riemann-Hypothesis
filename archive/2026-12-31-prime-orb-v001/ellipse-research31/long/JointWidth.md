# The order of the absolute cost throughout the taper range

Fix the simple inert correction \(d=5,m=1\) of [Words](Words.md) with the averaged switch of [JointTaper](JointTaper.md). Let \(w\to\infty,\ w\le h=\log H,\ B=h/w\). All constants below may depend on the fixed smoothing and averaging density. For either sign, if \(\bar V_\pm=\sum (\pm\bar\Delta(n))_+W(n/Z)\), then
\[
 \boxed{\quad
 \log(\bar V_\pm/Z)\asymp \frac{L}{h}(1+\log B).
 \quad}                                                           \tag{1}
\]
In particular \(w=h/\log h\) has cost \(\exp(\Theta(L\log\log h/h))\) relative to Z, and a fixed fractional width \(w=\delta h\) costs \(\exp(\Theta_\delta(L/h))\). This is a result about variation. The signed smoothed value has the same transfer as before.

The upper bound is JointTaper. To prove the lower bound it suffices to rule out a sequence with the ratio of the two sides tending to zero. Every such sequence would have a further subsequence with either \(B\to\infty\) or B bounded. In the bounded case a positive ratio depending on the subsequence bound \(B_*\) suffices.

## Columns containing one large prime

Choose a compact nondegenerate interval \([a,b]\subset (0,1)\) on which the density f in JointTaper is bounded below by a positive constant. Use the turn primes P in all full dyadic intervals inside
\([H e^{wa},H e^{wb}]\), so there are \(\asymp w\) such intervals. On a bounded-B subsequence put \(S=\{5\}\). When \(B\to\infty\), put
\[
 Y=\exp(h/(\log B)^2),\qquad
 S=\{5\}\cup\{3e^w<p\le Y:\ a_0(p)=2,\ p\text{ prime}\}.
\]
Here \(Y>3e^w\) eventually. A slot is smaller than \(2He^w\), so it contains at most one prime from P and, if it does, the only other permissible prime from S is 5. Twist the S primes other than 5 by \(-1\) as in [Joint](Joint.md). Use \(A_i\) there with the present S and averaged cutoff. Put \(x=5^{-s}\),
\[
 E(x)=\frac{1-5x}{1-x^2},\quad
 C_p(x)=\sum_{j\ge0} c_j \phi_j x^j,\quad
 \phi_j=\bar\chi(p5^j),\quad c_{2l}=1,\ c_{2l+1}=-5 .
\]
The notation \(\bar\chi\) and \(\overline\chi\) is identical. The numerator replacing U in Joint (2) is \(\sum_{p\in P}p^{-s}C_p(x)\) for both rows.

The ratios \(R_p=C_p/E=\sum_{j\ge0}r_{pj}x^j\) have the uniform bounds
\[
 0\le r_{p0}=\phi_0\le1,\qquad
 c\,5^j/w\le r_{pj}\le C\,5^j/w\qquad(j\ge1).                     \tag{2}
\]
Indeed \(r_{p1}=5(\phi_0-\phi_1)\) and \(r_{pj}=5r_{p,j-1}+c_j(\phi_j-\phi_{j-2})\) for \(j\ge2\). Write \(u=\log(p/H)/w\). The negative derivative of \(\bar\chi(e^v)\) is the convolution of \(k(v-\log H)\) from JointTaper with the scaled density \(f(v/w)/w\), and \(\int k=1\). Taylor expansion gives
\(\phi_0-\phi_1=f(u)\log5/w+O(w^{-2})\) and
\(\phi_j-\phi_{j-2}=-2f(u)\log5/w+O((1+j)/w^2)\).
After division by \(5^j\) the errors in the recurrence sum to \(O(w^{-2})\). The multiplier of \(f(u)\log5/w\) is \(1-2\sum_{k=2}^j c_k5^{-k}\), equal to 1 for odd j and \(1-2\cdot5^{-j}\) for even j. This proves (2) even far beyond the cutoff of the polynomial \(C_p\).

## The other small primes

Fix a sufficiently small constant \(0<K\le1\), chosen below. At \(\sigma=1+K/h\), let
\[
 J_i(s)=\prod_{p\in S\setminus\{5\}}P_{ip}(-p^{-s}),\quad
 U_*(s)=\sum_{p\in P}p^{-s}R_p(5^{-s}),\quad
 M_i(s)=\frac{E(5^{-s})U_*(s)}{A_i(s)}.
\]
Uniformly on \(\Re s\ge1+K/(2h)\) we have
\[
 M_i(s)=U_*(s)J_i(s)(1+o(1)),                                     \tag{3}
\]
with the error coming from an analytic factor \(E/(J_i A_i)\) tending to one even in absolute coefficient norm. This use of (3) precedes taking a large power.

For bounded B the omitted 5 powers cost \(O(1/H)\) before inversion, and the complete inverse costs \(O_K(h)\). For \(B\to\infty\) repeat the decomposition \(\delta_i=D*(u a_i)+e_i\) in Joint, restricted and twisted, with \(u=1-\bar\chi\). The restricted absolute field series at \(1-1/\log Y\) has norm \(O(B^C)\) since \(p^{1/\log Y}\le e\) and \(\sum_{p\in S\setminus\{5\}}2/p=\log(\log Y/w)+O(1)\) by [FixedK](FixedK.md). The restricted inverse satisfies the same bound at \(1+K/(2h)\). Rankin on \(n\ge H/5\) saves \(O(\exp(-(\log B)^2))\). In the first summand D cancels the full correction inverse. In the second, \(u(n)-u(n/5)=O(1/w)\) absorbs all but \(O_K(h/w)\) of its norm. The relative residual is therefore \(O_K(B^{C'}\exp(-(\log B)^2))=o(1)\), proving (3) by geometric inversion. Cauchy's estimate gives derivatives of the error factor of size \(o(h^j)\) for each fixed order j at points of the original line.

## Size and concentration

Each dyadic interval \([X,2X]\) in P contributes \(\asymp1/h\) to \(\sum_{p\in P}p^{-\sigma}\) by the turn prime estimate, uniformly for \(0<K\le1\). Thus by (2)
\[
 U_*(\sigma)\gg 1/K,\qquad U_*(\sigma)\ll 1+1/K .
\]
The geometric tail over \(j\ge1\) supplies the lower bound. Also \(J_0(\sigma)\ge1\) and, when \(B\to\infty\), \(J_0(\sigma)\asymp B/(\log B)^2\) by the split prime estimate. Choose K so small that \(M=2M_0(\sigma)>2\) eventually on either subsequence. For unbounded B tending to infinity, \(\log M\sim\log B\). Uniformly in t, \(|M_1(\sigma+it)|/M\le1/2+o(1)\), by (2), (3) and the absolute inverse comparison at split primes.

The coefficients of \(U_*J_0\) at \(\sigma\), normalized to sum one, define a probability on log norms. Its mean is \(\asymp_K h\), variance \(\asymp_K h^2\), and its third absolute moment is \(O_K(h^3)\). In detail, \(h\le\log p\le2h\), and (2) gives a geometric upper bound on \(j/h\) with exponential tails and positive probability on each of two fixed separated intervals of \(j/h>0\), conditionally at each p. The independent \(J_0\) part has bounded exponential moment at increment \(K/(4h)\) since \(\sum_{p\le Y,\ a_0(p)=2}(\log p)/p\ll\log Y\). The same exponential moment bound holds for the whole probability. Its analytic transform is consequently bounded away from zero in a sufficiently small fixed multiple of the disk of radius \(1/h\) about \(\sigma\), by the mean-value estimate. By (3) the actual \(2M_0\) has logarithmic derivatives there giving \(\mu\asymp_K h,\ v\asymp_K h^2\) and cubic remainder \(O_K(h^3|t|^3)\) as in Joint (3). Here \(\mu=-(\log M_0)'(\sigma)\) and \(v=(\log M_0)''(\sigma)\).

The characteristic ratio of \(2M_0\) has modulus bounded by \(1-\eta\) for \(c/h\le|t|\le H^{7/8}\), for some \(\eta>0\) depending on K and any fixed sufficiently small c. For \(c/h\le |t|\le t_0<\pi/\log5\), extract from (2) the common positive component with weights \(c'5^j/w\) for \(j\ge1\). Its fraction of the total is bounded below. Its geometric distribution in j alone gives a fixed gap, by the denominator ratio in Joint. For \(t_0\le|t|\le H^{7/8}\) use the same component and the prime phases separately on each dyadic interval. A fixed sufficiently short arc contains fewer than half of the turn primes there. We give the details since a gap decreasing with h might fail to absorb the error of (3) when B increases slowly.

For any interval of length N sufficiently large the number of primes is \(O(N/\log N)\), uniformly in its location. Here is the elementary upper sieve proof. Take \(\xi=N^{1/12}\), \(G=\sum_{r\le\xi}\mu_{\mathbb Z}(r)^2/\varphi(r)\gg\log\xi\), where \(\mu_{\mathbb Z}\) is the ordinary Möbius function. The lower bound follows by partial summation from the positive lower density of squarefree integers, itself immediate from \(\sum_{n\ge2}n^{-2}<1\). Put \(y_r=\mu_{\mathbb Z}(r)/(\varphi(r)G)\) and \(\lambda_d=d\sum_{r\le\xi,\,d\mid r}\mu_{\mathbb Z}(r/d)y_r\). Then \(\lambda_1=1,\ \sum_{d:\,r\mid d}\lambda_d/d=y_r\), with all indices at most \(\xi\). The sum over interval integers of \((\sum_{d\mid n}\lambda_d)^2\) covers all primes exceeding \(\xi\). It is
\(N\sum_{r\le\xi}\varphi(r)y_r^2+O((\sum|\lambda_d|)^2)=N/G+O(\xi^6)\)
by the divisor sum for the greatest common divisor and the trivial weight bound. Add the smaller primes to prove the sieve estimate.

On \([X,2X]\) the preimage of an arc of radius \(\delta\) under \(t\log n\bmod 2\pi\) is covered by \(O_{t_0}(|t|)\) intervals of length \(C\delta X/|t|\). For fixed \(\delta>0\) the length is at least \(X^{1/9}\) eventually since \(X\ge H\). The upper sieve costs \(O_{t_0}(\delta X/\log X)\), below half the turn count for small enough \(\delta\). This proves a fixed gap for the common component, and hence for the full ratio by positivity and (3).

## Shell extraction

The exact marked difference in Joint (2) is now
\[
 \frac{(-1)^{r+1}}r\big[(2M_0(s))^r-(-M_1(s))^r\big].
\]
Take r nearest \(L/\mu\), so \(r\asymp_K L/h\). The same Gevrey-\(3/2\) subwindow and the local integral in Joint give an absolute lower bound
\[
 (1+o(1))\,\frac{Z^\sigma M^r L\widehat V(1)}{r\sqrt{2\pi r v}}
\]
on the total variation. The central estimate uses the actual mean and variance, the fixed intermediate gap just proved absorbs the factor r in the exponent, and the tail beyond \(H^{7/8}\) absorbs \(2^r\) as before. Since \(\log M\) is positive and grows as \(\log B\) when B tends to infinity, this proves the lower order in (1) for the total variation. The signed sum is \(O(Z\log Z)\) by JointTaper and the elementary prime-power bound, so each sign has half the variation to relative \(o(1)\).
