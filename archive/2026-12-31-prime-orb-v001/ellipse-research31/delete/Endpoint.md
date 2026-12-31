# Exact scale of the truncated deletion cost

Written proof, 31 December 2026. The asymptotic analysis here is separate from the Lean module.

Let \(P\) be finite, \(D=\prod_{p\in P}p\) and \(P'=\{p\in P:p\nmid c\}\). For the signed inverse \(b\) and \(|h|\le1\) periodic modulo \(c\), assume the sharp periodic estimate for \(a\) in [Review §1](../../digest31-review/Review.md). Then
\[
 \left|\sum_{n\le X,(n,D)=1} a(n)h(n)\right|
 \le c\sqrt X\ U(X,P'),\qquad
 U(X,S)=\sum_{\substack{d\le X\\ p\mid d\Rightarrow p\in S}}\frac{|b(d)|}{\sqrt d}.
\]
Indeed include the mask of all primes in \(P\setminus P'\) in \(h\) for free. This weight is still periodic modulo \(c\). Expand by the restricted inverse over \(P'\), then apply the estimate at \(X/d\) to \(k\mapsto h'(dk)\), retaining \(d\le X\). This is at least as good as the unrestricted reduced-period product in Review §2 because the factors on the removed primes are each at least one. If desired a further subset \(E\subseteq P'\) may be absorbed into the period at cost \(\prod_{p\in E}p\), replacing \(P'\) by \(P'\setminus E\). For instance \(p=2\) is a turn prime, since \(A(2)=0,B(2)=2\), so the cost 2 improves \(1+1/\sqrt2+1/2\) in the full product when \(c\) is odd. At 23 the quadratic term vanishes.

For \(S=\{p:p\le Y\}\), put \(L=\log X\), and assume \(X,Y\to\infty\). If \(\log Y/\log L\to\kappa\in(0,\infty)\), then
\[
 \boxed{\frac{\log U(X,S)}{\log X}\longrightarrow \max(0,\tfrac12-\tfrac1\kappa).}
\]
In particular subpower cost holds for every \(Y\le(\log X)^{2+o(1)}\), with arbitrary fixed powers of \(\log\log X\) allowed on top of \((\log X)^2\). The exponent is sharp for this **absolute truncated sum**, and does not imply a lower bound for the signed discrepancy. The upper estimate also holds if \(S\) is replaced by a subset varying with \(c\).

## Upper estimate

For \(0\le\delta<1/2\), set \(\sigma=1/2+\delta\). The support table for \(b\) yields
\[
 U(X,S)\le X^\delta\prod_{p\le Y}\big(1+|a(p)|p^{-\sigma}+|m(p)-1|p^{-2\sigma}\big)
 \le X^\delta\exp\big(2\sum_{p\le Y}p^{-\sigma}\big).
\]
For fixed \(\kappa\), choose \(\delta=\max(0,1/2-\log L/\log Y)\). The quantity \(1-\sigma\) stays bounded below by a positive constant. Chebyshev's estimate and dyadic summation give \(\sum_{p\le Y} p^{-\sigma}\ll_\kappa Y^{1-\sigma}/\log Y\) uniformly. To check uniformity, sum trivially over integers up to \(\sqrt Y\), then use dyadic intervals above \(\sqrt Y\), where the logarithm is comparable to \(\log Y\), and a geometric series of ratio \(2^{-(1-\sigma)}\). The Chebyshev estimate follows by observing that the primes between \(n\) and \(2n\) divide \(\binom{2n}{n}\le4^n\), summing on dyadic endpoints to obtain \(\sum_{p\le t}\log p=O(t)\), and separating primes at \(\sqrt t\). Our choice gives \(Y^{1-\sigma}\le L\). Hence
\[
 \log U(X,S)\le \max(0,\tfrac12-\log L/\log Y)L+O_\kappa(L/\log Y).
\]
The bound also covers smaller \(Y\) by monotonicity.

## Elementary abundance of split primes

Write \(M(x)=\sum_{n\le x}m(n)=Rx+O(\sqrt x)\), \(R=3\pi/\sqrt{23}>0\), directly by the two ellipses. In detail both have area \(2\pi x/\sqrt{23}\) by the linear change of variables taking the positive quadratic form to a Euclidean squared norm. In that norm any point of a unit lattice square is within a fixed distance of its center. The union of the squares centered at the counted points is between norm balls of radii \(\max(0,\sqrt x-O(1))\) and \(\sqrt x+O(1)\), up to null sets, and excluding the origin costs one.

For the mass row define \(\Lambda_m\) by \(m\log =m*\Lambda_m\), where the left side is pointwise multiplication by \(\log n\). Multiplicativity and the formal logarithmic derivative give support on prime powers, values \(2\log p\) at all split powers and even inert powers, zero at odd inert powers, and \(\log23\) at powers of 23. Thus \(\sum_{d\le x}\Lambda_m(d)\ll x\) by the preceding Chebyshev argument, with \(O(\sqrt x\log x)\) from powers of exponent at least two. Partial summation gives \(\sum_{d\le x}\Lambda_m(d)/\sqrt d\ll\sqrt x\). Consequently
\[
 Rx\log x+O(x)=\sum_{n\le x}m(n)\log n
 =\sum_{d\le x}\Lambda_m(d)M(x/d)
 =Rx\sum_{d\le x}\Lambda_m(d)/d+O(x).
\]
The higher powers contribute \(O(1)\) to the harmonic sum by \(\sum_{n\ge2}\log n/(n(n-1))<\infty\). Hence
\[
 2\sum_{p\le x,\ \mathrm{split}}\frac{\log p}{p}=\log x+O(1).
\]
Subtract the same estimate at \(x/K\), choosing \(K>1\) fixed so that \(\log K\) exceeds twice the uniform error bound by at least 1. Each summand in the difference is at most \(2K\log x/x\). It follows that \((x/K,x]\) contains \(\gg x/\log x\) split primes. This uses only the mass Euler table and the ellipse area estimate.

## Lower estimate

Since \(U\ge1\), take \(\kappa>2\). Put \(k=\lfloor L/\log Y\rfloor\) and let \(r\gg Y/\log Y\) count the split primes in \((Y/K,Y]\). Each product of \(k\) distinct such primes is at most \(X\) and has \(|b(d)|\ge1\). As \(r/k\to\infty\),
\[
 U(X,S)\ge \binom{r}{k}Y^{-k/2}
       \ge \left(\frac{r}{k\sqrt Y}\right)^k
       \ge \left(\frac{c_0\sqrt Y}{L}\right)^k
\]
for an absolute \(c_0>0\). The binomial bound follows termwise from \((r-j)/(k-j)\ge r/k\) for \(0\le j<k\). Taking logs gives the required matching lower bound, even within \(O_\kappa(L/\log Y)\) after accounting for the floor. This survives deletion of primes dividing \(c\) whenever \(c\le X^{O(1)}\), since they account for at most \(O(L/\log Y)\) primes in the selected interval.

Thus the exact subpower threshold for this method at \(c=1\) is \(\limsup\log Y/\log\log X\le2\). For necessity along any subsequence violating this, minorize by a fixed \(\kappa>2\) on that subsequence. This says nothing about possible gains from retaining signs between dilates.


## Size inside the threshold and the transition at exponent two

A more precise two-sided comparison holds for \(X,Y\to\infty\), \(Y\le L^A\), with \(A>2\) fixed. Here \(S\) includes all primes up to \(Y\).
\[
 \log U(X,S)\asymp_A
 \begin{cases}
 \sqrt Y/\log Y,&Y\le L^2,\\
 (L/\log Y)\big(1+\log(\sqrt Y/L)\big),&L^2\le Y\le L^A .
 \end{cases}
\]
For the lower bound choose \(k=\lfloor\alpha\min(\sqrt Y,L)/\log Y\rfloor\) with \(\alpha>0\) a sufficiently small absolute constant. The estimate for \(r\) above ensures \(r/(k\sqrt Y)\ge 2\max(1,\sqrt Y/L)\), and \(Y^k\le X\). Apply the same binomial argument. The upper bound uses \(\delta=0\) in the first case and the previous optimized value in the second case. Furthermore when \(L^2\le Y\le L^A\), the original choice \(k=\lfloor L/\log Y\rfloor\) and the upper estimate give the additive precision
\[
 \log U(X,S)=(L/\log Y)\left(\log(\sqrt Y/L)+O_A(1)\right).
\]
In particular for fixed \(B>0\) and \(Y=L^2(\log L)^B\), the leading term is
\((B/4)L\log\log L/\log L\). At \(B=0\) one has instead order \(L/\log L\). For \(B<0\) the order is \(L(\log L)^{B/2-1}\). Unlike the truncated cost, the full product has logarithm comparable to \(\sqrt Y/\log Y\) throughout, by the same supply of split primes with \(|a(p)|\ge1\) and the upper estimate with \(\delta=0\). Thus hard truncation genuinely enlarges the subpower range.


## Consequence for the coupled long-factor reduction

This paragraph takes the smoothed estimate (3) and parity transfer (4) in [Long.md](../../ellipse30/Long.md) as inputs. It adjusts only the small-prime threshold. The displayed \(E_\sigma(z)\) there satisfies
\[
 \log E_\sigma(z)\le 4\sum_{p\le z}p^{-\sigma}
                    +2\sum_{p}p^{-2\sigma}.
\]
With \(L=\log Z\), \(\sigma=1/2+1/L+\max(0,1/2-\log L/\log z)\), and \(z\le L^{2+o(1)}\), this logarithm is \(o(L)\). The first sum is bounded by the preceding dyadic argument, and the second by \(\log\zeta(1+2/L)\le\log(1+L/2)\) from the Euler product and integral comparison. Thus both the zero-block discard and the parity transfer retain \(MZ^{1/2+o(1)}\) error on this larger range.

One can reach the **endpoint power** of the wider shell budget with a sufficiently small constant multiplier. Fix \(J\ge1\), \(M=1\), and let \(b\) here denote the shell scale. Define
\[
 \sigma_*=\tfrac12+49\log b/L,\quad
 \kappa_*=(1-\sigma_*)^{-1},\quad
 \sigma=\sigma_* -1/\log L,\quad z=\eta L^{\kappa_*}.
\]
On \(b^{2J+98}\le Z\le b^{2J+102}\), the values of \(\sigma_*\) lie in a compact subinterval of \((1/2,1)\) depending only on \(J\). For \(L\) large the same is true of \(\sigma\), and \(\kappa_*\) is bounded. In particular \(1-\sigma\ge \alpha_J>0\). Therefore for fixed \(0<\eta\le1\) we have
\[
 \log E_\sigma(z) \le C_J\eta^{\alpha_J}\,L/\log L+O_J(1)
\]
for all sufficiently large \(L\), since \(L^{\kappa_*(1-\sigma)}=L\exp(\kappa_*)\). Choose \(\eta=\eta_J\) so small that \(C_J\eta^{\alpha_J}<1/2\). Then
\[
 Z^\sigma E_\sigma(z)
 \ll_J \sqrt Z\, b^{49}\exp(-L/(2\log L)).
\]
The same error holds at the uniform cutoff \(z=\eta_J L^{(2J+102)/(J+2)}\), by the same upper bound on the two prime sums. This includes the upper endpoint exponent previously excluded by the fixed-\(\sigma\) estimate, with the stated restriction on the constant. The varying version has exponent as high as \((2J+98)/J\) at the lower shell edge. It does not bound the surviving signed population. For the application of (4), the coefficients in the ellipse count, the two kernel derivative integrals and the trivial zero-block bound must remain uniform in \(\sigma\) on this fixed compact interval, as they do from the direct estimates in Long.


## Separate elementary estimates for principal and turn primes

Assume the unweighted \(|S_a(x)|\le\sqrt x\) in addition to the local tables. An exact computation through 31 suffices to prove strictly positive \(H_a(\infty)\) and separate the supply of the two split classes. The nonzero \(a(n)\) are \(+1\) at \(1,6,8,23,25,26,27\) and \(-1\) at \(2,3,13,16,24,29,31\), by checking \(-8\le x,y\le8\); this box suffices by \(Q_i\ge(x^2+y^2)/2\). Hence
\[
 S_a(31)=0,\qquad H_a(31)=1072618057/2903050800>2/\sqrt{31}.
\]
Abel summation gives \(H_a(\infty)\ge H_a(31)-2/\sqrt{31}>0\), and \(H_a(t)=H_a(\infty)+O(t^{-1/2})\).

Write \(\Lambda_a=b*(a\log)\). The signed table gives \(|\Lambda_a(p^j)|\le2\log p\) for prime powers and zero off prime powers. Therefore
\[
 O(1)=\sum_{n\le x}\frac{a(n)\log n}{n}
 =\sum_{d\le x}\frac{\Lambda_a(d)}{d}H_a(x/d)
 =H_a(\infty)\sum_{d\le x}\Lambda_a(d)/d+O(1).
\]
Here the first estimate is partial summation with \(\sqrt t\) prefixes. The final error is at most a constant times \(x^{-1/2}\sum_{d\le x}|\Lambda_a(d)|/\sqrt d=O(1)\) by Chebyshev. Removing higher powers, the signed harmonic prime sum is bounded. Let \(I,T\) be the sums of \(\log p/p\) up to \(x\) over identity and turn primes respectively. Then \(2I-T=O(1)\), while \(2I+2T=\log x+O(1)\) by the mass argument. Consequently
\[
 I=\tfrac16\log x+O(1),\qquad T=\tfrac13\log x+O(1).
\]
The lower bounds for truncated costs therefore already hold using **only identity primes**, or using **only turn primes**. This survives any size cutoff in the above argument by allowing a larger constant K in the interval subtraction. It concerns abundance, not cancellation among the coupled terms. At the same time, \(\sum_{p\le x}|b(p)|\log p/p=(2/3)\log x+O(1)\). This gives the exponent \(2/3\) for the full positive Euler product at \(s=1\) by one further partial summation. No zero-location theorem is needed.


## Sharp harmonic asymptotic by an elementary integral equation

Let \(u=|b|\). Given the preceding Mertens bounds, one can upgrade both the cube upper bound and the Euler-log upper bound to
\[
 \boxed{\sum_{n\le x}\frac{u(n)}{n}
 =C_u(\log x)^{2/3}+O((\log x)^{-1/3}),\qquad C_u>0.}
\]
In particular no exponent below \(2/3\) works for the absolute harmonic step. This does not rule out cancellation of the actual signed squarefree sum.

Set \(\lambda\) by \(u\log=u*\lambda\). The formal coefficients of \(TU_p'(T)/U_p(T)\), times \(\log p\), give its prime-power coefficients and all others vanish. In the identity, turn, inert and ramified cases the series are respectively
\[
 \frac{2T}{1+T},\quad \frac{T}{1-T}-\frac{3T^3}{1-T^3},
 \quad \frac{2T^2}{1+T^2},\quad\frac{T}{1+T}.
\]
Thus each prime-power coefficient is at most \(2\log p\) in modulus. By the last paragraph and the convergent higher-power tail,
\(\sum_{n\le y}\lambda(n)/n=(2/3)\log y+O(1)\) uniformly for \(y\ge1\).

Write \(H(t)=\sum_{n\le e^t}u(n)/n\), \(J(t)=\int_0^t H(v)\,dv\). Expanding the finite convolution gives
\[
 tH(t)-J(t)=\sum_{n\le e^t}u(n)\log n/n
 =\tfrac23 J(t)+O(H(t)).
\]
Indeed \(J(t)=\sum_{n\le e^t}(u(n)/n)(t-\log n)\). Since \(H\ge1\), \(J>0\) on \(t>0\). Dividing by \(H(t)\) gives \(J(t)/H(t)=3t/5+O(1)\), hence
\[
 \frac{d}{dt}\log(J(t)t^{-5/3})=O(t^{-2})
\]
almost everywhere for large \(t\). The logarithm is locally absolutely continuous there and its derivative is absolutely integrable at infinity. It therefore tends to a finite real number with error \(O(1/t)\). Exponentiate and use \(J/H=3t/5+O(1)\) again to obtain the displayed asymptotic for all large real \(t\), including the jumps of \(H\).

To identify the constant, put \(T=1/p\), \(U_p(T)=\sum_j u(p^j)T^j\), and write \(M_p,A_p\) for the mass and signed local series. Then
\[
 C_u=\Gamma(5/3)^{-1}
 \left(R^2 H_a(\infty)
 \prod_p\frac{U_p(1/p)^3}{M_p(1/p)^2 A_p(1/p)}\right)^{1/3}.
\]
Indeed the ratio factors are positive and \(1+O(p^{-2})\), by the prime identity \(3u(p)=2m(p)+a(p)\). This holds uniformly for \(T=p^{-1-s},s\ge0\), so the product passes to the limit by absolute convergence. The mass series at \(1+s\) is \(R/s+O(1)\) by partial summation, while the signed series tends to \(H_a(\infty)\). On the other side the harmonic asymptotic gives \(\sum u(n)n^{-1-s}=s\int_0^\infty H(t)e^{-st}\,dt\sim C_u\Gamma(5/3)s^{-2/3}\), by the elementary gamma integral. Cube both sides and compare. All limits here use real \(s\downarrow0\) only.

