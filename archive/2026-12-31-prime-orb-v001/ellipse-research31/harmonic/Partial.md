# A stopped product fold for the corrected kernels

Written derivation, 31 December 2026. Uses [Long](../../ellipse30/Long.md) and the fixed-field area count and strip in [Population](../obstruction/Population.md). No new Lean checks. Here R is the stop requested on the inner factor, not the residue of the mass series. Take \(R=(\log Z)^B\) for any fixed \(B>0\). Write
\[
 D(x)=(C_0/\operatorname{Res}_{s=1}F_0)W(x)-V(x)+\beta(xW'(x)+W(x)),\qquad
 G_i(r,x)=(\log r)W(x)+[i=0]D(x).
\]
Use \(a_i,\mu_i,\Lambda_i\) of Long. In particular \(|a_i|,|\mu_i|\le a_0\) by the local table. Write \(d=d_{\le y}d_{>y}\) for the full prime-power parts. A label \(b(d_{>y})\) is arbitrary of modulus at most one. For a population indexed by exact singleton count above z, any \(y\le z\) works. Arbitrary labels of small valuations need not survive this fold.

**Results.** The original sharp outer cutoff gives (1) below. An alternative cutoff **inside the same allowed rectangle** kills every product containing two distinct primes up to y, regardless of multiplicities. Its error is quantified below. In particular let \(y=R,\ \ell=\log R\). For either row,
\[
 \sum_{d\ge Z/R} b(d_{>R})\mu_i(d)K_i(d/Z)
 =
 \sum_{\substack{Z/R\le c\le Z\\p\mid c\Rightarrow p>R}}
 b(c)\mu_i(c)\left([i=0]D(c/Z)+\sum_{p^j\le Z/c}\Lambda_i(p^j)W(p^jc/Z)\right)+E_i .
 \tag{A}
\]
The absolute sum after grouping the parentheses costs \(O(Z/\ell)\), uniformly in all such labels. The error is \(O(Z/\ell^2)\) for mass and \(O(Z e^{-c_1\sqrt\ell})\) for signed. The mass error order is sharp for arbitrary bounded labels of the rough part. At \(y=R^{1/2}\) or any fixed smaller power of R the same argument gives \(O(Z/\log^3 R)\) mass error, with some rough inner factors restored. A separate version with \(y=R^{1/u}\) gives arbitrary inverse powers of \(\log R\) in the error using positivity alone. All stops preserve \(d\ge Z/R,\ r\le R\). The absolute prices and errors concern grouped sums. They do not approach a square-root error in Z. For comparison, unmarked evaluation by a complete fold returns the original \(\Lambda_i\) question.

## 1. What the literal cutoff does

For \(n\le Z\) put \(T=nR/Z\). With any weight \(b_d\) the exact contribution at product n is
\[
 W(n/Z)\sum_{\substack{r\mid n\\r\le T}} b_{n/r}\mu_i(n/r)a_i(r)\log r
 +[i=0]D(n/Z)\sum_{\substack{r\mid n\\r\le T}} b_{n/r}\mu_i(n/r)a_i(r).
 \tag{1}
\]
This is just \(d=n/r\), including equality at the boundary. The weight bound and rapid decay of K show that dropping \(d<Z/R\) from the full sum costs \(O_A(ZR^{-A})\) for every fixed A. One must keep the cancellation inside K to say this. The V term on its own is large at small arguments.

Here is an exact rule even on the boundary. Write \(n=st,\ (s,t)=1\), and \(r=uv,\ u\mid s,\ v\mid t\). Suppose \(b_{n/r}\) is independent of u for each v. For every \(v\le T/s\) the complete u-fiber contributes
\[
 b_{n/v}\mu_i(t/v)a_i(v)
 \big([s=1]G_i(v,n/Z)+\Lambda_i(s)W(n/Z)\big).
 \tag{2}
\]
Indeed \(\mu_i*a_i=1_{\{1\}}\), and the log derivative splits at uv. Only \(T/s<v\le T\) needs the incomplete u-sum. Its absolute price at n is bounded by
\[
 (\log(2R)|W(n/Z)|+|D(n/Z)|)
 (a_0*a_0)(s)\sum_{\substack{v\mid t\\T/s<v\le T}}a_0(t/v)a_0(v).
\]
Thus if s contains two different permitted primes, cancellation is exact provided no live v lies in that last interval. In particular take \(s=n_{\le T}\) with \(1\le T\le z\) for a singleton population above z. Whenever \(1<s\le T\), the result is just \(b_n\mu_i(t)\Lambda_i(s)W(n/Z)\). This vanishes for two distinct primes in s. It also vanishes for any s whose local power trace is zero. Outside the W aperture even the prime-power case disappears. If any \(p^e\Vert n\) forces \(p^{e-2}>T\), no term survives, since the inverse has degree at most two. At 23 replace 2 by 1.

For squarefree n the sharpened formula, with a common label on all live divisors, is \(\mu_i(n)\sum_{r\mid n,r\le T}(-1)^{\omega(r)}G_i(r,n/Z)\) times that label. At \(n=pqt\) with \(p,q\le T<pq\), t free of primes up to T and n squarefree, the sum equals \(-G_i(pq,n/Z)\). There is generally a nonzero boundary. At \(n=pq\) with both primes \(>R\), only \(r=1\) is visible. The signed contribution is then zero, but mass is \(\mu_0(pq)D(n/Z)\). For example, at two distinct split primes its coefficient is 4 and below the W aperture \(D(n/Z)=-Z/n\). Such examples with \(n/Z\) fixed below the aperture follow by taking Z proportional to pq and comparable large split primes. This directly disproves universal cancellation of semiprimes under the literal stop.

Dyadic windows \((T_j,T_{j+1}]\) are differences of (1) at the two edges. With a partition of unity, adjacent boundary contributions telescope exactly back to (1). Interleaving the order of summation cannot change that coefficient. Even a different choice of weights among \(r\le R\) cannot supply a second term in the two-large-prime example. One must change the retained set or estimate a sum across products to gain further.

## 2. A cutoff that completes the small-prime fibers

Retain only \(c=d_{>y}\ge Z/R\), \(2\le y\le R\). This is a subset of the original long d. It retains every permitted small-prime assignment once c is fixed. In (2) now set \(s=n_{\le y}\), \(t=n_{>y}\). The live v run over \(v\mid t,\ v\le tR/Z\). The condition does not depend on u. Thus the exact retained total is
\[
 \sum_{\substack{c\ge Z/R\\c\ {\rm rough}}} b(c)\mu_i(c)
 \sum_{\substack{v\le Z/c\\v\ {\rm rough}}} a_i(v)
 \left(G_i(v,cv/Z)+\sum_{\substack{p\le y\\j\ge1}}\Lambda_i(p^j)W(p^jcv/Z)\right),
 \tag{3}
\]
where rough means all prime factors \(>y\), including 1 by convention. This proves the two-prime annihilation without counting patterns. At \(y=R\) only \(v=1\) occurs. The remaining short table is exactly (A). For \(R\le z\) the original marker now depends on c only. A doubled population identity must keep its original prefactor.

A cheap special case uses any finite set P in place of \(p\le y\), with \(\prod_{p\in P}p^2\le R^{1-\eta}\). On the support of the inverse the removed d satisfy \(d<Z/R^\eta\), so the total error is \(O_{A,\eta}(ZR^{-A})\) even in bounded outer labels. Thus one can, for example, include all primes up to a sufficiently small fixed multiple of \(\log R\) at this error. The cancellation itself still requires labels constant on each complete fiber.

## 3. A positive bound for a much larger set

Let \(\ell=\log y,\ u=(\log R)/\ell\ge2,\ \log u\le\ell/4\). The error in replacing (1) by (3) is
\[
 \ll_A ZR^{-A}+ Z\exp(-\tfrac12u\log u+O(u)).
 \tag{4}
\]
Indeed, if \(d<Z/\sqrt R\) use rapid decay before expanding K. Otherwise the omitted d have \(d_{\le y}>\sqrt R\). Tilt \(a_0(d)\) by \(d_{\le y}^{\theta}\) with \(\theta=(\log u)/\ell\). The tilted sequence equals \(a_0*g\) for a nonnegative g. At split primes its local ratio is \(((1-T)/(1-p^\theta T))^2\), at inert primes \((1-T^2)/(1-p^{2\theta}T^2)\), and at 23 the first ratio without the square. All have nonnegative coefficients. The logarithm of \(\sum g(e)/e\) is \(O(1+\sum_{p\le y}(p^\theta-1)/p)=O(u)\), using \(p^\theta-1\le (u-1)\log p/\ell\) and Chebyshev. The area bound \(\sum_{d\le Z}a_0(d)\ll Z\) completes (4).

Write \(A_y(X)=\sum_{n\le X,\ {\rm rough}}a_0(n)\). For \(X\ge y\),
\[
 A_y(X)\ll X/\ell,\qquad \sum_{n\le X,\ {\rm rough}}a_0(n)/n\ll(\log X)/\ell .
 \tag{5}
\]
The second bound follows by the ratio of the two mass Mertens products in Population. For the first, the range through \(\sqrt X\) costs \(O(\sqrt X)\). On the remainder use \(a_0\log=a_0*\Lambda_0\) restricted to rough integers, \(\sum_{n\le t}\Lambda_0(n)\ll t\), and the second bound, then divide by \((\log X)/2\).

Taking absolute values in (3) costs \(O(Zu^2)\). For V use \(V(x)\le1/x\) and (5) on both harmonic sums, with partial summation on \(Z/R\le c\le Z\). For each fixed v the W terms restrict c to a bounded-ratio interval at scale \(Z/v\). This costs \(O(Z/(v\ell))\) before \(\log v\), and the same bound handles \(xW'\). With \(p^j\) included the cost is \(O(Z/(vp^j\ell))\) when the interval meets the retained range. Sum using \(\sum_{p\le y,j\ge1}|\Lambda_i(p^j)|/p^j\ll\ell\). Thus the prime-power term alone costs \(O(Zu)\). In particular \(u=C\log\log R/\log\log\log R\) with C large gives any fixed inverse power of \(\log R\) in (4). The convergence is asymptotic, and the estimate is for the total over the permitted outer labels, even after choosing their phases adversely.


## 4. The discarded rough cores at fixed u

In this section \(u\ge1\) is fixed and \(y=R^{1/u}\). The extra input is just ordinary unmarked prime-power cancellation for the two **fixed** fields. The small table includes the endpoint correction even at small X:
\[
 T_i(X)=[i=0]D(1/X)+\sum_{n\le X}\Lambda_i(n)W(n/X),
 \quad h_i(t)=e^{-t}T_i(e^t).
\]
It vanishes for \(t\le0\). For \(t>c\) this is the original centered test after normalization. By the strip argument of Population,
\[
 |h_i(t)|+|h_i'(t)|\ll e^{-b\sqrt t},\quad
 \sum_{n\le X}\Lambda_i(n)=[i=0]X+O(Xe^{-b\sqrt{\log X}}).
 \tag{6}
\]
For clarity the second conclusion follows by integrating \(-F_i'/F_i\) from \(1+1/\log X\) to \(1-b_0/\log H\) in the truncated Perron rectangle with \(H=\exp(\sqrt{\log X})\). At a half integer the initial truncation error is \(O(X\log^2 X/H)\) by \(|\Lambda_i(n)|\le2\log n\), splitting at \(X/2,2X\) and summing the harmonic distance to X. The horizontal integrals cost \(O(X\log^2 H/H)\) and the shifted vertical costs \(O(X e^{-b_0\log X/\log H}\log^3 H)\), with only the mass pole crossed. Moving to a half integer changes the main term by \(O(1)\). Smooth partial summation yields the first assertion, also for the derivative. From Long's multiplier,
\[
 \int_0^\infty e^{-wt}h_0(t)\,dt
 =\widehat W(1+w)\Phi_0(1+w)/F_0(1+w).
\]
It has a double zero at zero, so \(\int h_0=\int t h_0=0\). This uses the correction and the small-X definition, not just a prime number theorem.

For each rough c the entire normalized inner block at \(t=\log(Z/c)\) is
\[
 H_i(t)=e^{-t}\sum_{e:\ p\mid e\Rightarrow p\le y}\mu_i(e)K_i(e e^{-t})
       =h_i*\exp_*(\nu_i)(t),
 \qquad
 \nu_i=\sum_{p>y,j\ge1}\frac{\Lambda_i(p^j)}{j\log p\ p^j}\,\delta_{j\log p}.
 \tag{7}
\]
Here the first e denotes the integer index. The exponential denotes \(\delta_0+\sum_{j\ge1}\nu^{*j}/j!\), locally finite since the measure starts beyond \(\ell\). Indeed the coefficients of the rough Euler product are exactly \(a_i(v)\) on rough v and convolving them with the full inverse leaves the smooth inverse. This proves (7) using finite sums at every t. In particular (3) is the sum of \(Z b(c)\mu_i(c)H_i(t)/c\) for \(0\le t\le\log R\).

**Continuous approximation.** Put \(U=\ell^2\) and \(d\nu_*=[i=0]1_{t>\ell}\,dt/t\). On \(0\le t\le U\) we have
\[
 H_i(t)=(h_i*\exp_*(\nu_*))(t)+O(e^{-b'\sqrt\ell}).
 \tag{8}
\]
The same holds for one derivative. By (6) and partial summation the cumulative difference on \((\ell,t]\) is \(O(e^{-b'\sqrt\ell})\), after removing powers with \(p\le y,\ p^j>y\), whose total cost is \(O(y^{-1/2})\) by splitting at \(\sqrt y\). Both total variations through U are \(O(\log\ell)\) by the elementary prime harmonic bound. Convolving the difference with h or its derivative costs \(O(e^{-b'\sqrt\ell})\) by integration by parts, since the first two derivatives are integrable by the same smooth argument in (6). Telescoping each convolution power and summing gives a factor \(\exp(O(\log\ell))\), absorbed by decreasing \(b'\). Beyond U use (7)'s original smooth-index sum with \(|K_i(x)|\ll x,\ x\le1\). For \(\theta=1/\ell\),
\[
 |H_i(t)|\ll e^{-t/\ell}\prod_{p\le y}(1+2p^{\theta-1}+p^{2\theta-2})
 \ll \ell^{O(1)}e^{-t/\ell}.
 \tag{9}
\]
The same follows for its derivative from Long. Thus the tail beyond U costs exponentially little even summed over all c, by the unrestricted area bound on each unit log interval.

For signed, \(\nu_*=0\), so (6)–(9) give exponentially small total for \(t>\log R\). For mass, the exponential measure equals
\[
 \delta_0+\ell^{-1}\omega(t/\ell)\,dt,
\]
where \(\omega(v)=0\) for \(v<1,\ \omega(v)=1/v\) for \(1<v<2\), and \(v\omega(v)=1+\int_1^{v-1}\omega(w)dw\) for \(v\ge2\). To see this multiply the exponential series by t and single out one summand. The resulting measure is \((t\nu_*)*\exp_*(\nu_*)\). This proves the delay relation and the density claim directly. The density is bounded by one. Its variation on the line is bounded, and the derivative on \((1,\infty)\) also has bounded variation. Indeed \(v\omega'(v)=\omega(v-1)-\omega(v)\) for \(v>2\). On \([n,n+1]\), \(n\ge3\), the supremum of \(|\omega'|\) is at most \(1/n\) times the maximum of its supremum on that and the preceding interval, by integration. This gives factorial decay. Differentiation on open intervals yields integrable \(\omega''\) at infinity, and only the finite jump of \(\omega'\) at 2 needs adding.

Let \(g(t)=\ell^{-1}\omega(t/\ell)\). Its total variation is \(O(1/\ell)\). Since \(\int h_0=0\), the translation inequality
\(\|g(\cdot-v)-g\|_1\le |v|\operatorname{Var}(g)\)
gives \(\|h_0*g\|_1\ll1/\ell\). Its derivative has the same bound by the measure derivative of g. For \(t\ge u\ell,\ u>1\) fixed, both norms on that range improve to \(O_u(\ell^{-2})\). To prove this, extend \(\omega\) left of \(1+(u-1)/2\) using a smooth cutoff that vanishes at and below 1 and equals one above \(1+(u-1)/2\). The change in the two convolutions there is exponentially small in \(\sqrt\ell\), by (6) and the finite width of the changed region. The new g has derivative of variation \(O_u(\ell^{-2})\). Subtract its translated constant and linear terms against the two vanishing moments of \(h_0\). The \(L^1\) Taylor remainder is at most \(v^2\operatorname{Var}(g')/2\) by integrating the first translation inequality. Apply the same argument to \(h_0'\), which has the required vanishing moments by integration by parts.

Finally each unit interval of t through U carries rough harmonic mass \(\ll1/\ell\) by (5), since \(Z e^{-U-1}\gg y\). The sum of suprema over nonoverlapping unit intervals of a differentiable function is at most its \(L^1\) norm plus that of its derivative. Start the intervals at the actual threshold \(u\ell\). This proves
\[
 \sum_{\substack{c<Z/R\\ c\ {\rm rough}}}\frac{|\mu_i(c)|}{c}|H_i(\log(Z/c))|
 \ll
 \begin{cases}
 e^{-b'\sqrt\ell}&i=1,\\
 \ell^{-2}&i=0,\ u=1,\\
 O_u(\ell^{-3})&i=0,\ u>1 .
 \end{cases}
 \tag{10}
\]
The endpoint \(c=1\) lies in (9). Adding the previously removed \(d<Z/R\) back only for this estimate costs \(O_A(ZR^{-A})\). For the retained cores the identical reasoning gives total \(O(Z/\ell)\) after taking absolute values of the **whole inner block**, by (6) and the global translation inequality. This proves (A) and its stated variants. It uses no estimate for the marked populations.

## 5. A sharp obstruction, and what the result saves

The primitive of \(h_0\) cannot vanish identically. Indeed on the positive real axis \(\widehat W(s)>0\), while \(-F_0'(s)/F_0(s)=O(2^{-s})\) as \(s\to\infty\) cannot equal the nonzero rational function \(1/(s-1)-C_0/\operatorname{Res}F_0+\beta(s-1)\) identically. Thus some fixed compact subinterval of \(v>0\) has \(\left|\int_0^v h_0(w)dw\right|\gg1\). For bounded such v, (8) gives
\[
 H_0(\ell+v)=\ell^{-1}\int_0^v h_0(w)\,dw+O(\ell^{-2}),
\]
because only the first convolution is active and \(h_0(\ell+v)\) is tiny. On this interval the discarded normalized block is therefore \(\gg1/\ell\) in absolute value.

For completeness, in any fixed-ratio interval about \(X=Z/y\) the harmonic mass of rough \(|\mu_0|\) is \(\asymp1/\ell\). To prove the lower bound, divide its Dirichlet series by \(F_0\). At small primes the ratio is \(P_{0p}\), at large primes \(1+O(T^2)\) with bounded polynomial coefficients. If g denotes the coefficients of this ratio then \(\sum|g(n)|n^{-(1-1/\ell)}\le\ell^{O(1)}\) by the same Euler estimate as (9). Convolution with the area estimate gives the summatory main term \((\operatorname{Res} F_0) X\sum g(n)/n\) and error \(O(X^{1-1/\ell}\ell^{O(1)})\), including the extended tail. The ratio at one is \(\asymp1/\ell\) by Mertens and the convergent large-prime correction. Subtract at the two fixed endpoints. Hence by choosing phases on the omitted cores the mass error of (A) really can be \(\gg Z/\ell^2\). The same argument on a fixed interval where \(h_0\ne0\) shows the retained absolute price \(\asymp Z/\ell\) at \(u=1\). Neither lower bound is a claim about a specific parity population.

For \(R=z=(\log Z)^2\), (A) leaves a rough outer inverse and a prime-power table through \((\log Z)^2\), with arbitrary bounded population labels. This is a gain over taking absolute values before the fold. The rough inverse still requires cancellation to reach a power saving. Replacing R by Z and collapsing all divisors returns the full \(\Lambda_i\) formula, which by itself estimates nothing. Interleaving complete windows on the original rectangle cannot evade (1). Changing the cutoff as in (3) is a different operation whose error is explicitly included above.


## 6. Extra saving in the signed row

There is an improvement in every estimate of §4 for the signed row. Multiply its prices by
\[
  \left(\frac{\log y}{\log Z}\right)^{1/3}.
\]
In particular at \(y=R=z=(\log Z)^2\), the absolute price after grouping by rough c is \(O(Z/((\log Z)^{1/3}(\log\log Z)^{2/3}))\). To see this, put \(b_1=|\mu_1|\). The local table gives
\[
 b_1(p)=\tfrac23 a_0(p)+\tfrac13 a_1(p),
\]
including the ramified prime. From (6) and the summable higher powers, the Euler product for the harmonic sum of rough \(b_1\) through X is \(\ll(\log X/\ell)^{2/3}\) when \(X\ge y\). Indeed the mass prime harmonic sum has coefficient one on \(\log\log X\), while the signed prime harmonic sum is bounded, by Abel summation. For \(n\) with \(b_1(n)>0\), expanding \(\log n\) by exact prime-power divisors uses only \(p,p^2\), each with weight \(b_1(p^j)j\log p\le 2\log p\). The sum of these weights through t is \(O(t)\). Splitting at \(\sqrt X\) as in (5) gives
\[
 \sum_{n\le X,\ {\rm rough}} b_1(n)
 \ll X(\log X)^{-1/3}\ell^{-2/3}.
\]
This improves the unit interval price for \(t\le(\log Z)/2\). Above that point (9) is negligible even against this saving, and on \(U<t\le(\log Z)/2\) use (9) with the improved unit interval price. To transfer the estimate back to the rectangle, take the rapid-decay exponent A large in terms of B, since \(R=(\log Z)^B\).

## Checks and evidence

[PartialCheck.py](PartialCheck.py) verifies (3) coefficient by coefficient using integers for both rows on every product through 8,000 and six choices of \((R,y)\), including equality at the cutoff and the ramified factor. It compares the coefficient of D and every formal \(\log p\) separately with deterministic signed labels on the rough cores. [Results](PartialCheck.json) record diagnostic integer norms, not estimates of the analytic kernels. The 96,000 product checks also require literal zeros in every two-small-prime class. The area and strip inputs are written arguments. No computation of zeros or Lean replay is being claimed.

Prior-work comparison used the original Long, the local partial-sum and Mertens proofs, the [fold source](../fold/Fold31.lean) for the complete marker, and the earlier [engine discovery](discover.json) from the loaded inverse. Its first lead supplies the form balance going into the prime rule, not a stopped convolution. The formula here is from finite regrouping and the displayed estimates. No application or independent replay of that bridge is assumed.



