# A zero-free strip from the absolute prime trace

Written argument, 31 December 2026. All constants below are absolute for the fixed pair of forms unless indexed. The inputs are the multiplicative table of [Review §2](../../digest31-review/Review.md), the unweighted mass area count, the periodic signed discrepancy with any absolute constant and, only for the final squarefree transfer, the estimates [Dual (1), (2)](../review/Dual.md). No zero-location hypothesis, continuation of an Artin function, prime equidistribution or exceptional-character exclusion is used. The only complex analysis needed is elementary disk theory and rectangular contour integration.

Put \(L=\log(2X)\). For every positive integer \(c\) and every complex \(c\)-periodic weight \(h\) with \(|h|\le1\), I obtain for some absolute \(\kappa>0\)
\[
 \left|\sum_{n\le X}b(n)h(n)\right|
 +\left|\sum_{n\le X}\Lambda_a(n)h(n)\right|
 \ll \sqrt c(1+\log c)^2 X e^{-\kappa\sqrt L},
 \qquad \Lambda_a=b*(a\log).
 \tag{A}
\]
For each \(\epsilon>0\), there is \(\kappa_\epsilon>0\) with
\[
 \left|\sum_{n\le X}q(n)h(n)\right|
 \ll_\epsilon c^{1/2+\epsilon}\sqrt X e^{-\kappa_\epsilon\sqrt L}.
 \tag{B}
\]
The constants are not optimized. This is log-scale decay at the square-root scale for q, and only at the full scale for b and the signed prime-power sequence. In particular (A) cannot absorb a fixed positive power of X in the long test.

## 1. The gap below one

Write \(F_\chi(s)=\sum_n a(n)\chi(n)n^{-s}\) for **any** Dirichlet character modulo c, extended by zero off the units. Write \(F,M\) for the untwisted signed and mass functions. For \(\sigma=\Re s>1\) absolute convergence follows from \( |a|,m,|b|\le\tau\), the divisor count, by the local table. Local factors are reciprocals of products of at most two \(1-\alpha p^{-s}\), \(|\alpha|\le1\), also for twists. Their products are nonzero there. The factor for a prime dividing c is 1 in the twist. Termwise differentiation gives
\[
 -F_\chi'/F_\chi=\sum_n\Lambda_a(n)\chi(n)n^{-s},
 \qquad |\Lambda_a(p^j)|\le 2\log p,\quad \Lambda_a(p)=a(p)\log p.
\]
The signed periodic estimate implies by partial summation that \(F_\chi\) is analytic for \(\sigma>1/2\), bounded there by \(O(c|s|/(\sigma-1/2))\). Indeed integrate \(s\int_1^\infty S_\chi(t)t^{-s-1}dt\), locally uniformly convergent. The unweighted count \(\sum_{n\le X}m(n)=RX+O(\sqrt X)\) with \(R=3\pi/\sqrt{23}>0\) follows by unit squares across the two ellipse boundaries (each area \(2\pi X/\sqrt{23}\)). Thus \(M(s)-Rs/(s-1)\) is analytic in the same half-plane.

The useful pointwise identity is
\[
 3|a(p)|=2m(p)+a(p).
\]
Both sides have values 6, 3, 0, 3 in the identity, turn, inert and ramified cases. Terms of exponent at least two in logarithmic derivatives have absolutely bounded total on \(\sigma\ge1\), by comparison with \(\sum_{n\ge2}\log n/n^2\). Therefore for \(0<\eta\le1/8\), uniformly in c and t,
\[
 |F_\chi'/F_\chi(1+\eta+it)|
 \le -\tfrac23 M'/M(1+\eta)-\tfrac13 F'/F(1+\eta)+O(1)
 \le \frac{2}{3\eta}+O(1).
 \tag{1}
\]
The unsigned majorant on the left includes all primes, even the omitted ones. If F has a zero of order j at 1 its contribution on the right is \(-j/(3\eta)+O(1)\), which only helps. This argument uses no nonvanishing at 1. Moreover
\[
 |1/F_\chi(1+\eta+it)| \ll \eta^{-2/3}
 \tag{2}
\]
by integrating (1) horizontally from \(1+1/8+it\), where the absolute Euler series of b is uniformly bounded.

## 2. Local disk proof and quantitative strip

Set \(H=\log(3c(2+|t|))\), \(s_0=2+it\), \(f(w)=F_\chi(s_0+w)\). On \(|w|\le R_0=11/8\) we have \(\log |f|\le C H\) by §1. At zero \(|f(0)|\gg1\) by the absolute series of b. For each zero \(|z|\le5/4\), repeated by multiplicity, remove the factor
\[
 B_z(w)=R_0(w-z)/(R_0^2-\bar z w).
\]
These factors have modulus one on the outer circle. The quotient g is analytic there and inside, with \(\log|g|\le CH\) by the maximum principle. At zero each removal increases the log modulus by at least \(\log(11/10)\), so there are \(O(H)\) removed zeros. The analytic logarithm of g exists in the open disk of radius \(5/4\). Its derivative is \(O(H)\) on \(|w|\le9/8\). For detail, expand \(CH-\log g\) at zero and integrate its nonnegative real part times \(e^{-in\theta}\) on radius \(r=19/16\). Each coefficient of degree \(n\ge1\) is bounded by \(2r^{-n}(CH-\log|g(0)|)\), and the differentiated series converges uniformly on the smaller disk. The logarithmic derivatives of the removed denominators are individually bounded there. Thus away from zeros,
\[
 F_\chi'/F_\chi(s)=\sum_{|\rho-s_0|\le5/4}\frac1{s-\rho}+O(H),
 \qquad |s-s_0|\le9/8.
 \tag{3}
\]
At \(s=1+\eta+it\) every summand has nonnegative real part by Euler nonvanishing. If \(\rho=\beta+it\) with \(\beta\ge7/8\), then
\[
 1/(\eta+1-\beta)\le 2/(3\eta)+C_1 H.
\]
Choose \(d>0\) absolutely small so \(\eta=d/H\le1/16\) and \(C_1d\le1/12\). This implies \(1-\beta\ge d/(3H)\). Shrink d to include \(\beta<7/8\). This is a zero-free region uniform over all characters including real, principal and imprimitive ones.

For \(|\Im \rho-t|\le5/4\) the corresponding height parameter is at most \(2H\), so \(1-\Re\rho\ge d/(6H)\). Put \(v=d/(24H)\). For \(z=1+v+it\) and \(s=\sigma+it\), \(1-v\le\sigma\le1+v\), one has \(|s-\rho|\ge(3/5)|z-\rho|\). Further,
\[
 \sum |z-\rho|^{-2}\le v^{-1}\sum\Re(1/(z-\rho))\ll H^2
\]
by (1),(3), with sums over the removed zeros. Subtract (3) at s and z to get \(F_\chi'/F_\chi(s)=O(H)\). Integrating over length \(2v\) now gives \(|1/F_\chi(s)|\ll H^{2/3}\) by (2). The same bounds extend to \(\sigma\ge1+v\) by (1),(2) and absolute convergence. All implied constants are uniform.

## 3. Sharp cutoffs by one elementary smoothing

Let \(D(s)\) be either \(1/F_\chi\) or \(-F_\chi'/F_\chi\), with coefficients \(d_n\). For \(X\ge3\), \(c\le\exp(\sqrt L)\), put \(T=e^{\sqrt L}\), \(\sigma_0=1+1/L\). Average the cutoff uniformly from X to \(X(1+1/T)\). The result is
\[
 \frac1{2\pi i}\int_{\sigma_0-i\infty}^{\sigma_0+i\infty}
 D(s)X^s K(s)\,ds,\qquad
 K(s)=T\frac{(1+1/T)^{s+1}-1}{s(s+1)}.
\]
Indeed the integral of \(y^s/(s(s+1))\) on this line with the same normalization equals \((1-1/y)_+\): close to the left for \(y>1\) across 0 and −1 and to the right otherwise, on rectangles with real and imaginary extents going to infinity together. The three closing sides contribute \(O_y(1/N)\) for extent N. Expand D absolutely and subtract the two ramps. The kernel is \(O(\min((1+|t|)^{-1},T(1+|t|)^{-2}))\) throughout \(7/8\le\sigma\le2\), by integrating the numerator with respect to its real base or bounding it directly.

The tails \(|t|>T^2\) cost \(O(X L^2/T)\) by absolute convergence with \(\tau(n)\) or \(2\log n\) as majorant, both giving \(O(L^2)\) on the right line by integral comparison. Set \(H_*=\log(3c(2+T^2))\). Move the truncated integral to \(1-d/(24H_*)\). Section 2 gives analyticity and bound \(O(H_*)\) in the rectangle. Horizontal sides cost \(O(XH_*/T^3)\). The new vertical side costs
\[
 O(X e^{-d\log X/(24H_*)} H_*(1+\log T)).
\]
The sharp cutoff differs from its average by \(O((X/T+1)L+\sqrt X)\): for the divisor majorant, every divisor pair has its smaller member at most \(\sqrt{2X}\), and for each such member j there are at most \(X/(Tj)+1\) multiples in the interval. For the prime-power majorant use \(2\log(2X)\) directly. As \(H_*\ll\sqrt L\), this proves
\[
 \left|\sum_{n\le X}d_n\right|\ll X e^{-\delta\sqrt L},
 \qquad c\le e^{\sqrt L}
 \tag{4}
\]
for an absolute \(\delta>0\), after shrinking to absorb powers of L. Compact ranges follow by increasing the implied constant.

## 4. Arbitrary periodic weights

Write \(n=dr\) uniquely with every prime of d dividing c and \((r,c)=1\). Here d retains the **entire** valuation even beyond that in c. This avoids applying multiplicativity across two factors sharing a prime. For fixed d restrict \(h(dr)\) to the unit group modulo c and expand in its characters. The sum of the absolute Fourier coefficients is at most \(\sqrt{\varphi(c)}\le\sqrt c\) by Parseval. This finite Fourier fact follows, for instance, by simultaneous orthogonal diagonalization of the commuting unitary translations on functions on the group. A common eigenfunction is determined by its value at the identity, so after normalization is a character. Characters extend by zero and (4) applies with omitted Euler factors as above. The group for c=1 has one element and the single character is the constant one.

Assume first \(c\le e^{\sqrt L/2}\). For \(d\le\sqrt X\) apply (4) to \(X/d\) and use \(b(dr)=b(d)b(r)\). The harmonic cost is bounded by
\[
 \sum_{p\mid d\Rightarrow p\mid c}|b(d)|/d
 \le \prod_{p\mid c}(1+1/p)^2\le(1+\log c)^2,
\]
since the unsquared product sums reciprocal squarefree divisors of c. For \(d>\sqrt X\), the trivial divisor sum for r gives \(O(XL X^{-1/8}\prod_{p\mid c}(1+p^{-3/4})^2)\), by inserting \(d^{1/4}X^{-1/8}\). The product is at most \(16\sqrt c\) by the same divisor expansion and integral comparison. For \(\Lambda_a\), only prime powers occur. Those coprime to c use (4) at d=1, and the others contribute at most \(2\omega(c)\log X\). This proves (A) for small c. For \(c>e^{\sqrt L/2}\), the trivial \(O(X L)\) suffices after taking \(\kappa<1/4\) sufficiently small.

In particular the signed prime-only sequence with log weights has (A) too: the powers of exponent at least two cost \(O(\sqrt X L)\) by summing at most \(2\log X\) for each prime up to \(\sqrt X\). The exceptional prime 23 costs at most \(O(L)\).

## 5. Squarefree transfer

Use \(q(n)=\sum_{d^2 k=n}b(d)a(k)\). Put \(K=e^{\lambda\sqrt L}\) with \(\lambda>0\) small and suppose X is large so \(K\le\sqrt X\). For \(k\le K\), (A) applies to \(d\mapsto h(kd^2)\), still periodic modulo c, at \((X/k)^{1/2}\). Thus this part is
\[
 \ll \sqrt c(1+\log c)^2\sqrt X e^{-\kappa\sqrt L/2}
       \sum_{k\le K} |a(k)|/\sqrt k
 \ll \sqrt c(1+\log c)^2\sqrt{XK}e^{-\kappa\sqrt L/2}.
\]
The final estimate follows from the mass area count and \(|a|\le m\).

For \(k>K\), use \(d\le Y=\sqrt{X/K}\). By [Dual (2)](../review/Dual.md) with radius \(\sqrt t\) one has the weaker global bound
\[
 |\sum_{k\le t}a(k)h(d^2k)|\ll c t^{1/3}\qquad(t\ge1).
\]
Indeed for \(\sqrt t\le c\) the original \(O(c\sqrt t)\) would not suffice, but the trivial count works up to \(\sqrt t=\sqrt c\), and the middle Dual bound divided by \(ct^{1/3}\) is at most \(c^{-1/6}\sqrt{\sum_{j\mid c}1/j}=O(1)\). The large-radius bound gives the claim directly. Subtract the two endpoints \(X/d^2,K\) and sum absolutely to obtain
\[
 \ll c X^{1/3}\sum_{d\le Y}|b(d)|d^{-2/3}
 \ll c X^{1/3}Y^{1/3}=c\sqrt X K^{-1/6},
\]
using \(|b|\le m\) by the local table. Choose e.g. \(\lambda=\kappa/2\). Since \((1+\log c)^2\ll\sqrt c\), the two bounds give \(O(c\sqrt X e^{-\kappa_0\sqrt L})\) for some absolute \(\kappa_0>0\).

Finally use the minimum of this and Dual (1), which is at most the geometric interpolation with weights \(\theta=\min(\epsilon,1)\) and \(1-\theta\). The latter costs \(c^{1/2+\theta/2}(1+\log c)^{3(1-\theta)/2}\ll_\epsilon c^{1/2+\epsilon}\). This proves (B) with \(\kappa_\epsilon=\theta\kappa_0\).

## 6. Scope and search

The decisive input in (1) is a strict trace gap. The mass trace is nonnegative, so its absolute logarithmic derivative has pole coefficient one and the same argument cannot be copied to produce a signed long-factor estimate. Even at c=1 the error \(X e^{-\kappa\sqrt{\log X}}\) eventually exceeds \(X^{1-\eta}\) for every fixed \(\eta>0\). No claim about the Prime Orb receiver follows.

Night prior queries “Heath Brown identity” and “logarithmic derivative zero free region” gave no preview hits. A matrix lookup for zeroFreeRegion returned a historic preview in the Alpoge tree. These searches do not exclude other relevant proofs. The proof above derives the needed estimates directly, in particular the uniform imprimitive twist and period treatment. This is written mathematics, without a Lean replay.

## 7. Independent check of the finite approaches

I checked [Balanced](../review/Balanced.md) separately from the disk proof. The identity through X is inclusive since each factor of the omitted convolution power has support strictly above \(Y=X^{1/r}\). The Λ variant has one extra ∂a factor compared with b. A first-maximum rule indeed leaves a single interval after freezing the other variables, even for tied maxima, with only one logarithmic cost. For \(t=1+\lfloor\log \max n_i\rfloor\), \(\theta=1/(4t)\), the truncated inverse moment is bounded by \(CY^\theta t(\log Y)^{-1/3}\), by dyadic summation on \([\sqrt Y,Y]\) and the harmonic cube estimate below. The moment for each remaining inner coordinate costs \(O(t^{2/3})\), since \(|a|\le u*w\) with the stated positive squareful correction. The maximum costs \(\sqrt V\le V^{1-\theta}e^{-(t-1)/4}\) on nonempty tuples only, after which one can safely enlarge the nonnegative summation range. Thus the dependence on t is \(t^{5j/3}\) or smaller. Assign \(t/8\) to the power, \(t/16\) to summation, and \(t/16\) to the mixed decay. This gives the bracket \(Cj^{5/3}(r/L)^{1/3}\le C(r^6/L)^{1/3}\), uniformly absorbed by the small choice of \(r/L^{1/6}\) together with the two j ranges there. I found no extra factorial or cutoff loss. The squarefree transfer also holds, as checked independently by the opposite order of splitting in §5.

I also checked the longer route via \(\partial b=-b*\Lambda_a\). The fixed-power induction is valid. In fact this route alone gives a stretched exponential, preserving the modulus cost. Suppose for some \(0<\alpha\le1\), \(P(c)\ge1\), \(\delta>0\) one has
\[
 |\sum_{n\le x}\Lambda_a(n)h(n)|\ll P(c)x e^{-\delta(\log x)^\alpha}
\]
uniformly over the bounded periodic tables. Put \(\beta=\alpha/(1+\alpha)\), \(l=\log x\) and \(N=\exp(l^{1-\beta})\). I claim for some \(0<k<\min(\delta,1/2)\) that
\[
 |B_h(x)|\le K P(c)x e^{-k(\log x)^\beta}
\]
for all x ≥ 1. Prove this by induction on integer x. The function \(t e^{-k(\log t)^\beta}\) is increasing for \(t\ge e\), so a sufficiently large K also covers small nonintegral arguments and extends integer estimates to all smaller real t. In the identity
\[
 B_h(x)\log x=\int_1^x B_h(t)\,dt/t-\sum_{nd\le x}\Lambda_a(n)b(d)h(nd),
\]
the integral is \(O(KP(c)x e^{-kl^\beta})\), by the substitution \(t=xe^{-v}\) and \(l^\beta-(l-v)^\beta\le v^\beta\), since \(\int_0^\infty e^{-v+kv^\beta}dv<\infty\). For \(2\le n\le N\) use induction on \(B_{h(n\,\cdot)}(x/n)\). Here
\[
 l^\beta-(l-\log n)^\beta
 \le l^{\beta-1}\log n\le1
\]
by \(z^\beta\ge z\) on [0,1]. The total is \(O(KP(c)x e^{-kl^\beta}l^{1-\beta})\) by Chebyshev's bound and \(\sum_{n\le N}|\Lambda_a(n)|/n\ll\log N\). For n>N sum first in n for each d, subtracting the two endpoints. This costs \(O(P(c)x(1+l)^{2/3}e^{-\delta l^\beta})\) by the u harmonic sum and \(\alpha(1-\beta)=\beta\). Each of the three estimates divided by \(K P(c)x l e^{-kl^\beta}\) tends to zero uniformly for \(K\ge1\). This proves the claim. In particular Balanced's \(\alpha=1/6\) for Λ gives \(1/7\) for b by this longer route. The direct finite identity is stronger at \(1/6\), while the disk proof above gives \(1/2\) for both. This comparison is between proven bounds here, not an optimality assertion.

## 8. Every signed large-prime population with arbitrary joint small labels

The strip argument gives more than a global estimate. Use the exact rational conventions
\[
 s_z(n)=\prod_{p\le z}p^{v_p(n)},\qquad
 k_z(n)=\#\{p>z:v_p(n)=1\}.
\]
For any fixed \(C>0\), suppose \(X\ge3\), \(L=\log(2X)\) and
\[
 23\le z\le\exp(C\sqrt L\,\log L).
\]
There is \(\kappa_C>0\) such that for every positive integer c, **every** complex table J with \(|J|\le1\), every \(|\lambda|\le1\), and the convention \(0^0=1\),
\[
 \left|\sum_{n\le X}b(n)\lambda^{k_z(n)}
         J(s_z(n),n\bmod c)\right|
 \ll_C \sqrt c\,X e^{-\kappa_C\sqrt L}.
 \tag{8}
\]
In particular this includes the requested range up to \(\exp(C\sqrt L)\). It also includes the bounded range \(1\le z<23\) if the same large-prime rule is used at 23. More strongly, **J may depend arbitrarily on the exact integer \(k_z(n)\)**. The same estimate then holds with a possibly smaller \(\kappa_C\). Thus the sum of the absolute signed totals over all joint cells (small part, residue, exact large population) obeys this bound.

### Proof

We may suppose \(c\le e^{\sqrt L/2}\), since otherwise the absolute bound \(O(X)\) by \(|b|\le m\) suffices after shrinking \(\kappa_C\). For the moment J does not depend on k. Let \(S=\{p:p\le z\text{ or }p\mid c\}\). Write \(n=dr\) uniquely, with d supported on S and r prime to every member of S. The function \(b(n)\lambda^{k_z(n)}\) factors across this decomposition. The large primes dividing c, if any, are retained in d **with** their required \(\lambda\)-weights. For each d expand \(J(s_z(d),dr\bmod c)\) on units r as in §4, with coefficients \(J_\chi(d)\), \(\sum_\chi|J_\chi(d)|\le\sqrt c\). This does not assume that the table factors. On \(\Re s>1\) the full weighted Dirichlet series is
\[
 D(s)=\sum_{\chi\bmod c} A_\chi(s) G_\chi(s),
\quad A_\chi(s)=\sum_{d\ \mathrm{supported\ on}\ S}
       J_\chi(d)b(d)\lambda^{k_z(d)}d^{-s},
\quad G_\chi(s)=\prod_{p\notin S}(1-\lambda a(p)x_p+\varepsilon(p)x_p^2)
\]
where \(x_p=\chi(p)p^{-s}\). The A sums are finite because b vanishes above exponent two at every prime. In particular
\[
 \sum_\chi|A_\chi(s)|\le\sqrt c\prod_{p\in S}(1+p^{-\sigma})^2 .
 \tag{9}
\]
With \(P_p(x)=1-a(p)x+\varepsilon(p)x^2\), the exact factorization is
\[
 G_\chi(s)=e^{-\lambda\log F_\chi(s)}
 \prod_{p\in S}e^{-\lambda\log P_p(x_p)}
 \prod_{p\notin S}
 \left[(1-\lambda a(p)x_p+\varepsilon(p)x_p^2)
     e^{-\lambda\log P_p(x_p)}\right].
 \tag{10}
\]
The sign of the finite product compensates the local factors \(P_p^\lambda\) of \(F_\chi^{-\lambda}\). At primes dividing c the compensator equals one. Local logarithms are the branches vanishing at \(x=0\), using \(\log P_p(x)=-\sum_{j\ge1}(\alpha_p^j+\beta_p^j)x^j/j\) with \(|\alpha_p|,|\beta_p|\le1\), one root zero in the ramified case. For \(\sigma\ge7/8\) the final brackets are \(1+O(p^{-2\sigma})\) uniformly for \(|\lambda|\le1\): both linear terms cancel. Their product is analytic on the interior and absolutely bounded there by a constant. No logarithm of the deformed numerator is needed, even if a local factor vanishes.

Use the same contour as §3 but move only to \(\sigma=1-\gamma/\sqrt L\), with \(\gamma>0\) chosen below. On the rectangle up to height \(e^{2\sqrt L}\), \(H_*\le 6\sqrt L\) for \(X\ge3\). Take \(\gamma\le d_0/144\), where \(d_0\) denotes the disk constant called d in §2. The rectangle and the adjacent half-strip to its right have an analytic logarithm of \(F_\chi\) agreeing with the Euler sum on the right, by zero-freeness and simple connectivity. It matters here to bound the full logarithm and not just its real part. At \(1+v+it\), with \(v=d_0/(24H)\), integrate \(F'_\chi/F_\chi\) horizontally as in (2), starting from the uniformly bounded Euler logarithm at \(1+1/8+it\). This gives
\[
 |\log F_\chi(1+v+it)|\le \tfrac23 \log H+O(1).
\]
Over the remaining horizontal interval to \(1-v+it\) the cost is \(O(Hv)=O(1)\) by §2. Hence \( |e^{-\lambda\log F_\chi}|\ll H^{2/3}\) uniformly throughout the contour, including its right edge.

Finally take \(\gamma C\le1/4\). Throughout the rectangle
\[
 \sum_{p\in S}p^{-\sigma}
 \le L^{1/4}\sum_{p\le z}1/p + e^{\gamma/2}\sum_{p\mid c}1/p
 \ll_C L^{1/4}\log(2L)=o(\sqrt L).
\]
For completeness, for \(y\ge2\), \(\sum_{p\le y}1/p\le e\log\zeta(1+1/\log y)\le e\log(1+\log y)\) by the absolute Euler product and integral comparison. This uses no asymptotic information on primes. Equations (9),(10) and \(|\log P_p(x_p)|\ll p^{-\sigma}\) now give
\[
 |D(s)|\le \sqrt c\exp(O_C(L^{1/4}\log(2L)))
\]
throughout the contour. This uniform subexponential cost is absorbed by the new vertical gain \(\exp(-\gamma\log X/\sqrt L)\). The horizontal integrals, right-line tails and sharp unsmoothing are bounded as in §3, since the starting coefficients are bounded in modulus by \(\tau(n)\). This proves (8).

For fixed J and integer j, integrate (8) at \(\lambda=e^{i\theta}\) against \(e^{-ij\theta}d\theta/(2\pi)\) to select \(k_z(n)=j\). The individual bound is uniform in j. A different J can be used in **each** projection. Summing over \(0\le j\le\log X/\log 2\) only costs \(O(L)\), absorbable in the exponential. Choosing J on each joint cell to be the conjugate phase of its signed total proves the stated absolute cell sum. There is no assertion of absolute cancellation inside a cell after forgetting the sign of each b.

### Consequences for the long test

For the compactly supported signed kernel \(K_1\) of [Long](../../ellipse30/Long.md), more generally for any fixed bounded-variation K on [0,1], (8) gives
\[
 \left|\sum_{n\le Z}b(n)K(n/Z)
 J(s_z(n),n\bmod c,k_z(n))\right|
 \ll_{C,K} \sqrt c\,Z e^{-\kappa'_C\sqrt{\log(2Z)}}.
 \tag{11}
\]
Indeed the prefixes below \(\sqrt Z\) are \(O(\sqrt Z)\) trivially. Above \(\sqrt Z\) keep z fixed and apply (8) at each prefix with C enlarged by an absolute factor, as \(\sqrt{\log(2t)}\log\log(2t)\) there is comparable to its value at Z for large Z. The constants are uniform in the frozen table. Abel summation costs at most \(\|K\|_\infty+\operatorname{Var}K\). For \(K_1\) bounded variation follows from the rapid decay of \(K_1,xK'_1\) stated and derived in Long. It also follows directly by smooth dyadic Poisson summation on the two forms with canceling zero terms.

Equation (11) applies to the signed \(k=2\) block, all higher positive even blocks, their sum, their difference and the sum of the absolute signed block totals. The mass row is outside the proof. No relation between its \(k=2\) block and higher even blocks at the needed **power** precision has been deduced. In the shell \(Z=b_{\rm scale}^{2J+t}\) with \(98\le t\le102\), the required size divided by Z is \(Z^{-1/2+49/(2J+t)}\). For fixed \(J\ge1\) even the smallest exponent of saving is positive, so (11) is still too large by a power up to subpower factors.

## 9. The sharp threshold and a two-sided profile for arbitrary joint labels

Here write \(L=\log X,\ u=L/\log z\) for clarity, with \(23\le z\le X\) and X large. At modulus one define the absolute cell sum
\[
 \mathcal V(X,z)=\sum_{s,j}\left|\sum_{\substack{n\le X\\s_z(n)=s,\ k_z(n)=j}} b(n)\right|.
\]
Let \(\mathcal V_j\) denote the same expression restricted to the one population j. This equals the supremum over arbitrary small-part signs for that population. The threshold \(\log z=O(\sqrt L\log L)\) in (8) is **necessary and sufficient** for a uniform \(\mathcal V\ll X\exp(-\kappa\sqrt L)\) with some fixed \(\kappa>0\). Necessity holds already for \(\mathcal V_0\). More precisely, throughout \(1\le u\le\sqrt L/\log L\),
\[
 \log(X/\mathcal V)\asymp \log L+u\log(2u).
 \tag{12}
\]
The same comparison holds for the zero population alone. In the intermediate regime
\[
 \log L=o(u\log u),\qquad u\log u=o(\sqrt L),
\]
one has the sharper asymptotic
\[
 \log(X/\mathcal V)\sim\log(X/\mathcal V_0)\sim u\log u
 \tag{13}
\]
for the total and the zero population. All lower bounds concern the supremum over cell labels. No lower estimate for the unlabelled signed sum is implied.

### Upper estimates

For \(0<\eta\le 1/8\), Chebyshev and partial summation give
\[
 \sum_{p\le z}p^{-1+\eta}\ll \log\log(3z)+e^{\eta\log z}.
\]
Indeed the integral is bounded up to constants by \(\int_{\log 2}^{\log z} e^{\eta v}\,dv/v\); split at \(1/\eta\) and substitute \(w=\eta v\) in the upper part. The endpoint is harmless. Thus (9),(10) and §2 give a contour bound \(\exp(O(\log L+e^{\eta\log z}))\) when the contour of §8 reaches \(1-\eta\), with \(c=1\). In (12) take \(\eta=\delta\log(2u)/\log z\), \(\delta>0\) a small absolute constant. This is admissible since \(u\log(2u)\le\sqrt L\) for large L in the indicated range. The right tails and sharp cutoff error are \(O(X\exp(-\sqrt L+O(\log L)))\). For the displaced vertical line and horizontal segments the relative log cost is at most
\[
 -\delta u\log(2u)+O(\log L+(2u)^\delta).
\]
This includes projection onto all j since their number is \(O(L)\). If \(u\log(2u)\) exceeds a sufficiently large absolute multiple of \(\log L\) this gives the required exponential saving. In the complementary case use \(\mathcal V\le\sum_{n\le X}|b(n)|\ll X L^{-1/3}\) from Dual (7). For (13), take \(\eta=\log u/\log z\), which is \(o(1/\sqrt L)\) and hence admissible for large X, giving relative log cost \(-u\log u+O(\log L+u)\). This proves the required upper bounds for the cell sums.

### An elementary supply of split primes

There is a fixed \(K>1\) such that every sufficiently large interval \((y/K,y]\) contains \(\gg y/\log y\) split primes. Here is a proof to avoid importing a prime-number theorem. The mass logarithmic derivative \(\Lambda_m\) is nonnegative with \(0\le\Lambda_m(p^j)\le2\log p\) and \(\Lambda_m(p)=m(p)\log p\). By Chebyshev and elementary counting for powers above one, \(\sum_{n\le y}\Lambda_m(n)\ll y\). Use \(m\log=m*\Lambda_m\), and the area estimate of §1 on both sides:
\[
 Ry\log y+O(y)=
 Ry\sum_{n\le y}\frac{\Lambda_m(n)}n+
 O\left(\sqrt y\sum_{n\le y}\frac{\Lambda_m(n)}{\sqrt n}\right).
\]
The error is \(O(y)\) by dyadic summation, so the weighted sum is \(\log y+O(1)\). The higher powers contribute \(O(1)\) by absolute convergence and 23 contributes \(O(1)\). Subtract the estimates at y and \(y/K\), choosing \(\log K\) larger than twice the uniform error plus one. Every remaining term is at most \(2K\log y/y\), giving the assertion. Summing successive disjoint such intervals gives
\[
 \sum_{\substack{Y<p\le Y^{1+\epsilon}\\ p\ {\rm split}}}\frac1p\gg\epsilon,
 \qquad
 \sum_{\substack{Y^{1-\epsilon}<p\le Y\\p\ {\rm split}}}\frac1p\gg\epsilon
\]
whenever \(0<\epsilon\le1/2\), \(Y\) large and \(\epsilon\log Y\ge 2\log K\).

### Adaptive product construction

First take j=0. Set \(\epsilon=\min(1/2,1/\log(2u))\), \(r=\lceil(1+\epsilon)u\rceil\), \(Y=X^{1/r}\). Then \(Y^{1+\epsilon}\le z\). Build an ordered product P of \(r-1\) distinct split primes, keeping the running product after i choices in
\([Y^{i-\epsilon},Y^{i+\epsilon}]\).
If it is at least \(Y^i\), choose the next prime in \((Y^{1-\epsilon},Y]\); otherwise use \((Y,Y^{1+\epsilon}]\). These choices keep the invariant by addition of logarithms. Each step offers reciprocal weight \(\gg\epsilon\) even after excluding earlier primes, since \(rY^{-1+\epsilon}=o(\epsilon)\) uniformly in this range. Consequently \(\sum_P1/P\ge(c_1\epsilon)^{r-1}\) over ordered choices. For each P take a final unused split prime in \((X/(KP),X/P]\). The upper endpoint is between \(Y^{1-\epsilon}\) and \(Y^{1+\epsilon}\), and the number of choices is \(\gg X/(P\log Y)\). Every product s lies in \((X/K,X]\), is squarefree, has \(|b(s)|\ge1\), and is z-smooth. For \(z>K\) its small-part label s is a singleton among **all** integers through X since a nontrivial remaining large part would exceed z. Divide by \(r!\) for the possible orderings. This proves
\[
 \mathcal V_0\gg \frac{X(c_1\epsilon)^{r-1}}{r!\log Y}.
\]
Its relative log loss is at most \(r\log r+O(r\log(2/\epsilon)+\log L)\). This is \(O(\log L+u\log(2u))\) throughout (12), and at most \((1+o(1))u\log u\) in (13). If \(\log z/(\sqrt L\log L)\) is unbounded, take a subsequence along which it tends to infinity. The last loss is \(o(\sqrt L)\) there by the general upper bound on the loss, proving necessity of the threshold. For \(z\ge X\) every integer has its own small-part label, and the same singleton construction with \(z=X\) still applies.



### Positive populations behave differently

There is a stronger upper bound for the nonzero populations when z is large. No analogue of the singleton lower bound is asserted there: \(b(p)\) has both signs on split primes. In fact for any arbitrary table J of norm at most one and \(23\le z\le X\),
\[
 \left|\sum_{\substack{n\le X\\k_z(n)>0}} b(n)J(s_z(n),n\bmod c,k_z(n))\right|
 \ll \sqrt c\, X (\log(2X))^{2/3} e^{-\delta\sqrt{\log z}}
 \tag{14}
\]
for some absolute \(\delta>0\). To see this discard all terms where the largest prime p appears at least twice. The cost is at most \(\sum_{p>z}\sum_{d\le X/p^2}|b(d)|\ll X/z\), since exponent above two makes the coefficient zero and \(|b(p^2)|\le1\). Write every remaining term uniquely as \(dp\) with \(\max(z,P^+(d))<p\le X/d\), taking \(P^+(1)=1\). Then \(s_z(dp)=s_z(d)\), \(k_z(dp)=k_z(d)+1\), and \(b(dp)=-b(d)a(p)\). The inner prime weight is periodic modulo c. Apply the prime-only consequence of (A) and partial summation to remove the logarithm, subtracting the two endpoints. In that estimate the factor \((1+\log c)^2\) may be dropped after shrinking the exponential constant: if \(c\le\exp(\sqrt{\log(2t)}/2)\) it is polynomial in \(\log(2t)\), otherwise the trivial estimate suffices. Thus the inner sum costs \(O(\sqrt c(X/d)e^{-\delta\sqrt{\log z}})\). Summing with \(|b(d)|\) and using the harmonic cube bound proves (14). This includes the sum of absolute joint-cell totals over all positive j by choosing phases.

For example if \(\sqrt{\log z}/(\log L+u\log(2u))\to\infty\) in (12), the positive population contributes \(o(\mathcal V_0)\). The zero block then accounts for asymptotically the entire absolute labelled variation. This conclusion is about a supremum over labels and differs from the unlabelled signed long test.

In particular the **positive-population estimate is uniform in all z** with a weaker exponent,
\[
 \left|\sum_{\substack{n\le X\\k_z(n)>0}}
 b(n)J(s_z(n),n\bmod c,k_z(n))\right|
 \ll \sqrt c\,X\exp[-\delta' (L\log L)^{1/3}]
 \qquad(X\ge3).
 \tag{15}
\]
An elementary deduction avoids the complex powers. Put \(w=\exp((L\log L)^{2/3})\) and take X large. If \(z\ge w\), use (14). Otherwise split according as the largest prime exceeds w. For the larger primes the proof of (14) applies unchanged, replacing only the lower endpoint z by w in the inner prime interval while retaining the original labels. In the remaining part discard all signs and put \(v=L/\log w\), \(\eta=\log v/\log w\). Rankin's inequality and the same Chebyshev integral give
\[
 \sum_{\substack{n\le X\\P^+(n)\le w}} |b(n)|
 \le X^{1-\eta}\prod_{p\le w}(1+p^{-1+\eta})^2
 \le X\exp[-v\log v+O(\log L+v)].
\]
Here \(v\log v\sim (L\log L)^{1/3}/3\). This proves (15), including the case of a table depending on the exact positive population. For \(z\le w\) the argument covers all populations since the condition \(k_z>0\) can be dropped in both parts. The same estimates apply to a fixed bounded-variation weight on n/X by partial summation; one may freeze z and use the all-z version for positive populations at each prefix. The stronger (8) remains available in particular at \(z=(\log X)^2\).
