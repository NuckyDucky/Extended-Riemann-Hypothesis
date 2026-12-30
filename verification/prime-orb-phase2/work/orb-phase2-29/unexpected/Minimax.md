# The largest prefix index needed for a growing Taylor row

**Written theorem.** The cylinder's original [matrix argument](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/README.md#L25) takes a limit at each fixed order. The result here treats the order and the available cutoff simultaneously. It changes the sampling schedule. All points, error weights and Taylor coordinates are the original ones.

Let \(F(y)=H(1+y)=\sum_{j\ge0}a_jy^j\). Use the coordinate \(y_m=-1/m\) for integer \(m\ge1\). Allow arbitrary signed or complex errors of modulus at most \(2^{-m}\). For \(k\) growing put
\[
N=\left\lfloor k\left(\log_2 k+2\log_2\log_2 k+c\right)\right\rfloor,\qquad
c_*=\log_2(3e/2)=2.02765\ldots .
\]
Write \(R_{k,N}\) for the smallest worst-case absolute error in estimating \(a_k\) on **degree at most \(k\) polynomials of unrestricted size**, given all the noisy values with \(1\le m\le N\). The estimator may be nonlinear. Then
\[
R_{k,N}
=2^{-N}N^{2k}\frac{(3/2)^k}{k!}\exp(o(k))
=2^{(c_*-c)k+o(k)} .
\]

* If \(c>c_*\), a linear estimator using only \(N-20k\le m\le N\) recovers **all** \(a_0,\ldots,a_k\) with sum of absolute errors tending to zero, uniformly even over entire \(F\) with \(\sum |a_j|\le1\). For any one fixed entire function its Taylor mass is finite. Multiplying the error envelope by any fixed constant, or imposing it only from a fixed stage onward, does not affect this conclusion.
* If \(c\le c_*\), even for polynomials with \(\sum |a_j|\le1\) the error in \(a_k\) alone stays bounded below by a positive constant depending on \(c\). This holds even with every measurement through \(N\). The adversaries can vary with the order. This is a uniform guarantee and makes no assertion of poor recovery for a fixed arithmetic function.
* Section 4 below resolves the borderline using a more precise estimate. There is no assumption that the field-specific errors realize an adversarial choice.

The model agrees with [PrefixRate](../../../../cylinder-channels/comparison/axis/collision/radix/phase/prefix/PrefixRate.lean#L14) and [Accurate](../../../../cylinder-channels/comparison/axis/collision/radix/phase/recovery/RecoveryLimit.lean#L14) once a constant and starting stage are specified. Without a common starting stage, an eventual error bound alone implies no uniform guarantee at a prescribed finite cutoff. See [the sampler and height comparison](Readers.md) for the direct consequences.

## 1. Transform the nodes

Set \(r=N-m\). For a degree at most \(k\) polynomial \(F\), the data after multiplying by \(m^k\) are values of
\[
Q(r)=(N-r)^k F(-1/(N-r)).
\]
This is an invertible polynomial change of coordinates, with \(F(y)=(-y)^k Q(N+1/y)\) and \(a_k=(-1)^kQ(N)\). The data errors are bounded by \((N-r)^k\,2^{r-N}\). This suggests a geometric weight on the distance \(r\) from the last measurement.

## 2. A geometric orthogonal basis

For \(1/2\le b\le3/5\), let \(d=b^{-1}-b\) and define polynomials \(P_j\) by
\[
\sum_{j\ge0}P_j(r)z^j=(1-z/b)^r(1-bz)^{-r-1}.
\]
Each coefficient is a polynomial of degree at most \(j\), by binomial expansion. Multiplying the generating functions at \(z,w\) and summing over \(r\ge0\) with weights \((1-b^2)b^{2r}\) gives
\[
\frac{1-b^2}{(1-bz)(1-bw)-b^2(1-z/b)(1-w/b)}
=\frac1{1-zw}.
\]
The geometric sum converges uniformly near \((0,0)\). Thus these real polynomials are orthonormal. With \(T_j=(-1)^jP_j\), differentiation gives the exact recurrence
\[
(j+1)T_{j+1}(x)=\big(dx-b-j(b+b^{-1})\big)T_j(x)-j T_{j-1}(x),
\qquad T_0=1
\]
where the last term is absent at zero. In particular they span all polynomials through the given degree.

Three estimates will be used. Constants are uniform for the indicated \(b\).

1. For integer \(r\ge0\), \(|P_j(r)|\le (1-b^2)^{-1/2} b^{-r}\) by a single term of its squared norm.
2. Taking the circle \(|z|=1/10\) in the power series gives \(|P_j(r)|\le2\cdot10^j(1.3)^r\). At \(b=1/2\), the weighted squared tail over \(r>20k\) is bounded by a constant times \(100^k(0.65)^{40k}\) for \(j\le k\). The sum over \(j\le k\) is exponentially small.
3. For \(N/k\to\infty\), \(j\le k\), the polynomial \(T_j(N+v)\) has nonnegative coefficients in \(v\). Indeed the recurrence for \((j+1)(T_{j+1}-T_j)\) is
\[
[d(N+v)-b-j(b+b^{-1})-2j-1]T_j+j(T_j-T_{j-1}).
\]
Starting at \(j=0\), the bracket has nonnegative coefficients for large \(k\). This proves coefficientwise monotonicity as well. At \(x=N,N+1\), successive ratios are between \((dx-5(j+1))/(j+1)\) and \(dx/(j+1)\), by the same recurrence and \(0<T_{j-1}\le T_j\). Hence
\[
\frac{(dx)^j}{j!}e^{-O(j^2/N)}\le T_j(x)\le\frac{(dx)^j}{j!}\qquad (1\le j\le k).
\]
For any integer \(0\le r\le N\), the recurrence or the binomial series also gives \(|P_j(r)|\le (C N)^j/j!\) with an absolute \(C\) when \(j\le k=o(N)\). For instance in the binomial product use \(\binom{r}{h}\le N^h/h!\), \(\binom{r+j-h}{j-h}\le (2N)^{j-h}/(j-h)!\) and the binomial theorem.

## 3. Upper bound, including the entire-function tail

At \(b=1/2\), fit \(Q\) by least squares on the integers \(0\le r\le20k\) with weights \((1-b^2)b^{2r}\), and return \((-y)^k Q(N+1/y)\). The weighted design matrix on the basis \(P_0,\ldots,P_k\) has Gram matrix \(I-D\), where \(D\) is the positive semidefinite omitted tail. Estimate 2 bounds its trace by \(o(1)\), so the least singular value is at least \(1/\sqrt2\). The weighted Euclidean size of the errors is at most \(\sqrt{20k+1}\,N^k2^{-N}\). The resulting coefficient error in the \(P_j\) basis is at most \(\sqrt2\) times this quantity in Euclidean norm. Under the inverse transformation each basis element has coefficient one-norm \(T_j(N+1)\), by estimate 3. Summing by Cauchy–Schwarz gives
\[
O(k)\,N^k2^{-N}(d(N+1))^k/k!,
\]
for the total absolute coefficient error, proving the required upper bound with \(d=3/2\).

For analytic bias the least-squares polynomial is a convex combination of interpolants on subsets of size \(k+1\). To see this, write the full weighted design as \(D_0\) and response as \(z\). For coordinate \(j\), Cramer's rule uses the determinant of \(D_0^*D_0\) with column \(j\) replaced by \(D_0^*z\). Expand both determinants by row subsets. Each numerator term equals \(|\det D_{0,S}|^2\) times the corresponding exact interpolant coordinate on \(S\). This follows by applying the row-subset determinant expansion to \(D_0^*\) times \(D_0\) with that one column replaced. The denominator sums the same nonnegative weights. Every square subdesign is invertible because its nodes are distinct. The change back to \(F\) is linear, and the interpolants in \(F\) match the original samples.

For any such subset, reduce powers of \(y\) modulo \(\Omega(y)=\prod_{m\in S}(y+1/m)\). The remainder of \(y^{k+1}\) has coefficient one-norm
\[
D_S=\prod_{m\in S}(1+1/m)-1
\le\exp((k+1)/(N-20k))-1=O(1/\log k).
\]
Eventually \(D_S<1\). Multiplication by \(y\) followed by reduction then has operator one-norm at most one, since the lower basis powers merely shift. Every higher monomial contributes at most \(D_S\) to the interpolated coefficient norm. Absolute convergence on the sample set gives a bias bound \(D_S\sum_{j>k}|a_j|\), uniform over subsets. The same bound with the common upper estimate holds for the convex combination.

## 4. Matching lower bound, allowing arbitrary estimators

Choose a fixed integer \(L\ge1\), sufficiently large depending on \(c\), and put \(j=k-L\). For this lower bound take \(b=\tfrac12\exp(2k/N)\), eventually at most \(3/5\). Use
\[
Q_0(r)=T_j(r)\prod_{\ell=1}^L (N-r-\ell).
\]
We claim, with \(m=N-r\) and \(1\le m\le N\),
\[
|Q_0(r)|\le2N^L\,2^r(m/N)^k .
\]
For \(m\le L\) it vanishes. For \(m\ge N/2\), estimate 1 and \(\log(1-r/N)\ge-2r/N\) give this directly. On \(L+1\le m\le N/2\) the crude estimate 3 gives \(|T_j(r)|\le(C' N/k)^k\) for an absolute \(C'\) eventually. The logarithm of \(2^{N-m}(m/N)^k\) is concave in \(m\). At \(m=N/2\) its \(k\)-th root greatly exceeds \(N/k\). At \(m=L+1\) the ratio of that root to \(N/k\) tends to \(2^c(L+1)\). Choose \(L\) to make this greater than \(2C'\). This proves the claim on the whole interval.

Set \(Q=2^{-N}N^k Q_0/(2N^L)\) and \(F(y)=(-y)^kQ(N+1/y)\). The estimate says exactly \(|F(-1/m)|\le2^{-m}\) at every available index. Thus both \(F\) and \(-F\) admit the same all-zero observations. By the triangle inequality any answer must incur error at least
\[
|a_k|=|Q(N)|=\frac{2^{-N}N^k L!}{2N^L} T_{k-L}(N).
\]
With \(d=3/2+O(k/N)\), estimate 3 shows that the natural logarithm of this bound differs from
\[
2k\log N-N\log2-\log(k!)+k\log(3/2)
\]
by at most \(O_c(k^2/N+\log k)\). This matches the upper bound to that precision. The transformation gives the absolute coefficient sum divided by \(|a_k|\) exactly
\[
(L+1)\frac{T_{k-L}(N+1)}{T_{k-L}(N)}
\]
because the polynomial \(T_{k-L}(N+v)\prod_{\ell=1}^L(v+\ell)\) has nonnegative coefficients. The ratio of the two \(T\) values is bounded, as one can see without any zero-location theorem. The same coefficientwise recurrence proof applies with \(N\) replaced by \(N/2\). Thus \(T_j(N/2+v)\) has nonnegative coefficients and its values at \(N/2+1\) and \(N/2\) as a polynomial in \(v\) have ratio at most \((1+2/N)^j\). Whenever \(|a_k|\) grows, scale these two adversaries down to coefficient mass one. The resulting indistinguishable leading coefficients stay separated by a fixed positive distance.

Finally, put \(s_k=\log_2 k\). By the elementary factorial estimate \(\log(k!)=k\log k-k+O(\log k)\) from integral comparison,
\[
\log_2 R_{k,N}=(c_*-c)k+2k\log_2\!\left(1+\frac{2\log_2 s_k+c}{s_k}\right)+O_c(k/s_k).
\]
At \(c=c_*\) the positive second term dominates the remainder. The unrestricted polynomial risk therefore grows even at this endpoint. The mass-one obstruction applies there as well. This distinction uses the error estimate above and would not follow from an unspecified \(o(k)\) remainder alone.

## 5. A refinement of the transition

For both bounds take \(b=\tfrac12 e^{k/N}\). The upper calculation still works because \((2b)^r(1-r/N)^k\le1\), and the weighted tail estimate for \(r>20k\) still decays exponentially for \(b\le3/5\), by \(100(0.78)^{40}<1\). For the lower construction on \(r\le20k\) use \(\log(1-r/N)\ge-r/N-(r/N)^2\) eventually, losing at most a factor \(\exp(400k^3/N^2)\) in the claimed bound on \(Q_0\). For \(20k<r\le N/2\), use estimate 2. Indeed \(2^r(1-r/N)^k\ge(2e^{-2k/N})^r\), and eventually \(20\log(2e^{-2k/N}/1.3)>\log10\). For \(r>N/2\) the fixed-\(L\) argument is unchanged. Scale down the lower construction by this one extra loss.

The recurrence at \(x=N,N+1\) gives, uniformly through \(j\le k\),
\[
\log T_j(x)=j\log(dx)-\log(j!)
-\frac{b+b^{-1}}{2d}\frac{j^2}{x}
+O(j/x+j^3/x^2).
\]
Indeed the ratio for the step from \(h\) to \(h+1\) is \(dx/(h+1)\) times
\(1-(b+h(b+b^{-1}))/(dx)+O(h^2/x^2)\), by the preceding ratio bound. Sum the logarithms. Here \(\log d=\log(3/2)-(5/3)k/N+O(k^2/N^2)\) and \((b+b^{-1})/(2d)=5/6+O(k/N)\). Applying the expansion at \(j=k\) for the upper bound and \(j=k-L\) for the lower gives the refinement in natural logs
\[
\boxed{\ \log R_{k,N}=2k\log N-N\log2-\log(k!)+k\log(3/2)
-\frac52\,\frac{k^2}{N}+O_c(k^3/N^2+\log k).\ }
\]
For the upper bound here one uses the monotonicity \(T_j(N+1)\le T_k(N+1)\) already proved in §2 before substituting the expansion.

All asymptotics in this note are written derivations. [ReciprocalChecks.py](ReciprocalChecks.py) checks the basis recurrence and 98 weighted orthogonality identities exactly by applying the finite Newton difference expansion to polynomial moments. See the output.
