# From bounded exceptional length to sharp prime intervals

Nick, here is a way to keep both endpoints sharp. The large class of bands in [the Lean estimate](Points.md) matters. It lets us choose a different lift of each small interval modulo \(\log q\). That freedom lets us measure the differences of two adjacent windows on many scales at once.

**Status.** This is a written mathematical argument. The input [uniform full-band control](ArcUniform.lean) and its [band](ArcBands.lean) and [interval](ArcPrime.lean) applications have Lean proofs. The steps below are set out for separate checking. They use the historical tensor argument through that input. There is no appeal here to the downstream ERH conclusion, a zero-density bound or a quantitative Chebotarev theorem. No priority is claimed.

## Statement and input

Fix a finite Galois extension \(K/\mathbb Q\), with Galois group \(G\) of order \(d\). Write
\[
 \mu_g=\sum_{p\ \mathrm{prime}}a_g(p)\frac{\log p}{p}\,\delta_{\log p}
\]
using exactly [the ordinary weight](ArcOrdinary.lean). We use \(0\le a_g(p)\le1\) and \(\sum_g a_g(p)=1\) outside a fixed finite set. The latter follows by summing over the unique Frobenius of each unramified place, or by cancelling the positive factor in [AxisLayer.total](../../L37/native18/lib/AxisLayerDensity.lean).

**Claim.** For an integer \(M\) depending on \(K\) and the chosen digit data, and each fixed \(H>0\),
\[
 \boxed{\displaystyle
 \sup_{g\in G,\ 0\le a\le H}
 \left|\mu_g([t,t+a))-\frac a d\right|
 \ll_{K,H}(1+t)^M e^{-t/2}\qquad(t\to\infty).}
\]
Constants may include the digit data. The bound is absolute, so at very short lengths it can exceed the main term.

Take two distinct digit primes \(q,q'\ge10^6\) for \(K\). These are available by [hasDigitPrimes](../../L37/port-source/work/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Exists.lean) with successive lower cutoffs. Write \(h=\log q,\ h'=\log q'\). The second prime is used only at the end. It plays no role in constructing the receiver.

For the first digit prime we use the band estimate with \(D\ge20\). To justify this choice, first take the exponent \(D_0\) in [Varying.uniform](ArcUniform.lean), increase it to \(D=\max(D_0,20)\), and run the [grid proof](ArcBands.lean) with \(D\). The implication \((\log m)^D\le b \Rightarrow(\log m)^{D_0}\le b\) holds there since \(\log m\ge1\). This repeats the choice of scales before testing bands. Simply enlarging the permitted support after applying the theorem would need justification.

Put \(P=51D+1,\ M=P+2,\ e_T=T^P e^{-T/2}\). Our input is that for each large \(T_0\), each closed fundamental band \(L\subset[T_0^{-D},T_0^D]\) having at most \(\exp(30T_0)\) pieces satisfies
\[
 \left|\{z\in[T_0,2T_0]:\exists g,\ \mu_g(z+\log L)\ge h/d+A e_{T_0}\}\right|\le W. \tag{1}
\]
In particular, the constant \(W\) is uniform in the band. Set \(C_0=2W+1\) and fix \(R=10000(W+h+1)\). We use \(T_0=T-R\), so \(z=T+r,\ |r|\le R\) is in range when \(T\ge3R\). Here and below \(T\) is sufficiently large with all these constants fixed.

## 1. Lift each small cell independently

For a test \(F\), write \(S_g(z;F)=\int F(x-z)\,d\mu_g(x)\). Suppose
\[
 F\ge0,\qquad \sum_{j\in\mathbb Z} F(v+jh)=1\quad(v\in\mathbb R),\qquad
 \mathop{\mathrm{supp}}\nolimits F\subset[-12\log T,12\log T],\qquad
 \mathop{\mathrm{Var}}\nolimits_{\mathbb R} F\le e^T .
\]
We use pointwise representatives and total variation on the line. There is a constant \(C_1\), uniform over these tests, such that
\[
 \left|\{r\in[-R,R]:\exists g,\ S_g(T+r;F)>h/d+C_1e_T\}\right|\le C_0. \tag{2}
\]
Here the bad set may vary with \(F\).

Divide \([0,h)\) into \(N=\lceil e^{5T}\rceil\) half-open cells of length \(\delta=h/N\). At each left endpoint \(v_i\) independently choose an integer \(j_i\) with probabilities \(F(v_i+jh)\). Only choices of positive probability are needed. Lift the cell to \([v_i+j_i h,v_i+j_i h+\delta)\). Close the cells and exponentiate. The resulting band has logarithmic length \(h\), covers modulo \(q\), has disjoint interiors, and lies in the allowed support since \(12\log T+\delta\le D\log(T-R)\). Also \(N\le e^{30(T-R)}\). Every realization therefore satisfies (1). Its half-open score is bounded above by its closed score.

At a fixed \(r\), distinct relevant primes have distinct base cells. Indeed, if their positions fell in the same cell modulo \(h\), then
\[
 |\log p-\log(q^j p')|<\delta
\]
after interchanging the primes to make \(j\ge0\). The two integers are distinct by primality, the larger is at most \(e^{T+R+\delta}T^{12}\) up to an absolute constant, and their log separation is at least the reciprocal of the larger integer. This exceeds \(\delta\). This argument is needed even though the cells can be very short in the original coordinate.

The half-open score is thus a sum of independent weighted indicators. Its expectation is the score for \(F\) sampled at the left endpoints in every lift. The maximum individual weight is \(O_R(T^{13}e^{-T})\). The total relevant weight is \(O_R(T)\) by [the factorial estimate](ArcFactor.lean). Hence the variance is \(O_R(T^{14}e^{-T})=o(e_T^2)\).

The integral in \(r\) of the absolute sampling error, summed over directions, is \(O_{R,d}(T\delta\,\mathop{\mathrm{Var}}\nolimits F)=o(e_T)\). For each prime, translate the integral to the test coordinate. On a mesh cell the error integrates to at most its length times the variation on that cell. Sum these bounds, then sum with the prime weights. This controls arbitrary jumps at the grid endpoints. The shifts where any expectation differs from the desired score by more than \(e_T\) have length \(o(1)\).

Choose \(C_1>A e^{R/2}+3\). At any remaining shift violating (2)'s score inequality, choose one offending \(g\) in a fixed order. Chebyshev's inequality gives probability at least \(3/4\) of violating the threshold of (1) there. Integrate this inclusion probability. The sample space is finite and each closed band has exceptional length at most \(W\), so the left side of (2) is at most \(4W/3+o(1)\le C_0\). All scores are Borel functions, being finite sums on the bounded ranges in question. This uses no common good set for all the bands.

## 2. Pin the total with the factorial identity

Let \(I=\mathbf1_{[0,h)}\) and \(D_g(t)=S_g(t;I)-h/d\). Use the kernel of [Baiying Liu, Lemma 21.6, pp. 177–178](https://hexagonmath.org/pdf/2612.01899v3#page=177),
\[
 k(v)=\frac{\mathbf1_{\{v\ge0\}} e^{-v}}{\log 2}
            \big(\lfloor e^v\rfloor-2\lfloor e^v/2\rfloor\big).
\]
It is nonnegative, at most \(e^{-v}/\log2\) on its support, and has mass one by the alternating harmonic sum. For our ordinary weights we have
\[
 (k*\textstyle\sum_gD_g)(x)=O((1+x)^2e^{-x/2})\qquad (x\ge1). \tag{3}
\]
For clarity, with \(\mathcal A=\sum_{n\ge2}\Lambda(n)n^{-1}\delta_{\log n}\) and \(u=e^x\),
\[
 (k*\mathcal A)(x)=\frac{\log(\lfloor u\rfloor!)-2\log(\lfloor u/2\rfloor!)}{u\log2}
             =1+O((1+x)e^{-x}).
\]
The numerator follows by summing \(\sum_{n\mid m}\Lambda(n)=\log m\). Integral comparison for \(\log(n!)\) gives the estimate. Passing to \(\sum_g\mu_g\) costs \(O((1+x)^2e^{-x/2})\), since the omitted powers \(p^j\le u,\ j\ge2\) have \(p\le\sqrt u,\ j\le x/\log 2\), and the exceptional primes are finite. Integrate from \(x\) to \(x+h\). The half-open endpoints have no effect on this integral, which gives (3).

Write
\[
 E(t)=(1+\max(t,0))^M e^{-t/2},\qquad
 Z(T)=\sup_{g,\ u\le T}|D_g(u)|/E(u).
\]
This is finite by local finiteness and the absence of primes far to the left. Set \(L_*=10\log T,\ m_*=\int_0^{L_*}k\) and
\[
 \lambda=U_{4R}*(k\,\mathbf1_{[0,L_*]}/m_*),\qquad
 B(v)=\int\lambda(u)I(v+u)\,du ,
\]
where \(U_s\) is uniform probability density on \([-s,s]\). This follows the truncation strategy in [Liu, Theorem 21.7](https://hexagonmath.org/pdf/2612.01899v3#page=178). We keep \(I\) sharp and use a cutoff growing like \(\log T\).

The test \(B\) is nonnegative, periodizes to one, has variation at most two, and is supported on \([-4R-L_*,4R+h]\). On \([-3R,3R]\) we have \(\lambda\ge(8R)^{-1}\int_0^R k\) for large \(T\). It follows that \(B(v)\ge c_0>0\) on \([-2R,2R]\) with \(c_0\) independent of \(T\).

For \(z=T+r,\ |r|\le R\),
\[
 \left|\sum_g\left(S_g(z;B)-h/d\right)\right|
 \ll_{R,d} \Delta_T,\qquad
 \Delta_T=e_T+Z(T)E(T)T^{-5}. \tag{4}
\]
Indeed \(S_g(z;B)-h/d=\int\lambda(u)D_g(z-u)\,du\). Complete the kernel inside the convolution and use (3) over \([T-5R,T+5R]\). For \(s\in[-4R,4R]\) and \(v\ge L_*\), \(z-s-v\le T\) eventually. Bounding its discrepancy by \(Z(T)E(z-s-v)\) costs at most
\[
 O_R\!\left(Z(T)E(T)\int_{L_*}^{\infty}e^{-v/2}\,dv\right)
       =O_R\!\left(Z(T)E(T)T^{-5}\right).
\]
The normalization \(m_*\) is bounded below. Only values at or before \(T\) were used in the tail.

## 3. Recover both signs at a good shift

Fix \(0<c\le c_0/4\). The three tests
\[
 B,\qquad I,\qquad B_-=(1+c)B-cI
\]
are admissible for (2). In particular the negative term is supported where \(B\) is uniformly positive. Outside a common set of length at most \(3C_0\), all directions satisfy
\[
 |S_g(z;B)-h/d|\ll \Delta_T,\qquad |D_g(z)|\ll \Delta_T . \tag{5}
\]
For the first bound, subtract the other directions' upper estimates from (4). The upper estimate for \(B_-\) then gives the lower estimate for \(I\), and \(I\) itself gives the upper one.

For fixed \(g,z\) define a signed measure on the box \(J_*=[-R,R+h)\) by
\[
 \nu_z(A)=\mu_g(z+A)-\mu_g(z+h+A).
\]
Let \(f\) be real, \(|f|\le1\), supported in the closure of \(J_*\) and with variation at most \(e^T/10\). Both
\[
 B(v)\ \pm\ c\big(f(v)-f(v-h)\big)
\]
are admissible, taking \(c\le1\). The difference periodizes to zero by cancellation. Its support lies inside \([-2R,2R]\). Outside a set of length at most \(2C_0\) in addition to the exceptions of (5), the two upper estimates and the lower estimate for \(B\) give
\[
 \left|\int f\,d\nu_z\right|\le C_2\Delta_T . \tag{6}
\]
The constant \(C_2\) is independent of \(T,g,f\). The set of shifts in (6) can still depend on \(f\).

## 4. Measure all the dyadic cuts at one shift

Partition \(J_*\) into \(2^j\) equal half-open intervals at level \(j\), \(0\le j\le n=\lceil T/(2\log 2)\rceil\). Write \(\mathcal D\) for all these cells. Choose independent uniform signs \(\sigma_C\) and take
\[
 f=\frac1{n+1}\sum_{C\in\mathcal D}\sigma_C\mathbf1_C .
\]
Exactly one cell per level contributes inside the box. Its absolute value is at most one and the variation is at most \(2(2^{n+1}-1)/(n+1)<e^T/10\) for large \(T\).

For fixed \(r\) put \(X=\sum_C\sigma_C\nu_z(C)\), \(V=\sum_C\nu_z(C)^2\). Independence gives \(\mathbb E X^2=V\) and \(\mathbb E X^4=3V^2-2\sum_C\nu_z(C)^4\le3V^2\). If \(V>0\), Cauchy–Schwarz applied above the cutoff \(X^2=V/2\) yields
\[
 \mathbb P\{|X|\ge\sqrt{V/2}\}\ge1/12 .
\]
Wherever \(V>2(n+1)^2 C_2^2\Delta_T^2\), this event violates (6). For each sign vector the length of violating shifts is at most \(5C_0\). Averaging over the finite set of vectors shows that the length where \(V\) exceeds its bound is at most \(60C_0\). Since \(63C_0<2R\), there exists a shift \(r\) satisfying (5) with
\[
 \sum_{C\in\mathcal D}|\nu_z(C)|^2\le 2(n+1)^2 C_2^2\Delta_T^2. \tag{7}
\]
The shift may depend on \(g,T\). It works for every interval in the box.

Indeed any half-open interval \(J\subset J_*\) is a disjoint union of at most \(2(n+1)\) maximal complete dyadic cells and at most two endpoint fragments of length \(O_R(e^{-T/2})\). At a given level only cells next to one of the two boundary paths can be maximal in this decomposition. Each fragment and its translate contain at most \(O_R(1+e^T e^{-T/2})\) integers after exponentiation and each weight is \(O_R(T e^{-T})\). By Cauchy–Schwarz on the full cells,
\[
 |\nu_z(J)|\ll_R (1+T)^{3/2}\Delta_T . \tag{8}
\]

The interval between \(-r\) and \(0\) in (8) gives \(|D_g(T)-D_g(T+r)|\), by subtracting the mass lost at one end and gained at the other. This identity holds even if the two sharp windows are disjoint. The interval \([-r,-r+a)\) gives the difference of two translates of an arbitrary length \(0\le a\le h\). Combining with (5) gives
\[
 |D_g(T)|+\sup_{0\le a\le h}
 |\mu_g([T,T+a))-\mu_g([T+h,T+h+a))|
 \ll_R (1+T)^{3/2}\Delta_T . \tag{9}
\]
All intervals here use the same half-open convention.

Divide by \(E(T)\). The first contribution is \(O(T^{-1/2})\), the second is \(O(T^{-7/2}) Z(T)\). Beyond a fixed \(T_1\) the latter coefficient is at most \(1/2\). Applying (9) at each \(u\in[T_1,T]\) and using \(Z(u)\le Z(T)\) gives
\[
 Z(T)\le\max\{Z(T_1),C+\tfrac12 Z(T)\}.
\]
Thus \(Z\) stays bounded and the entire left side of (9) is \(O(E(T))\).

## 5. Rule out a residual periodic term

Fix \(g\). The functions \(F_j(a)=\mu_g([jh,jh+a))-a/d\) on \([0,h]\) converge uniformly to a function \(F\) with error \(O(E(jh))\). Indeed (9) bounds consecutive differences, and the tail of \(\sum_{k\ge j}E(kh)\) is \(O(E(jh))\) by geometric decay. Each \(F_j\) is left-continuous on \((0,h]\), and \(F(0)=F(h)=0\) by the first part of (9). Extend \(F\) periodically with period \(h\). This extension is left-continuous.

Writing \(t=jh+s,\ 0\le s<h\), splitting at the grid boundaries, and using the uniform error yields for every fixed \(H\)
\[
 \mu_g([t,t+a))-a/d=F(t+a)-F(t)+O_H(E(t)),\qquad 0\le a\le H. \tag{10}
\]
At most \(2+H/h\) grid pieces are needed. For a fixed shift of the argument \(E\) changes by at most a constant factor.

Apply the [ordinary interval theorem](ArcPrime.lean) to \(q'\). If \(F(t+h')-F(t)>0\) anywhere, it stays bounded below by a positive constant on an interval to its left. That interval repeats with period \(h\). Equation (10) would give a positive constant surplus on a set of length growing linearly in \(T\) inside \([T,2T]\). Closing the upper endpoint can only add mass. This contradicts the bounded exceptional length there, since the second threshold tends to zero.

Hence \(F(t+h')\le F(t)\) for all \(t\). The ratio \(h'/h\) is irrational by unique prime factorization. The forward orbit modulo \(h\) of any \(t\) is dense, so it approaches any other point \(s\) from the left on the periodic line. Left continuity gives \(F(s)\le F(t)\). Interchanging \(s,t\) makes \(F\) constant, and \(F(0)=0\). This proves the claim by (10).

## 6. Consequences and limitations

For \(Y=e^t\), changing endpoint conventions costs at most \(O_H(\log Y/Y)\) in the weighted interval. Partial summation on \([Y,2Y]\) against \(p\) turns the uniform bound into \(O(\sqrt Y(1+\log Y)^M)\) for the error in the sum weighted by \(\log p\). Summing the dyadic blocks and then applying partial summation against \(1/\log p\) gives
\[
 \sum_{p\le Y}a_g(p)\log p=\frac Yd+O\!\left(\sqrt Y(1+\log Y)^M\right),\qquad
 \sum_{p\le Y}a_g(p)=\frac{\mathop{\mathrm{Li}}\nolimits(Y)}d+
       O\!\left(\sqrt Y(1+\log Y)^{M-1}\right).
\]
These statements concern the specified normalized place weights. They do not count a prime once for every element of its Frobenius conjugacy class. The constants and exponent are existential. The proof depends on the full family of allowed bands, not merely on the one interval \([1,q]\). In particular the choices of lifts, both sign tests and the use of a second incommensurable period perform distinct work.
