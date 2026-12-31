# An arbitrary fixed input height for the one-sided test

**Written theorem.** Fix \(0<\eta<1\), \(1/2<\theta<1\), and the normalized smooth bump. The positive-part bound
\[
 \int_t^{t+1} [T(e^v)]_+\,dv\ll e^{\theta t}\qquad(t\to\infty)         \tag{A}
\]
has an equivalent test whose variable arithmetic tables all stop at \(Z^\eta\) at scale \(Z=e^t\). Its first outer variable is a squarefree product of at least R principal split primes, all congruent to 1 modulo M and all larger than a sufficiently large fixed z. The integers R and M can be fixed arbitrarily. The first outer coefficients can be chosen nonnegative, at a subpower cost. Further stages need not retain squarefreeness.

There is also an **unconditional** approximation to \(T(Z)\) with the same input height and any prescribed fixed inverse-power error, using a different first exterior with prime powers allowed and nonnegative coefficients. Both constructions use a bounded number of nested finite sums and integrals and a finite set of analytic Taylor constants. The bounds concern the largest arithmetic input, not the number of arithmetic operations or numerical precision. The signed estimate (A) is still an assumption or goal. This approach gives another form of the arbitrary-root input reduction in [AggregateLift](../../orb-three29/AggregateLift.md).

## A common operation with smaller-scale data

Use \(f,\mathcal F,W,\chi\) from [Bootstrap](Bootstrap.md). Thus \(f(t)=T(e^t)\) for \(t>c\), \(f(t)=0\) for \(t\le0\), and \(\chi\) equals 1 below 1 and 0 above 2. For any delay \(v\ge1/2\), set
\[
 D_v(s;f)=\int_0^{\max(0,\log v)}
              (1-\chi(ve^{-w}))f(w)e^{-s w}dw .
\]
Let \(P_v(s;f)\) match \(v^{s-1}(\mathcal F(s)-D_v(s;f))/\widehat W(s)\) to prescribed fixed orders at a fixed finite collection of real nodes. The nodes and orders will be specified separately for the two applications. Always use the polynomial of minimal degree. When evaluating this operation on trial data \(g\) in place of f, keep the fixed Taylor constants of \(\mathcal F\) and \(\widehat W\) unchanged, and use g only inside the finite input integral \(D_v\) and the explicit point evaluations below. Put
\[
 J_v(x;f)=\chi(vx)f(-\log x)-v (P_v(-y\partial_y;f)W)(vx),\quad
 K_v(x;f)=\sum_m c(m)J_v(mx;f).
\]
Here \(c(m)\) is the selected interior coefficient table. The polynomial operator acts on W before evaluation at \(vx\). In particular \(K_v(x;f)=0\) for \(x\ge2/v\).

Set \(X=e^s,\ Y=X^{1-b}\) with \(0<b\le1/2\), writing s here for a real log scale. For selected exterior coefficients u, define
\[
 \mathcal A_b(s;g)=
  \sum_{d<2X^b}u(d)\big[K_Y(d/X;g)-K_{Y/d}(d/X;g)\big].             \tag{1}
\]
Each delay in (1) is at least \(1/2\). To evaluate it **expand the difference first**. All nonzero terms have \(m<2X^b\). The coefficient of \(g(s-\log(dm))\) is a multiple of
\[
 \chi(Ydm/X)-\chi(Ym/X).
\]
If this is nonzero, \(dm>X/Y\), so \(s-\log(dm)<\log Y\). Evaluate g as zero at negative arguments. The polynomial terms also use data only on \([0,\log Y]\). Therefore each application of (1) uses only \(d,m<2X^b\), the fixed constants, and input g through \((1-b)s\).

For both choices below there is a fixed \(C>0\) such that for all sufficiently large s,
\[
 |\mathcal A_b(s;g_1)-\mathcal A_b(s;g_2)|
 \le e^{Cs}\sup_{0\le w\le(1-b)s}|g_1(w)-g_2(w)|.                  \tag{2}
\]
Indeed the finite data enter linearly after subtracting the two outputs. Each of the fixed-order integrals costs a polynomial in \(1+s\) times the supremum, since all nodes are positive. Hermite interpolation uses a fixed matrix with bounded entries. The scaling powers of v, its logarithm, and the operator on W cost at most \(e^{O(s)}\). Each coefficient table is absolutely summable at some fixed real parameter, or bounded by such a table times \(e^{o(s)}\), so the total absolute mass at \(d,m<2X^b\) is at most \(e^{O(s)}\). The complete operation is defined also for bounded measurable input on the finite interval. The integral is an ordinary one over a bounded set.

## The unconditional smaller-scale operation

Take \(H=F_0 F_1^2\), \(c=[H]\), \(u=[H^{-1}(1-H)^2]=[H+H^{-1}-2]\). These two coefficient tables are nonnegative by [Delay](Delay.md). In the definition of \(P_v\) match at 1 only, through order 3. Set \(b=1/2\) and call this operation \(\mathcal B\). For every fixed \(A>0\) it satisfies
\[
 f(s)=\mathcal B(s;f)+O_A(e^{-As}).                                \tag{3}
\]
To prove this, the Mellin transform of \(K_v\) for the true input is
\[
 H(w)\left[\mathcal F(w)-D_v(w;f)
                -v^{1-w}P_v(w;f)\widehat W(w)\right].
\]
Both this transform and its product with H are entire. The logarithmic denominators inside \(\mathcal F\) cancel algebraically against H and the only remaining possible pole is removed by matching at 1. For every fixed \(B>0\), on the line \(\Re w=-B\) the two transforms are absolutely integrable with norms
\[
 \ll_B v^{1+B}(1+\log(2v))^{C_B}.
\]
Indeed \(D_v\) there is the transform of a compactly supported smooth function whose derivatives of each fixed order are bounded by \(O((1+t)e^t)\) on \(0\le t\le\log v\), with zero extension smooth at both ends. Repeated integration by parts supplies the desired vertical decay. At 1 its derivatives grow at most polynomially in \(1+\log(2v)\), so the Hermite correction obeys the same line bound. For \(1/2\le v<1\) the integral is zero and all costs are bounded. The fixed full transform obeys rapid vertical bounds after the cancellations by the elementary Epstein estimates of Principal.

On the original inversion line, \(\sum_d [H^{-1}](d)K_Y(d/X;f)=f(s)\) for large s by the convolution unit. At \(v=Y\), shifting the transform and its H multiple to \(-B\) shows that changing the exterior from \([H^{-1}]\) to u costs at most
\[
 O_B(Y(Y/X)^B(1+s)^{C_B}).
\]
The outer cutoff \(d<2X^{1/2}\) is automatic. The very same shift for the second delay gives
\[
 |K_{Y/d}(d/X;f)|\ll_B (Y/d)(Y/X)^B(1+s)^{C_B}.
\]
After summing this over d the extra cost is only polynomial in \(1+s\), since the Euler factors imply \(\sum_{d\le x}|u(d)|/d\ll(1+\log x)^C\). This bound also follows by evaluating the positive series for H at \(1+1/\log x\). Since \(Y=\sqrt X\), choosing B large proves (3). No signed induction hypothesis is used here.

## Finite descent

Fix an original large \(t=\log Z\) and a cutoff \(0<b_*<\min(\eta,1/2)\). For \(w\le b_*t\) take \(f^{[t]}(w)=f(w)\), with the usual zero extension. For \(b_*t<w\le t\) define \(f^{[t]}(w)=\mathcal B(w; f^{[t]})\). This is a finite recursive specification by (1), since arguments fall by a factor of at least two at each step. Equivalently construct the function on successive intervals with endpoints \(b_*t,2b_*t,4b_*t,\ldots,t\). The result is bounded and measurable there by the finite formulas. For each fixed \(A>0\),
\[
 \sup_{0\le w\le t}|f^{[t]}(w)-f(w)|\ll_A e^{-At}.                 \tag{4}
\]
In fact at most \(J=1+\lceil\log_2(1/b_*)\rceil\) stages are needed. The intrinsic error from (3) at every nontrivial stage is \(O_B(e^{-B b_*t})\) for arbitrary fixed B. The amplification in (2) is at most \(e^{CJt}\) across all stages, so take \(B b_*>A+CJ\).

**Input height detail.** Operation \(\mathcal B(w;\cdot)\) itself requires \(d,m<2e^{w/2}\) at each call. For an arbitrary exponent \(\eta<1/2\), that would exceed \(Z^\eta\) at the first calls. To obtain the stated general height, replace \(\mathcal B\) in the descent by the same operation with **\(b=b_*\)**, everywhere. Denote it by \(\mathcal B_{b_*}\). Its proof of (3) is unchanged with \(Y=X^{1-b_*}\), since \(Y(Y/X)^B=X^{1-b_*-b_*B}\), and \(Y/d\ge1/2\). The argument drop is now the factor \(1-b_*\). Use successive endpoints \(b_*t/(1-b_*)^j\) and \(J=1+\lceil\log(1/b_*)/(-\log(1-b_*))\rceil\) instead. The same proof gives (4). The number of stages is fixed for fixed \(\eta,b_*\). Every call uses \(d,m<2e^{b_*w}\le 2Z^{b_*}<Z^\eta\) for sufficiently large Z, and the direct base evaluations use the turn prime powers below \(Z^{b_*}\). This establishes the unconditional arbitrary-height approximation with repeated prime factors allowed.

## The squarefree first operation

Use \(b=b_*\) in (1). Take c from G in [AllOrders](../gao/AllOrders.md), u its squarefree table including the bounded interpolation multiplier \(w_R\), and the Hermite nodes and orders from [Bootstrap](Bootstrap.md). In particular choose a fixed \(0<\sigma<2\theta-1\) with \(1/\sigma\) nonintegral, also \(\sigma<1/2\). Fix all required auxiliary data, including z, and write the resulting operation as \(\mathcal S\). The promised test is
\[
 \int_t^{t+1} [\,\mathcal S(v; f^{[v]})\,]_+\,dv\ll e^{\theta t}. \tag{5}
\]
Use the **general-height** descent \(\mathcal B_{b_*}\) from the previous paragraph for \(f^{[v]}\). Every variable arithmetic table now has height at most \((e^v)^\eta\). The bound (2) and (4) allow us to replace this input by f at a cost smaller than any prescribed exponential in v.

For the one-sided induction suppose the earlier positive-part bound on integer intervals up to n has constant \(C\ge1\), and \(n\le t\le n+1\). Use the proof of [Bootstrap, (5)–(6)](Bootstrap.md) with \(a=b_*\), so all data through \(\log Y=(1-b_*)t\) lie a fixed fractional distance before n. The same proof gives for every \(1/2\le v\le Y\) the uniform estimate
\[
 |K_v(x;f)|\ll_\epsilon C x^{-\sigma}v^{\theta-\sigma+\epsilon}.
\]
Indeed the proof there uses (5) only through \(\log v\) and the localized moment integrals about \(\log v\). All future contributions beyond \((1-b_*/2)n\) are negligible uniformly over this range by the double-exponential decay of the positive theta kernel. Delays below 1 cost a fixed constant. The auxiliary estimates at \(v=Y\) give the analogous replacement error \(O(C Z^\sigma Y^{\theta-\sigma+\epsilon})\) before the second delay.

The sum of the new subtractions is bounded by
\[
 \ll C Z^\sigma Y^{\theta-\sigma+\epsilon}
       \sum_{d<2Z^{b_*}}\frac{|u(d)|}{d^{\theta+\epsilon}}
 \ll_{\epsilon,\nu} C Z^{\sigma+(1-b_*)(\theta-\sigma+\epsilon)
                              +b_*(1-\theta+\nu)}.
\]
Here \(\sum |u(d)|d^{-1-\nu}\ll_\nu1\). With \(\epsilon=\nu=0\), the exponent on the right is
\(\theta-b_*(2\theta-1-\sigma)<\theta\).
Thus sufficiently small positive \(\epsilon,\nu\) give \(O(C Z^{\theta-\xi})\) for fixed \(\xi>0\). The same argument holds for the positive modification of [Balanced](Balanced.md) since its coefficients and auxiliary weights introduce only \(Z^{o(1)}\). The one-sided induction closing (6) of Bootstrap therefore gives both directions of (A) \(\Longleftrightarrow\) (5).

This uses the signed arithmetic target only as the statement on the left of an equivalence, or as a finite induction hypothesis in proving the reverse implication. No window theorem or zero-location conjecture is required. A bound on the new test has not been proved. Fixed analytic constants and exact integration over a continuum of smaller scales are part of the formula, so no algorithmic speedup follows from the height alone.
