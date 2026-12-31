# One-sided induction for squarefree principal products below any fixed power

**Written theorem.** Fix \(1/2<\theta<1\), \(0<a<1\) and \(0\le\alpha<a\theta\). Let \(T=T_0-T_1\) use one fixed nonnegative smooth bump as in [Long](../../ellipse30/Long.md). A bound for the positive part of T on unit logarithmic intervals at exponent \(\theta\) is equivalent to the same bound on an explicit sum restricted to
\[
 Z^\alpha\le d<2Z^a,\qquad d\text{ squarefree},\qquad
 p\mid d\Longrightarrow p>z,\ p\text{ principal split},\ p\equiv1\bmod M,\qquad
 \omega(d)\ge R.                                                    \tag{1}
\]
Here \(M\ge1,\ R\ge1\) are arbitrary fixed integers and z is a sufficiently large fixed cutoff. The required inner arithmetic data reach \(Z^{1-\alpha}\), including an integration over smaller scales. Taking \(a>1/(1+\theta)\), \(\alpha=1-a\), gives both heights at most \(2 Z^a\), with a available below \(2/3\) for each fixed \(\theta>1/2\).

The equivalence relies on a **one-sided** induction. Its key point is to recover future moments of the original discrepancy using a positive theta convolution that cancels both logarithmic-derivative denominators. No two-sided arithmetic hypothesis on earlier scales is necessary. A bound on the new exterior sum is still required. This is a reduction of the analytic target, not a proof of that bound.

## Definitions and input from the all-order comparison

Put \(J(x)=\sum_n(\Lambda_0-\Lambda_1)(n)W(nx)-V(x)\),
\(f(t)=J(e^{-t})\), where \(V(x)=x^{-1}\int_x^\infty W\). Thus \(f(t)=T(e^t)\) for \(t>c\), and \(f(t)=0\) for \(t\le0\). On \(\Re s>1\),
\[
 \mathcal F(s)=\int_\mathbb R f(t)e^{-st}\,dt
  =\widehat W(s)\left(-F'_0/F_0+F'_1/F_1-1/(s-1)\right).
\]
Every fixed derivative of f is \(O_j((1+t)e^t)\) for \(t\ge0\) by the finite prime-power sum. By the classical prime-number estimate proved in [FixedK](FixedK.md), \(f(t)\ll_A e^t(1+t)^{-A}\) for every A. In particular the transform and all derivatives at 1 are given by absolutely convergent moments, by continuity from the right.

Use [AllOrders, (5)](../gao/AllOrders.md) with \(N=16R,\ D=6\varphi(M)\) and
\[
 0<\sigma<1/2,\qquad \alpha(1-\sigma)<a(\theta-\sigma),
 \qquad 1/\sigma\notin\mathbb N .
\]
Such a choice exists by \(\alpha<a\theta\). Fix \(z>\max(23,(ND)^{1/\sigma})\) also exceeding every prime divisor of M. Write \(\mathcal P\) for the selected primes of (1),
\[
 G=\prod_{p\in\mathcal P}(1-NDp^{-s})^{-1},\qquad
 S_j=\prod_{p\in\mathcal P}(1+jDp^{-s})\quad(0\le j<2R).
\]
The specific input is that \(G S_j\) continues to \(\Re s\ge\sigma\) with polynomial growth on the strip to 2, poles only at \(s=1/n,\ 1\le n\le\lfloor1/\sigma\rfloor\), and contains positive powers of both \(F_i\) in its factorization. The same holds for G by taking \(j=0\). To check the representation argument, the local numerator divided by denominator has form \((1+j r(g)t)/(1-Nr(g)t)\) with r the regular trace. Taking the log derivative gives \( (N^m+(-1)^{m+1}j^m) r(g)^m\) at degree m. Möbius inversion with \(g\mapsto g^d\) gives precisely (4) in AllOrders. Virtual integrality follows inductively from multiplying by the earlier determinants and taking the next coefficient. The identity contribution to n times each multiplicity is at least \((63/64)\dim V (ND)^n/D\), whereas all other divisors cost at most \((9/8)\dim V\sum_{m\le n/2}(ND)^m\). For \(n\ge2\) the former dominates since \(N\ge16\). Thus the factors have nonnegative powers. After extraction through \(\lfloor1/\sigma\rfloor\) the residual Euler product is absolutely convergent as claimed there. This argument does not require independence of the two splitting labels.

Fix a smooth function \(\chi:\mathbb R\to[0,1]\) equal to 1 for \(y\le1\) and 0 for \(y\ge2\). At scale \(Z=e^t\) set \(U=(1-a)t,\ Y=e^U\). Define
\[
 f_Y^-(v)=(1-\chi(Ye^{-v}))f(v),\qquad
 \mathcal F_Y^-(s)=\int f_Y^-(v)e^{-sv}\,dv.
\]
This transform is entire with input \(0\le v\le U\). Choose a real polynomial \(P_Y(s)\) by matching the Taylor coefficients of
\[
 Y^{s-1}\big(\mathcal F(s)-\mathcal F_Y^-(s)\big)/\widehat W(s)
\]
at each of the above \(1/n\), through the largest possible pole order among \(G S_j\) there. Use the minimal-degree Hermite interpolant. All orders are fixed. The W transform is positive at the real nodes. Regularity of \(\mathcal F\) there follows from the pole subtraction and the real nonvanishing proved below. These are fixed analytic constants plus data through Y. No future arithmetic value has to be supplied.

Define the delayed row
\[
 J_Y(x)=\chi(Yx)J(x)-Y(P_Y(-v\partial_v) W)(Yx),\qquad
 K_Y(x)=\sum_m [G](m)J_Y(mx).
\]
In this expression the operator acts on W in its own argument v. Then \(K_Y(x)=0\) for \(x\ge2/Y\). Our restricted arithmetic reading is
\[
 \mathcal R(Z)=\sum_{d\ {\rm as\ in}\ (1)}
    (-ND)^{\omega(d)}w_R(\omega(d))K_Y(d/Z),                       \tag{2}
\]
with the bounded multiplier from [Identity](../gao/Identity.md). Its input height follows from \(mx\ge x=d/Z\) and the support of W. The precise theorem is
\[
 \int_t^{t+1} f(v)_+\,dv\ll e^{\theta t}\quad(t\to\infty)
 \quad\Longleftrightarrow\quad
 \int_t^{t+1}\mathcal R(e^v)_+\,dv\ll e^{\theta t}\quad(t\to\infty). \tag{3}
\]

## A positive convolution for both rows

This step is inspired by the positive kernels in [Products](../../hex-window/Lead23/Products.md) and [the earlier manuscript](../../liu-list-living/main.tex). Here the mass factor can be treated directly by its binary theta series.

Set \(b=2\pi/\sqrt{23}\), \(S_i(x)=\sum_{n\ge1}a_i(n)e^{-bnx}\), \(E=-x\partial_x\), \(Q_0=E(E-1)S_0,\ Q_1=S_1\). The identity \(S_i(x)+d_i=x^{-1}(S_i(1/x)+d_i)\) with \(d_0=3/2,\ d_1=0\) follows from the determinant-one forms and the quarter-turn conjugacy to their inverses. Since reflection sends E to \(1-E\), \(Q_i(x)=x^{-1}Q_i(1/x)\). In particular \(Q_i(e^{-v})\) have double-exponential decay in both directions. For \(x\ge1\), \(y=bx>1.30\). The signed theta is positive by \(e^{-y}<0.28,\ |a_1(n)|\le n,\ a_1(1)=1\), since \(2-(1-e^{-y})^{-2}>0\). For the mass theta the summands are \(a_0(n)ny(ny-2)e^{-ny}\), nonnegative for \(y\ge2\) and positive for \(n\ge2\). For \(1.30\le y\le2\), divide the first three terms by \(ye^{-y}\) to get
\[
 y-2+4(2y-2)e^{-y}+6(3y-2)e^{-2y}>0.
\]
Indeed the middle summand increases on this range, the last decreases, and the lower bound \(-0.7+2.4e^{-1.3}+24e^{-4}\) is positive. All remaining terms are positive. This proves strict positivity on the entire axis by reflection.

Let k be the additive convolution of \(Q_0(e^{-v})\) and \(Q_1(e^{-v})\). It is strictly positive and continuous, bounded by \(C\exp(-c_1 e^{|v|/2})\) by splitting where one variable has absolute value at least \(|v|/2\). Its bilateral transform is
\[
 \widehat k(s)=s(s-1)b^{-2s}\Gamma(s)^2 F_0(s)F_1(s).
\]
The integral gives this first for \(\Re s>1\), and then by continuation. It also proves real nonvanishing of \(F_0,F_1\) on \((0,1)\) from the two separate factors. The product \(\widehat k\mathcal F\) is holomorphic on \(\Re s>0\). Indeed the factor \(F_0F_1\) cancels both logarithmic denominators and the pole at 1 was subtracted. By Mellin inversion at 2 and a shift to any fixed \(0<\eta<\theta\), with the gamma decay and polynomial bounds of [Principal](Principal.md), we obtain
\[
 |(k*f)(v)|\ll_\eta e^{\eta v}.                                  \tag{4}
\]

## Local estimates using earlier positive parts

Suppose for some large integer n and \(C\ge1\) that
\(\int_m^{m+1} f_+\le C e^{\theta m}\) for integers \(0\le m<n\). We need estimates for every \(n\le t\le n+1\). Then \(U=(1-a)t\) lies a fixed fractional distance below n. For \(0\le v\le (1-a/2)n\),
\[
 \int_v^{v+1}|f(w)|\,dw\ll C e^{\theta v}.                         \tag{5}
\]
In fact \(k*|f|=2 k*f_+-k*f\). In the positive convolution use the assumed bound through n and the crude \(O((1+w)e^w)\) beyond n. The part beyond n is negligible by double-exponential decay. Then use (4) and the positive minimum of k on \([-1,0]\).

At a node \(s_0=1/j\le1/2\), the derivatives of \(\mathcal F_Y^-\) of any of the fixed orders cost \(O(C (1+U)^{C_3} Y^{\theta-s_0})\) by (5), since \(s_0<\theta\). Here and below polynomial powers of \(1+U\) are fixed independently of the induction constant C. At \(s_0=1\) it is the **difference** \(\mathcal F-\mathcal F_Y^-\) that must be estimated. A naive bound on the initial portion would be insufficient.

For any of the required integers \(j\ge0\) put
\[
 M_j(U)=\int_U^\infty (w-U)^j e^{-w} f(w)\,dw.
\]
These converge absolutely by the prime-number estimate. Integrate (4) over \(v\ge U\) against \(e^{-v}(v-U)^j\). This gives \(O_j(e^{-(1-\eta)U})\). In the double integral with \(v=w+h\), replace the condition \(w+h\ge U\) by \(w\ge U\). The absolute cost is at most
\[
 \int_0^\infty |f(w)|e^{-w}
 \int_{|h|\ge |w-U|} k(h)e^{-h}(2|h|)^j\,dh\,dw
 \ll_j C e^{-(1-\theta)U}.
\]
Indeed the inner integral decays faster than every exponential in \(|w-U|\). Use (5) up to \((1-a/2)n\), then the crude bound beyond that point. The extended double integral is
\[
 \sum_{l=0}^j {j\choose l} M_l(U)\int_\mathbb R h^{j-l} k(h)e^{-h}\,dh .
\]
Its diagonal coefficient is the strictly positive \(\widehat k(1)\). Induction in j yields \(M_j(U)\ll_j C Y^{\theta-1}\). Replacing the sharp cutoff by \(\chi(Ye^{-w})\) costs the same by (5) over \([U-\log2,U]\). Consequently at all required real nodes the scaled interpolation data and the coefficients of \(P_Y\) are
\[
 \ll C Y^{\theta-1}(1+U)^{C_1}
\]
for some fixed \(C_1\). This is where the positive convolution allows a one-sided induction despite the apparently unknown future moments.

## Contour estimate and recursive conclusion

On the line \(\Re s=\sigma\), (5) gives \(|\mathcal F_Y^-(s)|\ll C Y^{\theta-\sigma}\). Integration by parts any fixed B times instead gives \(\ll_B (1+|\Im s|)^{-B}Y^{1-\sigma}(1+U)^{C_2}\) by the crude derivative estimates and the fixed cutoff. Taking the geometric mean with sufficiently small positive weight on the second bound, then B sufficiently large, gives for every fixed \(A,\epsilon>0\)
\[
 |\mathcal F_Y^-(s)|\ll_{A,\epsilon}
 C\,Y^{\theta-\sigma+\epsilon}(1+|\Im s|)^{-A}.
\]
The polynomial correction \(Y^{1-s}P_Y(s)\widehat W(s)\) satisfies the same bound. The full \(\mathcal F\) is used **only** after multiplication by \(G S_j\), which cancels its logarithmic denominators and has polynomial growth after the possible real poles are removed. Shift the product
\[
 G S_j\left(\mathcal F-\mathcal F_Y^-
             -Y^{1-s}P_Y(s)\widehat W(s)\right)
\]
from 2 to \(\sigma\). The matched Taylor coefficients cancel every possible real pole. The rapid decay on the horizontal segments for each fixed Y follows by integration by parts and the fixed strip estimates. This proves
\[
 \left|\sum_d [S_j](d)K_Y(d/Z)\right|
 \ll_\epsilon C Z^\sigma Y^{\theta-\sigma+\epsilon}.
\]
The case \(j=0\) at general argument also gives
\(|K_Y(x)|\ll_\epsilon C x^{-\sigma}Y^{\theta-\sigma+\epsilon}\).
As in Identity, \(\sum_d[G^{-1}](d)K_Y(d/Z)=f(t)\) by the convolution unit for large t, since \(Y/Z=e^{-at}\) is small and the derivatives of W vanish there. Combining the fixed interpolation nodes, the bounded multiplier kills every count below R. Dropping \(d<Z^\alpha\) costs an extra factor \(O_\nu(Z^{\alpha(1+\nu-\sigma)})\) by absolute coefficient summability at \(1+\nu\). We have therefore proved, using only earlier positive-part bounds,
\[
 |f(t)-\mathcal R(e^t)|
 \ll C \exp\!\left(\big[\sigma+(1-a)(\theta-\sigma+\epsilon)
             +\alpha(1+\nu-\sigma)\big]t\right)
 \ll C e^{(\theta-\xi)t}                                         \tag{6}
\]
for sufficiently small fixed \(\epsilon,\nu,\xi>0\) by our choice of \(\sigma\).

The forward implication in (3) follows at once from (6). For the reverse implication, bound the positive-part integral of the restricted reading on the integer interval by \(C_0 e^{\theta n}\). Choose the starting n large enough that the integrated error in (6) is at most \(C e^{\theta n}/2\), independently of C. Now take \(C\ge 2C_0+1\) large enough to cover all earlier finite intervals. The inequality \(f_+\le\mathcal R_++|f-\mathcal R|\) closes the induction. Every unit interval is covered by at most two adjacent integer intervals. This proves (3) and also supplies an absolute local integral bound for f by (5).

For any fixed admissible \(J,c\) in [Receiver](Receiver.md), choosing
\(\tfrac12<\theta<1-(J-1)/(2J+98+c^2J)\) makes the local bound sufficient for the dip. Indeed integrate \(e^{-t} f(t)_+\) over the required log range using the geometric sum from its lower endpoint. This gives \(O((m^2 b^{98+c^2J})^{\theta-1})=o(b/m)\). The equivalence in (3) uses **all** large log intervals for a single fixed bump. It does not assume that estimates merely on a sparse selection of intervals close the induction, and does not imply the uniform unsmoothed WindowBound at all parameters.
