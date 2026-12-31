# The coupled test using only two finite form tables

**Written theorem.** Let \(W\) be as in [Finite](Finite.md), with a fixed compact Gevrey-q density for \(q>1\), or its specified varying compact family at \(q=1\). Let \(A>0\) be fixed and take \(B=\lceil\log_2 Z\rceil,\ H=\lceil C B^{2q}\rceil\) for a sufficiently large fixed C. For \(i=0,1\) define
\[
 a_i^\flat(n)=a_i(n)-4a_i(n/2)+4a_i(n/4),\qquad
 b_i(n)=a_i^\flat(n)\chi(n/H),
\]
interpreting nonintegral arguments as zero. These are **ordinary finite form counts**, with \(b_i(n)=0\) for \(n\ge2H\). Let
\[
 B_i(s)=\sum_{n<2H} b_i(n)n^{-s},\qquad
 \ell_i=b_i^{*-1}*(b_i\log).
\]
The coefficient \(\ell_i(n)\) is the coefficient of \(-B'_i/B_i\) on the absolute line. It can be computed without first making an inverse table by the triangular formula
\[
 \ell_i(n)=b_i(n)\log n-
       \sum_{\substack{d\mid n\\2\le d<2H}} b_i(d)\ell_i(n/d).
\]
Then
\[
 \boxed{\quad T_0(Z)-T_1(Z)
   =\sum_{\substack{n\le Z\\p\mid n\Rightarrow p<2H}}
       (\ell_0(n)-\ell_1(n))W(n/Z)-Z + O_A(Z^{-A}).\quad}           \tag{1}
\]
The only variable arithmetic inputs of the transformed expression are the two short form tables. In particular neither a prime representation oracle at large norms nor a table of the original inverses is required. The support consists entirely of smooth integers. For large Z, every contributing n has at least \((\log Z-c)/\log(2H)\) prime factors counted with multiplicity. It remains to estimate the coupled sum after the main term is removed.

The moving cutoff and the smooth window matter. (1) does not identify individual prime coefficients with smooth integer coefficients. It also gives no zero-free region from a finite polynomial. For fixed W the same H is usable throughout any comparable large shell by choosing B from the largest scale. Thus the upper bound at the scale of [Long (5)](../../ellipse30/Long.md) transfers with the allowed error for the same fixed test.

## A common dyadic correction

Suppress the index i. Write \(D(s)=(1-2^{1-s})^2\) and \(F^\flat=DF\). This is the series of \(a^\flat\), and is entire even on the mass row. Its logarithmic derivative coefficients \(\lambda^\flat=(a^\flat)^{*-1}*(a^\flat\log)\) satisfy
\[
 \lambda^\flat(n)=\Lambda(n)
   -\mathbf1_{n=2^j,\ j\ge1}\,2^{j+1}\log 2 .
\]
This follows by differentiating D on the absolute line. The same subtraction occurs in both rows, so their difference is unchanged at every n. Although the dyadic coefficients can be large, each multiplicative window of fixed ratio contains only a bounded number of dyadic powers.

Let
\[
 J(y)=\sum_n\lambda^\flat(n)W(ny).
\]
For \(x\le H\) all terms in the convolution at \(n\le x\) see the full table \(b=a^\flat\), so
\[
 \sum_{n\le x}\big((b\log)(n)-(b*\lambda^\flat)(n)\big)W(n/x)=0.
\]
For \(H<x\le Z\) each of the two sums separately is tiny. More precisely for any prescribed \(A_1>0\) we can arrange
\[
 \left|\sum_n b(n)\log n\,W(n/x)\right|+
 \left|\sum_n (b*\lambda^\flat)(n)W(n/x)\right|
       \ll x Z^{-A_1}                                             \tag{2}
\]
by fixing C large enough. The two reasons are as follows.

* The first sum vanishes unless \(H<x<2e^c H\). Regard \(\chi((x/H)t) W(t)\) as a single compact test. The log derivatives through order \(2B+10\) satisfy the same bounds as in Finite, uniformly in \(x/H\), by the product rule. Its Mellin integral has multiplier \(-(F^\flat)'\), which is entire. On the line \(-B\) the bound from Finite gives \(x^{-B}\exp(2qB\log B+O(B))\), since D and its derivative cost only \(e^{O(B)}\). This proves the required precision.

* The second sum is the kernel \(K_v(1/x)\) from [Finite, (3)](Finite.md) at \(v=x/H\), with \(J\) in place of the original raw prime-power reading. To check this expand the three dilations \(1,2,4\) and collect \(a^\flat(n)\chi(n/H)\) before convolving with \(\lambda^\flat\). In its Mellin transform the full part is \(D F (-(F^\flat)'/F^\flat)\widehat W=-(F^\flat)'\widehat W\). The removed part is \(-F^\flat D_v(s)\), where \(D_v\) denotes the compact transform of \((1-\chi(ve^{-t}))J(e^{-t})\) as in Finite. Both are entire. The extra dyadic powers in J obey the same derivative bounds \(C^{j+1}(j!)^q(1+t)e^t\), or the indicated varying-family bound, by their finite number per multiplicative window. The identical shift gives a bound
\(O((1+\log Z)^2 v H^{-B}\exp(2qB\log B+O(B)))\).
This proves (2).

In both steps \(H\ge C B^{2q}\) and \(B\ge\log_2 Z\), so the two errors admit every prescribed inverse power by increasing the fixed C.

## Removing the residual convolution

The signed estimates in the preceding paragraph do not require estimates for reciprocals on a critical line. It suffices to use the norm at real part 4. There
\[
 \sum_{n\ge2}\frac{|b(n)|}{n^4}
 \le \zeta(4)^2(1+4/16+4/256)-1 < 1/2,
\]
since \(|a_i|\le\tau\) and \(b(1)=1\). The convolution geometric series gives \(\sum |b^{*-1}(d)|/d^4\le2\). As
\[
 \ell-\lambda^\flat=b^{*-1}*(b\log-b*\lambda^\flat),
\]
using (2) at \(x=Z/d\) costs at most \(O(Z^{1-A_1}\sum_{d\le Z}|b^{*-1}(d)|/d)=O(Z^{4-A_1})\). Choose \(A_1>A+4\). Finally \(\ell\) is supported on integers with all prime factors below \(2H\), by its finite triangular recursion. Subtract the two rows to obtain (1).

## A stationary evaluation without enumeration of the smooth support

Define \(J_b(x)=\sum_n b(n)\log n\,W(n/x)\). For all \(x>0\) set
\[
 U(x)=J_b(x)-\sum_{2\le d<2H}b(d)\,U(x/d),
 \qquad U(x)=0\ \ (x\le1).
\]
Then \(U(Z)=\sum_n\ell(n)W(n/Z)\) exactly by convolution. Thus (1) has an evaluator involving just the two short tables, logarithms of their indices and the specified window. This operator is stationary in the log variable. The degree-four norm bound shows that local absolute errors of size \(\delta\) on \(1\le x\le Z\) propagate by at most \(2\delta Z^4\) in unnormalized output, by the same geometric series. Computing with a fixed number of additional multiples of \(\log Z\) bits therefore suffices.

All nontrivial calls are indexed by \(x=Z/n\) with n supported on primes below \(2H\). The Rankin count and the bit estimates of Finite apply directly. In particular the explicit varying family with \(q=1\) has \(Z^{1/2+o(1)}\) theoretical bit complexity at integer Z. This statement uses the rational polynomial approximants as in Finite. The smooth mollification need only be charged on the true final reading by the already proved error bound. There is no claim about the practical magnitude of C.

A second evaluator can instead set the right-hand source to zero for \(x>H\), and to the direct second dyadic difference of the smoothed \(a_i(n)\log n\) sum at \(x\le H\). The initial part agrees exactly with \(J_b\). The omitted part costs \(O_A(Z^{-A})\) at the end by the first estimate of (2) and the same norm bound. Hence the recurrence above H is homogeneous. This underlines the remaining issue: short initial data determine the output to high accuracy, but its signed growth is still to be proved.

## Finite experiment

[Stationary.py](Stationary.py) evaluates both recursions using form counts only below \(2H\). Its independent comparator enumerates all prime powers and form counts through Z, explicitly charging the common dyadic subtraction in each individual row. For \(Z=2,097,152,\ H=65,536\), the [binary64 results](Stationary.json) are \(0.00020231346975\) for the full stationary normalized reading, \(0.00020165903433\) for the homogeneous version, and \(0.00020258356356\) for the direct value. The corresponding absolute discrepancies are \(2.70\cdot10^{-7}\) and \(9.25\cdot10^{-7}\). Errors at the small empirical heights are much larger. The prototype uses dense base evaluation and numerical midpoint normalization of a fixed Gevrey-2 bump. Neither the asymptotic constant nor the sparse complexity exponent is measured by these runs.
