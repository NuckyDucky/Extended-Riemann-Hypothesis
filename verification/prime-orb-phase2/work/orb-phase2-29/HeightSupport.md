# The height versus support tradeoff in the random model

Take the independent balanced ternary law throughout. The conclusions are probability limits for \(r\to\infty,\ r\le n=2^w\). They do not make a worst-case assertion. Let \(M_H\) be the minimum number of nonzero entries of a successful integer mark of absolute height at most \(H\). Allow \(H=\infty\), which also gives the minimum support for real witnesses by rational row reduction, including the single nonvanishing constraint. Write \(M_+\) for the minimum support for zero-one marks.

The [sharp first-order result](SharpAtoms.md) has a second-order correction which distinguishes these choices. Write
\[
 D=4w-\log_2 r,\qquad \gamma=(w+\tfrac12\log_2 r)/D,\qquad \sigma=4/9 .
\]
Let \(A\) be the set of allowed **nonzero** coefficients, either \(\{1\}\), \(\{\pm1,\ldots,\pm H\}\) for fixed \(H\ge1\), or all nonzero integers. Define the following number in bits for \(t>1\),
\[
 \Phi_A(t)=\sup_{y>0}\left(
 \log_2\sum_{j\in A}e^{-y j^2}
       +\tfrac t2\log_2(2e y/t)\right).
\]
Then put
\[
 x_A=\gamma r+
 \frac{2w+r\left[
  \log_2(\sigma\sqrt{2\pi\gamma})
   -\gamma(\log_2(e/\gamma)+\Phi_A(1/\gamma))
 \right]}{D}.
 \tag{1}
\]
For every fixed \(\epsilon>0\), with probability tending to one the respective minimum \(M_A\) lies between
\[
 \boxed{\displaystyle \left\lceil x_A-\epsilon r/w\right\rceil
 \ \le M_A\le\
 \left\lceil x_A+\epsilon r/w\right\rceil.}
 \tag{2}
\]
The ceiling matters when \(r\) is small compared with \(w\). The upper construction always has a unique hit of the target with coefficient \(+1\).

Consequently \(\Phi_{\{1\}}=0\), \(\Phi_{\{\pm1\}}=1\), and the correction strictly improves at each larger fixed signed alphabet. This follows by evaluating the enlarged sum at a maximizing \(y\) for the smaller alphabet. The maxima stay in compact subintervals of \((0,\infty)\) for \(t\) near \([2,4]\), as shown below. For instance, at \(r=n\) allowing signs saves \((1/6+o(1))n/w\) cells over positive indicators. Even for unrestricted real marks, using height two already captures a strictly positive further multiple of \(n/w\), while all these minima have first term \(n/2\).

For \(r=n\) the asymptotic expansion is \(n/2+c_A n/w+o(n/w)\). The following numerical values come from [SupportCost.py](SupportCost.py) and its [output](SupportCost.json). The program bounds the subdivision and truncation errors and uses high-precision decimal arithmetic. The displayed decimals are illustrations.

| Allowed entries | \(\Phi_A(2)\) in bits | \(c_A\) |
|---|---:|---:|
| Zero and one | 0 | −0.52184149 |
| Absolute height 1 | 1 | −0.68850815 |
| Absolute height 2 | 1.09188919 | −0.70382302 |
| Absolute height 3 | 1.09420132 | −0.70420837 |
| Absolute height 4 | 1.09421133 | −0.70421004 |
| Unrestricted real | 1.09421134 | −0.70421004 |

The height-two gain as a fraction of the available additional improvement over ternary is about 97.5 percent. The analogous figure for height three is about 99.99 percent. The term \(2w/D\) in (1) comes from requiring at least one hit on the target. It is absorbed by the last error here.

## From high atom to a primitive norm

Denote \(B=1+\frac12\log_n r\). For the lower bound take \(s\) of order \(r\) near or below the leading threshold. The [inverse estimate and its refinement](SharpAtoms.md) exclude all successful marks on at most \((\gamma+c_b)r\) cells having maximal single-column zero probability \(P(f)\le n^{-B-b}\), with probability tending to one. Fix \(b=1/10\). For the others divide by the greatest common divisor of the entries to make \(f\) primitive, without changing the condition of success or leaving the alphabet.

For such a primitive vector, uniformly,
\[
 P(f)\le\frac{1+o(1)}{\sigma\sqrt{2\pi}\,n\|f\|_2}.
 \tag{3}
\]
To prove it put \(\Delta=C\sqrt{\log n}/n\) for a sufficiently large constant and
\[
 T=\{u\in\mathbb R/\mathbb Z:\ \sum_i\|u f_i\|_{\mathbb R/\mathbb Z}^2\le\Delta^2\}.
\]
The Fourier estimate in [Atoms](Atoms.md) bounds the integral outside \(T\) by \(n^{-10}\). In particular \(|T|\ge\frac12 n^{-B-b}\).

For nonzero entries \(f_i,f_j\), reduce their ratio to \(h/k\). Then
\[
 |T|\le 4\Delta^2+\frac{4\Delta}{\max(|h|,|k|)}.
\]
Cancel the common divisor by uniformity on the circle. Given the fractional part of the larger multiple, the smaller is uniform on a translated grid of the larger size by coprimality. This gives the estimate. Since \(B+b\le1.6\), all these numerators and denominators are at most \(n^{0.6+o(1)}\). For \(u\in T\) let \(z_i\) be nearest integers to \(u f_i\) using one lift of \(u\). Now \(k z_i-h z_j\) has absolute value at most \((|h|+|k|)\Delta<1\), so it is zero. All \(z_i\) are proportional to \(f_i\), with a common **integer** multiplier by primitivity. Thus \(T\) is precisely the single arc \(\|u\|\le\Delta/\|f\|_2\).

At its center scale the variable to \(v=2\pi\sigma n\|f\|_2u\). The uniform Gaussian projection in [Normal](Normal.md) gives the standard Gaussian characteristic function plus \(o(1)\) on each fixed compact interval, and the global estimate bounds the absolute tails inside this arc by \(e^{-c v^2}+O(e^{-c'a})\), where \(a\) is the smaller virtual dimension. The scaled arc has length \(O(\sqrt{\log n})\). Fourier inversion proves (3), absorbing \(n^{-10}\) since \(P(f)\ge n^{-B-b}\).

## The weighted sum of coefficient choices

For support \(s\sim\gamma r\), set \(t=r/s\). Uniformly for \(t\) in a compact neighborhood of \([2,4]\) contained in \((1,\infty)\),
\[
 \frac1s\log_2\sum_{f\in A^s}
       \left(\frac{\|f\|_2^2}{s}\right)^{-r/2}
   =\Phi_A(t)+o(1).
 \tag{4}
\]

Indeed, with \(Z_A(y)=\sum_{j\in A}e^{-y j^2}\), the sum inside the logarithm equals
\[
 \frac{\int_0^\infty (y^{t/2}Z_A(y))^s\,dy/y}
      {\int_0^\infty (y^{t/2}e^{-y})^s\,dy/y},
\]
by positivity and rescaling. We have \(Z_A(y)\le C y^{-1/2}\) near zero and \(Z_A(y)\le C e^{-y}\) for \(y\ge1\). Thus the maxima are confined to a common compact interval, and the integrals of the bases to the first power are uniformly bounded. Each integral has \(s\)-th root tending uniformly to the maximum of its base. For the upper estimate factor out the maximum to power \(s-1\), and for the lower use uniform continuity near a maximizer. The denominator maximum is \((t/(2e))^{t/2}\). This proves (4) and also continuity and local Lipschitz continuity of \(\Phi_A\) by taking suprema on compact intervals with a common derivative bound in \(t\).

The expression has a useful finite version. For every \(\xi>0\) there is a fixed finite subset \(A_0\subset A\) containing \(+1\) such that, for each \(t\) in the stated interval, some distribution \(\pi\) on \(A_0\) satisfies
\[
 H_2(\pi)-\tfrac t2\log_2\mathbb E_\pi j^2
 \ge\Phi_A(t)-\xi.
 \tag{5}
\]
Here \(H_2\) is entropy in bits. Truncate the series uniformly on the compact interval of maxima, and take \(\pi_j=e^{-y j^2}/Z_{A_0}(y)\) at a maximizing \(y\) for the finite set. Differentiating gives \(y\mathbb E_\pi j^2=t/2\), which yields (5). In particular the mass on \(+1\) is bounded below by a positive constant. Rounding the counts to sum to \(s\) changes (5) by \(o(1)\).

## The threshold in the first moment

Consider the function
\[
 G(s)=s(4w-\log_2 s+\log_2 e+\Phi_A(r/s))-2w
      -r\log_2(\sigma\sqrt{2\pi s}\, n).
\]
For \(s\sim\gamma r\), \(\log_2\binom{n^4}{s}=s(4w-\log_2s+\log_2e)+O(\log(s+1)+s^2/n^4)\) by integral comparison for the logarithmic factorial. At most a fraction \(s/n^2\) of these supports hit the target at all. Equations (3) and (4) give the expected number of successes in the retained high-atom directions at most \(2^{G(s)+o(r)}\). We have counted primitive directions with possible repetitions and extended their upper sum to all coefficient vectors after using (3).

Near \(\gamma r\),
\[
 G(s)=D(s-x_A)+O(|s-\gamma r|).
\]
This follows by writing \(s=\gamma r+(s-\gamma r)\) inside the logarithms and using the Lipschitz estimate for \(\Phi_A\). For \(s\le x_A-\epsilon r/w\) near \(\gamma r\), we obtain a bound exponentially small in \(r\). Indeed the error is \(O(|s-x_A|+r/w+1)\) and \(D\ge3w\). Further below, (2) of [SharpAtoms](SharpAtoms.md) suffices. More explicitly, choose a fixed small neighborhood of \(s/r=\gamma\) where \(r/s\) stays in the compact interval used above, apply the same estimates uniformly there and use the first-order lower bound below it. Summing over at most \(r\) support sizes proves the lower estimate of (2).

## Attaining the upper bound

Set \(s=\lceil x_A+\epsilon r/w\rceil\). Then \(G(s)\ge 2\epsilon r\) for large \(n\). Choose the finite alphabet and rounded proportions in (5) with \(\xi<\epsilon/2\), write \(K=\max_{j\in A_0}|j|\), and put \(Q=\sum f_i^2\), constant on this type.

Use every support of size \(s\) hitting the signal exactly once, with maximum multiplicity of any letter at a single site at most \(1+\lceil\log(s+1)\rceil\). On each such support use every arrangement of the type with signal coefficient \(+1\). The proportion of supports with exactly one signal is \((1+o(1))s/n^2\), by a first and second moment count. Given the signal, the multiplicity condition removes a fraction \(o(1)\). Indeed putting \(l=\lceil\log(s+1)\rceil\), after one cell is specified, any given \(l\) further cells have probability at most \((2/n)^l\) of sharing a specified site's letter. This remains valid when the first is a nonsignal and some specified further cell is the random signal, since the signal has uniform one-site marginals. A union bound costs at most \(4s\binom{s}{l}(2/n)^l=o(1)\). The number of arrangements has logarithm \(sH_2(\pi)+o(s)\) by the multinomial formula, as a positive fraction of arrangements place \(+1\) on the signal. Thus the family size \(F\) satisfies
\[
 F(\sigma n\sqrt{2\pi Q})^{-r}\ge 2^{\epsilon r}.
 \tag{6}
\]

Here are the details needed to extend the [matching second moment](Normal.md). In each sum normalize by \(\sigma n\sqrt Q\). For a pair with overlap \(h\le c_*s\), take \(c_*>0\) so small that each has a positive fraction of private unit coefficients and \(|\rho|=|\langle f,g\rangle|/Q\le K^2h/s\le1/2\). The graph of distinct cells has degree \(O(\log s)\), so the radius-four Taylor argument in (3) of that note acquires only a fixed power of \(\log s\) in the error. Each scaled coefficient is still \(O_K(1/\sqrt s)\). The private unit entries give the same global Gaussian tail. Hence each single probability is
\(p_*(1+o(1/s))\), \(p_*=(\sigma n\sqrt{2\pi Q})^{-1}\),
and the joint probability is \(p_*^2(1+o(1/s))/\sqrt{1-\rho^2}\), uniformly.

The overlap bound (7) of that note holds with a constant factor change. Choose the signal cell uniformly, then the rest uniformly without replacement among nonsignal cells. Specifying \(j\) of the latter costs at most \((2s/n^4)^j\), and conditioning on the multiplicity cap costs at most two. Thus small positive overlaps contribute \(o(1)\) to the normalized second moment since the \(r\)-fold ratio is at most \(C'e^{C'h}\).

For \(c_*s<h\le s/2\), some fixed nonzero coefficient occurs on at least \(c_Ks\) private cells of each sum. Using these two groups in the Fourier bound gives joint probability at most \(C_K/(n^2 s)\). This costs \(C_K^r\), absorbed by the overlap probability \(n^{-\Omega(s)}\).

For \(h>s/2\), two distinct marks are linearly independent because their signal is normalized and they have equal support size with exactly one hit each. Among all the coefficient pairs, a fixed nonzero pair occurs at least \(c_Ks\) times. Take one further cell with an independent coefficient pair. The two frequencies are related to the original torus variables by an integral matrix with nonzero determinant, which preserves uniform probability. The resulting bound is \(C_K/(n^2\sqrt{s})\). Its cost \((C_K\sqrt s)^r\) is absorbed as before by
\(n^2(C s/n^4)^{s/2}\), since \(s/r=\gamma+o(1)\) and
\[
 \tfrac12\log_n s-\tfrac{s}{2r}(4-\log_n s)
 =-\tfrac12+\tfrac14\log_n r+o(1)\le-\tfrac14+o(1).
\]
Identical marks contribute \(o(1)\) by (6). The second moment divided by the square of the mean therefore tends to one. This proves the upper estimate and completes the argument.
