# The first gap gives a lower bound for every fixed window width

Written argument using the hypotheses and theta identities of [Transfer](../../tools/Transfer.md). No claim of Lean verification.

Let \(G=-F_0'/F_0+F_1'/F_1\). Call a zero visible when the orders of the two functions differ. Assume there are no visible zeros with real part strictly above \(1/2\) in the open strip. Their identical gamma factors give \(G(s)=-G(1-s)\), so all visible zeros lie on the line. The real-axis check excludes a pole at \(1/2\), and the line-one argument in Transfer excludes nonreal poles there and on its reflection. The residues at 1 and 0 are **both +1**. In particular \(-G(1-s)\sim 1/s\) at 0.

For the two completions set \(H_i(s)=a^{-s}\Gamma(s) F_i(s)\), \(a=2\pi/\sqrt{23}\). Write \(H_0(s)=3/(2s(s-1))+I_0(s)\), \(H_1=I_1\), where the \(I_i\) are the integrals in Transfer. The constant \(C=\operatorname{FP}_{s=1}G(s)/6\) satisfies
\[
6C=1-\tfrac23 I_0(1)+I_1'(1)/I_1(1)>3/5 .
\]
Indeed the theta coefficients have \(|a_i(n)|\le n\) and the character theta sum is positive on \([1,\infty)\) by its first term, yielding \(I_1(1)>0\) and \(I_1'(1)>0\) since the differentiated kernel there is \((1-y^{-1})\log y\). Moreover
\[
 I_0(1)\le 2\int_1^\infty \frac{e^{-ay}}{(1-e^{-ay})^2}\,dy=\frac{2}{a(e^a-1)}<0.6,
\]
using \(a>1.3\), \(e^{1.3}>3.6\).

Set \(S(t)=\sum_{n\le e^t}(\Lambda_0-\Lambda_1)(n)/(6n)\). For \(t>0\), as distributions and hence a.e.,
\[
 S(t)=t/6+C-e^{-t}/6+e^{-t/2} Z(t),\qquad
 Z(t)=\sum_{\rho=1/2+i\gamma}\frac{\operatorname{res}_{\rho}G}{6(\rho-1)}e^{i\gamma t}.
\]
To justify this formula invert \(G(s)/(6(s-1))\) with weight \(e^{(s-1)t}\) against a smooth compactly supported test in \((0,\infty)\). Start at real part 2, and move to real part \(-N\) for fixed \(N\ge1\). In a bounded strip around \([0,1]\), the polynomial growth, Jensen and local logarithmic derivative argument of Transfer gives \(O(\log T)\) zeros with multiplicity per unit height and \(O(\log^2 T)\) bounds along a sequence of heights avoiding zeros by \(\gg 1/\log T\). For clarity the disk about \(2+iT\) through radius \(13/8\) covers only the right half of the critical strip locally. Use the reflection for the left half and finitely many overlapping vertical centers per unit interval. Absolute convergence and reflection handle more distant real parts. The transformed test decays rapidly on each fixed vertical strip. On the new vertical line \(G(-N+iv)=-G(1+N-iv)\) is bounded uniformly, and integration by parts twice on the test contributes a bound \(O(e^{-(N+1)d}|s-1|^{-2})\) if the support lies in \([d,\infty)\), \(d>0\). Thus this line tends to zero. The pole at zero contributes \(-e^{-t}/6\) from \(1/(s-1)\).

The series for \(Z\) converges in the norm \(\sup_u\|\cdot\|_{L^2[u,u+1]}\). In the frequency bin \([k,k+1)\), the sum of coefficient moduli is \(b_k\ll\log(2+|k|)/(1+|k|)\). Integrate the squared sum on \([u,u+1]\) against a translated smooth majorant of its indicator. Two integrations by parts give a bound by a constant times \(\sum_{k,l} b_k b_l/(1+(k-l)^2)\ll\sum b_k^2\), also on tails. This is a real Stepanov almost periodic function by conjugation and uniform local convergence.

On the first gap \(0<t<\log2\), one has \(S(t)=0\). Thus for \(A=Z+1/6\),
\[
 6A(t)=1+e^{-t/2}-e^{t/2}(t+6C).
\]
Its limit from below at \(\log2\) is strictly negative, since \(\log2+3/5>1/\sqrt2+1/2\). Consequently \(A\) is bounded above by a strictly negative constant on some interval of positive length.

For the prime-only window of [PhaseSigned29](../../../phase-signed29/PhaseSigned29.lean), set \(f_c(t)=\sum_{t-c\le\log p\le t}\mathrm{wt}(p)-c/6\). The full weighted prime-power window is \(S(t)-S(t-c)-c/6\) a.e. Removing turn squares costs
\[
 \sum_{e^{(t-c)/2}\le p\le e^{t/2},\,p\text{ turn}} \frac{\log p}{2p^2}
 =\frac{e^{c/2}-1}{6}e^{-t/2}+o_c(e^{-t/2})
\]
by partial summation of \(P(x)\sim x/3\), which follows from Transfer at any fixed \(\sigma\in(1/2,1)\) under our assumption. All powers at least three cost \(O_c((1+t)^2e^{-2t/3})\), the denominator change costs \(O_c((1+t)e^{-t})\), and small primes disappear. Hence
\[
 e^{t/2}f_c(t)=H_c(t)+o_c(1),\qquad H_c(t)=A(t)-e^{c/2}A(t-c)
\]
a.e., with error tending to zero in uniform local \(L^2\) on the tail.

For **any fixed \(c>0\)** the function \(H_c\) must be positive on a set of positive measure. Otherwise \(A(t+nc)\le e^{nc/2}A(t)\) for every integer \(n\ge1\) a.e. Integrating the square on translates of the negative interval contradicts uniform local boundedness. This argument uses the entire boundary series. It requires no nonresonance of the frequencies.

Here is a direct way to turn that positive set into a uniform lower bound. Fix an interval \(I\) of length at most one with \(\int_I (H_c)_+=a_*>0\). A finite trigonometric polynomial approximating \(H_c\) to within \(a_*/8\) in the uniform local \(L^2\) norm has relatively dense \(a_*/4\)-almost periods in sup norm by compactness of its frequency torus. Indeed cover the orbit closure by finitely many translated neighborhoods centered at orbit points. Each time differs from one of these finitely many center times by a return time. The translated integrals of \((H_c)_+\) on those returns remain at least \(a_*/2\), by the Lipschitz property of positive part. Therefore every interval of some fixed length \(D\) has positive-part mass at least \(a_*/2\). This is also the positive uniform mean criterion here.

Set \(L=2J+98\), \(u=L\log b\). Integrating the identity for \(f_c\) gives
\[
 b^{L/2}\operatorname{excess}(b^{2J+100},b,c)=\Phi_c(u)+o(1),\qquad
 \Phi_c(u)=\int_0^\infty e^{-y/2}(H_c)_+(u+y)\,dy .
\]
Indeed the upper endpoint in \(y\) is \(4\log b\) and the remaining tail is uniformly small by the unit-interval norm bound. This function is continuous Bohr almost periodic by uniform approximation with the same convolutions of positive parts of finite trigonometric polynomials. It is bounded below by \(e^{-D/2}a_*/2\) and bounded above by a geometric sum. Thus **under the visible-zero hypothesis the exact positive window is of order \(b^{-J-49}\) for all sufficiently large \(b\), for every fixed \(c>0\)**.

Conversely, even a finite limsup of the left side at one fixed \(c>0\) forces the visible-zero hypothesis by the Landau argument in [Review](Review.md). Hence in the absence of that hypothesis the same limsup is infinite. This dichotomy gives a positive limsup unconditionally for each width, without using the numerical zero bracket. It supplies no unconditional upper bound of that size.
