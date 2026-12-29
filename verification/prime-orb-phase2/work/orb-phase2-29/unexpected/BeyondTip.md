# Marked capture outside a cusp above the tip

**Written theorem.** Use the actual ordered cap of [MarkedStrip](MarkedStrip.md). There are constants \(C,\epsilon>0\) such that for \(L=X+i(\rho+H)\) with
\[
H>0,\quad 0<|L-i\rho|<\epsilon,\qquad |X|\ge C H^{3/2},
\]
the marked pair converges to the nearby attracting fixed pair. By symmetry the corresponding statement holds below the lower tip. The order \(H^{3/2}\) matches the local stability calculation `FixedPair.md`. The constant here is existential. There is no claim that it equals the leading half-width constant for neutral stability or that a repelling pair cannot be reached by an exceptional exact landing.

This extends capture into regions where the fixed disk from the strip proof need not remain invariant. The proof uses a compensated change in modulus of the cross ratio of the two nearby fixed points. A real cubic coefficient is important. Without that cancellation a direct summation of absolute values in the approach to the fold would cost a logarithm.

## Center the two fixed points

Use conjugation and slot exchange to take \(X>0\). Keep \(p=s+id,\ a=(1+\bar p)/2,\ b=p-1/4\) and the coordinate \(u=a(p-z)\) from [StripRate](StripRate.md). Put
\[
\lambda^2=\frac{1+s}{\rho}(-H+iX),\qquad
 \pi/4<\arg\lambda<\pi/2 .
\]
The scalar return is analytic in \(u,\lambda^2\). Its expansion is
\[
f(u)=u+\lambda^2-u^2+\nu u^3+O(|u|^4+|\lambda|^2|u|+|\lambda|^4),
\qquad
\nu=\frac{2(1+3\bar p+\bar p^2)}{3(1+\bar p)^2}\in\mathbb R.
\]
Indeed \(T'''_{i\rho}(p)=1+3\bar p+\bar p^2\), and division by \(\bar p\) in numerator and denominator exhibits reality. Substituting \(u=\lambda v\) and applying the implicit function theorem shows the two local fixed points are \(m\pm h\) with \(m=O(\lambda^2)\) even in \(\lambda\), \(h=\lambda+O(\lambda^3)\) odd. The variable \(h\) is a local analytic parameter. In the centered coordinate \(x=u-m\) the return has exact form
\[
x'=x+(h^2-x^2)B(x,h^2),\qquad
 B=1-\nu x+O(|x|^2+|h|^2).
\]
To see divisibility analytically, divide the vanishing fixed-point difference first by \(x-h\), then by \(x+h\), using the other root for \(h\ne0\) and continuity at zero. The quotient is even in \(h\).

Write \(t=|h|,\ \alpha=\Re h,\ \beta=\Im h\). We prove capture for small \(t>0\) whenever
\[
 \beta\ge t/2,\qquad \alpha\ge A t^2
\tag{1}
\]
for a sufficiently large absolute constant \(A\). All constants below can be chosen before \(A\), apart from final smallness requirements on \(t\).

## A compensated estimate

Let \(W=(x-h)/(x+h)\), \(V=(x+h)/(2h)=1/(1-W)\). In a sufficiently small fixed neighborhood \(|x|<r\), the update satisfies
\[
\frac{W'}{W}=\frac{1-(x+h)B}{1-(x-h)B},\qquad
\frac{V'}V=1-(x-h)B .
\]
We use these identities when \(x\ne\pm h\). Landing at \(+h\) finishes the proof immediately. The factors are close to one, so take their small logarithms. Uniformly there,
\[
\begin{aligned}
\log(W'/W)&=-2h-2(1-\nu)hx+O(t|x|^2+t^3),\\
\arg(V'/V)&=-\Im x+\beta+O(|x|^2+t^2).
\end{aligned}
\]
The first logarithm is odd in \(h\), which gives the stated factor \(t\) in the remainder. As \(1-\nu\) is real, decreasing \(r\) if needed gives
\[
\boxed{\quad
 \log |W'/W|+2(1-\nu)\beta\arg(V'/V)
 \le -\alpha+C_0(t^2+t|x|^2).
 \quad}
\tag{2}
\]
The terms involving \(\beta\Im x\) cancel, and \(O(\alpha |x|)\) is absorbed. Also
\[
 -3t\le \arg(W'/W)\le -t/2
 \tag{3}
\]
by (1) and a further decrease of \(r\). Each argument here is the small argument of a single ratio.

## The marked trajectory reaches the contracting side

Follow either scalar subsequence \(z_{2j+e}\), \(e=0,1\). Only the initial approach uses the endpoint disk theorem. With \(Y_j=2ab/u_j-1\), the unperturbed half-plane return has positive real drift bounded below and bounded step size by the [endpoint calculation](MarkedStrip.md#convergence). The perturbation estimate (3) of [StripRate](StripRate.md#entering-a-neighborhood-on-the-right-time-scale) for an input in the closed right half-plane holds for complex perturbations in **all** directions. Its proof uses only the \(O(|\lambda|^2)\) perturbation of the disk formula on the closed disk before taking the Cayley transform. It does not require an invariant disk for the new lift. The two seeds \(0,L\) remain strictly inside that disk.

Consequently for some fixed small \(\gamma>0\), with \(J=\lfloor\gamma/t\rfloor\),
\[
 c_1(j+1)\le\Re Y_j\le |Y_j|\le C_1(j+1)\qquad (0\le j\le J).
\]
This follows by the same induction as in StripRate, since the bound \(C|\lambda|^2(1+|Y_j|)^2\) can be kept below half the positive drift by choosing \(\gamma\) small. In particular
\[
 |u_j|\asymp1/(j+1),\qquad
 \Re(u_j/(ab))\ge c_2/(j+1).
\]
The second estimate follows by taking the real part of \(2/(1+Y_j)\). Shrink \(\gamma\) so that \(x_j+h=u_j-m+h\) and \(x_j-h\) also lie in the same open half-plane \(\Re(z/(ab))>0\) over this entire range. Since \(|x_j|\le C_2/(j+1)\), a fixed \(j_0\) suffices to enter the small neighborhood for (2) up to \(J\). The initial \(\log|W_{j_0}|\) is \(O(t)\), because \(u_{j_0}\) is bounded away from zero.

The arguments of \(V_j\) through this interval can be chosen inside one open interval of length \(\pi\). Thus the sum of the small arguments of their successive ratios telescopes to a bounded quantity. Sum (2), using \(\sum_{j=j_0}^{J}|x_j|^2=O(1)\) and \(Jt^2=O(t)\), to get
\[
\log |W_J|\le-\alpha (J-j_0)+C_3 t\le -\alpha\,\gamma/(2t)+C_3t.
\tag{4}
\]
This is where the **marked starting points** enter the proof.

## Controlling later near-returns

Let \(M=\lfloor1/t\rfloor\). Choose a large fixed \(B_0\ge1\). Suppose at the start of a block, index \(l\), we have \(\log|W_l|\le-2B_0t\). Consider a prefix of \(q\le M\) steps such that
\[
\log|W_j|\le-B_0t\quad (l\le j<l+q).
\]
For sufficiently small \(t\), each such input satisfies
\[
|1-W_j|\ge B_0t/2,\qquad
 |x_j|=\left|h\frac{1+W_j}{1-W_j}\right|\le4/B_0<r .
\]
Thus the formulas for the step apply, and \(x_{j+1}+h\ne0\) since \(V'/V\) is nonzero. All \(V_j\) in this input range have positive real part. The argument sum telescopes up to the last input, and the final step adds at most \(\pi\) whether or not its output is still on the contracting side.

There is a **uniform** bound
\[
\sum_{j=l}^{l+q-1}|x_j|^2\le C_4
\tag{5}
\]
independent of \(B_0,q,t\). Indeed (3) makes the lifted arguments of \(W_j\) monotone, with spacing at least \(t/2\) and total span at most \(3\). Write \(\theta_j\) for distance of its argument to \(2\pi\mathbb Z\). Since \(|W_j|\le1\),
\[
 |1-W_j|\ge \theta_j/\pi.
\]
For \(0\le\theta\le\pi/2\) minimize over the radius to get \(\sin\theta\), and for larger angles the distance is at least one. Each bin \(kt\le\theta_j<(k+1)t\) has bounded occupancy, since in each full turn it has at most two arcs of length at most \(t\). In bin zero use \(|x_j|\le4/B_0\), and for \(k\ge1\) use \(2\pi/k\). Summing squares proves (5).

Combining (2) with (5) gives, for every such prefix,
\[
 \log|W_{l+q}|\le\log|W_l|-\alpha q+C_5 t.
\tag{6}
\]
Here \(C_5\) is independent of \(B_0\) once \(4/B_0<r\). Now choose \(B_0>C_5\) also satisfying this last condition. No prefix can first cross the barrier \(-B_0t\), by (6). For a full block, take \(A>4C_5\) in (1). Since \(M\ge1/(2t)\), each full block reduces the logarithm by at least \(\alpha M/2\). Increase \(A\) so (4) starts the first block at or below \(-2B_0t\). Induction gives \(W_j\to0\), so \(x_j\to h\). The derivative there is \(1-2h+O(t^2)\) and has modulus below one for \(A\) sufficiently large. Both marked parities converge to the same root, proving convergence of the physical pair.

## Translation back to the parameter

Set \(q_0=(1+s)/\rho\), \(D_0=\sqrt{X^2+H^2}\). Then
\[
 |\lambda|^2=q_0D_0,\qquad
 \Re\lambda=X\sqrt{\frac{q_0}{2(D_0+H)}}.
\]
If \(X\ge H\), the real part is bounded below by a fixed positive multiple of \(|\lambda|\). If \(0<X<H\), the ratio \(\Re\lambda/|\lambda|^2\) is bounded below by a positive multiple of \(X/H^{3/2}\). Since \(h=\lambda+O(\lambda^3)\) and \(\Im\lambda\ge|\lambda|/\sqrt2\), a sufficiently large \(C\) and then sufficiently small \(\epsilon\) ensure (1) in both cases. This proves the announced exterior capture result.
