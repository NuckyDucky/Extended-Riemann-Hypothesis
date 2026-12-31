# Gamma profile by a finite size-bias equation

This gives a second derivation of the lead researcher's reciprocal gamma profile and refines the crossing in [Transition](Transition.md). It starts from the positive histogram in [Population](Population.md). No Hankel contour for a complex power of a field function is needed. The residual estimates remain insufficient for the power-saving target.

With \(P,\lambda,L,M,D_k,\kappa\) as in those notes, and \(\gamma\) Euler's constant, one has
\[
 \sum_{k\ge0}\left|(-1)^kD_k-
  \kappa M[x^k]\,\frac{\exp(\lambda(x-1))}{\Gamma(x-1)}\right|
 \ll M L^{-1/20}.                                                  \tag{1}
\]
The limiting shape has a first-order zero at \(x=1\). At central integers \(k=P+d\) with d bounded, its second-order expansion gives
\[
 \frac{(-1)^k D_k}{\kappa M\pi_P(k)}
 =\frac dP+\frac{\tfrac32\zeta(2)d-\zeta(2)+\zeta(3)}{P^2}
       +O(P^{-3})                                                   \tag{2}
\]
when \(\kappa\ne0\). Thus the transition is at
\[
  P+\frac{\zeta(2)-\zeta(3)}{P}+O(P^{-2}).
\]
The meaning is a sign test away from an \(O(P^{-2})\) interval, without assigning a root to a function initially defined at integers. The simpler asymptotic \(P=\lambda+\gamma+o(1)\) can here be sharpened to \(P=\lambda+\gamma+O(u)\), \(u=(\log z)/L\), directly from the proof in Transition. The last integral there has bounded variation, the small-prime shift costs \(O(u)\), and the higher-power error beyond z is \(O(1/z)\).

## A transform with no complex branch ambiguity

Fix \(|x|\le1\) complex. Define
\[
 H_x(t)=\sum_{n\ge0}\frac{(Px)^n}{n!}\Pr(V_n\le t),\quad t\ge0,
 \qquad E=e^{P|x|},\quad I_x(t)=\int_0^t H_x(v)\,dv .
\]
The random variables are from Population. In particular \(H_x(1)=\sum H_n x^n\). The function is bounded by E, and its total variation on the positive half-line, including its jump at zero, is at most E. For \(0<t\le1\), size bias on one coordinate gives
\[
 tH_x(t)-I_x(t)=x\int_{[0,t]} H_x(t-v)\,d\mu(v),
 \qquad \mu([0,t])=P\mathbb E[X_1\mathbf1_{X_1\le t}]=t+O(u).
\]
This is the exact equality before replacing the measure. Integration against the cumulative error by parts thus gives
\[
 t H_x(t)=(1+x)I_x(t)+O(u E).                                      \tag{3}
\]
This estimate includes all atoms and is uniform for the whole closed disk.

Since \(I_x'=H_x\) almost everywhere, integrate the differential equation for \(t^{-1-x}I_x(t)\) from t to 1. The power uses the positive real logarithm of t. As \(\Re(1+x)\ge0\), the propagation factor \((t/v)^{1+x}\) has modulus at most one for \(t\le v\le1\). Hence
\[
 I_x(t)=t^{1+x} I_x(1)+O(uE\log(1/t)),\qquad
 H_x(t)=t^x H_x(1)+O\left(uE\frac{1+|\log t|}{t}\right).
\]
The second statement uses (3) at both t and 1, with no division by \(1+x\). If \(\Re x\le-1/2\), taking \(t=L^{-1/4}\) yields \(H_x(1)=O(E L^{-1/8})\).

Suppose now \(\Re x\ge-1/2\). Put \(y=L^{1/16}\) and \(t_0=L^{-1/2}\). The exact Laplace identity is
\[
 y\int_0^\infty H_x(t)e^{-yt}dt
 =\exp\left(x\sum_{z<p\le Z}\frac{a_0(p)}p e^{-y\log p/L}\right).
\]
Subtracting P in the exponent's sum yields
\[
 \int_0^1\frac{e^{-yv}-1}{v}\,dv+O(yu)
 =-\log y-\gamma+O(yu+e^{-y}).
\]
Indeed the test function has variation \(O(y)\), so (3)'s measure estimate applies, and the gamma constant follows by the same integral as in Transition. The exponential differs from \(e^{(P-\gamma)x} y^{-x}\) by \(O(E y^2 u+E y e^{-y})\), uniformly in this half-disk.

On the left, replace \(H_x(t)\) by \(t^x H_x(1)\). The part below \(t_0\) costs at most \(3E y\sqrt{t_0}\), since \(\Re x\ge-1/2\). The part from \(t_0\) to 1 costs \(O(u E y\log^2 L)\). The part above 1 is \(O(E(1+y)e^{-y})\). The replaced transform equals \(H_x(1)y^{-x}\Gamma(1+x)\). Multiply by \(y^x/\Gamma(1+x)\), whose modulus is \(O(y)\). We conclude for the full disk, including the earlier negative half by the trivial size of the proposed main term there,
\[
 H_x(1)=\frac{e^{(P-\gamma)x}}{\Gamma(1+x)}
                    +O(E L^{-1/8}).                              \tag{4}
\]

## Coefficients and the crossing

By Population the signed histogram is approximated by \(\kappa C_* x(x-1)H_x(1)\) in the coefficient \(\ell^1\) norm. The recurrence of gamma gives \(x(x-1)/\Gamma(1+x)=1/\Gamma(x-1)\). Replacing \(P-\gamma\) by \(\lambda\) costs \(O(Eu)\) on \(|x|=1\) and \(C_* e^\lambda=M\). Thus Cauchy's estimate on that circle costs \(O(M L^{-1/8})\) for each coefficient in substituting (4) into the histogram. The first \(12P+O(1)\) such errors total \(O(M L^{-1/20})\). The remaining histogram tail is smaller by the argument of Population. For the gamma expression use the circle \(|x|=2\), on which the reciprocal gamma factor is bounded and the exponential is at most \(e^\lambda\). The resulting tail \(O(M e^\lambda 2^{-12P})\) is smaller as well. This proves (1).

For (2) use \(v=x-1\). On the unit circle the profile factor is
\[
 e^{Pv} v\,\frac{e^{-\gamma v}}{\Gamma(1+v)}
 = e^{Pv}\left(v-\tfrac12\zeta(2)v^3+\tfrac13\zeta(3)v^4+c_5v^5+O(|v|^6)\right).
\]
The discarded change \(\lambda-(P-\gamma)=O(u)\) is negligible. The displayed coefficients follow by taking the logarithm of the convergent Euler product for \(1/\Gamma(1+v)\) near zero. The remainder bound holds on the compact circle by analyticity. On \(x=e^{it}\), \(|e^{Pv}|=\exp(-P|v|^2/2)\), so integration of the remainder costs \(O(P^{-7/2})\) per coefficient. Dividing by \(\pi_P(k)\asymp P^{-1/2}\) in the central range gives \(O(P^{-3})\).

With \(\Delta f(k)=f(k-1)-f(k)\), the coefficient ratio of \(e^{Pv}v^m\) to \(\pi_P(k)\) is
\[
 \frac{\Delta^m\pi_P(k)}{\pi_P(k)}
 =P^{-m}m![w^m] e^{-Pw}(1+w)^k.
\]
For \(k=P+d\) the ratios at \(m=1,3,4,5\) respectively are
\[
 d/P,\quad (2-3d)/P^2+O(P^{-3}),\quad
 3/P^2+O(P^{-3}),\quad O(P^{-3}).
\]
These follow by expanding \(\exp(dw+k(\log(1+w)-w))\). This proves (2). Coupled with the signs outside the central range from Transition, it gives the finer location claimed above.
