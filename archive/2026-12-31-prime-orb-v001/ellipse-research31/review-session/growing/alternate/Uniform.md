# The second cosine root from every growing prefix

**At every integer height \(H\ge153\), the fit below recovers the second upper cosine root \(u_1\) with absolute error less than \(8.80\cdot10^{-23}\)** under arbitrary simultaneous complex perturbations of relative magnitude at most \(10^{-40}\) at every observed height. The fit always starts at 0. No positive-height observation, including the first, ever leaves it. The numerical certificate uses bounds on the exact Mellin correction and the [independent quadrature data](../../recheck/Direct.json). These are deterministic mathematical estimates with outward interval arithmetic. No new Lean build was run.

## The estimator

Let \(F(k)=\operatorname{entireCorrection}(1,1/4+ik)\) and \(Y_k=F(k)+e_k\) with \(|e_k|\le\varepsilon |F(k)|,\ \varepsilon=10^{-40}\). Fix \(r=10,\ \tau=0.2,\ \gamma=1.30\) and
\[
 D_k=e^{\tau k}+\varepsilon e^{\gamma(k+r)}.
\]
From \(Y_0,\ldots,Y_H\) fit the monic polynomial \(P_H(X)=X^r+\sum_{i<r}c_{H,i}X^i\) minimizing
\[
 \sum_{k=0}^{H-r}\frac{\left|Y_{k+r}+\sum_{i<r}c_{H,i}Y_{k+i}\right|^2}{D_k^2}.
\]
All row weights are strictly positive, independent of the horizon and the observations. Increasing \(H\) appends one row. The contributions of older rows are unchanged. The weighted cross products can be accumulated by adding one outer product at a time, although a stable implementation must respect severe conditioning. This is a forward recurrence on the whole prefix. The first term in \(D_k\) controls the scale at smaller \(k\). The second limits amplification after the leading mode outgrows the smaller modes.

Sort the roots of \(P_H\) by decreasing modulus and let \(z\) be the second. Return
\[
 \mathcal U(z)=\exp\!\left(\frac{\operatorname{Log}(ze^{2i\log(2\pi)})-2i\log(2\pi)}{-2i}\right).
\]
Only the readings, fixed scales and index enter the estimator. The proof of its performance uses the independent target brackets. The numerical parameters were chosen in a comparison of several orders and scales. They are sufficient settings, with no optimality claim.

At \(H=153\), a trial center obtained from the clean quadrature midpoints decodes to approximately
\[
 5.86956037734761439408823444987313+
 2.54488576688570932655602677406297\,i.
\]
The distance of the unrounded center from \(u_1\) is less than \(8.370\cdot10^{-23}\). The uncertainty from computing the clean least-squares solution at that height contributes below \(2.04\cdot10^{-62}\) in the certificate. All admissible changes to observations **and all newly appended rows at once** contribute at most \(4.269\cdot10^{-24}\) more. In the proof we use the tighter machine-enclosed quantities before rounding. The final result is an upper bound, with no assertion that an adversary can attain it.

## A finite-dimensional certificate for all future heights

For the first \(m=153-r+1=144\) rows put \(A_{ki}=F(k+i)/D_k,\ b_k=-F(k+r)/D_k\) and use the same definitions for rows \(k\ge m\) of the tail. Denote by \(A_+,b_+\) any initial segment of that tail, possibly empty. In this proof a vertical stack is denoted by a subscript \(a\). Norms are Euclidean on vectors and Frobenius on matrices unless an operator norm is explicitly specified.

[Prefix.py](Prefix.py) uses midpoint orthogonalization twice to choose a square column transformation \(T\), and three residual corrections to choose trial coefficients \(c\). They are stored internally as exact dyadic points. Only the checks below must be rigorous. Write \(Q=AT\), \(v=b-Ac\), \(P=(c,1)\) in ascending powers. Let
\[
 g=\|Q^*Q-I\|_F,\quad s=\sqrt{1-g},\quad d=\|Q^*v\|,\quad
 X\ge\|A_+T\|_F,\quad Y\ge\|b_+-A_+c\|.
\]
The interval calculation proves \(g<2.26\cdot10^{-44}\), so \(T\) is invertible and the least singular value of \(Q\) is at least \(s\). Adding exact rows preserves this lower bound. For the noisy system let
\[
 \eta\ge\|\delta A_aT\|_F,\qquad
 \beta\ge\|\delta b_a-\delta A_a c\|,\qquad
 \nu=\sqrt{\|v\|^2+Y^2}.
\]
On the first \(m\) rows direct bounds for \(\eta^2,\beta^2\) are
\[
 \varepsilon^2\sum_{k,j}\left(\sum_{i<r}|A_{ki}||T_{ij}|\right)^2,\quad
 \varepsilon^2\sum_k\left(|b_k|+\sum_{i<r}|A_{ki}||c_i|\right)^2 .
\]
These permit the same datum to enter several rows. They do not assume any independence, cancellation, random phases or a probability law. Stack the tail bounds by adding squares.

If \(\eta<s\), every fitted polynomial has coefficient vector \(c+Ty\) where
\[
 \boxed{\displaystyle
 \|y\|\le B=\frac{d+XY+\eta\nu}{(s-\eta)^2}+\frac{\beta}{s-\eta}.}
\]
Indeed the changed design \(W=(A_a+\delta A_a)T\) has least singular value at least \(s-\eta\). The normal equations give \(y=(W^*W)^{-1}W^*(v_a+\delta b_a-\delta A_ac)\). For \(v_a\) use \(\|W^*v_a\|\le d+XY+\eta\nu\). For the remaining perturbation use the operator norm of the least-squares inverse, at most \(1/(s-\eta)\). This also proves uniqueness. In particular, no assumption that the computed center exactly minimizes a nearly singular problem is necessary.

### Bounding unseen rows by two explicit modes

Let \(u_j\) be the upper cosine roots, \(a_j=u_j^{-1/2}\), \(z_j=\exp(-2i\operatorname{Log}u_j)\), and \(\lambda_j=\log|z_j|=2\arg u_j\). For \(k\ge100\), the [Mellin peeling bound](../../../../../L37/revision-work/stable-ports/lean/SuperZeta/MellinRootPeeling.lean#L373) gives
\[
 \left|F(k)-\sum_{j=0}^n a_j z_j^k\right|
 \le(100+3(n+1))(k+2)e^{\lambda_{n+1}k}.
\]
The factor \(\sqrt{|u_n|}\) in the relative bound cancels the mode amplitude. The script independently brackets the first four roots by the increasing levels used in [the grid calculation](../../../../hex-final31/GridBalls.py). For \(t>0\), let \(x(t)=\cosh(t)\sqrt{1-(t/\sinh t)^2}\). The level is \(x(t)+\arcsin(t/\sinh t)=\pi(n+1)\), and \(u_n=x(t)+it\). In the bracket \([1,5]\), \(a=t/\sinh t\) has \(a'<0\) and \(\cosh(t)a=t\coth(t)>1\), so the level derivative is
\[
 \sinh(t)\sqrt{1-a^2}+\frac{a'(1-\cosh(t)a)}{\sqrt{1-a^2}}>0.
\]
The end signs and 600 bisection steps enclose each level. The calculation verifies \(|u_j|>1\) and \(\lambda_j<1.26,0.82,0.63,0.52\), respectively.

Consequently at every \(k\ge140\),
\[
 |F(k)|\le2e^{1.26k},\qquad
 |F(k)-a_0 z_0^k-a_1 z_1^k|\le2e^{0.63k}.
\]
For the first inequality apply peeling at 0 and absorb \(103(k+2)e^{-0.44k}\le1\). The exponent \(0.44=1.26-0.82\) comes from dividing the absolute upper envelope by \(e^{1.26k}\). The actual first gap is slightly smaller than \(0.44\). For the second apply peeling at 2 and absorb \(109(k+2)e^{-0.11k}\le1\), retaining the third mode in the bound. Again \(0.11=0.63-0.52\) compares the two chosen upper envelopes. Each displayed polynomial-exponential term decreases beyond the first checked integer. The script checks these facts at the first omitted row \(m\ge140\), which suffices. For the common cutoff 140 the larger term already satisfies \(109\cdot142 e^{-15.4}<1\).

For any coefficient vector \(q\) let \(q(t)\) denote its polynomial and set
\[
 V(q,t)=\sum_i |q_i|e^{ti},\qquad
 G(t)=\frac{e^{(t-\gamma)m}}{\sqrt{1-e^{2(t-\gamma)}}},\quad t<\gamma.
\]
The Euclidean norm of the entire weighted clean tail \((q(E)F(k)/D_k)_{k\ge m}\), where \(E\) shifts by one, is at most
\[
 C(q)=\frac{e^{-\gamma r}}{\varepsilon}
 \left(\sum_{j=0}^1|a_j q(z_j)|G(\lambda_j)
       +2 V(q,0.63)G(0.63)\right).
\]
For its noisy increment the bound is \(N(q)=2e^{-\gamma r}V(q,1.26)G(1.26)\). Both follow by \(D_k\ge\varepsilon e^{\gamma(k+r)}\), geometric summation in \(k\) and the triangle inequality. Keeping \(q(z_j)\) intact for the leading two modes is crucial. Replacing it with the sum of absolute terms loses the cancellation that made the fit useful.

Use \(X^2=\sum_j C(T_{\cdot j})^2,\ Y=C(P)\). The corresponding extra contributions to \(\eta^2,\beta^2\) use \(N\) in place of \(C\). These bounds hold for every partial stack, hence every height. At degree ten the computation gives
\[
 X<0.051213,\quad Y<1.432,\quad \eta<2.060\cdot10^{-5},\quad
 \beta<0.24789,\quad B<0.3960 .
\]

### From the coefficient bound to the individual root

Let \(\zeta\) be a trial root of \(P\), \(P(\zeta+w)=\sum a_i' w^i\) and \(T_{\cdot j}(\zeta+w)=\sum b_{ij}w^i\). These are finite binomial expansions. On \(|w|=h\) the difference from \(a'_1w\) of **any** admissible fitted polynomial has modulus bounded by
\[
 \sum_{i\ne1}|a_i'|h^i+B\sum_i\|(b_{ij})_j\|_2h^i .
\]
The code proves this is strictly less than \(|a_1'|h\) on ten disks with strictly ordered radial intervals. Rouché therefore gives exactly one zero per disk and the second by modulus is selected unambiguously. Its shift is at most \(3.025\cdot10^{-24}\) from the second trial node. Unlike a single norm bound for all coefficient errors, this test preserves each polynomial's cancellations at the specific node.

For \(v=h/|\zeta|\), the change in argument is at most \(\arcsin v\), verified smaller than the margin to the rotated logarithm cut. The logarithm series then bounds the decoded displacement by
\[
 |\mathcal U(\zeta)|\left(\exp\big(-\tfrac12\log(1-v)\big)-1\right).
\]
Adding the independently bracketed target distance proves the stated bound. The estimator is specified in exact arithmetic on its inputs. The code certifies the set of its possible values. Ordinary double-precision normal equations are unsuitable.

## Checks and limitations

The uniform claim is a bound for a **fixed positive noise allowance** and a fixed regularization. The damped design has a convergent infinite Gram sum even for these errors because \(1.30>1.26\). This does not imply the bias disappears at infinite height. The complementary [radius theorem](Growth.md) gives exact asymptotic recovery with a different weighting and a vanishing noise condition. The target here is the second upper cosine root. These calculations have no consequence for the location of zeta zeros.

| Degree | \(\tau\) | Error bound for every \(H\ge153\) |
|---:|---:|---:|
| 6 | 0.30 | \(1.616\cdot10^{-20}\) |
| 8 | 0.25 | \(9.513\cdot10^{-22}\) |
| 9 | 0.225 | \(2.310\cdot10^{-22}\) |
| 10 | 0.20 | \(8.797\cdot10^{-23}\) |

[Uniform.py](Uniform.py) uses the same direct-quadrature balls as [the uncertainty audit](../../recheck/Precision.md) from the real-axis integral, and no mode input in the fit. Its comparison and unseen-row bounds explicitly use bracketed roots. The existing [quadrature error proof](../../quadrature/Report.md) applies with the parameters in [Direct.py](../../recheck/Direct.py). [260-digit](Uniform260.json) and [360-digit](Uniform360.json) runs agree on all displayed bounds. The larger finite sweep includes \(K=100\), plain undamped fits and failed certificates in [Prefix260.json](Prefix260.json) and [Prefix360.json](Prefix360.json). For instance, at \(K=100,\ H=153,\ r=4,\ \tau=.4,\ \gamma=1.25\) the finite stress bound is \(6.009\cdot10^{-18}\). At orders five and six with that same start and end, the respective tested choices failed the disk and rank checks. At \(K=0,\ r=10,\ H=153\) before bounding any additional rows, the stressed error was below \(8.707\cdot10^{-23}\).

Use the repository environment and assertions enabled. Output is JSON on standard output. The scripts do not overwrite the stored runs.

~~~powershell
$py = '.\work\orb-integrated30\review\maintest\Scripts\python.exe'
$d = '.\work\ellipse-research31\review-session\growing\alternate'
& $py -B "$d\Prefix.py" 360
& $py -B "$d\Uniform.py" 360
& $py -B "$d\Sweep.py" 360
~~~
