# Recovering the second phase after unknown causal filtering

The degree-10 fit through height 320 recovered the second upper root with absolute error below $6.051\cdot10^{-81}$ after a complex gain, lag, and four startup errors. The uncalibrated inverse square of the same jump had error above 6.30. A separate interpolation from the two first observed poles recovered the gain and lag coefficients to within $6.067\cdot10^{-79}$ and $2.135\cdot10^{-78}$ respectively.

These are finite tests on [the direct quadrature data](../data/All.json) at high precision. The unknown filter was fixed across the whole stream. The additive edits were fixed in advance.

## Setup and decoder

I formed three streams from the same real-axis integral enclosures. The clean control is $F_k$. The gain-only control is $(2+i)F_k$. The full test is
\[
 Y_k=(2+i)F_k+(1-i)F_{k-1}
    +10^6\big((k+1)+i(1-k)\big)\mathbf{1}_{k\in\{0,1,5,11\}},
 \qquad F_{-1}=0 .
\]
Only the measured prefix and the degree enter the fitter. The extraction radii $2/5,1/2$ and the index used to center the phase are fixed as in the [two-circle test](../Cylinder.md). All observations from zero through M have equal weight, including the four edited samples. The fit takes no quartet heights, roots, input filter coefficients or edit locations.

I implemented the [Unit.py](../Unit.py) objective for $K=P/Q$,
\[
 Q=\arg\min_{Q(0)=1,\ \deg Q\le r}
      \sum_{k=0}^M\left|\sum_{\ell=0}^{\min(k,r)}Q_\ell Y_{k-\ell}\right|^2,
 \qquad P=\Pi_{\le M}(Q\sum_{k=0}^M Y_k q^k).
\]
[Experiment.py](Experiment.py) shares the midpoint preconditioner in [Causal.py](../Causal.py). In the changed basis it verifies the interval Gram defect below 0.001, solves the corrected normal equations, and checks each numerator coefficient by direct multiplication. It uses the quadratic formula at degree two and complex ball polynomial root isolation at degree ten. It tests separation, simplicity, one denominator root inside the smaller circle and exactly two inside the larger, with no root on either boundary. The first and second jumps are nonzero in these tests.

Write $M_R(K)$ for the average over $|q|=R$. The program computes **both** averages on each circle from the residues
\[
 M_R(K)=P(0)+\sum_{|t|<R}\frac{P(t)}{tQ'(t)},\qquad
 M_R(qK)=\sum_{|t|<R}\frac{P(t)}{Q'(t)},
\]
where the sums run over fitted denominator roots. For the single pole t gained across the annulus let $J,J'$ be the inner mean minus the outer mean for $K,qK$, respectively. Then $J=-P(t)/(tQ'(t))$ and $J'=tJ$. In every case the computed ratio $J/J'$ encloses values consistent with $1/t$. Set
\[
 D=2i\log(2\pi),\qquad
 V=\exp\left(\frac{\operatorname{Log}(e^D J/J')-D}{-2i}\right),
 \qquad A=J^{-2}.
\]
The rotated argument was in the open right half-plane in every fit. The reported errors are $|V-u_1|$ and $|A-u_1|$.

For exact continuation a causal two-tap filter multiplies the generating function by $H(q)=h_0+h_1 q$. The edits add a polynomial, which contributes equally to the two averages. At an isolated surviving pole $q_1$ the new jump is $H(q_1)u_1^{-1/2}$. Thus $J^{-2}$ targets $u_1/H(q_1)^2$ and $J/J'$ still targets $1/q_1$. The test filter has no zero on the unit disk since $|2+i|>|1-i|$. A filter vanishing at the pole would erase both jumps and invalidate the ratio. A finite prefix need not retain exact invariance to a lag or an edit. For a constant gain g alone the finite objective scales by $|g|^2$, so the fitted denominator is unchanged, both jumps scale by g and the naive estimate scales by $g^{-2}$. The gain control checked these identities by enclosure overlap.

## Measured absolute errors

Rounded values from the two precision runs agree at the displayed digits.

| End M | Degree | Clean phase | Filter and edits, phase | Filter and edits, inverse square |
|---:|---:|---:|---:|---:|
| 100 | 2 | $2.07711\cdot10^{-8}$ | $1.72473\cdot10^{-8}$ | 6.30472923 |
| 203 | 2 | $5.43565\cdot10^{-17}$ | $4.51347\cdot10^{-17}$ | 6.30473015 |
| 320 | 2 | $9.69479\cdot10^{-27}$ | $8.05003\cdot10^{-27}$ | 6.30473015 |
| 203 | 10 | $5.30144\cdot10^{-52}$ | $9.92781\cdot10^{-52}$ | 6.30473015 |
| 320 | 10 | $3.32316\cdot10^{-81}$ | $6.05040\cdot10^{-81}$ | 6.30473015 |

At degree 10 and height 320 the gain-only control had the same phase error as the clean control and inverse-square error approximately 5.72211. The clean inverse-square error there was $4.16936\cdot10^{-78}$. These differences are consequences of calibrating the amplitude, independently of any finite numerical error.

Only after all fits had run, I bracketed the positive solution of $x(t)+\arcsin(t/\sinh t)=2\pi$, where $x(t)=\cosh t\sqrt{1-(t/\sinh t)^2}$. The [monotonicity argument](../../quadrature/Report.md) identifies the second upper root. The program also checks the equation directly at every phase estimate. For $f(z)=\cos z-z$ and $d=1.001|f(V)/f'(V)|$ it verifies that the bracket lies within d and
\[
 |f(V)|+\cosh(|\Im V|+d)d^2/2<d|f'(V)|.
\]
Rouché's theorem gives exactly one zero in that disk. For the filtered degree-10 fit through height 320 the residual is below $3.636\cdot10^{-80}$ and the certified disk radius is below $6.057\cdot10^{-81}$. The inverse-square residual exceeds 3.85 in this case.

## Recovering an affine filter after the fit

[Verify.py](Verify.py) consumes only the saved first reading and four circle means for this reconstruction. It takes the first jumps as $Y_0-M_{2/5}(K)$ and $-M_{2/5}(qK)$, and the second jumps as above. For $j=0,1$ it obtains $t_j=J'_j/J_j$ and decodes $V_j$ with center $2i\log(\pi(j+1))$. When the transfer is affine, interpolation recovers its coefficients from the two values $B_j=J_j\sqrt{V_j}$ using the principal square root,
\[
 \widehat h_1=\frac{B_1-B_0}{t_1-t_0},\qquad
 \widehat h_0=B_0-\widehat h_1 t_0.
\]
The filter model is assumed in this extra step. The script uses the actual coefficients only in scoring and checks $\cos V_0+V_0$ and $\cos V_1-V_1$ directly. It compares the saved balls across both precisions in all 15 cases and both clean phases against [Unit760.json](../Unit760.json) at every matched setting.

## Reproduction

From the workspace root, with the installed python-flint 0.9.0 environment, run the following commands serially with assertions enabled.

```powershell
$py = '.\work\orb-integrated30\review\maintest\Scripts\python.exe'
$q = '.\work\ellipse-research31\review-session\growing\calibration-test'
& $py -B "$q\Experiment.py" 640
& $py -B "$q\Experiment.py" 760
& $py -B "$q\Verify.py"
```

The scripts write [Results640.json](Results640.json), [Results760.json](Results760.json) and [Verified.json](Verified.json) in this directory. They check the data and implementation hashes. This evidence depends on the supplied quadrature bounds and python-flint interval arithmetic. It establishes the tested finite cases. There was no Lean build or registry action.

