# Choosing the extraction circles from the data

The [Lean theorem](join/Join31.lean) supplies an increasing sequence of circles for every continuation of the Mellin series. This note gives a separate measurement procedure for selecting circles. Its consistency proof is written, and the numerical tests use complex balls.

## The count

Fix \(0<R<1\) and use \(f_0,\ldots,f_M\), with negative indices set to zero. Form the matrix \(V_{k\ell}=R^k f_{k-\ell}\), \(0\le k\le M,\ 0\le\ell\le d\). Let \(K_M(R)\) be the first degree \(d\) with
\[
 \min_{\|v\|_2=1}\|Vv\|_2^2\le\sqrt{M+1}.
\]
This always exists by \(d=M+1\). The minimum is the least eigenvalue of \(V^*V\). The program locates the first failure of positive definiteness of \(V^*V-\sqrt{M+1}\,I\) by checking leading principal determinants. At any fixed degree the minimum is nondecreasing in \(R\), so one can bisect an ordered grid.

For each fixed radius \(K_M(R)\) eventually equals the number of poles with \(|q_j|\le R\). This holds for any fixed additive error analytic in the unit disk. At the correct degree a polynomial cancelling the enclosed poles has bounded cost. A polynomial of smaller degree cannot vanish at the first \(d+1\) nodes. The evaluation map there is invertible on the coefficient vectors. Each sufficiently late block of \(d+1\) rows contains a Vandermonde matrix with diagonal factors of magnitude at least a positive constant. The slower modes are uniformly smaller. Every such block therefore contributes at least a fixed positive amount of energy for every unit vector, including when \(R=|q_d|\). This forces linear or faster growth, greater than the threshold. See [the detailed proof](alternate/SelectorReview.md).

## A repeatable search

Search dyadic grids of increasing denominator for two distinct points of count \(j\) and two of count \(j+1\). Choose the first two points of each kind on its first successful grid. Write them \(a<b<c<d\). For the true counts we have
\[
 p_{j-1}<b<p_j<d<p_{j+1},\qquad p_i=|q_i|,
\]
where \(p_{-1}=0\). The repeated counts keep the two chosen circles strictly away from poles. The first successful grids are finite. The count decisions on them and every earlier grid stabilize at each fixed \(j\), so the choices stabilize too. In an implementation the search depth must grow with the amount of data to claim this limit. The test program caps the depth at 12 for its five finite trials and stops with no estimate if the necessary pair cannot be found. Its depth cap does not enter the asymptotic proof. The proof assumes exact decisions. All determinant signs in the reported trials were resolved with intervals.

## What worked and where counting failed

The [selector](Select.py) uses the raw measured coefficients, an index and fixed degree choices. The cosine brackets enter only after fitting. The input to the search contained neither 0.4 nor 0.5 as a designated extraction radius. For all five endpoints, the four selected radii at indices one and two were \(5/16,3/8,15/32,1/2\). Thus the second-root circles were **\(3/8\) and \(1/2\)**. Independent brackets verified both counts at both pairs. The automatic degree-two combined error at endpoint 203 was \(3.35159\,10^{-19}\).

A second test kept the same two extraction circles and used a degree-ten denominator with a fitting radius chosen by the same count rule. Here the finite count was wrong in every trial. True counts were established after fitting.

| Endpoint \(M\) | Selected fitting radius | Inferred count | Actual count | Absolute error of combined second-root estimate |
|---:|---:|---:|---:|---:|
| 100 | \(27/32\) | 10 | 17 | \(6.521\,10^{-27}\) |
| 153 | \(53/64\) | 10 | 15 | \(1.816\,10^{-40}\) |
| 203 | \(13/16\) | 10 | 13 | \(2.817\,10^{-53}\) |
| 240 | \(103/128\) | 10 | 12 | \(1.630\,10^{-62}\) |
| 320 | \(51/64\) | 10 | 12 | \(1.773\,10^{-82}\) |

The count near the edge and the second root deep inside the disk are different measurements. A small second-root error cannot certify the outer count. For fixed degree \(r\) and \(R>p_r\), use the polynomial cancelling the first \(r\) poles as a competitor. Its weighted prefix norm is \(O((R/p_r)^M)\). The last \(r\) equations for the minimizing polynomial \(Q_M\) then give
\[
 |Q_M(q_j)|(R/p_j)^M\le C(1+\|Q_M\|)(R/p_r)^M,\qquad j<r.
\]
Interpolation at zero and at these \(r\) nodes bounds \(\|Q_M\|\) by a constant times \(1+\max_{j<r}|Q_M(q_j)|\). Since \(p_j<p_r\) the extra term can be absorbed for large \(M\). The first \(r\) pole positions converge at rate \(O((p_j/p_r)^M)\). Applying the exact truncation identity from [the prefix proof](Prefix.md) gives the corrected bound \(O((p_j/p_r)^M/M)\). The [independent review, §6](review/CausalReview.md) treats the equality case and the uniformity for \(p_r\le R\le1\). It requires the error function to extend analytically beyond \(p_r\). This also provides a way to fit a fixed degree at \(R=1\) without knowing any pole radius in advance. The approximant is used on interior circles. The full function need never be evaluated on the unit circle.

The [640-digit](Select640.json) and [760-digit](Select760.json) trials agree. [SelectedCheck.py](SelectedCheck.py) independently bracketed the first nineteen levels and compared the stored centers, errors, input hashes and inferred counts. Its [results](Selected.json) include the failures. A separate calculation used Schur pivots for the count and an alternative basis to reproduce the estimate at \(M=203\).

## Removing the radius choice for one root

[Unit.py](Unit.py) uses \(R=1\) in the **finite least-squares norm**, giving each coefficient the same multiplier. The continued function is never evaluated on its singular outer boundary. Choose any fixed degree \(r>j\) for the desired zero-based index \(j\) and sort the roots of the denominator by modulus. Recover the \(j\)-th amplitude from the corresponding residue and the phase from the reciprocal pole with the index-based branch. Apply [the combined correction](Prefix.md#removing-the-common-displacement). The fixed-stream proof above applies, including for bounded additive errors, and works without root or radius inputs. Equal coefficient weights still allow the exponentially larger readings to influence the fit more strongly.

At \(R=1\), the second-root errors measured against an independently bracketed solution were as follows. The ten-mode column uses more nuisance modes but exactly the same measurements as the two-mode column.

| Last height | Second root, degree 2 | Second root, degree 10 | Tenth root, degree 10 |
|---:|---:|---:|---:|
| 100 | \(3.978\,10^{-10}\) | \(4.415\,10^{-27}\) | \(10.796\) |
| 153 | \(9.973\,10^{-15}\) | \(8.317\,10^{-41}\) | \(1.484\) |
| 203 | \(5.128\,10^{-19}\) | \(1.848\,10^{-53}\) | \(3.153\) |
| 240 | \(3.583\,10^{-22}\) | \(8.269\,10^{-63}\) | \(0.2359\) |
| 320 | \(5.802\,10^{-29}\) | \(7.349\,10^{-83}\) | \(0.005429\) |

All 60 recovered coordinates and the three error measures for each were cross-checked at [640 digits](Unit640.json) and [760 digits](Unit760.json). [UnitCheck.py](UnitCheck.py) checked the second root in all ten fits a second way. For the candidate \(Y\), put \(f(z)=\cos z-z\), \(a=1.0001|f(Y)|/|f'(Y)|\). The code verifies
\[
 |f(Y)|+\tfrac12\cosh(|\Im Y|+a)a^2<|f'(Y)|a .
\]
On that circle the linear term dominates, giving one zero by Rouché's theorem. The bracket identifies it as the second. [The ten checks](UnitChecked.json) record both the distance and the enclosing radius. These are high-precision observations without extra relative-error stress. All input integration radii are included. The last column illustrates the lack of a uniform-in-index accuracy claim and shows that extending the prefix need not improve every finite estimate.
