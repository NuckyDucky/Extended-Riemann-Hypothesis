# Independent check of the finite Hankel sensitivity certificate

**Verdict.** The [finite estimator](Precision.py) correctly bounds absolute root error for componentwise complex relative perturbations of the exact Mellin readings. The last-tag gain is exact as a formula for the relative change of the noiseless finite ratio. The decimal radii in the output enclose that gain times the allowed input error. At the second root and tolerance 10⁻⁴⁰, I independently obtain three distinct first failures on the integer sweep 100 through 225. The numerator can vanish starting at 206, the denominator at 207, and the last tag alone can zero the ratio starting at 209. These conclusions concern the displayed estimator and error model only.

## Input and determinant check

Write F(T) for the entire-correction sample at 1/4+iT. The input hypothesis is |ΔF(T)|≤ε|F(T)| for each of the 2n+2 complex tags N,…,N+2n+1, allowing independent phases. A single shared tag must be perturbed consistently in all its occurrences. Taking ε=10^(−d) is a specified radius. Quoting d decimal digits or setting a working precision alone does not guarantee this tolerance. A per-coordinate absolute bound ε|F| on both real and imaginary parts yields only the complex bound √2 ε|F| in general. The successful bounds do not include unbudgeted floating-point arithmetic in a separate decoder.

With uⱼ the upper roots, zⱼ=exp(−2i log uⱼ), wⱼ=|zⱼ|, aⱼ=|uⱼ|^(−1/2), Mⱼ(T)=uⱼ^(−1/2)zⱼ^T, the [peeling theorem](../../../../L37/revision-work/lean/SuperZeta/MellinRootPeeling.lean#L371) gives

    |F(T)−∑_{j=0}^R Mⱼ(T)| ≤ (100+3(R+1))(T+2) w_{R+1}^T,    T≥100.

The factor a_R cancels and the gap exponential changes w_R to w_{R+1}. The retained last index is R=5, so the coefficient is 118 and the independent tail root is index 6. For 0≤i,j<r, T=m+i+j has T+2≤m+2r exactly. The extra factor w_{R+1}^{i+j} stays inside the polynomial majorant. The script uses these indices correctly for every reported block, including r=0 with determinant 1.

For r≥1 let V_{ij}=zⱼ^i and D=diag Mⱼ(m) over the first r roots. In the determinant the factor is (det V)² det D, with transpose and no complex conjugation. Congruence by D^(−1/2)V⁻¹ normalizes V D Vᵗ to the identity. The rows of V⁻¹ are coefficient vectors of the Lagrange cardinal polynomials Lᵢ. A retained residual mode contributes an entrywise majorant |Mₖ(m)|v vᵗ, vᵢ=|Lᵢ(zₖ)|/√|Dᵢ|. An arbitrary entry error of size A w^{i+j} in the raw matrix instead contributes A v vᵗ with

    vᵢ = ∏_{l≠i} (w+w_l)/|zᵢ−z_l| / √|Dᵢ|.

This follows by bounding the absolute polynomial coefficients before evaluating. Pointwise noise multiplies the majorants for **all** modes and the remainder by ε. It cannot use the exact residual cancellations. This gives precisely the trace returned by pair, including noise on the tail. Correlations caused by repeated use of a tag cannot invalidate the entrywise estimate.

The resulting real majorant B is both positive semidefinite and entrywise nonnegative. For the complex error Y, entrywise comparison gives |tr(Y^j)|≤tr(B^j)≤(tr B)^j. Also ‖Y‖₂≤‖B‖₂≤tr B by applying the bound to componentwise absolute vectors. Thus if t=tr B<1 the log series on I+sY, 0≤s≤1, converges absolutely and gives a continuous log determinant from zero bounded by −log(1−t). No choice of principal log of a product of four determinants is needed.

The two size-r leading determinants at m=N+1 and m=N differ by ∏_{j<r} zⱼ. Taking the quotient of the size n+1 and size n ratios leaves zₙ. The sum B* of all four scalar log bounds controls an additive logarithmic error E in this ratio, so its value is zₙ exp(E). [UnitGrid31.phase_margin](../../../hex-final31/grid/UnitGrid31.lean) puts the rotated unperturbed exponent's imaginary part in [−2,2]. The strict B*<π−2 check therefore keeps it in (−π,π), justifying the principal logarithm. The decoded root is uₙ exp(E/(−2i)), giving absolute error at most |uₙ|expm1(B*/2). The inequality and strict tests in cert are conservative.

## Last tag and independent all-tag thresholds

For the noiseless data, write Hᵣ(m) for the Hankel determinant and Q for the shifted quotient. Only H_{n+1}(N+1) contains the last tag T=N+2n+1, in its bottom-right corner. Its cofactor is H_n(N+1) with positive sign. Hence

    ΔQ/Q = ΔF(T) H_n(N+1)/H_{n+1}(N+1).

This is exact for finite perturbations of that tag alone. The Vandermonde quotient in modulus is 1/(aₙ wₙ^(N+1) ∏_{j<n}|zₙ−zⱼ|²). The two clean trace bounds give the exp(±B) enclosure. The dominant mode plus/minus the remaining mode moduli and the enlarged T+2 remainder encloses |F(T)|. Thus the output relative_last_radius encloses the radius of a complex disk centered at 1 for the perturbed-to-clean ratio. Equality to 1 would already permit zero for closed input disks. All sweep comparisons are strict on one side. The clean ratio needs the unshifted determinants too. While last alone checks only the shifted pair, I independently verified cert(n,N,None) succeeded on every listed test and all 126 sweep starts. Future uses of last outside this set should check both unshifted determinants explicitly.

Here is a threshold test independent of the quadrature-based [ShiftAudit](ShiftAudit.py). For n=1 denote the four readings by F₀,…,F₃ and put A=F₁F₃, t=(F₁F₃−F₂²)/A, p=ε/|t|. Thus p is exactly the last-tag radius. The shifted numerator determinant divided by A after perturbation equals

    (1+δ₁)(1+δ₃) − (1−t)(1+δ₂)²,    |δᵢ|≤ε.

If this vanishes, triangle inequalities give 1≤(4+2ε)p+2ε+ε². Conversely, put δ₁=δ₃=−δ and δ₂=δ. The new expression is t(1+δ)²−4δ. For 4p>(1+ε)² the second term strictly dominates on |δ|=ε, so Rouché gives a root inside. One can choose the remaining δ₀ arbitrarily small avoiding the sole bad value for the other determinant. The singleton denominators stay nonzero. For the denominator the same argument shifts the start back by one, with the fourth tag free. At N=100 the complete certificate excludes a zero denominator without any need for a reading at 99.

I checked the following inequalities with Arb at 320 working digits on every integer in the sweep, using ε=10⁻⁴⁰ and p=last(1,N) ε. The two displayed boundary values are the actual enclosures in that run.

* For N≤205, (4+2ε)p+2ε+ε²<1. At 205 its value is 0.99166115229 ± 1.45·10⁻¹².
* For N≥206, 4p−(1+ε)²>0. At 206 its value is 0.53937418231 ± 1.25·10⁻¹².
* For the last tag alone, p at 208 is 0.9273549692 ± 2.02·10⁻¹¹ and at 209 is 1.439550490 ± 3.05·10⁻¹⁰. The threshold at 209 holds throughout the tested sweep by the script's direct comparisons.

These are finite sweep assertions. A zero ratio makes the analytic log decoder invalid. They give no general impossibility claim for other estimators. The absence of a determinant zero does not guarantee that a perturbation stays off the logarithm cut.

## Reproduction and scope

I reran [Precision.py](Precision.py) in fresh Python processes with python-flint 0.9.0 at 200 and 320 working decimal digits. Both parsed outputs equaled [Precision200](Precision200.json) and [Precision320](Precision320.json) respectively. Separate processes matter because [GridBalls](../../../hex-final31/GridBalls.py) sets ctx.dps on import. Both source SHA-256 values match the recorded hashes. The tests use root enclosures and the existing spectral theorem. They do not independently integrate the Mellin readings.

At n=1, d=40 the log certificate returns a finite bound for N=100,…,203. The smallest certified upper bound among these occurs at N=142 using the four complex tags 142,…,145 and is strictly below 1.567·10⁻¹¹. This minimizes the script's upper bound among successful tests, without claiming minimization of the true error. N=204 and 205 remain outside this sufficient certificate even though neither determinant can be zeroed under the stated input error. At N=200 the root error bound 0.637786882 ± 1.81·10⁻¹⁰ certifies only error below 1. In particular no accurate decimal digits follow merely from the small clean bias there.

The printed digits in a ball are rounded displays of a certified expression, not lower bounds on the actual error. All conclusions above refer to the specified complex relative-error model and the finite tested range. No Lean builds were run.

## Sharper global optimization at the second root

**Verified for the fixed scheme.** The earlier N=142 statement concerns minimizing a conservative upper bound. The [direct quadrature](Direct.py) and the [two-sided risk calculation](Optimal.py) instead separate actual worst-case errors. Among all integer starts N≥0 of this particular four-reading quotient and principal-log decoder, the unique minimizers for ε=10⁻⁴⁰ are as follows. Undefined estimates count as failure. The uncertainty is on exact complex readings, with exact arithmetic in the decoder.

| Admissible perturbations | Optimal tags | Worst absolute root error in units of 10⁻¹² | Second-best start |
|---|---|---:|---:|
| All four independently | 141–144 | [7.895065474589, 7.895065474592] | 140 |
| Final tag only | 143–146 | [4.737039587070, 4.737039587072] | 144 |

This makes no minimax claim over other estimators, nonintegral shifts, different spacings or alternative tag budgets.

### Quadrature and reproduction

I reran Direct.py with python-flint 0.9.0 at its specified 224 decimal digits, and Optimal.py at 240 and 320. The parsed JSON outputs matched [Direct](Direct.json), [Optimal240](Optimal240.json) and [Optimal320](Optimal320.json) respectively. Direct uses 154 integer samples 0 through 153, sufficient through N=150. Its initial amplitude at T=0, multiplier exp(−2iy) and final factor 2s sin(πs)/π at s=1/4+iT agree with the [real-ray normalization](../quadrature/Report.md). Repeated multiplication computes translated values in outward balls. The saved decimal balls are checked to contain the computed balls. The references are used for validation and for the analytic tail, outside the finite sample calculation.

For an independent check of the strip constant put z=exp(y+iv), x=exp y, |v|≤1/4. Then

    |cosh z|² = sinh²(Re z)+cos²(Im z)
             ≥ 1+x² cos(2v)+x⁴ cos⁴(v)/3 ≥ 1+0.87x²+0.29x⁴.

Thus |z²/cosh²z|≤min(x²,0.52) by arithmetic-geometric mean. The log branch is regular there, and |log(1+w)|≤|w|/(1−0.52). Each edge integral before scaling is at most exp(T/2)(2/3+2·0.52)/(1−0.52), using x^(−3/2) dx. Summing the geometric aliases of the trapezoidal rule at step 1/351 gives less than 16 exp(T/2)/(exp(351π/2)−1), including T=0. The omitted real-axis terms are bounded by integration of the monotone envelopes exp(3y/2) on the left and 4x^(3/2)exp(−2x) on the right. After x substitution the latter integral is at most (2r+1)exp(−2r) for r=exp 6. This verifies all three additions to the pre-scale error disk.

### Four-tag derivative and exact risk enclosure

Write x,y,z,t for the readings, A=xz−y², B=yt−z², Z=xB/(yA), a=xz/A, b=yt/B. The logarithmic derivative of Z in componentwise relative input coordinates is

    (1−a, b+2a−3, 2−2b−a, b).

Indeed the two determinant cofactors give δA/A=a(δx+δz)−2(a−1)δy and δB/B=b(δy+δt)−2(b−1)δz to first order, and the singleton ratio adds δx−δy. These coefficients sum to zero by scale invariance. I checked the uncollected cofactor expressions against the code at all 151 finite starts. The last component agrees with the earlier exact relative ratio gain in modulus. For final-tag perturbations only, Z changes by the exact factor 1+bδt.

For each determinant parameter v=a,b put Eᵥ=|v|+|1−v| and hᵥ=(2ε+ε²)Eᵥ. Its relative quadratic remainder is at most ε²Eᵥ and its total relative change at most hᵥ. Each log remainder on the disk of radius h<1 is at most h²/(2(1−h)). Adding the determinant and singleton terms gives exactly Q in risk. The angular allowance arcsin h is the angle to the tangent of the unit-centered disk. The two singleton disks cost 2 arcsin ε. The strict margin checks keep the rotated quotient on the same analytic log branch for the entire polydisk. In the last-only case use h=|b|ε without two singleton terms.

The attainable linear log errors fill a complex disk of radius L equal to ε times the sum of active coefficient moduli. This follows from independent complex perturbations and includes the direction parallel to the clean bias after division by −2i and multiplication by the clean decoded root Y. With R=(L+Q)/2 the nonlinear loss after decoding is bounded by |Y|(Q+R² exp R)/2. The supremum is consequently within this loss of |Y−u₁|+|Y|L/2 on both sides. The script compares the winner's upper bound to every other lower bound, and repeats this for the runner-up. The preliminary floating sort only proposes the candidates.

### Why every later start loses

Let m=N+1≥152 and write F(m+j)=M₀(m+j)(1+dⱼ) for j=0,1,2. The n=1 relative peeling estimate has prefactor 106√|u₁|. The term (T+2)exp(−gap·T) decreases on T≥152 by the checked gap inequality. The amplitude ratio is √(|u₀|/|u₁|) and the modulus rate ratio is ρ=w₁/w₀<1. Therefore |dⱼ|≤Bρ^j with B as in Optimal. Since the pure M₀ progression is geometric, the numerator of the normalized residual equals

    d₀−2d₁+d₂+d₀d₂−d₁².

The absolute sum and denominator lower bound yield exactly U in Optimal, enclosed above by 1.753·10⁻²⁹. If the clean decoder fails, that N already loses. Otherwise the relative last-tag gain is at least 1/U and the radius ε permits both real ratio factors 1±r with r=4·10⁻¹². These positive factors preserve the principal argument even for an input exactly on a chosen branch convention. The two decoded values have separation

    2|Y| |sin(log((1+r)/(1−r))/4)|.

If the clean error exceeds 10⁻¹¹, it already exceeds both runner-up upper bounds. Otherwise |Y|>6. For complete precision the reference check should use |u₁|>6+10⁻¹¹, since >6 alone does not imply this last step. I confirmed the stronger inequality independently using the same ball, |u₁|=6.39751378191767043 ± 4.43·10⁻¹⁸. Thus half the separation exceeds 10⁻¹¹, and at least one of the two admissible errors exceeds that value. This excludes every N≥151 for both models. No asymptotic approximation of the finite optimum is needed.
