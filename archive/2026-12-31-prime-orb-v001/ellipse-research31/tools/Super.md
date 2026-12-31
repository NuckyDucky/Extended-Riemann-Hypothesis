# Where the Super Zeta projection preserves the long test

Written mathematics. The input is the two-row Euler table of [Long](../../ellipse30/Long.md), the fixed-n formulas of [Fold31](../fold/Fold31.lean), and the Super Zeta root readings listed below. Keep the original W, V, β, R and Kᵢ of Long. Put L=log Z, z=L² and B=∏_{p≤z}P₀ₚ(1/p). The result concerns the full outer range, before rapid decay is used to shorten the inner table. No zero estimate is assumed or obtained.

## A sign at every rational prime-log coordinate

Let Uᵢ=2μᵢ on positive even singleton counts and zero elsewhere, Dᵢ=Uᵢ*aᵢ, Cᵢ=Dᵢ*Λᵢ. Write C=C₀−C₁. By block_at and block_log the full doubled population difference is ∑ₙ G(n), where x=n/Z and

    G(n) = C(n) W(x) + D₀(n) [(C₀^Laurent/R)W(x) + β(xW′(x)+W(x)) − V(x)].

For every n one has D₀(n)≥|D₁(n)| and C₀(n)≥|C₁(n)| even coordinate by coordinate in the formal basis log p. Indeed Dᵢ is zero unless n is rough with r≥2 distinct primes. There it equals

    (2^r−2) ∏_{p^e∥n} aᵢ(p) aᵢ(p^{e−1}).

The mass coefficients dominate in every factor. The same is true for Λ at each prime power by the Euler table, including inert powers and 23. Convolve with D. In particular C(n)W(x)≥0. The negative contribution is entirely from the mass correction. When D₀(n)>0 every prime is split, and the log p coordinate of C₀(n)/D₀(n) at p^e∥n is exactly

    e−1 + (2^{r−1}−2)/((2^r−2)e).

Removing j<e powers contributes 2(e−j)/e, and removing all e powers contributes the last term. At squarefree rough n with all primes split and r≥2 the coupled reading is

    C(n) = (2^{r−1}−2) [2^r − ∏_{p|n} a₁(p)] log n.

Thus even very fine grouping of the logarithmic part cannot supply internal negative mass. At r=2 that part vanishes altogether.

## Total variation at fixed n

For fixed W the following asymptotics hold, using the elementary lattice count ∑_{n≤t}a₀(n)=Rt+O(√t) and the estimates of Long:

    ∑ G(n)₋ ∼ ∑ G(n)₊ ∼ (1/2) Z (R B L)²,
    ∑ |G(n)| ∼ Z (R B L)².

Here y₋=max(−y,0). In particular signs at fixed total norm conceal cancellation on a scale larger than Z. To check constants write A=a₀. By the three terms U₀=μ₀+g₀−2μ₀·1_{k=0},

    D₀ = 1_* + A*A*c − 2 A*e.

The local factors of c are P₀ₚ(t)² below or at z and P₀ₚ(t)P₀ₚ(−t) above z. Those of e are P₀ₚ(t) below or at z and 1+ξₚt² above z. This follows by multiplying the actual polynomials. At 1, ∑c(n)/n=B²(1+O(1/z)). For either correction the norm ∑ |c(n)| n^(−1+1/log z) is at most (log z)^O(1), by the small-prime harmonic sum and absolute convergence of the large quadratic factors. This also bounds the absolute harmonic norms with up to two log powers by (log z)^O(1), after reducing the exponent shift by half. B⁻¹ is at most (log z)^O(1).

Partial summation gives ∑_{n≤X} A(n)/n=R log X+O(1), hence ∑_{n≤X}(A*A)(n)/n=R² log² X/2+O(1+log X), by a second harmonic summation. In the convolution replace log₊²(X/d) by log² X with error at most 2(log X)log d, including d>X. Uniformly for X=Z or e^(−c)Z, this proves

    ∑_{n≤X}D₀(n)/n = R² B² log² X/2 + O((L+L²/z)(log z)^O(1)).

Also ∑_{n≤Z} D₀(n) ≪ Z(1+L)(log z)^O(1) by summing the positive majorant for A*A. Below e^(−c)Z exactly G(n)=−Z D₀(n)/n. Inside the support window its negative part is at most a fixed multiple of D₀(n), since C≥0 and V is bounded there. This proves the negative asymptotic. By Long (1),(4) the signed total is O(Z), using the elementary Chebyshev upper bound for prime powers. This proves the positive and variation assertions. It also shows that on the window alone ∑ C(n)W(n/Z) has the same positive leading term.

## Two different places to rotate

Use the Super Zeta relative projection

    M(h,n) = cos(2h δₙ),   δₙ=logRadius(nearestRank n)−log n.

The cited bounds apply to integer n>π, with no primality condition. For h²≤n they give 0≤1−M≪1/n. All nonzero D and U here are supported well above π.

1. Apply one arbitrary such mark to each complete outer Kᵢ(d/Z), possibly different across rows. The change to the coupled output is O_W(log Z). Indeed |Uᵢ(d)|≤2τ(d) and Kᵢ(d/Z)≪d/Z, so the sum is at most a constant times Z⁻¹∑_{d≤Z}τ(d). This remains true after the outer truncation.
2. Mark each G(n) instead. On the W window the change is polylogarithmic, but the deep V tail admits changes ≫Z/(z² log² z) along a sequence of Z, even with one common mark per n. This exceeds the original shell budget by a power. Thus near-identity cylinder stability cannot be extended indiscriminately through this regrouping.

Here are details of the second assertion. For n=pq with distinct split primes in (z,3z/2], D₀(n)=8 and G(n)=−8Z/n for large Z. Let z run over denominators of reduced approximants a/z to α=1/π satisfying |α−a/z|≤1/z², and take Z=exp(√z). Only irrationality and the elementary pigeonhole approximation are needed. By the split-prime estimate in [FixedK](../long/FixedK.md), the set P of such primes has size ≍z/log z. Positive density on this interval is the only prime distribution input. For e(t)=exp(2πit) Cauchy gives

    |∑_{p,q∈P} e(αpq)|² ≤ |P| ∑_{z<j≤3z/2} |∑_{p∈P} e(αpj)|²
      ≪ |P|² z log z.

Indeed a difference r of two distinct p has 0<|r|≤z/2. Its frequency distance to an integer is at least (s−1/2)/z, where s is the positive least absolute residue of ar modulo z. Each s occurs for at most a bounded number of r, each difference for at most |P| pairs. Summing the geometric bound z/(s−1/2) and including the diagonal proves the claim. Thus the average cosine tends to zero. A positive proportion of unordered distinct pairs satisfy dist(n/π,ℤ)≥1/8, since otherwise the cosine is at least 1/√2 on almost all pairs.

For k=round(n/π) the actual recovered root modulus is πk+O(log² k/k). Indeed the Super Zeta level equation is θ+x=πk+π/2 where θ=arccos(−t/sinh t), x=cosh t sin θ. Thus x=πk+O(1), t→∞, cosh t∼x, t=O(log k), and θ−π/2=O(log k/k). Taking the modulus of x+it proves the assertion. The selected n therefore have |δₙ|≍1/n. Choose h(n)=√n on these pairs and zero elsewhere. Then 1−M(h,n)≍1/n. The increments all have the same sign and sum to ≫Z/(z² log² z). This obstruction concerns the untruncated fixed-n expansion. It does not contradict the rapid decay of any complete d kernel.

The order just obtained is optimal along that subsequence for arbitrary adaptive marks at fixed total norm. For all sufficiently large Z the change on the deep tail is

    ≪ Z ∑ₙ D₀(n)/n² ≪ Z (∑_{p>z} p⁻²)² ≪ Z/(z² log² z).

Indeed D₀ is bounded by ∏_{p^e∥n}4e on numbers supported on at least two distinct primes above z. The local nonconstant sums at exponent 2 are 4p⁻²/(1−p⁻²)². Bounding elementary symmetric sums by powers of their first sum divided by factorial gives the second inequality. The last follows by dyadic subdivision and Chebyshev. The compact-window change is smaller by the variation bound above. For z=L² the worst adaptive change thus has positive finite limsup on multiplying by z²log²z/Z.

## A signed average of nonzero shifts restores precision

There is a direct repair if separately rotated summands are needed. Fix 0<κ<1/2 and choose any nonzero h with |h|≤κ(n−π). For an integer m≥1 form

    Aₘ(θ)=1−(1−cos θ)^m / (binom(2m,m)/2^m),   θ=2hδₙ.

Its Fourier constant is exactly zero. The coefficient of cos(jθ), 1≤j≤m, is 2(−1)^{j+1}binom(2m,m−j)/binom(2m,m). The total absolute coefficient cost is 4^m/binom(2m,m)−1=O(√m). By nearest_root_bound, |θ|≤2πκ. Consequently

    |Aₘ(θ)−1| ≤ (4^m/binom(2m,m)) sin(πκ)^{2m}.

This uses the exact relative rotation identity also for the higher harmonics jh outside the elementary adaptive range. For any fixed A, m=C(A,κ)log Z rounded up restores the unmarked test to O(Z^(−A)) even when applied before summing individual terms of the convolution. Indeed the absolute sum there is at most O_W(Z(1+log Z)^5) by |μᵢ|,|aᵢ|≤τ, |V(u)|≤1/u and two harmonic divisor bounds. One may choose n to be the outer d or total norm independently per term. This is a transfer with a signed combination of rotations. It supplies no cancellation estimate for that combination.

## Library and checks

* [CylinderAdaptiveProjection](../../../L37/revision-work/lean/SuperZeta/CylinderAdaptiveProjection.lean) gives quadratic projection error. [MellinCylinderRotation](../../../L37/revision-work/lean/SuperZeta/MellinCylinderRotation.lean) recovers the radius, its strip and nearest bound. [MellinAdaptiveMarks](../../../L37/revision-work/lean/SuperZeta/MellinAdaptiveMarks.lean) gives the adaptive cap. [QuartetRadius](../../../L37/revision-work/lean/SuperZeta/QuartetRadius.lean) and [RootBounds](../../../L37/revision-work/lean/SuperZeta/RootBounds.lean) supply the actual coordinates. [Historical audit](Superaudit.json) found the two required paths but truncated at 49,999. No complete graph claim.
* [LiuSignedBlocks](../../../L37/revision-work/verification/liu-cylinder/research/LiuSignedBlocks.lean) gives the exact loss of negative mass under grouping via total variation. Its cylinder_windows needs condition67 on a selected mass. The coefficients here are a different arithmetic population. [PrimeCylinderMellin](../../../L37/revision-work/lean/SuperZeta/PrimeCylinderMellin.lean) transforms finite pulses with a common factor and [CylinderWindowStability](../../../L37/revision-work/lean/SuperZeta/CylinderWindowStability.lean) bounds a change assuming |b(p)|≤2log p. These do not bound the original signed output. No identification of the Dottie determinant with the discriminant −23 L-function is used.
* [SuperCheck.py](SuperCheck.py) reuses the direct form enumeration in [Verify.py](../fold/Verify.py). It checks the sign inequalities and rational coordinate formula through 6000 for four cutoffs. [SuperResult.json](SuperResult.json) also reports binary64 bisection of the true level equation for selected pairs at denominators 355 and 103993. At the latter, 1,840,446 of 2,454,220 pairs were selected. The numerical increment divided by Z, multiplied by z²log²z, was 0.17523. These are finite diagnostics, not interval certification. No Lean builds were run.
