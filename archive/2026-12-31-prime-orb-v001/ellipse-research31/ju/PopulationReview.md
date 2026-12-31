# Review of the original-kernel population and the first mass moment

31 December 2026. Written independent review and a new rational calculation. No Lean build. The reviewed versions and calculation are pinned in [PopulationHashes.json](PopulationHashes.json). The two source notes are [FixedK](../long/FixedK.md) and [Population](../long/Population.md).

**Verdict.** I found no fatal error in the fixed-k asymptotic, the histogram first difference, the leading Poisson approximation or the sign. The one-sided power estimate remains outside the error in these calculations. I obtain an improved histogram error below by retaining the first derivative at a moving point. The inputs remain the Euler table, the smooth normalized kernel, the Epstein continuation and vertical estimates in [Principal](../long/Principal.md), and the standard analytic ingredients of the prime-number proof. This review checks the arguments conditional on those mathematical inputs. It does not formally certify the form-to-field identification.

## Fixed-k checks

1. The mass coefficient has residue R=3π/√23 since the two complete count areas are each 2π/√23. For H=F₀F₁² the ramified factor is (1−T)⁻³. All logarithmic derivative coefficients of −H′/H are nonnegative. If the entire F₁ vanished at 1 then H would tend to zero from the right, contradicting H(σ)≥1. The individual zero-free regions used here come from H by the product since the only possible pole is at 1.
2. The disk proof needs the logarithm of the quotient only on the open radius-3/2 disk, with zeros on its boundary also removed. The polynomial bound for the quotient uses the radius-7/4 circle and the maximum principle. The argument at the center may be chosen in [−π,π]. At σ=1+a/log T the coefficient of log T is at most (3−4/1.1)/a+C in the excluded case. This is negative for small enough a. On the shifted Perron line the pole at 1 costs O(log T) near height zero and the horizontal cost uses a narrower zero-free region. Rounding x first avoids a near-integer discontinuity. These steps give arbitrary fixed logarithmic savings, with no fixed power improvement.
3. The decomposition d=e∏p_j uses only nonzero inverse terms. The word “allowed” should be understood in this sense since a number with a cubed prime can pass the population filter while contributing zero. Squares at large p remain in e. Its coefficient product over e, with the remaining primes excluded, differs from B by relative O(1/z) uniformly, including the inert sign. It is important here that a small prime dividing e cannot occur among the remaining primes. The selected prime choosing weight sums to one after the d and e tails are discarded. Symmetry gives 1/(k−1)!.
4. In the selected integral the Taylor shift is (log u−log e)/L. The log e term vanishes only because the corrected K₀ has integral zero. At small total remaining logarithmic size v the derivative is −(1−v)⁻². Combining this with k negative prime coefficients gives (−1)^(k−1)κ. For k=2, B∼c₀/(2 log L) and P∼log L give the positive coefficient −κc₀/2. The lower cutoff d≥Z^(1−δ) may be removed for any fixed δ>0. No uniformity as δ tends to zero follows.
5. The higher-even cancellation uses the full prime-number theorem and the earlier parity transfer, independently of uniform summation of the fixed-k formula. At Z=b^(2J+98) the positive two-prime term divided by √Z b^49 grows like b^J/log² Z. Bounds for that term in isolation cannot give the target.

## Histogram stress tests

Let n=k−1. The zero case n=0 gives −H₀, so the sign and location of the first difference are fixed. For n≥1 the positive boundary term nF_{n−1}/P becomes H_{n−1} after multiplication by Pⁿ/n!. The other term gives −H_n. Dropping the derivative of the small-prime cutoff would lose the positive term. The interval concentration estimate applies to atoms at both endpoints after taking left limits of the uniform distribution estimate. In the stated proof the Taylor remainder divided by M is at most a power of log z times 1/(L b₀²), safely below L⁻¹ᐟ² at b₀=L⁻¹ᐟ¹⁰. The Poisson tail cutoff 12P is ample since 12 log(12/e)>17. These checks use P∼log L, so a fixed small Z is outside the asymptotic claim.

The normalizing Euler product for the histogram at p>z is P₀ₚ(T) exp(a₀(p)T) with vanishing linear coefficient. Its absolute first log moment follows by shifting to 1−1/log z as in FixedK. The resulting relative O(1/z) in the leading term costs O(BL/z) in the harmonic sum and is absorbed. The comparison between F_{n−1} and F_n extends through n=1 by V₀=0. The Poisson shift identity uses Δf(k)=f(k−1)−f(k). In the final approximation the shift from n to k costs O(1/P) in ℓ¹. Alternating sums of positive and negative parts are bounded by their total variations, hence by ‖Δ²π‖₁≤2/λ. This supports the four quarter-masses in summed error. It gives no required sign at every individual k near λ.

## Sharper histogram remainder

I get the following strengthening of (1) in Population, for each fixed ε>0,

    Σ_k |(−1)^k(B₀,ₖ−B₁,ₖ) − κ C_* (H_{k−2}−H_{k−1})| ≪_ε M L^(−1+ε).

The improvement concerns the actual cutoff histogram. The simpler Poisson approximation retains its separate O(M/λ) error. Here are details to avoid differentiating a narrow spike twice.

Take 0<η<min(ε,1/2) fixed, a=L^(−1+η), replacing b₀ by a in Population. Write u₀=O(log z/L) for the discrepancy in (4), so u₀=o(a). The same separation is valid since K_* a=o(1). The selected prime satisfies log p≥L^η. In the partial summation error use the prime-number theorem with an arbitrarily high fixed power depending on η and the requested accuracy. The derivative integral still costs O(x(1+1/(La))). Coincidences involving the selected prime cost exponentially little in L^η. The signed row remains negligible. Work with the mass integral *before* Taylor expansion.

Let e have the same allowed small-prime and large-square support as in FixedK. Keep the sum over all such e. The ratios Pⁿ/n!, the random variables X_j,V_n,S, and the function G_S are as in Population. Remove mutual distinctness of the remaining n primes and their coprimality to e in the original bounded integral. The collision probability is O(1/z), since n/P is bounded. For coprimality use the union bound over primes p>z sampled with probability a₀(p)/(pP). The absolute e-sum at p²|e costs O((log z)^C/p²), making the summed coincidence cost O((log z)^C/z²). After summing n, either error is at most

    O((Z/L) e^P (log z)^C / z) = O(M (log z)^C/L).

Thus after the singleton sign is removed it suffices to analyze

    (Z/L)(Pⁿ/n!) Σ_e μ₀(e)/e ∫₀¹ K₀(w) E G_S(1−V_n+s) dw,
    s = (log w−log e)/L ≤ 0.

The extension to all e and tuples introduces no integral contribution when ed′>Z, since the argument of G is then negative. The unconditional independent variables are essential in the next step.

**Uniform derivative estimate.** For −1/4≤h≤0, n≤K_*, put D=1+h. Then

    E G′_S(D−V_n) = n F_{n−1}/P − F_n + O((n+1)a+|h|),

where the first term is zero for n=0. To prove this, the interval estimate of Population gives E g′(D−V_n)≪1 since the nonnegative spike has height O(1/a), width a, and sits in [1/2,1] in V_n. For n=0 it vanishes. For n≥1 multiply inside by V_n at error O(a+|h|) and condition on the other n−1 variables. Denote by ν the measure P x dPr(X₁≤x), meaning ν(A)=P E[X₁ 1_{X₁∈A}]. Then

    E[V_n g′(D−V_n)] = (n/P) ∫₀¹ E g′(D−V_{n−1}−x) dν(x).

On [0,a] the expectation is uniformly O(1) by the same concentration estimate, including n=1 where it vanishes. The ν mass and ordinary length there are O(a). On (a,1] the **interval** discrepancy between ν and Lebesgue measure is O_{A,η}(L^−A) for every fixed A. Indeed with U=exp(aL), partial summation of Θ₀(t)=t+O_B(t/log^B t) against 1/(Lt) from U to any higher endpoint ≤Z has error O_B((log U)^(1−B)/L), for B>1. This step uses the difference of two endpoints above U, so the removed small primes introduce no constant error. The test has variation and supremum O(1/a), uniformly under translation and expectation. Replacing ν by dx therefore costs O(a) in all. The integral becomes E g(D−V_{n−1}), equal to F_{n−1}+O(a+|h|) by concentration. This proves the shifted spike formula.

When V_n≤D, S+ψ(D−V_n)=D+O((n+1)a)>1/3. The reciprocal and its square differ from 1 by O(|h|+(n+1)a). The term g ψ′ is 1 outside the bottom 2a strip and bounded inside it. The strip and the gap D to 1 cost O(a+|h|). Substitution into the exact derivative as in Population proves the derivative estimate.

**Integrating the shift.** Subtract G_S(1−V_n) using ∫K₀=0 and write the difference as s times the integral of G′ at shifts h=θs for 0≤θ≤1. In the range |s|≤1/4 the residual is O((n+1)a|s|+s²). For |s|>1/4 the original difference is bounded, as is nF_{n−1}/P−F_n. Thus the difference minus its predicted linear term is O(1+|s|)=O(s²) there, with no use of a large derivative bound. Integrating the linear term gives κ/L independently of e, and the e-product is B(1+O(1/z)). The two log moments in FixedK, the absolute kernel moments, and Σ(n+1)Pⁿ/n!=(1+P)e^P bound the residual after division by M by

    O((log z)^C ((1+P)a + 1/L)).

Since η<ε this proves the stronger assertion. Replacing the remaining histogram by its squarefree restriction costs O(M/z) as before. This remains a logarithmic estimate even for arbitrarily small fixed ε.

## Independent first-moment enclosure

The original [Moment.py](../obstruction/Moment.py) hash agrees with the [saved result](../obstruction/Moment.json). For 25 atanh terms the discarded tail is at most (9/4)3⁻⁵¹, below one fixed-point unit at 10²². The floor recursion on powers at ratio ≤1/9 loses at most 9/8 units, hence less than four per summand. The final log error y−x used throughout bounds the earlier errors since the binary exponent never decreases. The absolute signed floor errors are harmless for j>0, and j=0 is recomputed separately. The period ends exactly at N=1150000. The character prefix bound 5 and decreasing log powers give the L tail, and the integral test gives the ζ tail after subtracting the integral through N. The program's strict assertion uses rationals. Its output decimal endpoints use floating conversion after outward integer rounding, so the rational assertion is the preferred certificate. I checked the hash and results by a different calculation rather than rerunning that script.

For w=s−1 write F₀=R/w+a+bw+cw²+O(w³). The multiplier is

    Φ₀ = −F₀′ − F₀(1/w−a/R+((a/R)²−2b/R)w).

Its constant is −2b+a²/R−R((a/R)²−2b/R)=0. Its linear coefficient is −3c+3ab/R−a³/R². Since the Mellin transform of W at 1 is one, this coefficient equals ∫K₀(x)log x dx. The Taylor coefficients of L and of wζ require factorial denominators before multiplying. In particular c includes the third derivative of L divided by six.

[RecheckMoment.py](RecheckMoment.py) uses N=230000 and integer scale S=10³⁶. The output [Independent.json](Independent.json) has integer endpoints in units of 10⁻¹². All component intervals lie inside the decimal bounds of the original result. It gives

    −0.295206668061 ≤ κ ≤ −0.295206665472.

Here are error details for independent reproduction.

- Sum log((n+1)/n)=2 atanh(1/(2n+1)) with 40 terms and fixed-point floors. The tail is at most (9/4)3⁻⁸¹<1/S. The same geometric estimate for power errors gives at most 161/S per increment. Power rounding for j≤3 adds fewer than 184 units including division by n. The explicit total in the script is below 10⁻¹⁹. Replacing log N by the lower endpoint in the integral and endpoint corrections costs less than 10⁻¹⁹ more, covered by 10⁻¹⁸.
- Let f(x)=logʲ(x)/x. For x≥N we have log x>9. With D differentiation in log x, the signs of its first three derivatives follow by applying D−1, then D−2, then D−3 to tʲ at t=log x. Explicitly f′<0, 0<f″≤2 logʲ(x)/x³, and f‴<0 for j=0,…,3. Thus Δ²f(n) is positive decreasing, with Δf(n)=f(n)−f(n+1).
- Write A for the repeated partial sums of χ over one period, B for partial sums of A−3, and C for partial sums of B−3. The three sequences have zero terminal value and max |C|=39 by direct finite calculation. Starting after N divisible by 23, three Abel summations yield the χ tail as 3f(N+1)+3Δf(N+1)+Σ_{r≥1} C_r Δ³f(N+r). The first two terms equal 3f(N)−3Δ²f(N). The total error about 3f(N) is bounded by (39+3)Δ²f(N) ≤ 84·13ʲ/N³.
- For ζ subtract the integral through N. The tail correction is −f(N)/2 plus the sum of trapezoid errors. Each error is the integral of f″ times t(1−t)/2 in local unit coordinates, bounded in total by −f′(N)/8≤13ʲ/(8N²). This argument also justifies the Laurent coefficient limit, by locally uniform convergence of the sum-minus-integral remainder and its derivatives near s=1.

No sign conclusion is asserted for kernels with extra Taylor corrections. The calculated number is for Long's original mass kernel only.
