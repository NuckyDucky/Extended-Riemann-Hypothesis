# Part IV analytic proofs

Only results included in ExtraChecks.txt are accepted. Captures.tsv pins the automatically recorded source, receipt and object hashes separately from any loaded engine graph. Check the accepted log list in ExtraChecks.txt and the corresponding ExitCode=0 before counting a theorem. Drafts and intermediate logs are retained for diagnosis. The files use ordinary Mathlib imports. No replay library is needed for the new analytic identities.

## §43.1

OrbPrefix.complex_prefix takes a Mathlib complex vector measure on the whole real line. Its positive control measure is the sum of the total variations of its real and imaginary components. The first conjunct recovers the input measure as that control weighted by its complex Radon–Nikodym derivative. The energy integrates against this pair of conjugate densities. Both transform equalities are complex equalities with the real nonnegative integrals embedded into ℂ. The proof works without a compactness hypothesis.

The Fourier transform in Mathlib includes 2π. Integrating exp(−2π|x|) on the two half-lines and applying inversion cancels this convention, giving exp(−|u−v|) for the characteristic transform of dt/(π(1+t²)). The second factorization integrates 2 exp(u+v−2t) on t≥max(u,v). OrbPrefix.integrate checks Fubini for each factorization via a bound of 1 on the integral of the absolute value of each two-point kernel.

OrbPrefix.corrected_terminal handles any weight vanishing above a real cutoff. OrbPrefix.box_terminal specializes to N=n+1 positive box steps, derives the support directly, and removes the zero index. The cutoff is exp((1+a)N), including equality. Arithmetic coefficients start at 2. The terminal contribution remains present for all larger J.

## §44.2

Take a positive s-finite measure μ on ℝ and a complex density a vanishing on the negative half-line, integrable on every left ray. This includes any locally finite complex input given by a polar density, and allows both atomic and continuous components. UnitLocal bounds actual squared norms on all natural unit intervals. Scaling the density by 1/M incorporates the paper's normalization. The theorem uses N=n+3, and the transform already divides by H(b)^N. Its conclusion is the squared Cauchy norm. The numerical factor fmax n equals √96/(2√(N−1)).

The argument avoids derivative norms. OrbTilt.uniform gives a single global rational majorant for the squared modulus of the tilted box transform. Taking powers, integrating and applying Fourier inversion bounds the penultimate convolution density. Keep the last box explicit. For t>L=u+1/2 the segment contribution is exp(v−t)P(v)−exp(L−t)P(L), v=min(t,u+3/2). For t≤L it is zero. This accounts for atoms on either boundary of the half-open interval. The row of the resulting quadratic bound integrates to at most fmax n, while its column integrates to the two endpoint squares plus one unit of local energy. Averaging endpoint squares against a convolution of a probability density with a bounded one-step box costs an absolute constant. This is the source of N^(−1/2) in squared norm.

## §44.3

FixedMix.pivot conditions on the sum of all terms except one, using independence. A section of the exceptional event has diameter at most 2δ since two successful cancellations force the corresponding scalar multiples of the pivot within twice the tolerance. Covering by an interval centered at one witness costs 4δ. FixedMix.exists_common uses a pivot of maximal weighted size for each nonempty stage and δ=n⁻². The first Borel–Cantelli lemma makes the lower bound simultaneous for every sufficiently large stage. Neither independence of stages nor nested sets is required.

The general family statement uses a second-countable real normed space. FixedMix.box_family specializes to complex L² of the Cauchy measure viewed as a real normed space. It uses the exact integral defining H, proves the least-upper-bound transfer and assumes the common envelope of §44.2. FixedMix.from_square converts the bound on the squared norm divided by H^(2N) into D H^N / N^(1/4). Individual growth rates are supplied as L j with least upper bound log H. The uniform upper envelope is supplied as A*H^n. The conversion to the concrete family of completed L-functions, including individual growth and the local hypothesis, is separate.

## §42, §44.1 and §45.3

OrbProbe uses the actual coefficient of the monic polynomial ∏(X−zᵢ). The minimization is over the product of the allowed root set with itself m times. The radius uses the half-plane map at arbitrary real T≥3. Reflection yields the line criterion for a set of zeros. Local finiteness in each strict closed subdisk gives attainment, positivity and separation of a minimizing zero from the allowed root disk. These arguments are independent of the Taylor expansion.

For a probe w the complex coefficient box has both coordinates bounded by d. Its intersection with Q(w)=1 is compact and nonempty for d≥1. The proof compares two minimizers at *the same* w in opposite directions, then takes a maximum over the same mesh. This gives the √2 d(d+1) ε bound even if the optimizing probes differ. At K=m², 1≤d≤m and ε=2^(−K), the error is at most 1 for m≥3, and the logarithmic rates differ by at most log(2)/m². A separate telescoping estimate ensures |Q(z)|≥1/2 for all feasible Q once d≥4 and the probe lies within 2/d⁵ of z. Establishing the unrounded rate from the automorphic data remains a different step.

OrbSmooth.stopped_summable integrates over m consecutive unit intervals. At the kth cutoff, log(X_k)=2^k log(2)≤2^k. A geometric series dominates the stopped charges. This direction does not require the critical-line hypothesis.

OrbSaving takes the digamma estimate as given, converts it to a 1/(132X) distance, and specializes to X=13nh. It also proves the strict cube-root saving constant by an elementary cubic inequality. The proof of the profile bound for negative tilt uses reflection. The analytic zero estimates and the weighted infinite summation still need justification.

