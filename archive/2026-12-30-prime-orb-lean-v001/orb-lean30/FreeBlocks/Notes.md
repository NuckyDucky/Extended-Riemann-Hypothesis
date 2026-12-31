# One prescribed reading per window

The paper source is Automorphic.tex, lines 1960–2303 of the continuous edition. The working record is Coverage.tsv. The accepted builds and direct source, log and receipt hashes are in Results.json. The local checker is L37/Check-SharedLean.ps1 on Lean 4.37.0. All files are independent standalone checks using the shared Mathlib alone. The proofs needed jointly in a file are included directly. Importing all these files as a group would duplicate names.

## Finite budget

FreeBudget.lean uses complex amplitudes on n+1 ordered sites. Their charged energy is the sum of the two real kernel energies, so the imaginary cross terms of the symmetric double sum cancel. The extra entry of the real diagonalization is retained. The final optional probe at index n+1 is chosen as the last tone times the last decay. Its residual term plus its terminal square cost exactly one. The others cost at most 2(3+T)² min(1,h) at frequencies of modulus at most T. Thus one obtains both the count and span bounds without assuming a formula for a capacity minimizer. The sequence s is ordered on all naturals and only its entries through n need to lie inside the allowed interval. After n the sequence serves as a harmless extension.

For each budget K the construction uses min(M,floor(K |d_i|/(C √M))) extra sites with unit spacing. This gives exact readings and a sum of integer extras at most K. Clipping avoids any need to treat zero readings, K=0 or very large K separately. For rate = M/(K+√M)+1/√M, block gives

    rate / [8 C³ (1+2(3+T)²)] ≤ Q ≤ 6(C²+C) rate.

Here C≥1 controls each of the first and second absolute moments in units of √M. A subset of cardinality at most C√M has total signal at least √M/C and frequencies at most T in modulus. The theorem is about the infimum over all such plans. It avoids the preceding unnumbered exact capacity formula.

## Mixed grids

Applications.lean uses the specified mixture CDF and the midpoint equation. The quantile parameter q can vary arbitrarily in [0,1]. A slot is an element of the dependent sum of Fin (2^k) over k. Its window number is 2^k+i. This includes the finite initial block of size one. Each reading is taken on a subset of its original finite set. The two series are over all slots separately.

The counting argument proves M(F(b)-F(a)) ≤ number of samples in [a,b] + 2, with no endpoint hypotheses other than the CDF range. Any fixed nonempty open interval can be replaced by a smaller closed interval of positive length. For all large blocks every such fixed interval has a sample, uniformly in the mixture. For [0,1/√M], the count plus two is at least q√M/8. The two units of rounding error give a summable term, so the necessity argument does not need a positive lower bound on q. The transfer and off-line signal inequalities force a matching bill of at least one in the off-line case, contradicting decay of the block sums. With the central lower signal the bound is q ≤ 32 C² W_block + 16/√M. For sufficiency the finite exceptional blocks use the full original subsets. The rest use a local construction and a geometric-plus-harmonic majorant per bin. The summable correction is k²/√M.

## Two prices

The historic finite real-amplitude dual and the two-coordinate rounding bodies come from the published verification/grand-rh/JointPrice.lean and BoxRounding.lean. Check.py verifies the bodies against commit 8c0a563b1111f17ba8d343f4310eec0736c9bdf8 excluding the Mathlib umbrella import. We use narrower imports. The new lower bound charges gaps against the mesh clipped one unit beyond the probe support. Only gaps touching that support pay. The terminal term costs at most one. For a probe bounded by one with Lipschitz constant 4b and support [N−2R,N+2R], where 1≤R≤8√N√(1+min(N,log A)), the resulting lower estimate has numerical loss 160000. It needs a discarded-reading bound W L with 4 A L ≤ √N b. It is a necessary estimate for each feasible set. It does not encode an empty minimum as extended-real infinity.

For the upper construction a real-linear isomorphism can rotate and stretch the complex observations. Hahn–Banach puts the transformed target inside the image of the unit box given the directional inequalities. Rounding occurs in the original coordinates. The result chooses a finite set of entire disjoint triples with the original weights. Pairing with the lower bound uses finiteness of the powerset. The supply of triples and directional bounds are explicit hypotheses.

## Analytic boundary

The cubic calculations take a sequence of distinct-index ordinates with natural multiplicities, a positive gap, and a summable weighted zero-count bound by C log(3+|t|). The phase H(x) here means H(ix) for the paper's a=1/2. The uniform Fourier error class Rapid asks for every natural inverse power, eventually and uniformly on |t|≤√N. The contour estimate, square estimate, prime-power decomposition and high-power estimate are separate inputs. The sinc estimate near zero is bounded below by exp(−R²/4) for |t|≤R/√N. With the gap the other ordinates have a uniform rapid bound on a fixed central interval. This yields the asserted near-zero lower bound, with positive constant exp(−R²/4)/4.

The analytic statements about the actual automorphic functions and the primes require more work. In particular these files do not derive the explicit formula from contour movement, verify the Mellin argument for central nonvanishing, prove the fixed-field prime estimates, or supply the spline estimates and prime-triple library. The general joint-series criterion uses a proposition CL with on-line and off-line signal inputs, and data fields for the observations and costs. Instantiating these fields by the paper's arithmetic and verifying those hypotheses for the specified tolerances is a separate obligation. No unconditional assertion about cubic zeros follows.
 
## Source and replay boundary

I checked the relevant prior declarations through the research engine, the local prior index, the proof library and the current manuscript ledger in ../Automorphic/Results.tsv. The concrete finite kernels and rounding argument in these files reuse the sources named above. No independent transitive graph audit is claimed. Coverage.tsv uses the manuscript identifiers and statement hashes from that prior ledger. Check.py confirms the historical text matches, matches each successful run to a receipt by path, module and source hash, rejects unexpected axiom reports and records the accepted evidence. Ledger.py regenerates the line references from those sources. Drafts contains earlier development fragments. The logs series1, cubic1, triples1 and apply1 concern failed intermediate versions. Only the successful files in Results.json are evidence.
 
## How the spectral estimate removes the free moment assumptions

The intended stronger route in Moments.lean uses the numerical window parameter 1/2, as in the displayed interval for the free positions. Here the variable a in OrbMoment stands for the ordinate of a chosen zero. The finite-budget theorem in OrbFree.block works for arbitrary data satisfying its moment and signal hypotheses. The later derivation of those hypotheses from the sinc expansion specializes to parameter 1/2. An interpretation of §50.1 that requires deriving the moment hypotheses for every fixed parameter in (0,1) therefore requires a further scaling argument.

For a fixed ordinate y, weight each sampled profile by 1+|t|. On |t−y|≤1 use the inverse spacing M exp(1−|y|) in the discrete decay estimate. If there is such a sample, (1+|y|)³ is at most 800√M by the extreme midpoint logit bound. Away from this interval retain two powers of the sinc for decay in y, and sum a geometric bound on the rest. This gives the uniform majorant

    ∑ᵢ (1+|tᵢ|) |H(i(y−tᵢ))|ⁿⁱ ≤ 31,000,000 √M / (1+|y|)²

for nᵢ≥M and all sufficiently large M. The weighted count from Spectrum then gives both moments, since the full absolute profile is at most a logarithm in the sampled frequency. A single distinguished zero of positive multiplicity gives a lower bound exp(−1)/2 on |t−a|≤1/√M. The model needs the corrected expansion with error ≤1/M at every midpoint sample, with the remaining ordinates expressed relative to a. No derivation of that expansion from the completion is included.

For the cubic data, bin_readings retains two powers before applying the discrete decay estimate on a unit neighborhood of a. With inverse spacing B, nᵢ≥10, u²≤nᵢ−2 and uniform error ≤1/M, the sum of absolute readings there is bounded by

    1 + 589824(1+B/u)(1+C log(3+|a|)).

This is one ingredient for summing the two costs. The weighted per-bin hypothesis in from_bins still requires assembly, including the two sides of an absolute-frequency bin. The paired-orientation lemma support_from_moment pays for independent perturbations of the two readings by adding the sum of their common error bounds to the target radius in a quadratic test. The actual prime triples and the trigonometric lower bound are still inputs.

## Accepted runs

All four invocations of the shared checker exited 0. Window.lean with window1.log has 11 reports, FreeBudget.lean with budget1.log has 16, Applications.lean with apply2.log has 57 and Moments.lean with moments2.log has 42. There are 126 reports of 68 distinct names, all using only propext, Classical.choice and Quot.sound. Earlier moments1.log was a failed draft. The two final files contain all reported applications from the first two. Their common sections are intended for separate standalone checks. The evidence commands from this directory are

    python -B Check.py Window window1.log FreeBudget budget1.log Applications apply2.log Moments moments2.log
    python -B Ledger.py

Ledger.py builds Coverage.tsv. Ledger.tsv is the shorter four-entry summary for the continuous edition.
