# Part II, additional Lean checks

See Results.tsv for each paper result and Coverage.md for the earlier evidence record. This pass leaves all three previously accepted sources and logs intact. Paths in Coverage.md are relative to ERH-Local unless specified. For 12.2 the two historical Rotation modules under work/orb-phase2-29/simultaneous/primes compare equal line by line with verification/orb-cylinder/proofs. Their raw bytes differ. Historical checks are identified separately and do not establish a new graph audit.

The final combined file BakerTransfer30.lean imports Supplement and Weighted via the project_libs sequence in Pin.json from Link-Proof.ps1 for project volume-c34e569c5a, module Supplement, revision e12c79bd689653540878432b2868f11cb6da558e2a011c855cd777da693622d1. To replay one file with the shared queue, from ERH-Local run

```powershell
$p=(Resolve-Path work/orb-lean30/Volume).Path
$libs=(Get-Content "$p/Pin.json" -Raw | ConvertFrom-Json).project_libs
& .\L37\Check-SharedLean.ps1 -Source "$p/BakerTransfer30.lean" -ProjectLib $libs
```

The Pulses series is developmental. Use only the last BakerTransfer30 log. Intermediate diagnostics may include Lean's placeholder recovery during failed elaboration. No final dependency independence audit is claimed.

## Algebraic transfer

The ordinary volume has algebraic coefficients multiplying log primes. Weighted.rational_sep supplies rational independence including the empty set and the small primes. Indexing the active primes by Fin allows the exact finite-dimensional statement Matveev.Baker.baker to be used with α the primes and ℓ their positive real logarithms in ℂ. The constant term is zero. Supplement.collision produces a relation with a specific nonzero entry whenever marks differ, giving a contradiction. Orb30.BakerTransfer.identify14 leaves this one imported statement as an explicit function argument. Its axiom print does not discharge the argument. To apply with the separate port, use Orb30.BakerTransfer.identify14 Matveev.Baker.baker ha had hm hn.

The same batch covers the three-letter permutation matrices and the centered triples. In the latter, one reference and an arbitrary indexed family of other faces include the paper's seven. Representing the third coordinate by −x−y is exact. Writing D for squared Euclidean distance, the product D(a,b) D(a,Rb) D(a,R²b) equals 2(3ΔC²+(2ΔT+ΔC)²). A zero factor aligns the references. The remaining two scalar products determine a face by a linear system with determinant −3(x²+xy+y²), nonzero for a nonzero reference.

## Pulse calculations

The support specialization uses every good prime via tsum. Bounded heights give a finite dominating set even if a pulse touches the measured set in a null subset. Nonnegative weights then allow dropping all primes outside the specified set from the signed identity and observed turn upper bound.

At fixed parity the first trial has mark 1 at every even position and the second repeats 1, −2, −2 along the ordered even positions. Odd positions and off-band primes have zero marks. Their sum has prefix heights 0,2,1,0,... . Discrete summation of the increments against the increasing log or decreasing price controls every consecutive subinterval. Integrating the pointwise bound over the full window gives the two constants in the theorem. The all-even limit uses Mathlib Chebyshev.tendsto_theta_div_atTop, discrete partial summation against 1/p and a harmonic difference. The correction for the actual price is at most the raw sum divided by X.

## Historical and auxiliary proofs

The accepted combined run is BakerTransfer30-3.log with 31 standard reports and zero diagnostic errors. SHA pins in AdditionalReceipts.tsv cover each final run and source. BakerSection.txt is the exact namespace section for the parent to integrate. The auxiliary draft texts are superseded, including the standalone Pulses file. Lines 43 and 111 give Energy.energy_eq and Triples.triples. The finite profile estimate at line 1011 gives |Δ(A−B)| ≤ 2ΔT+4δ+2w, using T for cumulative mass, δ for the uniform difference of absolute prefix profiles and w for the bound on a single change of either prefix. The case of changing relative sign uses a discrete crossing with both prefixes small. Line 1047 passes this estimate to the limiting increments. Neither lemma gives the subsequence or dual integral in 19.3. Line 1064 constructs a prefix of arbitrary nonnegative weights with imbalance at most the largest weight, including an empty list. Applying that cut to ordinary positive and negative volumes and proving the asymptotic in 19.2 are separate problems.

For 13.3 the SHA256 in work/prime-orb-paper-next/evidence/OrbVolumePrice-03.log is 0af9e99effa12f2efbe267c80cb5e30c5159d9cc03e88910c6b8ac91289c62f6, identical to the source under volume and to the copy in work/orb-turn-ci29/verification/orb-turn/proofs. For 13.8 the SHA256 in evidence/OrbTurnCap-02.log is 392d00e73cd71a76242f1fb8f1f5baae6c72cb4ba5d85f174f2ba4290bd564d0 matching the source under one. The archived volumeGain requires Ready for C+j and jointGain uses the raw centered cost difference divided by n>0. See ArcInstall.lean:30 and OrbJoint.lean:23 in A as defined in Coverage.md.

## Applied arithmetic checks

Use ReadTurn30.lean with ArchivePin.json. The loaded group is volume-73d9544f8b revision fad258f4347cffcd1ed0bee72f0d0d9aae0058866207be6772ebc37cae21fa2d, from Link-Proof.ps1 with module OrbVolumePrice. The imports are Mathlib.Tactic.LinearCombination, OrbVolumePrice and BridgeFirst. Use the project_libs array in its original order. The separate discovery pins TurnPin.json and EndpointPin.json are not used here. TurnClass and the archived pricing modules define some overlapping names. UnionPin.json is an unused diagnostic on filename matches and cannot establish declaration compatibility.

The fixed E argument is adapted directly from work/orb-publication28/OrbEndpoint.lean under PrimeOrb.Compare30. The varying allowance follows by applying measured at E=A₀√(log M), letting β=c²/d and δ=β−α, using 2A₀√(log M) ≤ δ log M + A₀²/δ. The threshold depends on these constants and precedes the prices, output and observation. The proof retains the price and digit hypotheses of the historical result.

For the strict cap, the hypothesis in cap30 has the paper's C and D before arbitrarily large widths, which precede all lists. PrimeOrb.IntegerWalk.outside_at supplies the fixed-list certificate with exponent C+5 for w≥2. This is the same implication as the one used in Integer/Determinant.lean:452. No assumption on existence of compatible prices is introduced.

ReadTurn30-3.log passed with 13 standard axiom reports and zero errors. Lines 29, 67 and 129 cover one30, read30 and noise30, including p=2. Line 178 price30 uses badLogs directly and the unnormalized charge. Line 201 cap30 has the cofinal C,D quantifiers, with 308 and 397 giving the two endpoint statements. Line 518 certificate30 proves the two implications of 13.6 given a supplied function R, cost W, the measurable sets, integrability and the exact negative-part transfer bound. In the application R should be the parity sum and W=(r+l)N+rP. This remains conditional. The negative-part estimate has not been obtained from the actual scales in this check.

The local 14.1 ledger row deliberately records only the conditional transfer in this directory. The lead combined it with the checked Baker theorem and the original producers. See ../Baker/VolumeComplete30.lean, ../Baker/VolumeComplete30A.log and its JSON receipt (exit 0, source SHA256 7e5e8c8af25bed62ddc123e3aa65c2faa2d5ffd6ab97e9f660611a131d269e5d). Orb30.volume_identification and Orb30.ordinary_iff each show the three standard axioms.

