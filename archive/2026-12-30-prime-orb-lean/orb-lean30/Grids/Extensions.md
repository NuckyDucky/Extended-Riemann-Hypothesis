# Additional Part V checks

Results.tsv covers the 16 entries with part V and paper_result=1 from ../Statements.tsv. Each row carries the original text digest. The earlier Coverage.tsv records anchors at the previous stage. Results.tsv and this file supersede its earlier assessment for the entries below. Scopes have their usual meanings in the integrated ledger. Exact covers the mathematical statement, Conditional records its full conclusion under the stated extra inputs, Partial records a proper subclaim, and Open means no matching supplier identified in this review. No search result is a nonexistence claim.

## Moments.lean

Check from the ERH workspace with the standard queue and no extra ProjectLib.

```powershell
& .\L37\Check-SharedLean.ps1 -Source (Resolve-Path work/orb-lean30/Grids/Moments.lean)
```

Moments4.log is the accepted run, exit zero with 27 standard axiom reports in source order. The first three logs record discarded iterations. Mathlib only, imports at lines 1–22. The engine's build receipt for Moments.lean has digest 6335036bb87d4b1566dae6a670d85d505b1ebe3d7fdd1890cb4cb2990d44da0b. Source digest cf909cd7cab77d55f963c475446cf587a608ecba26b1ddecf1139edb35deddfd. Object digest 47067269bd318757e82e58332f0f332b5cb5add67e5abf299f1183fb5e6feadc. Verified with the read-only receipt function in ../LocalChecks.py. The new namespaces are under OrbContinuous.

### Proposition 71.1

CoprimeLoss.Uniform is the exact quantification over every positive natural x. It requires a positive w, positive u on the integer interval [1,r], pairwise coprimality there, equality of the product including w, and the logarithmic inequality with radical given by the product over x.primeFactors. There is no condition on the gcd of w with any u.

* assemble (457) proves that choices at individual prime powers suffice. It multiplies the assigned primes, proves the disjointness condition, reconstructs x and adds the inequalities after multiplication by log p. necessary (526) specializes to x=2^v, proves that at most one of the u is nontrivial, and recovers the local inequality.
* point_iff (576) takes the finite maximum over e with exponent v/e in natural division. adjacent (594) proves the upper estimate using s=m or m+1. The odd valuation and tail comparison yield lower and beyond (682,659). The definition optimum (678) takes the finite maximum up to the ceiling in (299).
* sharp (694) holds for every real loss parameter at each r≥4. optimum_isLeast (767), both_bounds (708), and small_values (738) give the least uniform loss, all inequalities including the strict improvement, and the three exact small values. This needs no analytic assumptions.

### Lemmas 62.1 and 62.2

Products.expansion (798) handles the exact complex powers at an arbitrary complex parameter, including i s ν. A finite index type can contain repetitions. The coefficients count k-tuples with the specified product. mass and square_mass (809,814) compute their total and their squared sum bound given a coefficient cap. log_gap (825) gives the precise inequality |a−b| ≤ N|log(a/b)| on positive inputs bounded by N.

Moments.maximal (109) takes fixed block moment bounds of order p with cost A times length^k and gives a bound for arbitrary subintervals chosen separately at each sample. Take p=2k and a dyadic containing interval, with offsets absorbed into F. Its loss at depth D is [2(D+1)]^p (D+1), a fixed logarithmic power. Since the endpoints can be chosen separately in a finite family this supports a maximum for each sample. No assumption on cancellation of individual frequency pairs at the sampled points was added.

Moments.plain (151) uses a complex amplitude family with uniformly bounded variation including its final value. The output includes the actual supremum over the amplitude parameter b, including when b depends on the sample. dual_fourth (180) retains the M⁻¹ error and gives the explicit constant 24 for a normalized high-frequency block with 1≤M, 0<V≤M². The inputs are the amplitude bound, count and fourth moment on the dual scale V/M. The fixed-block moment, Poisson and stationary phase, low-frequency estimates and subsequent summation remain separate.

### Exponents in §§60 and 63

Exponents.line_bound (230) proves the upper bound cut/(3a) for every real v, where a=5t/2. fourth and third (253,267) supply positive margins on the indicated open t ranges. explicit (240) checks the exact intersection and global margin at 6/13. powers (280) produces t with positive slack even at equality of 4k−1 ≥ 8s/5. These calculations do not prove the prime-counting statements.

### Theorem 64.2

Variation.total (402) proves convergence of the series of suprema over the entire interval [0,H]. In the notation of Data, the upper bound is 2(6ε+KL+LH·2⁻ᴶ), valid also for the absolute value of every stopped sum. width gives the simultaneous contracted-width estimate. The retained estimates are for E and Z individually, with errors ε·2⁻ʲ. K is the stopping scale, L an upper bound for individual integer weights. This proof preserves the supremum inside the infinite sum.

## Rates.lean

The accepted check is Rates2.log, exit zero with nine reports, each limited to propext, Classical.choice and Quot.sound. Rates1.log is a discarded iteration. Check from the workspace with the same Check-SharedLean.ps1 command as Moments, replacing Moments.lean with Rates.lean. Mathlib imports are at lines 1–11. The new file is self-contained because no loaded Moments import pin had issued at the time of writing. Lines 15–138 repeat the four majorant lemmas of Moments under OrbContinuous.QuantitativeVariation for a standalone check. Count those four reports only once for mathematical coverage.

* scale (143) uses the exact ℒ(X) and the proof retains all j ≤ ⌊ℒ(X)⌋. absorption (147) and exponential (202) take d = min(c,1,α/3,log(2)/4) for H ≥ X^α and absorb both logarithmic and geometric tail terms.
* integer_bound (235) counts the integers in the actual open-left closed-right prefix after division by 2^j. integer_stop (249) proves vanishing below 2. of_prefixes (263) chooses the terminal depth ⌈A log X / log 2⌉ and proves all conclusions of 64.2 for sufficiently large X at once with explicit bound (12B+4) H exp(−dℒ(X)). This includes summability, the sum of suprema, all stopped sums and the width estimate with constant 2B and the original c. The input consists of the uniform E and Z estimates for retained j with constant B, x≥0, X^α≤H and x+H≤X^A, and the integer representation for Z−2E with absolute marks at most A log X vanishing below 2. The proof is pointwise in each good index so no new exceptional set is required. Applying the arithmetic estimates and identifying the signed prime-power marks are separate obligations.

Read-only receipt verification via ../LocalChecks.py gives source SHA 01a95b0fe11e0a3278aa255bc8f4a0637b4e37dd796b3bad7c2124ac85aecde4, receipt SHA 2ad378281022cc951143fb6ee1939ba4b93ebc2127e289f4b6f881b36aafeda1 and object SHA 2d366ff9b5378b079e81a8f99cf36c15d2d3d6a5bbe96d9eae54ac377843025e. The receipt and accepted logs document local checking, with no independent graph audit or replay claimed.

Ledger.tsv follows ../LedgerGuide.md. All 16 numbers and original hashes in Results.tsv were checked against ../Statements.tsv. All cited declaration names in Ledger.tsv occur in the accepted axiom logs of the corresponding files. The counts are 2 Exact, 3 Conditional, 8 Partial and 3 Unmatched (Open in Results.tsv).
