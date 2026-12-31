# Fixed intervals and shifted tests

I used `SignedInterval.tex` in `work/orb-integrated30/source`, corresponding to the continuous edition at 8c0a563b1111f17ba8d343f4310eec0736c9bdf8. The anchors are `shiftcomparison` on page 61, `flatbound` on page 62 and `bandoverlap` on page 64. Example 24.2 is the numerical calculation between the first two.

## Scale and arithmetic

The proofs use the actual `Scale q P` of OpenAI math. See `L37/port-source/grid435/src/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean` lines 36–42 and 63 onward. The core and fundamental band are distinct. I use the field `s.regL.buffer` with `M^(-100)` and the scale identity `s.X_eq`. The paper assumes `l < r` and the closed interval inside `logs s.H`. Several lemmas use the weaker half-open inclusion, and the calculus and variation bounds also allow zero width.

The project source ledger is under `work/orb-reader30/verification/orb-turn-free/proofs`. `TurnMean.lean` lines 36 and 321–335 define the weight and discrepancy and prove the identity and point conclusion. `TurnSquare.lean` lines 29–47 give the sharp reversed half-open slice, its integrability and the enclosing core interval. `TurnRays.lean` gives the reciprocal, allowance and location bounds. I use `TurnExact.exact_discrepancy` for strictness at equality, `TurnLocal.signed_iff` at width 1/b, and `TurnIntegral.lean` for finite interchange. The point in the dilation band has positive coordinate u. Its logarithm is the coordinate used in the paper.

## Shifted and flat comparisons

`OrbSigned24C.log` and its JSON receipt record exit 0, no warnings and 37 axiom checks with only propext, Classical.choice and Quot.sound. This run supersedes A and B. Example 24.2 is excluded from the paper-result count in `Statements.tsv` and therefore has no separate ledger row.

`OrbSigned24.lean` imports `TurnExact`, `TurnLocal`, the Mathlib basic special-function integrals and exponential bounds. Lines 30–165 replay the companion shift proof, with exact weak inequality at a single integer. The strict implication uses the countable-value lemma in `TurnExact`. The reverse implication bounds the extra integral independently of n. This argument treats zero reciprocal mass as well.

* Theorem 24.1, `PrimeOrb.Signed24.fixed` on line 170. The allowance is exactly h(log q+6b/M−A). The shift can be chosen after the scale and the interval. The equivalences do not produce a uniform n.
* `unclipped`, `shifted_polynomial` and `difference` on lines 180–224 give the identities for every real n ≥ bh. The threshold uses the upper endpoint b of the band. `two_readings` and `two_iff` on lines 225–248 use the actual two integers 1 and 2, the open upper width bound 1/b and the closed inclusion in the dilation set.
* Example 24.2, lines 255–301. `example_values`, `example_energy`, `example_strict` and `example_one` evaluate the integral on (0,log 2], show strict loss for every real nonnegative shift and certify the decimal comparison. The missing left endpoint has zero mass. This is an example for integrals with constant E.
* Proposition 24.3, `PrimeOrb.Flat24` on lines 332–482. The companion proof gives `core_gap`, `core_lt`, `strict`, `dip` and `two`. I additionally prove `buffer` with no nonemptiness assumption, `flat_strict` in the stated order QV ≤ B² and `flat_two` with the stated coefficient 36. The location comparison `raw_flat` works with arbitrary endpoints a and d.
* `reciprocal_lower`, `reciprocal_sum`, `ray_price`, `top_price`, `core_positive` and `reciprocal_positive` treat the lower endpoint estimate, the interval formula including shared endpoints, the price table and positivity. The upper endpoint bound comes from `TurnRays.reciprocal_le` and its strict version from `TurnRays.reciprocal_lt`. The general price takes a=1/b or 1, and `top_price` gives the reduced expression for a=b/q.
* `dilation` takes two actual scales with the same X and cores related by multiplication by exp d. It proves that the raw energy and reciprocal integral change by exp d and exp(−d), so their product is invariant. `residual` and `strict_tail` give the exact residual above bh and strict eventual inequality from m<B.

## The overlap calculation

`OrbOverlap25.lean` imports `TurnExact` and the Mathlib interval calculus, Lebesgue differentiation, product integration and group integration files listed on lines 2–5. The namespace is `PrimeOrb.Overlap25`.

* Lines 27–83 define the indicator and overlap, compute the mass, show the interval formula and recover the intersection length exactly.
* Lines 85–140 give the primitive, absolute continuity, the almost everywhere derivative, the signed kernel integral and `variation`. The constant is (2+h)A, with no dependence on the component count.
* Lines 151–185 give `window` and `prime_mass` on the actual finite set of primes. The logarithmic shift is log(p/X). No smoothing or limiting operation changes the half-open window.
* Lines 187–246 enclose both the test and its derivative density in [−log b−r, log b−l]. `test_mass` integrates from an arbitrary cutoff to one unit beyond the upper edge by the absolutely continuous product rule.
* Lines 253–325 define `remainder d x` as the sum over 1 through floor x **minus the real number x**, and `pair` as this remainder divided by X exp y times the signed kernel. `pair_int` proves integrability. `partial_sum` identifies the negative of its integral with the coefficient test minus hA, for every real sequence d. The cutoff includes every active index. The proof writes the summatory function as a finite sum of truncated terms, retaining the integer endpoint.

`OrbOverlap25B.log` and its JSON receipt record exit 0. All printed axioms are confined to propext, Classical.choice and Quot.sound. The warnings concern unused tactics only. The earlier A log failed and is superseded.

## Arithmetic and the uniform error

`OrbTail25B.log` and its JSON receipt record exit 0 with no warnings and twelve axiom checks confined to propext, Classical.choice and Quot.sound. This run supersedes A. The main statements are `comparison` on line 258 and `uniform_comparison` on line 321.

`OrbTail25.lean` uses `OrbOverlap25`, `Mathlib.NumberTheory.Chebyshev` and the checked coefficient supplier `../Intervals/OrbCoefficients30.lean` lines 175–222, recorded by `OrbCoefficients30C.log`. The namespace is `PrimeOrb.Overlap25`. The rational-prime-power definition is `PrimeOrb.Continuous.coeff`. Identification with the logarithmic derivative is the separate Lemma 25.1.

`CoefficientEvidence.json` compares the two checked versions of the coefficient block. The merged `../Intervals/OrbPrefix30.lean` lines 766–774 use identical source for `presents`, `localValue` and `coeff`. Its `coefficient_identity` on line 859 and `orderrow` on line 891, accepted in `OrbPrefix30A.log`, identify this row with (3/2) times the quadratic field Mangoldt coefficients minus (1/2) times the sextic field coefficients and give the series in Re s>1. The coefficient proofs differ only in the names of the two rewrite lemmas for conditionals. Importing both versions together would duplicate declarations.

* `bound_coeff` uses the value on each prime power, including the vanishing terms. `loss_bound` bounds the difference from the corrected prime row by 3 times Λ(n)/n + 3 times Λ(n) restricted to nonprimes.
* `mass_loss` uses the Chebyshev bounds on ψ and ψ−θ. Splitting the first sum at √x shows that the total mass through x is O(√x). `tail_bound` sums over fourfold shells, whose square roots grow by a factor 2. This gives a single uniform constant for every finite subset above z>0.
* `active_prime` recovers an actual dilation and applies `Paper.not_ramified` to exclude 23. `prime_test` expresses the discrepancy using the prime row with the same finite cutoff as `partial_sum`. `exact_gap` identifies the difference before any inequalities.
* Proposition 25.2, `comparison`. One K>0 works for all regular scales and for every half-open interval in the log dilation band, including zero width. The nonnegative gap is at most Kh/√Z₋. This proves the stated big-O result without using a uniform lower bound on h.
* `scale_cut` and `uniform_comparison` give the sharper comparison on the actual scales. For h>0 the gap is at most Kh/(M b^49) and at most K B/(6 b^50). This uses exp r ≤ b and X=M² b^100. `fixed_estimate` and `fixed_dip` are conditional on a bound for the normalized remainder on just the compact logarithmic support. They supply no estimate on the size of that remainder by themselves.

## Verification

I used the research engine, the prior index for shifted quadratic comparisons, the companion proofs and the shared receipt collection. I checked the loaded import group recorded in `../Intervals/Front.json`, with project `orb-turn-free29-c5d3de824d` and loaded revision `4761b68fa658b332ce2501dd745bfbacbd68d008f88612575b2816a2f957000b`. Each run uses the pinned Lean 4.37.0 release and the ordered project libraries in its adjacent JSON receipt. The check is a single-file elaboration against those artifacts. There is no claim of a fresh replay of transitive imports.

The project-scoped engine audit of `PrimeOrb.TurnExact.exact_discrepancy` (loaded declaration 5035939) reached both `PrimeOrb.TurnExact.countable_values` and `PrimeOrb.TurnExact.exact_test` directly. This local graph cuts at 400 outside declarations and cannot establish independence of external imports.

The full loaded graphs for `PrimeOrb.TurnExact.exact_discrepancy` and `PrimeOrb.TurnLocal.signed_iff` reached 70,157 and 74,563 declarations, respectively. Both reported complete graphs, zero missing entries and the three standard axioms. `Audit.json` records the matching revisions and required paths. These audits concern existing suppliers.

`Inputs.json` records 36 object hashes compared to the first matching paths in the ordered project libraries, the three input manifest pins, and the 14 distinct companion Turn source hashes checked against the corresponding source entries. The manifests mark original import hash verification false. I use the verified working library as an input and make no claims about a clean historical reconstruction.

The original companion `TurnShift.lean` has SHA-256 D55365257C64B8466120B54B6ECC265BE3D02970BC6AB028957AD21D17C797CD and `TurnFlat.lean` has 46DED8462F937C6C3CAF19349BE2BC4DD296050FB4F1D935FC66FA565B971E47. I replayed the proofs in fresh namespaces here because the earlier shift capture differed and the flat proof lacked a matching local artifact in the pinned group.

`Verified.json` records the matching private source hashes, axiom-report counts and captured object receipts for the three accepted files. The 61 printed checks refer to individual declarations, including auxiliary results. The ledger counts three numbered results. I did not formalize the asymptotic construction of extremal bands, the later prime-square asymptotic, or the subsequent explicit-formula estimates here.

