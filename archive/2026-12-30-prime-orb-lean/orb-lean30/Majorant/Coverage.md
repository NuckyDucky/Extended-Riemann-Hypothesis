# §34.1, ClosedIntervals.tex (29–50)

The scope is (ii) through (iv) and the original one-base test. The pole-free strip and its sharp square-root prefix estimate are outside this file. The definitions use the regular Scale q P with t.m=M, t.X=X₀, t.b=b. Every weight is zero when the representation fails or p≤23. The prime condition is the literal integral representation by 2a²+ad+3d². The logarithmic dilation is a real variable.

## Prior and checked inputs

The prior index query PhaseAbel29 returned no match. The direct sources and earlier logs do supply the ingredients. In particular, PhaseAbel29-2.log and PhaseSeries29-3.log each contain four standard reports. The new code specializes or adapts PhaseAdmit29.L, V, V_eq, base_le, V_pos, V_power, PhaseSigned29.represented and wt, PhaseOrdinary29.ordinary, PhaseSeries29.Closed, error, pay, mirror and PhaseAbel29.D, D_step, partial_sum, PrefixBound and series. The proof of series retains the original C≥1 in the conclusion. The earlier SeriesBound only requested C≥0. The panel-specific argument is replaced by an arbitrary finite prime set and a direct integral proof with the actual core.

The Lean engine reference for TurnFront is ../Intervals/Front.json, project orb-turn-free29-c5d3de824d, revision 4761b68fa658b332ce2501dd745bfbacbd68d008f88612575b2816a2f957000b. Probe.json is the Link-Proof response for phase-probe-orb29-d03893e32b, module ProbeBand, revision 8cc1fdec3a3c8d9cde15380f2a421667fd2cfbf0038ada374d6e6c18f665b231. Both.json preserves both library orders at their common unified20 root. Overlap.txt records bytewise SHA256 equality checks for the ten files shared by both private libraries. The imports are historical loaded artifacts. No independent dependency audit or external replay is claimed.

## Quantifiers and boundaries

* PrefixBound (ii) and SeriesBound (iii) each require one d and one C≥1 before every ScaleParams P, eventually in Scale.large 2 P. The scale threshold may depend on P. Nonnegativity and domination are local to the integer interval [L,V]. Discrepancy is tested only from L−1 through V. The Abel induction includes m=n. Both integer endpoints in the sum are included.
* ordinary_sum makes no endpoint conventions on the selection of primes. It fills the closed integer interval between the least and greatest selected prime and uses local nonnegativity. The empty selection is handled separately.
* The passage from u to u⁺ uses M+1≤L and the pointwise factor 1+1/M on that interval. The resulting upper bound c/6+c(b/M)/2 uses the earlier estimate E≤c(b/M)/512. This avoids a separate infinite sum for the denominator correction.
* The integral is over the full width c inside an H component. The signed swap returns a prime interval closed at the lower end and open at the upper end. The bounds on the entire core and H give the required two integer floors, and the strict point lies in the open component segment. The comparison uses log 2≤1.
* Plus q (iv at q) has the quantifiers ∀ P, eventually at q, ∃ v∈log H. The bound is strictly below log q/6 + b/M. The chosen point may change with the scale. The existential base is chosen before the parameters.

## Successful independent section check

Majorant30.lean (SHA256 695398163bd53c36a89e00bcd3b5b05b97405291a58f2487680a907f345950ad) imports only TurnFront with ../Intervals/Front.json. Majorant30-4.log (SHA256 80589975f510d5a67c781ddff685e8a12815d32742b372c60711adb9505fe66b) records Lean 4.37.0, exit 0, twelve reports with propext, Classical.choice and Quot.sound. The only warnings concern tactic sequencing. The namespace is PrimeOrb.Continuous.Majorant.

* Lines 60, 67, 102, 115 and 156 give Closed, error, SeriesBound, D and PrefixBound. partial_sum (123), series (165) prove (ii) ⇒ (iii).
* sqrt_partial (403) and closed_square (455) additionally prove the stronger exponent 2 in the prose after (ii). The induction subtracts 2e/√b from its endpoint term. Its increment absorbs the Abel contribution using 1 ≤ 2(b+1−√b√(b+1)).
* pay (70), ordinary_sum (225), plus_le (262), small_sum (276), ranges (300), Plus (333), local_dip (337), plus_of_series (379) and majorant (391) give (iii) ⇒ (iv). local_dip works on any eligible component, not just the first.
* Prior.sha256 records direct source and log hashes. Majorant30-2.log records the rejected import of ProbeBand alongside TurnFront. The two declare a common name through OrbStrip and TurnClass. Majorant30-3.log is superseded by the clean exit in run 4.

## Arithmetic bridge and integration

Bridge30.lean uses the library order in Both.json. It imports the eight modules listed on lines 1–8, with TurnFront and the lower-level arithmetic imports. The direct ProbeBand import is intentionally absent. The file takes the PerrinMass variant based on TurnScaleBounds, followed by the needed parts of WindingSign, WindingBase and WindingPrice, from work/orb-integrated30/package/research/e9302fe59cc4/verification/orb-turn-free/proofs. The source hashes are in Prior.sha256. This reaches OrbWinding.Price.missing_iff_form at line 605. The prime comparison is adapted from ProbeBand.price_le. The use of reciprocity, reduction and the class-field-theory imports is part of the arithmetic proof.

Integration uses one copy of each common declaration. Matches.json checks literal source inclusion after normalizing line endings for Majorant30 lines 2–398, OrbFront30 lines 21–22, 30–31 and 92, and OrbCoefficients30 lines 172–204. Do not import the two new standalone files together. For a merged check keep the eight imports, the arithmetic proof through line 609, one copy of the Majorant30 namespace, and the original definitions from the Intervals files. The new comparison proofs begin at Bridge30 line 1027 in PrimeOrb.Continuous and line 1123 in PrimeOrb.Continuous.Majorant.

* Majorant.form (1028) and scalar_le (1033) use p>23. test_of_plus (1050) retains the chosen v, uses eventual M>23 and Pullback.escape on every prime of the actual core, and substitutes M=b^J. No change of q is needed. original_one (1067) uses the existential q>1 and all J≥100000. original_two (1072) composes the implication from (ii) through (iii) and (iv) at q=2 to the same test.
* represented_tag (1127), ordinary_coeff (1145) and weight_identity (1158) identify the actual three weights for each prime p>23. prefix_of_sharp (1177) needs an eventual estimate of the stated order for the prescribed coefficients with fixed C≥1. This is a reduction for (i) ⇒ (ii), leaving the analytic prefix estimate to be proved. No uniform estimate on smaller k is needed.

Bridge30.lean SHA256 b54e32d8ceee42fb5e99053cac2e5915d13022d2b76520bed36fecc469cefdd8. Bridge30-3.log SHA256 ff7cd2c086776b02a34ebb0dcd807ccafb3473b1804d12c9f372b55a52de3f12 records a successful exit and 21 standard reports, including ten shared with Majorant30.lean. The single warning concerns an unused tactic combinator. Runs 1 and 2 are superseded drafts. The pole implication from the original one-base test belongs to the separate analytic argument.

Update for §34.1. [Combined check](Sharp.md) supersedes the earlier status. The same-base pole converse now passes and the sharp estimate has been reduced to the explicit formula.
