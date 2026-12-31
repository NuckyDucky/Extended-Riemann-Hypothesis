# Part VIII §§118–125

Paper sources under ../../orb-integrated30/source at 8c0a563b1111f17ba8d343f4310eec0736c9bdf8. Local Lean 4.37.0 preflight and single-file Check-SharedLean.ps1, with stable Mathlib imports only. Accepted log names below. Earlier numbered logs with errors are drafts.

The five standalone Lean files have 47 axiom reports. See [the analytic branch extension](Branch.md) for the sharper results in §119. See Evidence.tsv for hashes and accepted logs. This is verification of the named statements in the local compiler, without an independent transitive graph replay.

## Quantization.tex

* §118, lines 629–721. No claim of reproducing the tables, high-order series comparisons or numerical Fatou tests.
* §119, Hypothesis 119.1, lines 749–769 is an assumption. No orbit selection, limiting fixed point or return construction here.
* Proposition 119.2, lines 771–803. OrbReturns30.frozen (Returns30.lean:21) checks the stationary Taylor coefficient with an explicit quadratic remainder. OrbReturns30.displacement (:55) checks p²Δ → 4π²/κ from t²=κΔ, the cleared phase identity and shift/p → 0. This last hypothesis is the normalized consequence of bounded shift and diverging periods. No all-orders implicit-function proof.
* Proposition 119.3 and Remark 119.4, lines 805–854, equation 421. OrbReturns30.moving (:11) solves the moving stationary equation with H=J₀″>0, A=J₁′, B=J₁, x=θ−θⱼ. Inputs substitute E=t²+t⁴e, E^(3/2)=t³+t⁵w, partials Hx+AE+t⁴R and B+t²S. The output has cubic coefficient B₃−B/(πH) and an explicit t⁴ remainder, including the clock tail t⁴T. The identity is exact for arbitrary values of the remainder variables. Turning it into an O(t⁴) estimate requires bounds on them, including control of x. Those estimates are not assumed proved.
* §119.1, lines 881–900. OrbReturns30.branch (:28) proves the odd-period floor and shift iff, including θ=1 and excluding θ=−1. OrbExits30.periods (Exits30.lean:107) proves equation 423 from the specified inverse-log sum and signed difference with r=1/√E. No choice of logarithm branch or slope error estimate.
* Returns30-2.log contains five standard axiom reports and exit 0. There is one unused tactic warning at line 73. Imports Trigonometric.Basic, FieldSimp, Linarith, Ring.

## Exits.tex

* Lines 17–26 equation 424, OrbReturns30.lattice (Returns30.lean:40) checks both fractional parts for 0<θ<1 with arbitrary integer representatives.
* Proposition 120.1, lines 31–42. OrbExits30.ratio, translate, intrinsic, complete (Exits30.lean:12,16,22,94) give invariance, multiplicativity for differences and the converse modulo integers. deck (:26) checks the oriented canonical representative and exact negative real exponential ratio from an affine half-step squaring to translation by one and an integer lift. halfLoop (:49) proves the product, imaginary equality 426 and real class, given period coordinates and half-step real class. Assumes a common chart, does not construct it.
* Remark 120.2, lines 63–71 is numerical. No extrapolation or chamber survey certified.
* Proposition 120.3, lines 81–89. OrbExits30.Pair, forward, backward (:61,63,72) give both directions for chosen logarithms U,V and opposite exponential preimages. Existence and exhaustiveness of branch indices k,m remain external.
* Proposition 120.4, lines 90–96 equation 428. OrbExits30.locus (:80) checks the iff for any chosen U,V satisfying the two branch equations at ∓μ/L. The multiplier is expressed as −L²exp(U)exp(V). Its identification with the dynamical derivative is external. Later numerical and analytic examples in this section are outside this check.
* Exits30-3.log contains eleven standard axiom reports and exit 0. Imports Complex.Log, FieldSimp, Linarith, Ring.

## Measurements and open questions

§121 Quantization.tex:913 onward and §§122–123 Profiles.tex are measurements and hypotheses, including 123.1 and 123.2. No fit or analytic deformation certified. Offset.tex:26–33 complementary translation cancellation is OrbExits30.complement (:58). §§124–125 Offset.tex:35 onward are open questions and scope statements.

## Discovery

Consulted engine guide and RateAnalytic stats, live437 revision 6c6c7ba1b2ac4c67177182e89e60d77738c57b0b845447ba709240e37f4c7d35. The frozenPhase lookup gave unrelated arithmetic sampling, Night prior moving return gave no exact match and Lambert returned unrelated Lambert sums. Checked proof-library and recovery notes plus local Lean name searches. No old proof or receipt used to certify these results. This is a scoped search, with no claim of novelty or absence of stronger earlier work.

## Formal coefficients and limiting profiles

* §118, Quantization.tex:629–646 and :678–684. OrbFormal30.table (Formal30.lean:106) checks the eight printed quotient and exact 2-adic valuation identities by kernel reduction. This does not derive the denominators themselves. OrbFormal30.recurrence (:69) derives the recurrence from the coefficient equation of XΦh′=νXΦ′h with Φ₀=1 already substituted.
* §§119.2–119.3, Quantization.tex:790–840. OrbImplicit30.exists_unique (:172) constructs a unique solution coefficient by coefficient, for a fixed phase at degree zero, with diagonal H ≠ 0 and arbitrary dependence on lower coefficients. OrbImplicit30.first_difference (:199) proves equality through degree 2 and the cubic difference −G₀/(πH) from the three-degree delay. G n receives n coefficients and outputs the coefficient of degree n−1 of ∂EJ. In particular G 1 on the constant prefix is J₁(θⱼ). The series operate in v=√E. The model takes as input the triangular form of the scalar stationary equation after eliminating the periodic point.
* Proposition 119.3, Quantization.tex:830–840. OrbFormal30.separate and odd_criterion (:17,38) prove the even-phase iff constant-minimum test for evaluations of the two partials at E=v². Assumptions include parity on even substitutions, stationarity, uniqueness at the given constant term and the coefficient chain rule along the frozen solution. OrbFormal30.clock (:82) transfers equality of the odd coefficients with those of the local clock to phase evenness via a unit triangular odd-degree coefficient formula. Extraction of that formula from formal composition with a specified odd coordinate remains external.
* Profiles.tex:48–55, §123. OrbFormal30.variation (:121) derives the pointwise p²/(4π²) limit from the normalized scale and convergent difference quotient for nonzero E. OrbFormal30.envelope (:135) proves the derivative of the minimum equals the partial E derivative for a differentiable selection, a differentiable joint profile, and an interior local minimum. No analytic deformation or convergence of derivatives certified.
* Formal30 imports Trigonometric.Basic, Linarith, FieldSimp, LocalExtr.Basic, Deriv.Prod, Deriv.Comp.

* **Combined criterion.** OrbImplicit30.frozen_even, moving_iff and criterion (Formal30.lean:244,266,294) discharge the frozen parity and both uniqueness requirements from the lower-coefficient model. Assumptions left are H ≠ 0, vanishing of odd lower terms on even prefixes, parity of ∂EJ on even series, the two recurrence solutions (provided by exists_unique), and the chain rule on the frozen branch. Existence and uniqueness are on the fixed constant term. H1 and the analytic passage from the actual return to these coefficients remain external.
* Formal30-4.log contains twelve successful reports and exit 0. The table uses propext only. All others use propext, Classical.choice and Quot.sound. One unused tactic warning at :311. The previous source snapshots in .txt are superseded.

## Derivative at fixed period

* Quantization.tex:815–823 (422), :901–909. OrbStationary30.speed (Stationary30.lean:13) differentiates the inverse clock 2π/(p−θ) and gives t²/(2π). OrbStationary30.critical (:22) derives (422) from a local minimum in θ and the Fréchet derivative of J at (E,θ), using E=(2π/(p−θ))². The factor in Lean is (2π/(p−θ))³/π, which represents E^(3/2)/π on the positive clock branch. No higher regularity needed here. Transport of the minimum from y to θ is external.
* Stationary30-2.log contains two standard reports and exit 0. Imports Trigonometric.Basic, LocalExtr.Basic, Deriv.Prod, Deriv.Inv, Deriv.Pow, FieldSimp and Ring.




