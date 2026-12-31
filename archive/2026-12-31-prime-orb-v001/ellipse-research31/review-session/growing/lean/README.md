# Fixed-origin weighted energy on the actual grid

[Growing31.lean](Growing31.lean) is in SuperZeta.UnitGrid31 and imports UnitGrid31 through the original [grid pin](../../../../hex-final31/grid/GridPin.json). Put zⱼ = node 1 j and wⱼ = ‖zⱼ‖. The observations are the actual data k = sample k on the nonnegative integers. The operator act P data k is the finite sum of P.coeff i times data (k+i), from i = 0 through P.natDegree.

For every complex polynomial P and positive r, weighted_interval establishes

    1/wᵣ₋₁ ≤ ρ < 1/wᵣ  implies
    ∑ₖ ‖ρᵏ P(E)data(k)‖² is summable  iff  P(zⱼ)=0 for every j<r.

There is no extra residual assumption and no degree restriction. The more general weighted_energy_iff uses ρ ≥ 0, 1 ≤ ρwⱼ for all j<r and ρwᵣ < 1. It covers r=0. The modulus order follows from angle_order. The theorem concerns an infinite sum from a fixed origin. It does not specify a finite stopping rule or tolerance for errors in the observations.

## Argument

* act_mode evaluates the filter on one mode. act_residual then replaces the entire observation by the residual at rank j whenever all earlier nodes are roots of P.
* act_limit applies the actual [Mellin filter limit](../../../../hex-final31/MellinFilter31.lean) with empty shift list to each summand. The response divided by mode j k tends to P(zⱼ). Thus scaleSq P j k tends to ‖P(zⱼ)‖² ‖mode j 0‖².
* term_factor multiplies this normalized square by ((ρwⱼ)²)ᵏ to get the actual weighted square. If ρwⱼ ≥ 1, summability forces the normalized limit to vanish, and mode j 0 is nonzero. Induction handles all j<r including the lower endpoint. At j=r the geometric factor is summable and the normalized sequence is eventually bounded. This yields the converse.

## Evidence

The Night prior located MellinRootPeeling.recover_each_root. The research engine discovery seed MellinFilter31.filter_limit (ID 5312596) led first to upper_re_pos in the read_upper proof. That positivity concerns identifying the decoded root. The needed statement here is the shift limit itself, applied at an empty mask and then along integer heights.

Check1.log and Check2.log are failed drafts. The final [Check3.log](Check3.log) records Lean 4.37 via the shared gate with all nine reports limited to propext, Classical.choice and Quot.sound. The command python -B Verify.py Check3.log validates the 56 pinned library hashes, source and receipt hashes, library order, object and axiom reports. [Verified.json](Verified.json) contains the results and consumer paths. This is a local import check with pinned dependencies, without a new full transitive replay.

## Stability under weighted square-summable errors

[Perturb31.lean](Perturb31.lean) imports the captured Growing31 object. In the same namespace Energy ρ f means summability of the squared norms of ρᵏ f(k). For ρ>0, shifting a weighted sequence forward by i and scaling by a costs the factor ‖a/ρⁱ‖² on the corresponding tail sum. The squared triangle inequality and finite induction extend closure to all polynomials of the shift. Applying this to a perturbation and to its negative proves perturb_iff for arbitrary base sequences and arbitrary polynomials.

The specialization perturbed_interval has the exact same node vanishing criterion for data + g whenever Energy ρ g holds. Every finite change qualifies, even with arbitrarily large individual changes. Consequently control of a specific finite window is distinct from this invariance of the infinite summability test. The assertion does not bound the change in the numerical energy or protect against errors outside the stated weighted space.

The project ID is lean-79d03c6ff3. Perturb1.log pertains to a draft with incomplete per-theorem reports. The final [Perturb2.log](Perturb2.log) has six individual standard-axiom reports and no warnings. Run python -B VerifyPerturb.py Perturb2.log after the base verification for [VerifiedPerturb.json](VerifiedPerturb.json). It rechecks the base proof hashes as well as the new capture and object.
