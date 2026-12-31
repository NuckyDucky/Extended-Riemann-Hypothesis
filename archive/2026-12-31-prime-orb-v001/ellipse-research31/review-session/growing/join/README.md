# One meromorphic continuation and universal recovery

Join31.lean imports Unique31 and UnitDisk31. All names are in SuperZeta.UnitGrid31. Theorem meromorphic_recovery combines the following two conclusions.

* There exists a meromorphic F on the open unit disc such that, throughout a neighborhood of 0, the actual series ∑ data(k) qᵏ has sum F(q).
* For each j there exist 0 < ρ < σ < 1 such that, for every meromorphic K on that disc having the same local series, the inverse square of its circle mean at ρ minus its circle mean at σ, with the subtraction taken before the inverse square, equals upper j.

More precisely, meromorphic_sequence gives a single strictly increasing sequence R(j) in (0,1) tending to 1, independent of K, with

    (circleAverage K 0 (R j) − circleAverage K 0 (R (j+1)))^(−2) = upper j.

The proof of existence selects one admissible radius for each index. The lower bound from the preceding node tends to 1, while all radii are below 1. This is an existence statement and supplies no numerical procedure for locating radii from coefficients. The theorem canonical_mean also proves equality of the averages of K and H for every radius in (0,1), including circles where their point values might differ.

H_meromorphic uses the local agreement H_local and G_meromorphic_disk on a slightly larger disc. Theorem germ_from_hasSum converts genuine local series convergence to the germ needed for uniqueness. The proof uses the prior work on meromorphic uniqueness and the actual local continuation. The search centered on MeromorphicAt.congr produced no cross-project bridge in its bounded snapshot. The direct dependencies are checked below.

## Evidence

Check1.log records the first shared Lean 4.37.0 check with six standard axiom reports and no warnings. Libs.json records the ordered inputs using the identical Observed31 suffix. Verify.py checked receipt and artifact hashes and identities. Verified.json records receipt d302802a253d37db24f1f306c15ecdbb33111f19f1395b403b30bacda5f323e1. Join31-State.json records project join-ac5e87edf4, matched and current at loaded revision 8acecce4cf1960a09976f10009bdd0aab2d3aa4afb4e152685b3a5ca08b7fffd.

Audits.json gives all six full audits with zero missing, complete graphs and both axiom policies passing. The meromorphic_recovery audit reached 59,400 declarations. JointPaths.json confirms H_local, G_meromorphic_disk, mean_unique_on, mean_difference, the codiscrete circle congruence and meromorphic order propagation. No sorryAx path was found. This evidence concerns loaded inputs and does not include an independent rebuild of the entire import closure.
