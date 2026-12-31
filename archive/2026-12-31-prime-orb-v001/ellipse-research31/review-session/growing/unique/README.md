# Uniqueness of the circle data

Unique31.lean imports Observed31 and Mathlib.Analysis.Meromorphic.Order. All names are in SuperZeta.UnitGrid31.

Theorem mean_unique_on proves that two meromorphic functions on a preconnected set agreeing on one punctured germ have identical averages on every nonzero-radius circle contained in that set. The difference has infinite meromorphic order at the germ. Propagation of that order yields agreement on punctured neighborhoods of every point on the circle. Real.circleAverage_congr_codiscreteWithin allows the possible exceptional values. There is no assertion of pointwise equality at poles or isolated modified values.

Theorem G_meromorphic_disk treats the finite rational pieces by closure of meromorphic functions under sums and quotients. The remainder power series is analytic inside each disc with R ‖node 1 r‖ < 1. G_germ uses coherence back to G 0 near the origin. For any continuation K meromorphic on the unit disc with the prescribed coefficient germ, continuation_mean identifies the average with that of G r on every admissible radius. Theorems continuation_difference and continuation_root recover the amplitude and upper root respectively. Theorem continuation_two_circles allows the radii to be chosen before the continuation.

## Verification

Shared Lean 4.37.0 Check1.log gives eight standard axiom reports and no warnings. Verify.py checks the source, receipt, library order and immutable object hashes and identities. Verified.json records build pin 60b45d868936f63b2133d6f20e0067fd1ade0067fa43467c4ad77fe6baf94889. Project unique-e28bf27401 has matched loaded revision 6e03654d5960e1ffc3c5453e11e1ed3da17ec87b171887cf0d38664d4ba9dd83. All eight full audits in Audits.json were complete, with both axiom checks passing and zero missing. The top result reaches 59,372 declarations. The graph reflects loaded inputs, without a new transitive rebuild.

The first loaded bridge led to PrimeOrb.Landau.Right.inside and the filter inclusion argument for an exponential-integrability set. This does not propagate meromorphic equality. The scout found the appropriate argument in L37/native31/lib/DedekindZetaZeroFree/Analysis/MeromorphicGermUniqueness.lean. The present proof uses the Mathlib order theorem directly with a punctured germ, then restricts to the circle.
