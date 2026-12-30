# Real-axis nonvanishing for the quadratic subfield

Target in WindowChoice.tex:224–234. This is the zero exclusion for F, the discriminant −23 quadratic subfield. No assertion about the residue for K, the pole of the comparison function, or the rest of the Landau argument is included.

The common theorem uses OAI IsContinuation K g, where the function g clears the pole. On z≠1 its associated meromorphicZeta g is g(z)/(z−1). Analyticity and the right half-plane equality give ArtinPrimitiveRootsConjecture.IsDedekindZeta K (meromorphicZeta g). By uniqueness (FieldTarget.lean:36) that function agrees pointwise with mixedThetaContinuation K away from 1. This supplies exactly the normalization required in the proof.

The alternate analytic input is a signed theta estimate. It proves the stronger region 0 < Re z < 1 and |Im z| ≤ 7/6. A zero of g would give a zero of the Dedekind continuation, hence a zero of the signed base reading, contradicting its real part ≤ −3/13. This bypasses any appeal to an unproved Riemann hypothesis. It does not reproduce the elementary Legendre-series calculation.

Source trail under L37/revision-work/validation/dottie-score/dedekind-mixed-theta:

* DedekindMixedThetaSignedRings.lean:19,39 identifies the Dedekind continuation and its signed zeros.
* DedekindDiscriminant23DottieReading.lean:200,221 bounds the total fold by 216/143, the pole factor by 11/6 and the resulting real part by (11/6)(216/143)−3=−3/13.
* DedekindDiscriminant23CompletedProduct.lean:195 supplies the completed base identity. The proof does not use the sextic nonvanishing result or a zero-line hypothesis.
* DedekindDiscriminant23DirichletReduction.lean gives an embedding and conditional RH reductions. Those conditional results are not used.

The search included the historical Night index for discriminant23QuadraticSubfield, live437 exact-name search, the signed-reading sources and DyadicSign.lean. The selected supplier is in unified20. This is a local compiler check of named results, without a fresh audit of every transitive dependency.

Lean 4.37.0 accepted Quadratic30.lean using Check-SharedLean.ps1 and the two project_libs from ../Intervals/Front.json in the given order. Imports are DedekindDiscriminant23DottieReading and OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta. Quadratic30-1.log includes #check on the requested target, and #print axioms for both PrimeOrb.Continuous.quadratic_band and PrimeOrb.Continuous.quadratic_nonzero. Both use only propext, Classical.choice and Quot.sound. Exit 0. See Evidence.json for exact hashes and input order.
