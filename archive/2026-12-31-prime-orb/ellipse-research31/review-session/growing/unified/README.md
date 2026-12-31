# One function on the open unit disk

[Unified31](Unified31.lean) defines H(q) by taking Gᵣ(q) for the least index with ‖q‖ ‖node 1 r‖ < 1, with zero as a default when none exists. By G_coherent every eligible index gives the same value. The strict inequality persists on a neighborhood. Thus H_eq_G and H_germ supply pointwise and local agreement.

The single theorem SuperZeta.UnitGrid31.unified_recovery proves all three statements about the same function.

1. In a neighborhood of zero the series with actual grid coefficients data k and powers qᵏ has sum H(q).
2. Each disk above has pointwise agreement with Gᵣ.
3. For each j there are ordered radii 0 < ρ < σ satisfying the two annulus conditions. The difference of means of H there, raised to integer power −2, equals upper j. This also holds after adding the same series with coefficients e(k) whenever the sum of ‖e(k)‖ σᵏ converges. The radii are chosen before the error sequence.

[UnitDisk31](UnitDisk31.lean) proves H_local on the entire open unit disk. The positive real part x of the j-th upper root satisfies x ≥ j+1 and, for j ≥ 1, the imaginary part y is at most log(3x). Hence y/x tends to zero. The right-half-plane arctangent formula gives angle_limit and exponentiating twice this angle gives modulus_limit, with limiting node modulus one. For any ‖q‖ < 1 an eligible index therefore exists. The arbitrary default never enters this disk.

The proof uses Lean's total division at poles. The strict annulus inequalities keep every integration circle away from poles. Meromorphicity and uniqueness are separate from these local agreement and exact recovery results. No finite-sample extrapolation guarantee follows here.

## Verification

Project unified-7b4c066aca. The discovery seed G_coherent (ID 5317068) came from lib-mean-7c9d9bcd25. Its first engine bridge supplies upper_re_pos to read_upper for decoding. Agreement of the disk formulas uses G_coherent itself with Nat.find_min' and Nat.find_spec. History, equivalents and the prior index were consulted without making a novelty claim.

The gated Lean 4.37 runs [Check1](Check1.log) and [Disk1](Disk1.log) report six and five declarations respectively with only propext, Classical.choice and Quot.sound. The first reports one deprecated spelling dif_pos. Use python -B Verify.py Check1.log and python -B VerifyDisk.py Disk1.log to reproduce [Verified](Verified.json) and [VerifiedDisk](VerifiedDisk.json). They check the original grid manifest and 56 library files, the imported [mean captures](../mean/VerifiedAll.json), source and object hashes, ordered libraries and axiom reports. [ConsumerLibs](ConsumerLibs.json) supplies import UnitDisk31 with its ordered local paths. No fresh transitive replay is claimed.
