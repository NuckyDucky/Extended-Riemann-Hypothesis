# The second logarithmic moment at sixth powers and cubes

Lean 4.37.0, namespace E31.PairedArea, using the actual divisor-pair moment M and triangle loop negArea imported through TiltRead31.

* [AreaMemory31](AreaMemory31.lean) extracts the second moment by row. For a prime p, j ≥ 0 and L = log p, rowTwo b (p^(j+2)) equals (2j+1) Λ_b(p^(j+2)) L + 2 a_b(p^(j+2)) L². The proof uses inv_power, the three surviving terms, recurrence and EllipseInverse30.two_back. At powers 23^(k+1), second_23 gives (1−θ)(2k+1) log²23.
* At p ≠ 23, sixth_first and sixth_det give 2(1−θ)L and its negative square. In contrast sixth_second gives 20(1−θ)L² + 12 L ((1−θ)I(p)+2T(p)). At θ = −1, sixth_memory recovers the additional term as 8 L √negArea(−1/2,p).
* [AreaTags31](AreaTags31.lean) proves sixth_classes and sixth_decode. At θ = −1 the second moment divided by L² is 40 for inert, 52 for turn and 64 for principal. The first moment is 4L for all three. The classification uses the actual coefficient pair via joint_values. The inverse formula uses L > 0.
* [AreaCube31](AreaCube31.lean) proves cube_coeff_gap and cube_prime_power. For every prime p, including 23, and positive e, the θ = 1 second moment at (p^e)^3 equals 2 log(p^e) (Λ_false(p)−Λ_true(p)). The first-row difference at the cube vanishes by power_delta. At an unramified prime the trace wheel is 1 at multiples of three, and at 23 both coefficient rows agree. This file makes no assertion for non-prime-powers.

## Verification

The shared checker ran once for each of the three modules using its automatic gate. [Check1](Check1.log), [Tags1](Tags1.log) and [Cube1](Cube1.log) give 11, 2 and 2 axiom reports respectively, all limited to propext, Classical.choice and Quot.sound. Cube1 reports a redundant concluding ring tactic and the deprecated if_false spelling. The checked sources remain unchanged for consumers.

[Verify.py](Verify.py) checks the prior area-lean manifest, the three directly preceding module source and object hashes, and each new source, capture receipt, object and library list. [Verified.json](Verified.json) records the hashes and axiom report names. [ConsumerLibs.json](ConsumerLibs.json) supplies ordered libraries for importing AreaCube31 with the same local pins. The input area-lean revision is 4ff5bfde0448fc70b4cee43ca2389d322bca0f05e428741b235f5b9b66e232ac. These local checks are not a fresh transitive replay.

The Night prior query for PairedArea also found the unrelated LiuAreaEven predicate. The research engine's loaded EllipseInverse30.two_back at revision df595e746e905e7f2916a7ce1ff85922d5399622adf7e1b631a89439768b34ae was queried by discovery, history and equivalents. Its first bridge suggested prime_178481 for the primality premise of E31.Double.two_fixed. That establishes a concrete prime, whereas this argument needs arbitrary prime powers and a second moment. The imported two_back theorem itself is applied in rowTwo_back.
