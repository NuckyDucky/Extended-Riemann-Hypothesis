# Slot o and the two Hasse charts

The same ordered pair (2,3) serves twice. It has Q₁(2,3)=41 and slope 3/2=6 mod 9 in [the incidence convention](../README.md). Its affine quartic coordinate is the **reciprocal** 2/3=28 mod 41. This lies on the simple Gaussian branch. The old cover already supplies a second chart, 51/26=13 mod 41, hitting exactly the repeated branch.

[HasseCover.lean 49–90](../../../../L37/revision-work/stable-ports/lean/SuperZeta/HasseCover.lean#L49) gives F(51,26)=7414²·5·41·101 and F(2,3)=5²·41·101·1033. Both fixed values have valuation one at 41 and 101. The cover takes (9,5) instead for each prime to solve y²=F. The complementary question F(x,1)=0 distinguishes these cases.

|p|chart|x mod p|all lifts mod p²|
|---|---|---|---|
|41|51/26|13|none|
|41|2/3|28|110|
|101|both|68|5219|

The determinant 51·3−26·2=101 explains the collision at 101. Thus identical squareclass obstructions on these two fixed charts can mask either two different branches or a single simple root. [Finite verifier](exception.py) enumerates every lift and the branch roots. At 41, F(13+41t,1) ≡ 6·41 mod 41² for all t by the vanishing derivative. No point y²=F even survives mod 41² in that disk. The simple root 28 admits a lift with y=0. At 23 the old repeated residue 4 has all 23 lifts through 529 and none through 23³. A repeated residue alone gives no lifting rule.

[FieldWeights.lean 85–114,184–189](../../../grand-rh-publish/lean/SuperZeta/FieldWeights.lean#L85) factors F and identifies the conductor branch. For i=9 and 32 the roots are {8,28} and {13}. For i=109 and 348 at 457 they are {40} and ∅. The conductor product vanishes in both cases. Keep the surviving sign AND the branch order. With (G,D)=((a+b)/2,(a−b)/2) and a²+b²=1, isolated signed readings (Y,Z)=c(G,D) give c=2(GY+DZ), energy c²/2, inverse norm √2. At 41 in the stated order c=Y+Z. At 457 c=Z−Y. A missing sign here means an actual zero. An unknown surviving orientation confounds c with −c. This rule needs isolation or an equivalent linear inversion before decoding. The two separate unit assumptions of [two_marks](../../../orb-lean31/Mixed31/Signed31.lean#L450) fail even after rescaling. Use [joint](../../../orb-lean31/Mixed31/Signed31.lean#L418) directly with x=cG, y=cD, w=c²/2 on exceptional terms and w=c² on good ones. Its spacing and harmonic length assumptions still apply. This retains 3L/(16(L−1)) times the exceptional sum of squares plus twice that factor on the good terms in the same harmonic. No analytic cancellation follows.

## Indexed check

erh437 d5ae7949103f0147ef65308906aa8228525d6e9a524d36320c08011b0071d2fb has four_charts_cover 2577279 and branch_product 2573610. These are mathematical leads. No loaded application connecting the separate definitions is asserted.

[QuarticLift31.lean 24–55](../../../orb-lean31/QuarticLift31/QuarticLift31.lean#L24) under lib-quarticlift31-4d02fa877a revision 09055fdce3e426a95b5d6721b33f4319a201067849c819577d2ae27afaf54d0c, source 567f5e54e71e1a7f608365349faf625ad2413873940c0f8be6ce6f77eccfbb20, null group. Workflow matched. Both frozen full audits on graph c8a4908f1c86e45565cbe1bb029689b1ca1994301998ba7aa18feac9385195fa found red directly, reached 3099 and 3101, complete with zero missing and three standard axioms, 30 back edges reported each. No fresh replay. In base_int, red converts both integer divisibilities to ZMod 23 equalities. Cast normalization, sub_eq_zero and base finish the equivalence. In residual_int the same red converts the negated divisibility of remQ. Cast normalization and residual rule out the final lift. Second consumer leanref-fb54966387dc1fcf21f9f35a3d96a35a40ee7d6e994fe52f000000000051239d.


