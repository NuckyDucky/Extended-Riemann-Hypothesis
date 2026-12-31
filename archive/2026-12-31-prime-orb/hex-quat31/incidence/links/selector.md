# Restoring the ordered sign

In [the slot table](../README.md) add d=175 to slot b. Both d=−5 and 175 are 13 mod 18, with h=2 and slope 2 mod 9. Their primes 73 and 92233 are both 1 mod 36. For p=m²+n² take 0<m<n. Order the two ideals by z=m+ni first, then its conjugate. This convention is intrinsic modulo units because Im(z⁴)=4mn(m²−n²)<0 and conjugation reverses that sign.

| p | m,n | ordered root counts | G,D |
|---|---|---|---|
|73|3,8|0,2|0,−1|
|92233|168,253|2,0|0,+1|

Hence a fixed slot, agreement bit and choice of negative fourth imaginary part cannot predict the first sign. With known p, the fourth imaginary sign of an **observed Gaussian generator** selects one of the two factors. There is no identification here with the fourth angular moment of the −23 ellipse. Averaging conjugates before reading kills this orientation signal.

[selector.py](selector.py) passed with assertions, testing the 18 table witnesses, 92233, 13, 37, 41 and 457. It checks primality, unique ordered sum of squares, both full branch root counts at r=−m/(±n), and the conductor formula on all four associates. The two exceptional pairs were (0,+1) and (−1,0) in signs.

## Prior

Paths below are under L37/revision-work. The decisive written argument in archive/2026-11-20-dedekind-phase-v001/README.md:65–95 identifies the sign with the product of Legendre readings of m+tn at (q,t)=(41,32),(457,109),(1414835497,516876951), via squarefree conductor and ray classes. Each q is 1 mod 8, so a unit rotation changes none. docs/proofs/marked-gaussian-direction.md:9–23 gives the bounded prime resolution error < arcsin(1/X)/2 at norm ≤ X and warns that multiplication by (73) preserves direction but flips the sign on coprime general ideals.

In stable-ports/lean/SuperZeta/FieldWeights.lean, residue_from_generator and mark_symmetries fix the reduction. conductor_norm_product supplies the product only. Identification with local splitting above is written evidence. At erh437 d5ae7949103f0147ef65308906aa8228525d6e9a524d36320c08011b0071d2fb the full audit of norm_only_fails found root_counts_73, complete with zero missing. Discovery gave no cross-project bridge. A same-type integer function is insufficient.

## Painting

work/orb-lean31/AngularPaint31/AngularPaint31.lean:58–110, lib-angularpaint31-29dcbb43c9 at e87bd964907d49745b6fa6899c7bc7571c79ffa987d0d5f4edb674c8029abdb3. Full audit squared → weighted value-only, 17123 reached, zero missing, standard axioms, 30 back edges reported. weighted supplies the real projection lower bound for nonnegative weights and N>0. squared needs N≥2 for nonnegative cosine, sum positivity and Re≤norm before squaring. Both six and twelve use squared directly, weighted transitively, full audits zero missing. No second direct weighted consumer established. No replay. Picking a rotation of each oriented input presupposes those inputs and cannot unmix a slot after cancellation.
