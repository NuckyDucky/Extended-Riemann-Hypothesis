# Exact patch expansion by transmitting states

**GOOD NEWS**  [Broadcast.small](PrimeOrbBroadcastExpansion29.lean) proves \(\mathrm{CanExpand}(K,M,L,H,w)\) for every \(K\le1002\), with no conditions on the other parameters. The construction also works for any \(K\) if \(L\le M\) or \(H=0\) or \(w=0\). [Broadcast.price_window](PrimeOrbBroadcastWitness29.lean) gives an exact criterion for late failures at \(M=12000K+3\).

## Elementary construction

[Broadcast.disk](PrimeOrbBroadcast29.lean) uses a chain of \(s+2\le3s\) nodes for \(s>0\). An internal label passes unchanged from one end to the other, emitting the prescribed signal at each leg. Only one endpoint supplies a signed weight. PatchNetwork grafts give the actual disk, and the identity holds on arbitrary natural signals.

[Broadcast.build](PrimeOrbBroadcastExpansion29.lean) keeps exactly the internally compatible states with nonzero product weight. If their number is at most \(2^{d+b}\), embed them in the product of a \(d\)-bit list index and a \(b\)-bit disk label. Pad unused states with weight zero. One disk for each index has exponent zero, so \(d\le2w\) and \(b=1000w\) suffice. In particular \(K\le1000\) needs only one disk and \(K\le1002\) uses at most the allowed \(2^{2w}\). These two extra vertices consume the two bits per width in the list allowance. The wider cap applies directly at exponent zero when the narrow condition is vacuous.

## Summing before encoding

[Broadcast.grouped](PrimeOrbBroadcastGrouping29.lean) works at larger sizes by transmitting only boundary words with nonzero net coefficient. In a patch with \(v\) vertices, the absolute value of every coefficient is at most \(2^{wv}\). Signed binary digits from the existing PatchDecoder give \(wv+1\) layers of disks with exponents from zero to \(wv\). If \(v\le H+M\), a sufficient bound at any \(d\) is
\[
  |\mathop{\mathrm{supp}}\nolimits Z|\le2^{1000w+d},\qquad
  (wv+1)2^d\le2^{2w}.
\]
Here \(Z\) is the exact partition function. Restrict one realizing state for each word to its vertices incident to designated legs. Distinct words have distinct restrictions, giving at most \(2^{wb}\) words when \(b\) distinct vertices touch the legs.

## What failure would require

For \(w\ge\max(4,K+1)\), \(wK+1\le w^2\le 2^w\). Suppose \(K\le H+M\), automatic for the stated price. [Broadcast.iff_large](PrimeOrbBroadcastWitness29.lean) proves that failure is equivalent to the existence of a **single failing patch** with all these properties.

- It has at least 1,003 vertices, at least 1,002 of them incident to designated legs.
- More than \(2^{1002w}\) internally compatible states have nonzero weight.
- More than \(2^{1001w}\) distinct boundary words have nonzero net value.
- The final bound strengthens to more than \(2^{1000w+d}\) for every \(d\) satisfying \((wv+1)2^d\le2^{2w}\).

The criterion retains failure of the actual expansion on that patch. These size properties alone do not imply failure. The construction does not use injectivity of the legs or the assumption that each designated dart is fixed. Both assumptions are retained when extracting a failing patch from the original specification.

## Local verification

`Base.json` records the starting sources and objects. `Receipts.json` verifies SHA-256 and ordered library lists for all five focused Lean 4.37 checks. Successful logs cover the [chain](../../../../../reports/orb-phase2-29/depth/fixedleg/broadcast/PrimeOrbBroadcast29-2.log), [list](../../../../../reports/orb-phase2-29/depth/fixedleg/broadcast/PrimeOrbBroadcastExpansion29-2.log), [grouping](../../../../../reports/orb-phase2-29/depth/fixedleg/broadcast/PrimeOrbBroadcastGrouping29-1.log), [witness](../../../../../reports/orb-phase2-29/depth/fixedleg/broadcast/PrimeOrbBroadcastWitness29-2.log) and audit. The grouping log reports the deprecated spelling of an integer cast lemma.

The [full Lean traversal](PrimeOrbBroadcastAudit29.lean) reaches 11,492 declarations from the elementary failure bounds and 11,666 from the strengthened price window, including roots. Both have zero missing declarations. The grouped route reaches the signed digit decomposition, the elementary route does not. Both exclude polygon descent, decoded thinness, schedules, arithmetic endpoints and the placeholder axiom. Printed axioms are confined to `propext`, `Classical.choice` and `Quot.sound`. These checks reuse the shared environment.
