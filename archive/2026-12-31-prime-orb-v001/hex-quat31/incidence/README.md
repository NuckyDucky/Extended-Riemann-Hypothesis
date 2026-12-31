# Six slots and Gaussian branch signs

[Finite verifier](Check.py) · [Branch polynomial](../../grand-rh-publish/lean/SuperZeta/FieldWeights.lean#L85) · [Slot convention](../../hex-final31/Fibers.md#L3) · [Physical readings](../../phase-common29/README.md#L36)

Run `python -B Check.py` with assertions enabled. This is a finite integer test, with no fresh Lean compilation. The original Gaussian cases at 37 and 73 are loaded under SuperZeta.FieldWeights in erh437 at revision d5ae7949103f0147ef65308906aa8228525d6e9a524d36320c08011b0071d2fb.

## Fixed first coordinate

Use the discriminant −23 forms \(Q_0(h,d)=h^2+hd+6d^2\) and \(Q_1(h,d)=2h^2+hd+3d^2\). Choose \(h=2\), so \(p=8+2d+3d^2\). The slot at slope \(r\) satisfies \(d=2r\bmod 9\). The three entries of each row share the same \(d\bmod18\) and \(p\bmod36\).

For each of the two roots \(u^2=-1\bmod p\), count roots of
\[
 (310+930u)x^2+(-579-366u)x+277-1318u=0\bmod p.
\]
Subtract one from each count. The signs in the columns are unordered. Each cell gives \((d,p)\).

|Slot|Slope|d mod 18|p mod 36|− −|Mixed|+ +|
|---|---:|---:|---:|---:|---:|---:|
|a|8|7|25|(25, 1933)|(−11, 349)|(−83, 20509)|
|b|2|13|1|(−131, 51229)|(−5, 73)|(13, 541)|
|c|14|1|13|(−53, 8329)|(19, 1129)|(−35, 3613)|
|o|6|3|5|(21, 1373)|(−15, 653)|(−69, 14153)|
|z|12|15|29|(−3, 29)|(123, 45641)|(−39, 4493)|
|k|0|9|17|(−117, 40841)|(45, 6173)|(−9, 233)|

The verifier enumerates the two forms via \(4Cp=(2Ch+d)^2+23d^2\), \(C=1,2\), checks primality and the absence of cubic roots, enumerates both branch root counts and checks the discriminants independently. At 37 the Gaussian root counts are \(2,2\), the cubic \(x^3-x-1\) has root 13, and neither ellipse represents 37. At 73 the Gaussian counts are \(0,2\), and \(Q_1(2,-5)=73\). At 127 the same norm residue modulo nine as 73 gives a different slope. No Gaussian sign pair is assigned at 127.

## Exceptional primes and the two marks

The [split product identity](../../orb-lean31/Compare31/LocalQuartic31.lean#L243) gives the product of the two discriminant signs as the Legendre symbol of
\[
5045155^2+1027708^2=26509772707289=41\cdot457\cdot1414835497.
\]
At a good split prime the product determines whether the two signs agree. It does not distinguish ++ from −−. For \(G=(s_1+s_2)/2,\ D=(s_1-s_2)/2\), the squared weights are \((1+\chi)/2\) and \((1-\chi)/2\), respectively, for this product character \(\chi\).

The original slot-o witness \(41=Q_1(2,3)\) gives two roots at \(i=9\) and one repeated root at \(i=32\). Its signs are \(+1,0\), so \(G^2+D^2=1/2\). It remains a valid slot witness but fails the unit-sign hypotheses of [two_marks](../../orb-lean31/Mixed31/Signed31.lean#L450). At 457 the pattern is \(0,-1\). Also \(31\) divides both terms of the leading coefficient and is Gaussian inert. None of the 18 table witnesses is exceptional. The finite verifier checks every listed sign product, both repeated-root examples and the leading coefficient restriction.

## Implications for an estimate

The slot and these residues cannot determine the Gaussian signs. No frequency, equidistribution or cancellation claim follows. A test that uses both signs must keep the two labeled branches until the desired projection. The −23 turn indicator, the signed Gaussian average and the sum of the two branch root counts are three different weights. At 73 they give 1, 0 and 2 respectively. A prime split in the Gaussian plane is an extra condition. Any full prime bound must account for the rest.

For slot totals \(v\), the opposite pair gives \(M=(1,1,1)\cdot(R+R')/2\). The centered contrasts ignore \(v\mapsto v+t\mathbf1\) even though \(M\) moves by \(6t\). This linear test does not claim the shifted totals form a prime window. If phases can be selected only once per slot, then opposite signed contributions within a slot remain opposite after the same rotation. An adaptive per-prime choice requires its own source of readings and a comparison back to the original weight.

The first analytic test is the [signed dilation average](../../ellipse-research31/long/Receiver.md#L44). Compare the sum after removing the Gaussian labels with the unmarked sum at identical starts, signs and weights. Preserve the distinction between the existence of one good dilation and [every sampled trial](../../phase-shared29/PhaseTargets29.lean#L21). Stop if the only new estimate controls a rephased norm or assumes the common mass. No claim of a new uniform prime bound.
