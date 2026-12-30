# Arithmetic of two intersecting strips

## Checked interfaces

* [PrimeOrb.Halves.schedule](PrimeOrbHalves29.lean) assumes `2*r+52 ≤ 3*w` and uses an interior gap with `w+8 ≤ 2*i`, `i+5 ≤ w`. [PrimeOrb.Halves.tight](PrimeOrbHalves29.lean) needs only `2*r+25 ≤ 3*w`. Each gives `Fits v w ∨ Fits (fun j => w-v j) w`, including positive integral m at most N and the two requested 95/100 and 199/100 bounds.
* [PrimeOrb.Eighths.schedule](PrimeOrbEighths29.lean) assumes `5*r+97 ≤ 8*w`. It gives the same disjunction with 995/1000 and 1999/1000. The orientation, the order of the arguments and the two comparisons match the three-halves result.
* [PrimeOrb.Flags.p and q](PrimeOrbFlagSplit29.lean) use `i < v j` and `v j ≤ i` respectively. Both inputs use all of `Fin r` with `∀ j, v j ≤ w`.

The exact checked paths are in HalvesLibraries and EighthsLibraries. They use the same ordered list of five libraries. To import a final module, append the capture directory of its checked object. The [three-halves](../../../../reports/orb-phase2-29/simultaneous/flags/PrimeOrbHalves29-1.log) and [eight-fifths](../../../../reports/orb-phase2-29/simultaneous/flags/PrimeOrbEighths29-1.log) checks returned only the standard three axioms.

## Review of the two strips

The [derivation](../../TwoFlags.md) checks out in the prepended order. [Frame](../../PrimeOrbFrame29.lean) gives \(x_j(c_k)=0\) for \(j<k\). In the first survival case choose the last nonzero Y row. The Y terms in the reflected factorization then see a forbidden right letter at or above their own index. Every X term dies by the common kernel. In the second case all Y rows vanish. Choose the **last** surviving G row, say k. The earlier X terms vanish at its pivot. All later G rows vanish identically. Every potentially nonzero G row has index \(j\le k\) and the corresponding triangular equation in [FlagBox](../../PrimeOrbFlagBox29.lean) annihilates its pairing with \(B_i(\cdot,c_k)\). The zero entries of G on designated letters in [the mask](../../PrimeOrbStrips29.lean) make Y directly visible. No inverse of the pivot matrix enters either case. The displayed equation and height counts are sufficient.

For 995/1000, take b = 398. Then (b+2)·995 = 1000b. For 1999/1000, h = 1999·403 = 805597 suffices because (h+b+5)·1999 = 2000h. The final height exponent in the given argument is h+b+2 = 805997. These are written numerical consequences. This directory proves the width arithmetic separately from the strip argument.

## Larger slopes and smaller heights

[HighSides](PrimeOrbHighSides29.lean) and [Eighteenths](PrimeOrbEighteenths29.lean) give the same 995/1000 and 1999/1000 comparisons under \(11r+361\le18w\). For the three slopes choose \((A,B)=(2,6),(5,16),(11,36)\) respectively. Maximize
\[
  A|S|^2+c|S|-B\sum_{j\in S}v_j.
\]
Divide \(2A|S|+c=Bi+a\) with \(0<a<B\). The two odd tilts \(c=Be+1\) and \(B(e+u+1)+1\) ensure an interior gap in one orientation when \(2Ar+B(2e+u+1)+2\le Bw\). In fact the cardinality of a maximizing set cannot decrease as the tilt increases, so the second gap advances by at least \(u+1\). Use that gap if it satisfies \(w+u\le2i\), and otherwise reflect the first. Either selection gives \(i+e+1\le w\).

The [split](PrimeOrbFlagSplit29.lean) controls all subsets of either side by \(An^2\le B\sum d_j+an\) with phase \(a\) on the left and \(B-a\) on the right. Consequently
\[
 T(h)=\sum_j\max(h-d_j,0)\le
 \left\lfloor\frac{(Bh+a)^2}{4AB}\right\rfloor,\qquad AT(1)\le a .
\]
Apply the subset constraint to \(d_j<h\) and complete the square for the first bound. For the second, use just the zero distances. In the 18/11 case use five integral radii, then the same finite recurrence. Rounding the phase upwards to \(9,11,13,21,23,25,35\) gives one-sided factors \(1043,1616,1651,1852,2416,2461,3366\) in thousandths. Complementary phases pair them in reverse order. The 3/2 factors are \(870,1660,2600\), the 8/5 factors \(852,1462,1606,1653,1841,2416,2604,3214\).

[FlagHeight](PrimeOrbFlagHeight29.lean) keeps both factors at each phase. Let \(L,R\) be the integer factors, so \(1000q\le L4^i\), \(1000p\le R4^{w-i-1}\). Set \(N=2^w\), \(x=2^{2i-w-u}\), \(U=2^u\), \(V=4^{e+1}\) and \(m=kx\). The gap gives \(x\ge1\) and \(UVx\le N\). Write
\[
 D=4000UV,\quad Z=k(VR+4000),\quad Y=4LU^2V+kZ+kRV.
\]
Then \(D(pm+m)\le ZN\) and \(D(q+pm(m+1)+m^2)\le YNx\). Choose \(k\) separately in each phase to meet \((b+2)Z\le bD\) and \((h+b+5)Y\le2hDk\). The exact values and both integer margins are in Constants. These choices retain the \(m\) and \(m^2\) terms in the two counts.

| Length condition | e | u | b | h | Final C |
|---|---:|---:|---:|---:|---:|
| \(2r+25\le3w\) | 2 | 3 | 5 | 79 | 86 |
| \(2r+52\le3w\) | 4 | 8 | 4 | 52 | 58 |
| \(5r+97\le8w\) | 3 | 5 | 38 | 25020 | 25060 |
| \(5r+161\le8w\) | 5 | 9 | 19 | 2225 | 2246 |
| \(11r+361\le18w\) | 5 | 9 | 96 | 241607 | 241705 |
| \(11r+451\le18w\) | 6 | 12 | 66 | 81798 | 81866 |

The [arithmetic log](../../../../reports/orb-phase2-29/simultaneous/flags/PrimeOrbFlagHeight29-1.log), receipt evidence, ordered import paths and [strip consumer](../../PrimeOrbShort29.lean) trace the arithmetic through to the actual signed columns. The exponents are sufficient choices. No optimality claim is intended.

## Normalization and an obstruction to the two inequalities

For a gap \(i<w\) put \(\lambda=q/4^i\), \(\rho=p/4^{w-i-1}\). Hence \(pq/N^2=\lambda\rho/4\). In the interior of the doubly infinite alternating pattern \(1,2\) the sums are \(8/5,12/5\), in either order. Their product divided by four is \(24/25\), so the second ratio is at least \(2\sqrt{24/25}\). The finite unbroken pattern across all widths violates \(2r+25\le3w\). In any valid 3/2 selection, \(2T(1)\le a\) on one side and \(2T(1)\le6-a\) on the other force one adjacent level to be empty or both multiplicities to be at most one. Thus the proof cannot select a gap in that alternating interior.

A sharper obstruction uses \(w=3d+1\) and multiplicities \((2,2,1)^d,2,2\) from width zero to width \(w\). There are \(r=5d+4=(5w+7)/3\) columns. The pattern is invariant under reflection. At \(i\equiv0\pmod3\) both adjacent levels have multiplicity 2. At \(i\equiv1\pmod3\) the nearest two levels on the left and three on the right give \(\lambda\ge5/2\), \(\rho\ge13/8\), whose product exceeds four. The remaining residue follows by reflection. Thus \(pq\ge N^2\), and \(q+pm^2\ge2Nm\) for every positive \(m\). At \(i\ge w\) the final level alone contributes \(2N^2\) to \(q\), enough for every \(m\le N\). In both cases the second inequality fails for all heights.

The same obstruction applies to **every assignment to the two strips**, even when the two covering sets overlap. Use saturated widths \(u_j=w-v_j\). At fixed positive \(m\), any cover \(S\cup T=\mathrm{Fin}\ r\) has
\[
 Q+P m^2=\sum_{j\in S}4^{v_j}+m^2\sum_{j\in T}4^{w-v_j}
 \ \ge\ \sum_j\min(4^{v_j},m^2 4^{w-v_j}).
\]
The minimum uses the first summand exactly up to a threshold in \(v_j\), choosing the first on ties. Width zero always qualifies. The right side therefore equals \(q+pm^2\) for one of the gaps just considered, including the possibility \(i=w\). Since this is at least \(2Nm\), no covering strategy can satisfy the second inequality for those width counts. Saturation leaves no alternative padding.

This written example bounds the slope for these two numerical inequalities by \(5/3\), just \(1/33\) above \(18/11\). It leaves open the existence of separators by other arguments, and makes no assertion about the endpoint with an additive loss. The obstruction is a mathematical argument separate from the checked positive results.
