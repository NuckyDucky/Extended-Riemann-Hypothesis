# Four signed integer tables with one common mark

Write \(s\) for the bit budget on each table entry, so the endpoints \(\pm 2^s\) are allowed. This places no bound on the external scalar. Let \(g\) be any natural number with \(s\le 2^g\).

**Result.** One column admits a list of at most
\[
  2^{g+2\lceil\log_2(\max(1,g))\rceil+32}
\]
signed binary columns on the same two widths. Every integer mark orthogonal to this list is orthogonal to the original reading. The replacement works for **every** mark. In particular the mark furnished by one call to Tests on a concatenation of lists has the original target pairing and the original height bound. For a heterogeneous finite family one adds the individual costs.

The power 32 is a convenient boundary constant. At small heights the checked four-index construction can be cheaper. For \(s=2^{100}\) the displayed exponent is 146, compared with a little over 400 for the four-index bound. Here \(s\) counts bits.

## A univariate identity

Choose \(d=2^a\) for \(a\ge1\), \(L=\lfloor s/d\rfloor+1\) and \(B=2^L\). Since \(Ld>s\), the magnitude of any entry has \(d\) base-\(B\) digits including leading zeroes. Give all of them the sign of the entry. Call the associated polynomial \(P_x\), with \(P_x(B)=x\). For \(0\le j\le4(d-1)\),
\[
  |P_x(j)|\le 2^{L+(a+3)d}.
\]
This follows by Horner's rule using \(1+4d\le 2^{a+3}\).

Replace every entry of every face by its polynomial. Pair the resulting contraction with a fixed mark \(f\) and call the polynomial \(F\). Each monomial before collecting terms uses exactly four faces, so \(\deg F\le4(d-1)\). If \(f\) annihilates the columns at all \(4d-3\) nodes, this polynomial vanishes identically over the integers. Evaluation at \(B\) gives the required annihilation. The same node is used at all sites, at all internal indices and at every external input. There is no division in this argument.

The polynomial evaluation step draws on [Toom–Cook multiplication](https://arxiv.org/abs/2603.14038). The relevant operation here is exact annihilation of a four-linear contraction with a common mark. The recursive schedule and the application to the square below have separate proofs.

## A finite schedule with no unspecified threshold

Use \(b_n=2^n+2n+7\) and \(R(n,g)=2^g+2^{\max(g-n,0)}\). Claim that for \(0\le g\le b_n\), a column with at most \(R(n,g)\) bits costs at most \(2^{g+2n+32}\) binary columns.

* For \(n=0\), \(g\le8\) and \((R+1)^4\le2^{4(g+2)}\le2^{g+32}\).
* At level \(n+1\), if \(g\le b_n\), decrease the level directly. The earlier bit allowance is larger.
* Otherwise write \(g=b_n+a\), where \(1\le a\le 2^n+2\). The elementary bound
  \[
  1+(a+3)2^a\le2^{b_n-n-1}
  \]
  follows from \(a+3\le2^{n+3}\). Dividing the parent allowance by \(2^a\) therefore gives a child cost in bits of at most
  \[
  2^{b_n}+2^{b_n-n-1}+1+(a+3)2^a\le R(n,b_n).
  \]
  There are at most \(2^{a+2}\) nodes, exactly within the claimed increase in list bits.

Set \(n=\lceil\log_2(\max(1,g))\rceil\) to obtain the result.

## Evidence and earlier work

December 28, DualLong contains the earlier signed polynomial construction, a stronger integer span assertion, a smaller asymptotic constant and a conversion by coprime moduli for bounded marks. This note supplies a separate proof organized around direct annihilation. The rate itself was already in the earlier work. [Independent analysis](review/PolyDigit.md) gives a lower bound for the full-cap sampling recursion, an unrestricted linear lower bound on universal plans and a packing construction with unused width. [Bounded marks](review/BoundedMark.md) accounts for inclusive endpoints and truncation of the moduli.

The Lean sources are [one substitution](../../drafts/orb-phase2-29/PrimeOrbToom29.lean.txt), [the signed leaf](../../drafts/orb-phase2-29/PrimeOrbToomBase29.lean.txt), [scalar digits](../orb-librarian-toom29/OrbDigitPolynomial29.lean) and [the schedule](../../drafts/orb-phase2-29/PrimeOrbToomNear29.lean.txt). These links identify sources. Build status is tracked separately.

## Effect on the square

For leaf exponent \(d\), diagonal allowance \(k\), and face height rate \(H\), assume
\[
 2Hw\le2^g,\qquad d+k+g+2\lceil\log_2(\max(1,g))\rceil+32\le\lfloor w/D\rfloor.
\]
At a positive width with Tests, the routed list has at most \(2^{d+k}\) terms. Applying the result to that list and using the sharp endpoint contradiction excludes the loose approximation at \((\max(C,1)+4)w\). For a flat approximation with any positive reciprocal divisor \(J\), use \(k=\lfloor\sqrt w\rfloor\) in the displayed budget. Either the original chunk or the residue routing is covered. All of these consequences still assume the integer tests.
