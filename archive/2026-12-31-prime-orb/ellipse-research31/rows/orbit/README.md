# Discriminant −23 and the Mersenne exponents

Write \(M_n=2^n-1\) and let \(E(X)\) count exponents \(1\le n\le X\) for which both integral representation counts of \(M_n\) vanish. The exponents and X are natural numbers. No primality restriction on the exponent or the value occurs.

**Lean checked and audited.** [OrbitHalf31](half/OrbitHalf31.lean) proves

\[
 X \le 2 E(X)+2.
\]

This gives lower natural density at least one half. The additive error is best possible since \(M_1=1=A(1,0)\) and \(M_2=3=B(0,1)\), so \(E(2)=0\). Here A and B denote the forms in Lean. The proof also shows that whenever positive exponents n,m sum to \(11\cdot23^k\), at least one has zero counts for both forms. The lower bound leaves open the existence and value of the natural density of all missing exponents.

## The rule at each level

[Orbit31](Orbit31.lean) uses the original integer shell counts from EllipseInert. All theorem names below are in `E31.Orbit`.

1. Modulo 23, the forms are \((x+12y)^2\) and \((5x+7y)^2\). Hence a nonsquare residue precludes either representation. Since \(2^{11}=1\pmod {23}\), the exponent classes giving a nonsquare are exactly \(3,4,6,9,10\pmod {11}\). The finite table proof is by kernel reduction. See `obstruction_iff`, `actual_counts` and `paired_residue`. Every nonzero pair of opposite classes has one nonsquare.
2. At multiples of 11 this first test yields zero, a square. For every k and m, `strip` proves
   \[
    M_{11\cdot23^k m}=23^{k+1}v,\qquad v\equiv20m\pmod {23}.
   \]
   For a direct derivation the geometric quotient S of \((1+23t)^m-1\) by \(23t\) satisfies \(2S\equiv2m+23m(m-1)t\pmod{529}\), by a recurrence valid even at t = 0. For m = 23 this gives \(S\equiv23\pmod{529}\). Starting from \(2047=23\cdot89\), every lift by 23 preserves the quotient residue \(89\equiv20\). A final power m multiplies it by m.
3. The existing theorem `FieldTarget.CylinderThesis.Ellipse.counts23` preserves both counts upon multiplication by 23. Thus every nonzero square m modulo 23 forces missing counts at exponent \(11\cdot23^k m\), since 20 is a nonsquare. See `ramified_missing`, `eleven`, `ramified_pair` and `paired_cycle`. This separates the obstruction on a stripped unit from the unstripped test at residue zero.
4. The first 22 positive residue classes modulo 23 have at least half squares in **every initial segment**, with exactly 11 in total. At each level k, a full block of 23 consecutive multipliers therefore contributes at least 11 hits plus the next level's hit at the endpoint. The last incomplete block contributes at least half. Strong induction on the cutoff, generalizing k, proves `layer_half`. The nonzero part of the 11-cycle has five obstructions and the maximal deficit of twice the count over any initial segment is two. Applying the same block argument at 11 gives `missing_count` directly for a filtered finite set of actual exponents.

The local test alone has density exactly one half by the disjoint class densities \(5/11+\sum_{k\ge0}11/(11\cdot23^{k+1})=1/2\), with the unexamined tail bounded by \(1/(11\cdot23^K)\) after K levels. This density calculation is written. The finite lower bound and paired vanishing for actual counts are Lean theorems. Local passage does not ensure representation. In particular \(M_8=255\) passes the test but is divisible by 5 exactly once, and \(-23\) is nonsquare modulo 5. The paired exponent 3 also fails.

## Evidence

[Check2.log](Check2.log) and [half/Check1.log](half/Check1.log) contain 13 standard axiom reports in Lean 4.37.0. The first Orbit31 development check needed a one-sided rewrite and reassociation in an integer congruence. The final worker peaks were 901.93 MiB resident and 2921.29 MiB committed for Orbit31, and 852.45 / 2879.74 MiB for OrbitHalf31. The [source, receipt and artifact record](Evidence.json) is checked by [CheckOrbit.py](CheckOrbit.py) and [AuditOrbit.ps1](AuditOrbit.ps1). The six full traversals have 6,318 to 9,000 reached names, zero missing names, the specified dependencies, three standard axioms and no downstream target path from the named exclusion set. These are pinned graph checks. No clean independent replay is claimed.

The Night prior index did not return a directly matching Mersenne entry. The type search located Mathlib's natural-number Mersenne definition and order lemmas. The integer definition used here avoids coercion of truncated subtraction. Discovery for the shell count again led to the at13 → seed_turn application in counts_example, described in [the parent note](../README.md). The useful arithmetic input was [counts23](Counts.json) with [its full audit](CountsAudit.json) reaching 7,169 names through the two shell images. Its exact application in the new environment is checked by the final proof and [the full count audit](half/missing_count-audit.json).

[VerifyOrbit.py](VerifyOrbit.py) checks [the recorded results](Result.json) using modular exponentiation, increasing the modulus until the first nonzero base-23 digit is found. Through one million exponents 500,007 fail the local test, and the maximal deficit X minus twice this count is 2, first attained at X = 2. The script also checks the first four complete cycles, 16 ramification levels, and direct ordered representation counts via the quadratic formula through exponent 32.
