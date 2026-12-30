# Persistent reversal for the actual dyadic kernel

[Reversal.lean](Reversal.lean) uses real polynomials because both words and all their powers have real coefficients. The finite sum in equation 249 is literally E in this specialization. There is no assumption of a measure, orthogonality, Parseval, a moment inequality or a floating-point comparison.

## The finite argument

For q = 1/2 the bilinear pairing uses q raised to the sum of two natural differences, which is the absolute difference. A common shift preserves it. For separated blocks, cross at line 61 gives the exact interaction p(2) qⁿ r(q). For p = a + Xg this gives E(p) = a² + a g(q) + E(g).

Put S(p) = 3 E(p) − 3 p(q)²/2. Completing a square gives

    S(a + Xg) − a² − S(g) = (a + 3 g(q)/2)² / 2.

The resulting induction at line 111 gives p(−1)² ≤ (D+1) S(p) whenever degree p ≤ D. It proves positivity and, for the alternating polynomial B of length N, E(B²) ≥ N³/6. This is weaker than the paper's (2N³+N)/9 and suffices from N = 16 onwards.

The adjoint identity at line 167 uses the reversed alternating word. For p = Bˢ, nonnegativity of E(B²p − d(−X)^(N−1)p) gives

    E(B^(s+2)) ≥ 2d E(B^(s+1)) − d² E(B^s).

With d = 2N, a single lower estimate at s = 1 therefore propagates indefinitely. In the opposite direction the Rudin–Shapiro pair obeys E(Pₙ p) + E(Qₙ p) = 2N E(p) by cancellation of the two cross terms. Thus each individual energy grows by at most the same factor. No division by an energy is needed.

The initial energy of the larger word lies in [N,N+4] by the evaluations at 2 and 1/2. At odd indices from 3, the cross term is strictly negative. At length 8 the proof expands the two actual polynomial squares, proves each coefficient identity by ring normalization, and compares energies by the exact finite recurrence. For all larger dyadic lengths the N³/6 bound suffices. The odd-index sign statement is addressed separately by coefficient induction and counting at z=1.

## Accepted check

[Reversal-6.log](Reversal-6.log) gives exit 0 and 18 axiom reports, each using only propext, Classical.choice and Quot.sound. The exact reversal theorem is OrbReversal.persistent at line 445. The odd case is OrbReversal.odd_persistent at 465 with its sign counts in equal_counts at 526. The finite choice is inhabited by choice_exists at 557. Run the shared 4.37.0 script with -Source Reversal.lean from this directory. This file imports Mathlib only. The prior search used RudinShapiro in the engine and Night prior and reviewed the 48-module inventory. Historical runs here include failed drafts. Only the final run is evidence for this complete file.
