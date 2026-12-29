# Centered signed digits

The Prime Orb lead recovered DualLong.md, lines 30–55. The 29 December review used SHA256 `cb18d1dd43b62f01a367e8761e6d9fd2d6c2e7fb330f93481fe4cb2bd16ba9cf`. The HIGH `orb-width` entry records this as event 72. Search for signed columns, centered residues, hidden widths, balanced ternary and forward differences as well as Toom–Cook. The first catalogue search missed this written precedent.

The note starts with strict height `|x| < 2^h`. For d digits of width m with dm ≥ h, its centered evaluations at the 4d−3 integers from −2d+2 through 2d−2 reduce the height to m + (d−1)⌈log₂(2d−1)⌉ without changing hidden widths. The recurrence is for an exact integer combination. The subsequent bounded reading argument has a separate scope.

For the inclusive supplier `|x| ≤ 2^s`, set h = s+1 and m = ⌊s/d⌋+1. For d = 2^a ≥ 2 the centered exponent becomes ⌊s/d⌋+1+(a+1)(d−1). [The scalar draft](OrbDigitPolynomial29.lean) supplies each entry at once for all nodes. [The centered specialization](OrbDigitCentered29.lean) narrows the range. [Finite checks](DigitChecks.md) exercise the implementation. These are scalar statements. The contraction argument, recursion, and the separate bounded testing argument have their own proof obligations. See the queue for compiler status.
