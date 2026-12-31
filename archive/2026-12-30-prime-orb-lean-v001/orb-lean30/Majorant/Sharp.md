# Proposition 34.1, combined check

[Combined30.lean](Combined30.lean) and [Combined30-1.log](Combined30-1.log) supersede the overlapping sources for this result. Use [Both.json](Both.json) in its recorded order. This is one gated Lean 4.37 check, successful exit, 72 axiom reports with only propext, Classical.choice and Quot.sound. It is not an independent replay or a graph audit. Do not add the report counts of Bridge30 or Sharp30. The standalone proof incorporates the earlier bridge and selected proofs from Intervals/OrbContinuous30, with a wider growth strip for the disk argument.

* Lines 1553–1566 prove necessity from the original test at one base, Plus at one base or SeriesBound. These require the field continuations and no explicit formula.
* Lines 1567–1657 remove terms above the half line by exact order cancellation. On the remaining terms the power of k is at most √k. Harmonic summation over the absolute-height blocks gives the second logarithm.
* Lines 2293–2450 and 2814–2834 prove the weighted block bound for both continuations. Jensen counts divisor multiplicity in disks centered at 2+it. A finite low-height bound handles the inverse norm near zero. No separate zero-count hypothesis remains.
* Lines 2835–2844 give the eventual sharp bound for the actual coefficients with one constant C≥1 and the equivalence of the four propositions, conditional on Truncated. This asks only for each sufficiently large integer k a finite set in 0<Re z<1, |Im z|<k with the combined prefix discrepancy equal to its signed residue sum up to A(1+log k)². It is the specialization x=T₀=k of the paper's joint explicit formula.
* Lines 2846–2913 supply Truncated from FieldFormula for each individual field. The two finite sets may differ. Enlargement to their union adds zero terms to each missing side and preserves the signed multiplicities at coincident zeros. FieldFormula uses the ordinary full integer prefix, with error O((1+log k)²).

The truncation formula itself remains an extra analytic input. The check does not derive it by contour integration. In particular the epsilon-loss result alone would not justify the sharp estimate.

SHA256 in source, log, import-list order

    60A30E3895B5DFFE05C82F6FDC77A33D4309E92910E31386A2A3151A16D40DBB
    333E32BF914ACCD0F013CF09718ABEBAB8F9DAB3DBD1D5B4F7E4A748BF485F87
    7D97C1441E3DBCCD46A30475CF65C779DDF9A9F55D04D7811933D17B6034A1F9
