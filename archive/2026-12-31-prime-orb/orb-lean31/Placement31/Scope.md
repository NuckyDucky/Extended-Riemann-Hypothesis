# Placement and uniform transfer for §§26.2 and 26.4

[Placement31.lean](Placement31.lean) uses direct Mathlib imports only. [b3.log](b3.log) is the accepted shared Lean 4.37.0 check, exit 0, seven reports containing only propext, Classical.choice and Quot.sound. The first two logs are diagnostics. No independent graph audit.

Source SHA256 66016677DCF9E229EC4A3D9824A867179C45A88F2D86CFB5E2C7A5B51C756702

Log SHA256 4CA47B5B776E5A18411B01C935DD002BA6E2044E4970E86D363978C113890B0C

Use namespace PrimeOrb.Placement. Bands.tex gives X₀=M²b¹⁰⁰. With b=exp R, M=exp(JR), log_position at 17 verifies log X₀−r−R=(2J+99)R−r. The span equivalence at 25 gives the exact closed interval of WindowChoice.tex lines 175–182, including 1≤N. The floor argument of the earlier AllWindows/Windows30.lean cover informed the proof. Here cover at 36 obtains a valid placement for every sufficiently large real t with n above any prescribed cutoff and λR≤t<λR+λQ. Parameters J,c,Q are real, n is natural and N is a natural ceiling.

The trimming input is the eventual uniform one-sided bound G(pos)−m ≤ D exp((1−100J)R). Lemma negligible at 78 absorbs that error into arbitrarily small multiples of exp((1−J)R). Lemma lift_bound at 93 carries a uniform positive coefficient δ to a positive-part bound with factor 2δ exp((J−1)Q). Theorem transfer at 118 gives the eventual bound for any real C,D. Theorem small at 128 takes the uniform epsilon formulation for max(m,0) and yields the normalized positive-part limit over real t. These are transfer implications. The trimming inequality itself, arithmetic estimates, and analytic conclusions are outside this file.
