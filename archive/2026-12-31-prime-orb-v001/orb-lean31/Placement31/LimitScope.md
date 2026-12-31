# §26.5 limiting strip

[Limit31.lean](Limit31.lean) and [limit2.log](limit2.log) passed the L37 shared gate on Lean 4.37.0. Exit 0, seven reports listing only propext, Classical.choice and Quot.sound. Direct Mathlib imports. No graph audit. The standalone copy of lam and beta at lines 7–8 can be omitted when merging with Placement31.lean.

Source SHA256 B063AD617CD0610A199271A4377B094A29C5667A582C0896A9FE5AC7959D598F

Log SHA256 A711394DB53253E68DBA6FEF4B03F6205D9EB449843B4D2214B95C690715948D

For real J≥100000, PrimeOrb.Placement.beta_range (11), beta_zero (22), beta_strict (29), beta_limit (39), and choose_width (47) give the range, offset, strict comparison, right-hand limit and width witness. The open_strip_iff (55) and closed_strip_iff (65) equivalences hold for arbitrary complex-valued functions on ℂ. The left boundary at β(J,0) remains open even when all the positive-width hypotheses are closed there at their individual thresholds. Both keep the upper endpoint 1 open.

This is the limiting step of WindowChoice.tex lines 371–383, applicable after a separate fixed-width result. The earlier OrbStrip30 cofinal_edges varies J. This argument fixes J and chooses c separately for each s. No uniform analytic estimates or pole identification are asserted.
