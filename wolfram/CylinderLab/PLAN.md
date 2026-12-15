# Protocol before blind extrapolation
Use only the complete prime word below 2^25 for the fit. Recover frequencies by the
even explicit formula including the archimedean term and all prime powers. Do not
supply a zero list to the fit. Compare only after freezing the fit. Score on the
unseen octaves starting at 2^26 in log x, 128 points/octave, left endpoints.
Compare raw S(x)/sqrt(x) and its convolution in log x with a Gaussian of sigma
0.10, truncated at +/- 0.6. Evaluate only where the whole smooth window is in
the held-out set. Baselines use prime powers alone and a deterministic phase scramble.
No choice of y-axis offset, frequency shifts, time shifts, or scale from test data.
Record all zero candidates, including ambiguous peaks. A direct computation with
the cubic in F_p[X] supplies the reference word. Compare the two-integer eta
prediction at every prime. Stop at 2^38, or on a mismatch. Preserve full octaves.
