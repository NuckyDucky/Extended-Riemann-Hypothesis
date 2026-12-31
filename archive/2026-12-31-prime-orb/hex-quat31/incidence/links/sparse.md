# Known support versus unknown support

The 31-prime test recovers coefficients on a known dictionary. In work/orb-lean31/Mixed31/PrimeExample.py:94–127, decode uses the eligible nodes in each channel including zeros, the leg signs and the clock. Real coefficients supply conjugate negative moments. The bounded arc gives a nonzero central annihilator coefficient after padding repeats. The Vandermonde solve uses only distinct nodes. Knowing which coefficients actually vanish is unnecessary.

## A missed total and a conditioning bound

Run sibling sparse.py with PrimeExample.py and python-flint on PYTHONPATH. At 90 decimal digits, the k/G-only primes are 233,239,269,311,443. Take v as alternating maximal minors of the four real rows cos,sin at frequencies 1,2, normalized to sum one. Duplicate-row determinant expansion kills those four readings exactly. Multiplying v by the G signs yields original coefficients of total −771.27984799367… and leaves D zero. Thus even the unsigned functional “sum of original coefficients” on signed inputs cannot be decoded from these two frequencies. Taking positive and negative parts gives a collision for nonnegative inputs too.

For this same vector the squared observation norm at 1,2,3 divided by squared coefficient norm is 1.9626893068264e−8 (unscaled real rows). This bounds the smallest squared singular value from above. Any exact linear decoder amplifies worst-case Euclidean noise by at least 7137. PrimeExample.py:129–140 divides the Gram by three. Its lower bound 6.25e−10 gives an upper bound 1/√(3·6.25e−10) < 23095 for the optimal inverse on unscaled rows.

## A support threshold

Any two measures with at most three arbitrary nodes each on this arc that agree through frequency three (both quadratures) agree identically. Apply the known-node argument to their difference on at most six nodes. This is an identifiability argument, with no supplied algorithm for finding those nodes. Four unknown nodes can fail. Add synthetic clock inputs 55 and 210 to the five primes above. Alternating maximal minors of the six rows now have signs +−+−+−+ after normalization to mass one, giving positive four-node and three-node measures with identical readings and unequal totals. This is a scalar channel counterexample on the arc only. Neither added node is asserted to be a represented prime.

## Prior evidence

work/hex-final31/hankel/RawHankel31.lean:15–23,131–168 extracts ordered Mellin modes in a fixed-rank large-T limit with shift h>0 for nonvanishing. Its normal_det gives only the exact determinant normalization. The caller hankel_limit uses normal_limit and determinant continuity. eventually_ne then needs leading_ne. No second direct normal_det caller found in that module. The shifted raw quotient uses 2n+2 consecutive samples at a=h and an asymptotic hierarchy absent from equal-modulus phases.

Loaded lib-hankel-ee4c843a24 revision 86f4cb0c5e7f09f423b3b7fa9f840274d3cb6e3e1dfeb10b6c38b6abc45e5ba9, source 9bc9d9c0651280e4c995cfa2f05e1fb7f4e53bdb6aa44a9a840fb1890b1ec537. Full frozen graph 366dccf78ad611bc6f3b7d0f38cdfab1db2b026fd05e13ce2c8140b1095d446f reaches 59273, zero missing, standard three axioms, 30 flagged back edges. Direct value-only edge to normal_det. First discovery bridge DiskSeries31.G_step (ID 5317085, lib-mean-7c9d9bcd25) reaches MellinRootPeeling.peel in full audit with zero missing. Removing one residual mode supports invariance of G under a convergence bound on q. It supplies no finite arc support identification. These are loaded paths, no fresh Lean replay.


## Compression to one mark

By definition G+D is the first sign. Given at most six candidate primes per labelled slot, three complex moments suffice unchanged for that one real channel if every first sign is known and nonzero. The listed exceptional 41 has (+,0), so use that orientation. Reversing it kills the column. At 31 use the discriminant sign convention, with no automatic root-count substitution. Unknown orientations for opposite-sign pairs allow a sign change in a signed coefficient to mask a reversal. Unknown slot labels invalidate the six-node candidate bound if the partition is lost. The two original readings retain both components and avoid losing a column whenever either sign survives. The two-mark Gram lower bound does not transfer to their sum. The k/G-only obstruction still gives the same inverse-norm lower bound for compression.
