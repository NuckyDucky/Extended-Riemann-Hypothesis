# Finite additions: supplier provenance and scope

Status: prepared for GitHub compilation; no local Lean execution or fresh kernel verdict.

Source pin: `388230f992d2b49255e26b648716bc497be9a781` of `NuckyDucky/Extended-Riemann-Hypothesis`.

## Low-height certificates

The actual supplier is `validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23DottieReading.lean`, Git blob `db8d0ad9322f9adbb970332fd7d86b24679a67c9`.

- `re_discriminant23_signed_base_le_on_wide_strip`, lines221–241, proves Re(mixedThetaSignedReading F23 w) ≤ −3/13 from 0 < Re w < 1 and |Im w| ≤ 7/6.
- `discriminant23_dedekind_ne_zero_to_seven_sixths`, lines294–301, proves mixedThetaContinuation L23 w ≠ 0 on that same strip.
- `discriminant23_dedekind_zero_iff_base_or_character`, lines127–134, is the actual same-point factorization of zero sets.
- The supplier imports DedekindDiscriminant23CompletedProduct, DedekindMixedThetaCompletedRings, and Discriminant23DottieDisk.

The new low-height module excludes quadratic zeros directly from the negative signed reading; it does not invoke linked_discriminant23_base, publishedDirichletOnFieldPin, or an RH-to-cover theorem. It uses the existing local weighted-certificate completeness theorem to construct records for every geometrically fitting disk:
`|T − 1/512| + dottieScaledRadius n ≤ 7/6`.
The closed family has `T_n = 7/6 − dottieScaledRadius n + 1/512` for every n. Its upper edge reaches7/6. Coefficients are noncomputably selected finite rational data, not an evaluated numerical table.

## Finite class-factor exclusion through31

The actual supplied census is `validation/dottie-score/dedekind-mixed-theta/DedekindDiscriminant23ThirtyOneCount.lean`, Git blob `b8d9fc9976323e2e13b2fe0131a82c7acce4cfb2`; the nine source-preserving scoped finite-count modules retain all these proofs.

- Lines101–107: total class-factor count and critical-line class-factor count are42.
- Lines109–114: a class-factor zero satisfying 0 < Re w < 1 and |Im w| ≤31 has Re w =1/2.
- Lines116–127: total and critical-line sextic counts each equal the respective quadratic-base count plus84.
- `DedekindDiscriminant23ZeroCounts.lean`, Git blob `6c1f3fe8375e060c6eaa21a9710175628b0cea7b`, supplies `discriminant23_stripZeroCount_eq_base_add_character` for arbitrary selection predicate P, together with the nonzero entire counting-function interface.

The new finite module proves zero-set equivalence away from the critical line through31, the absence of off-line class-factor zeros counted with multiplicity, equality of sextic and quadratic-base off-line counts, and equality of their total-minus-line count excesses. These results do not invoke quadratic-base RH. The finite class-factor census retains its genuine Hecke7/8 supplier; this dependency is not removed.

## Other finite suppliers investigated

`DedekindDiscriminant23Height29KernelCertificate.lean`, blob `bce15a941616fa7ce9378f6e72fe8cac89bbbbf4`, proves simultaneous sextic/base/class nonzero on the disk centered3/4+29i of radius63/256. It is a genuine closed local supplier, but that disk does not cover every Dottie disk through height31. The existing height100 strip-band supplier is also local. Neither is represented here as a replacement for the full31 quadratic-base input.

The full linked31 certificate bridge is preserved. The new finite statements strengthen the separately visible construction and specify what the census establishes before the quadratic-base theorem is used.

