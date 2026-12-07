# Independent source review of the finite additions

**Verdict:** approved at the source and mathematical-design level, with Lean compilation and exact axiom/dependency evidence still pending. No local Lean execution or remote mutation was performed for this review.

This review used the full conversation context, the two new modules, `SUPPLIERS.md`, the retained scoped height-31 census, and the actual pinned sources for `DedekindDiscriminant23DottieReading`, `DedekindDiscriminant23ZeroCounts`, and `DedekindFiniteStripCounts` at commit `388230f992d2b49255e26b648716bc497be9a781`.

## Low-height argument

The quadratic-base proof applies the existing signed-reading zero equivalence in the correct direction: a zero of the actual mixed-theta continuation gives a zero of its signed reading. The existing bound then says that its real part is at most `−3/13`, contradicting zero. Its hypotheses are exactly `0 < Re w < 1` and `|Im w| ≤ 7/6`; no quadratic-base RH theorem is invoked.

The sextic conclusion uses the existing nonvanishing theorem on the same strip. The closed Dottie disks fit when `|T − 1/512| + r_n ≤ 7/6`. The all-depth boundary family `T_n = 7/6 − r_n + 1/512` satisfies that inequality because `r_n ≤ 31/128 < 7/6`. There is no open-boundary substitution or sign mismatch.

The certificate constructors apply the existing finite rational weighted-sample existence theorem to those supplied nonvanishing proofs. Their coefficients are selected noncomputably, rather than numerically evaluated. The final consumer theorem verifies the interface composition; it does not constitute a second independent nonvanishing argument.

## Finite class-factor argument

The same-point factorization is applied only inside its stated open strip. Through height 31, the retained class-factor census places every class-factor zero on the critical line. Consequently, away from that line, a sextic zero is exactly a quadratic-base zero. This statement uses no quadratic-base RH input and does not assert that either side is empty.

`stripZeroCount` is explicitly a natural-number sum of `analyticOrderNatAt` over the finite zero set filtered by the chosen predicate. Thus the new off-line theorem concerns multiplicity, not just the number of distinct zeros. The existing factor-square identity is valid for an arbitrary selection predicate, so selecting `Re w ≠ 1/2`, proving the class-factor selected count is zero, and simplifying gives the stated equality of off-line multiplicities.

Both supplied total and critical-line counts increase by 84. The final `omega` goal is cancellation of equal addends in natural-number subtraction: `(a + 84) − (b + 84) = a − b`. It requires no unstated ordering premise. It also does not assert zero excess for the base.

The genuine Hecke `7/8 < Re w < 1` supplier remains part of the finite census ancestry. The review does not present this census as independent of that analytic theorem or as an all-height class-factor result.

## Reviewed file identities

| File | SHA-256 |
|---|---|
| `source/DottieLowHeightReinforcement.lean` | `a925c531d5582b97880579f520bbb0330d41027f38774032c93d1ab69508326a` |
| `source/Discriminant23FiniteClassExclusion.lean` | `55a0af520b0189dabaeb3fd317b27d1001cd47b7455b31ad59132ef9b139ac05` |

No source-level mathematical blocker was found among the 15 exports. The remaining gate is fresh compilation, with exact elaborated types, the transitive axiom report, and the surrounding build/replay provenance.
