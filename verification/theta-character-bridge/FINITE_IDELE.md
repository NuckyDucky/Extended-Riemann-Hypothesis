# Discriminant-23 finite-idele character bridge

This stage composes the supplied finite-idele divisor homomorphism with the
project's already checked discriminant-23 class character.

## Construction and claims

The source is [Discriminant23FiniteIdeleCharacter.lean](source/Discriminant23FiniteIdeleCharacter.lean).

1. Choose the upstream divisor homomorphism with its full specification.
2. Pass from its nonzero fractional ideals to the ideal class group.
3. Compose with the existing Circle-valued discriminant-23 character.
4. Prove that principal ideles have character value one.
5. Prove that each chosen finite-place uniformizer has the original prime-ideal
   class-character value.
6. Rewrite the existing prime coefficients and convergent Euler product using
   those same finite-idele values, retaining the hypothesis `1 < w.re`.

The character's cube identity is inherited from the existing class character.
All 13 new declarations are included in the exact type/axiom audit. The three
construction definitions are printed separately, and the emitted root object
must pass independent kernel replay.

## Inputs

- [Upstream divisor homomorphism and its principal/uniformizer specification](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/ClassField/Places/AdeleNorm.lean).
- [Previously accepted concrete Circle character](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/3c220a85151f809a8563a3281f0ecf34fa2c7d2f/verification/theta-character-bridge/source/Discriminant23ThetaCharacter.lean).
- [Its successful source/axiom/kernel check](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47635374201).

## Scope still to connect

This file supplies the algebraic finite-idele construction and its local
coefficient identities. Continuity, extension to full ideles, compatibility
between field conjugation and class inversion, and identification with the
upstream `HeckeChar` input remain separate proof obligations. It does not assert
an RH conclusion or an all-height estimate.

## Execution and reuse

The `finite-idele` matrix job is independent of the abstract and concrete jobs;
failure in one does not cancel another. It restores only authenticated completed
library records through the existing checkpoint verifier. Every adapter object
is rebuilt, every selected statement and axiom report is fresh, and root replay
is required before this stage can receive `accepted: true`.

The same pinned Lean, Mathlib, compact GRH package, source-owner checks,
forbidden-proof-root checks, standard-axiom gate, and source/object hashes remain
required. Completed dependencies and raw diagnostics are retained for 30 days
even if an unfinished stage stops. Source preparation alone is not acceptance.

