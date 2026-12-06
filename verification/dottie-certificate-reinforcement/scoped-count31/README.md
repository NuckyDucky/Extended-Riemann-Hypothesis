# Scoped suppliers for the height-31 certificate integration

These nine modules preserve the finite character-count proof from repository
commit `388230f992d2b49255e26b648716bc497be9a781` while omitting eleven downstream
declarations that reformulate global RH after the finite work. Their module names
are deliberately unchanged so the audit runner can select these recorded sources
as the explicit owners of the corresponding imports.

This is a source-preserving scope adjustment. It is not a new proof of the count,
an axiom cleanup of necessary suppliers, or a claim that the new adapter has
already compiled.

## What remains

Every retained statement, definition, numerical value and proof body is identical
to the pinned source. This includes the analytic approximation estimates, finite
cell checks, endpoint signs, crossing increments, multiplicity counts,
critical-line consequences and transfers to the squared character factor of the
sextic field.

| Height | Complete character count | Critical-line character count |
|---|---:|---:|
| `11/2` | 2 | 2 |
| `6` | 2 | 2 |
| `8` | 4 | 4 |
| `19/2` | 6 | 6 |
| `20` | 22 | 22 |
| `447/16` | 36 | 36 |
| `31` | 42 | 42 |

In particular, the final `discriminant23_character_counts_at_thirty_one` proof,
its count-equality-to-line-location corollary and the field count increment of 84
are preserved verbatim. The bridge needs these finite conclusions and the
independently linked quadratic-base result; it does not need a later equivalence
between global RH and a remaining higher-height nonvanishing condition.

## Necessary outer-strip supplier remains present

The numerical cell covers do not by themselves cover the entire open strip.
`DedekindDiscriminant23RightStripCount` and the height-20 cell argument use
`discriminant23_character_ne_zero_above_seven_eighths`, together with reflection,
to complete that coverage. The scoped `DedekindDiscriminant23SevenEighths` retains
this theorem and its import of `DedekindSevenEighthsCoverage` unchanged.

Consequently, this port makes no claim that all global or Hu-related material is
unnecessary. Only the specifically listed downstream RH-equivalence declarations
are omitted. The necessary seven-eighths supplier's complete theorem type and
transitive axioms must pass the same fresh audit as the final finite theorem.
If that supplier introduces a disallowed axiom, this scope adjustment does not
hide or repair it; the audit must report the actual dependency.

## Exactly what changed

1. A provenance comment was added at the start of each file.
2. Eleven downstream global-equivalence declarations and their `#check` /
   `#print axioms` commands were omitted. The manifest names each declaration.
3. `DedekindDiscriminant23SixBand` now directly imports
   `DedekindDiscriminant23CountCertificate` in place of
   `DedekindHighRightAfterCount`. The retained finite proof uses the former's
   count at `11/2`; the latter's high-right RH equivalence is referenced only by
   the omitted tail. No retained body was edited.

All namespace and section closures remain. No numerical tables or finite proof
obligations were cut. The remaining value, sign, cover, endpoint and analytic
modules are resolved from the pinned source checkout or their already registered
stable owners by the audit runner.

## Evidence and limits

`provenance.json` records the original repository path, commit, Git blob hash and
SHA-256 for each source, the scoped SHA-256, the exact omitted declarations, the
single import replacement and the retained UTF-8 byte ranges. Every retained
range has been compared byte for byte against the original. The original Git blob
hashes have also been recomputed from the exact bytes.

A lexical inspection found no reference to an omitted declaration in these nine
scopes or the fifteen unchanged supplier modules listed in the manifest. This
documents the inspected declaration-level dependency direction. The full import
closure must still compile, and the compiler is the decisive check for unresolved
names or additional inherited assumptions.

The fresh GitHub job should inspect the exact types and transitive axioms of the
count, its line theorem, the seven-eighths supplier, the linked base and each new
adapter, and replay the produced Lean objects. A posted or running job is not a
successful verification receipt.
