# Completed Axiom component probe: retained evidence

This package preserves the completed diagnostic probe from [run 47648330927](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47648330927), main job `146078517273`, at source commit [`fc7ce377f654eac6d903624aac3d062375a41a4f`](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/fc7ce377f654eac6d903624aac3d062375a41a4f). The workflow completed its diagnostic purpose. It did not discharge either native theorem interface or issue a provider.

## Exact observations

All eight comparisons completed with exit code 0 and no error or timeout. Five reported `match`; three reported `mismatch`.

| Index | Exact component category | Component | Completed result | Separately kernel-checked equality witness |
| --- | --- | --- | --- | --- |
| 0 | Actual root topology argument | `DifferentiableOn.argument[5]` | Match | Yes |
| 1 | Actual root topology argument | `DifferentiableOn.argument[9]` | Match | Yes |
| 2 | Declaration type | Archived/native `DifferentiableOn` | Match | No additional witness requested |
| 3 | Definition value | Archived/native `DifferentiableOn` | Mismatch | None |
| 4 | Declaration type | Archived/native `DifferentiableWithinAt` | Match | No additional witness requested |
| 5 | Definition value | Archived/native `DifferentiableWithinAt` | Mismatch | None |
| 6 | Declaration type | Archived/native `HasFDerivWithinAt` | Match | Yes |
| 7 | Definition value | Archived/native `HasFDerivWithinAt` | Mismatch | None |

The topology expressions at indices 0 and 1 were extracted directly from the actual transported and required root types. Both comparisons and their separately checked equality witnesses support equality at those precise positions. They should no longer be listed as speculative causes of the native mismatch at those positions. This does not establish equality of every topology expression elsewhere in the dependency graph.

The three derivative declaration types match, while their corresponding definition values do not match under these comparisons. The witness for index 6 establishes equality of the declaration **types**, not equality of the `HasFDerivWithinAt` definition bodies. Every witness result reports `kernelChecked: true`, `standardAxiomsOnly: true`, and exactly `propext`, `Classical.choice`, and `Quot.sound`; no provider object was exported. Each witness ran in its own process and used the same local declaration name. The package retains all three raw witness results, including their exact type and proof expressions.

The discovered frontier omits `HasFDerivAtFilter`, with the recorded reason `not a pair of safe total definition/opaque bodies`. That reason alone does not establish its archived or native declaration kind, whether a declaration is absent, or the sole cause of the full-root mismatch. Inspecting the actual archived/native declarations, their types and any constructors or recursors remains a future analysis task. This archive performs no such repair or new inspection.

## Acceptance and dependency limits

The summary explicitly records:

```json
{
  "accepted": false,
  "providerIssued": false,
  "fullNativeInterfaceProved": false,
  "independentReplayPerformed": false,
  "priorRootInterfaceStatus": "completed-mismatch",
  "priorRootObligationDischarged": false,
  "observationsOnly": true,
  "diagnosticsCompleted": true,
  "completedMatches": 5,
  "completedMismatches": 3
}
```

The prior completed comparisons of the main and quantitative native roots remain mismatches. Both candidate root axiom reports in this probe contain the standard three axioms; that axiom result does not prove the native interfaces. The separately completed candidate replay belongs to the earlier continuation workflow and is recorded in its own evidence package. This component probe did not perform another independent replay.

The probe allowed at most 16 comparisons, 75 seconds per fresh process, three equality witnesses, seven definition pairs and two prerequisite levels. It actually compared the eight components above and emitted three witnesses. Its plan says `completeTransitiveGraphClaimed: false`. No complete predicate equivalence, native theorem, RH result, Hu input, or Dottie height-31 supplier follows from this package.

## Immutable input identities

The original component artifact is `15987506273`, exactly **121,629 bytes**, with SHA-256:

`983da754359b882500be675631514d1876ec6856a3ec9ce4e4a23a1276684658`

The reused candidate came from run `47628758082`, commit `fcd88b3c6002cd59b7a299378faf1ec61576ee72`, artifact `15982458325`. Its archive SHA-256 is `17acd0a699a52c48a853a51ead793fbe124ec3385b7f81c2a07b0f9966c69370`; its candidate object SHA-256 is `5b5e42b2cc61e903a39c1ecc0a8e1d69bf1c51f03c96fa10192968688596021d`. The raw `download-receipt.json` and `original-hygiene-manifest.json` retain the candidate, original source, compiler and configuration bindings.

The full original summary has SHA-256 `81a9aa8af4f69c259ca01f1f95cc47ac69439534d443d061725ff5044949a786` and is 365,890 bytes. The full original discovery plan has SHA-256 `77f3ef0a0d287abd723c0d369e064304febecfef5a1d6ed2d38acb5e8ed18a86` and is 361,154 bytes. Those complete files remain members of the authenticated original artifact; the files named `summary-excerpt.json` and `plan-excerpt.json` here are explicitly labelled, mechanically shortened excerpts.

## What is retained, and what is shortened

All eight raw comparison results and all three raw witness results are retained byte-for-byte. All discovery, comparison and witness logs and resource reports are retained byte-for-byte. The probe's actual Lean/Python sources, source README, canonical toolchain and package manifest, candidate download receipt, and original candidate manifest are also retained byte-for-byte.

One exact copy of `discovery/root-types.json` is retained. All eleven repeated root reports were verified byte-identical to it and are omitted. Per-process inputs remain bound by their original file hashes, their plan entries, and the labelled summary. They are not duplicated in this compact package.

In the two labelled JSON excerpts, expression strings are replaced by explicit omission markers with their UTF-8 byte lengths and SHA-256 hashes. All other original keys and values, including verdicts, limits, provenance and flags, remain present. Full witness proof/type expressions remain available in the three raw witness results. `archive-member-inventory.json` binds every original archive member, including those not retained. The package therefore distinguishes raw evidence from excerpts and generated validation records.

`retention-validation.json` records local consistency checks on already produced evidence. It is not an additional Lean run. `provenance.json` describes the source artifact and hashes every retained payload file; `MANIFEST.sha256` additionally covers the provenance file. This package contains no candidate object or executable provider and makes no promotion of the original theorem claims.
