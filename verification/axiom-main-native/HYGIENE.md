# Standalone AxiomMath replay: diagnostic preservation and resumption

## What failed, and what this update changes

The previous [standalone run 47408593069](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47408593069) checked the authentic original signature successfully, parsed 233,698 declarations and completed 11 relocation-closure passes. Its diagnostic artifact records 113,343 selected and relocated declarations. After the renamed declaration graph returned from kernel replay, the external-interface check rejected the quantitative theorem:

```text
Transported theorem AxiomMainArchived.DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero:
exact stable statement differs: AxiomDedekindStableChallenge.statement
```

That command exited 1 after 75 minutes 11 seconds, with peak resident memory 11,728,976 KiB. The saved evidence does not show an out-of-memory or timeout failure. The runner wrote its transported object only after the failing check, so the eight-file diagnostic artifact contains no reusable checked environment or object.

This update repairs that loss of diagnostic state. **It does not claim to repair the underlying mathematical-interface mismatch.** The exact post-relocation offending constant was not recorded by the earlier run. The relocation function changes constant and structure names while retaining the expression's universe levels and other syntax; the new reports expose the names and definitions needed to locate the actual discrepancy.

The later Dottie paired-score pilot is a separate workflow. Its success does not supersede the failed standalone Main transport.

## The unchanged mathematical target

The public and quantitative AxiomMath roots have the same original type. The stable challenge is:

```lean
∀ (K : Type) [Field K] [NumberField K],
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
    (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
    ∀ s : ℂ, 31 / 32 < s.re → s ≠ 1 → f s ≠ 0
```

This is the stated Dedekind nonvanishing strip. The update does not replace it with a weaker target, add a premise, or remove the kernel's exact-type comparison.

## Preservation before acceptance

The driver retains the original source authentication and interface checks, relocation algorithm, kernel replay, and exact original-renamed proof/type identity checks. After those succeed it saves:

| File | Meaning |
|---|---|
| `AxiomDedekindTransportedCandidate.olean` | The separately named, quarantined module containing the replayed renamed graph. |
| `candidate-checkpoint.json` | Records `accepted:false`, completed in-process kernel replay, passed original-renamed identity checks, and `exactTargetChecked:false` at the moment of saving. |
| `original-statement.json` | Both original root types, the native statement's unfolded definition body, direct signature constants that moved, and original/native/renamed declarations with related constructor and recursor definitions. |
| `relocations.ndjson` | The complete selected original-to-renamed name mapping. |
| `statement-diagnostics.json` | Both transported root types, the native expected type, and each actual `Kernel.isDefEq` result. Always marked `accepted:false`. |

Expression reports contain the full raw Lean expression and a pretty-printed representation with `pp.all` and universe display. The expected statement's definition is unfolded at its outer boundary; the declaration reports expose the relevant additional definitions without attempting an unrestricted normalization of the entire proof environment.

The shell runner records both producer and Lean exit statuses, attempts a separate exact-object kernel replay of a saved candidate, and preserves hashes of the candidate, authentic challenge object, source/configuration snapshots, original-input provenance, and logs. The quarantine can still be sealed if later report formatting fails; the manifest records that diagnostic incompleteness.

The accepted `AxiomDedekindTransportedProof.olean` is written only after the unchanged `requireExactStatement` and three-standard-axiom checks succeed for both roots. The existing independent object replay, quantitative/public-source replay and accepted-receipt gates remain required. A quarantine manifest cannot replace any of them.

## Diagnostic continuation

Initial transport accepts an explicit diagnostic directory:

```text
lean ... --run AxiomMainNativeReplay.lean proof-stdin OUTPUT_OLEAN DIAGNOSTIC_DIR
```

The original two-argument form remains supported and uses `OUTPUT_OLEAN.quarantine`. The hygiene workflow uses the separate work directory `quarantine/`.

To inspect a downloaded quarantine bundle without parsing and relocating the original multi-gigabyte stream again:

```text
python3 verification/axiom-main-native/hygiene_checkpoint.py inspect REPO EXTRACTED_QUARANTINE_BUNDLE --out NEW_DIAGNOSTIC_DIR
```

The wrapper verifies the retained hashes and exact stable challenge/configuration, obtains the pinned native dependency cache, independently replays the saved candidate, and calls:

```text
lean ... --run AxiomMainNativeReplay.lean inspect-candidate CANDIDATE_OLEAN REPORT_DIR
```

The current diagnostic driver may be improved while the original driver snapshot remains recorded. The independent replay checker stays hash-bound. The Lean inspector verifies that its module resolver loads the requested candidate path. It retains the exact target and axiom gates and never creates an accepted provider object or receipt.

## Verification status and sources

Preparation consists of source/API review and static runner checks. No local Lean execution or successful new proof transport is claimed. The isolated hygiene workflow performs an early driver elaboration before downloading or replaying the large proof stream.

The baseline is project commit `388230f992d2b49255e26b648716bc497be9a781`, official Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The original Main source remains the byte-identical AxiomMath revision `09afbb4ce6570c1615d58509dc197fc9f0956b7d`.

- [Original driver and exact target gate](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/verification/axiom-main-native/AxiomMainNativeReplay.lean)
- [Unchanged stable challenge](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/blob/388230f992d2b49255e26b648716bc497be9a781/verification/axiom-main-native/AxiomDedekindStableChallenge.lean)
- [Previous diagnostic artifact 15889235255](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47408593069/artifacts/15889235255)
- [Pinned MetaM.toIO API](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Meta/Basic.lean)
