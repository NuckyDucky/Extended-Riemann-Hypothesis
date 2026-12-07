# Exact Hu compatibility provider

This isolated workflow connects the successfully checked Hu compatibility
theorem to the canonical native entry. It requires the exact original candidate,
the completed original replay/identity evidence, and the independently replayed
compatibility adapter. It then compiles, audits and independently replays only
the new native entry. The original native issuer and all protected original
source remain unchanged.

## Completed inputs

| Input | Exact evidence |
| --- | --- |
| Original candidate | Source `4e7285406df51c81dd7ee9b640ee03771d2f8767`; [run 47652015879](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47652015879), job `146090129672` |
| Candidate artifact | `15995084375`, 760,265,548 bytes; ZIP SHA-256 `47938d7d180b10380bf3f583d9e20c7aba7db33b4ce52da834849ef4535761e2` |
| Sealed candidate manifest | `7674f160790091348673335821d4997fc119e613bba55b7d0f1b6a5f6a7a41d3` |
| Candidate object | `HuTransportedCandidate.olean`, SHA-256 `89c396476a097c498862ebd3c68c75f5d0c3c95f4e060a313153cc0a9ab31c22` |
| Completed original checks and later independent replay | Artifact `15996084683`, 5,914,817 bytes; ZIP SHA-256 `0463b2682e787e66d0b27cde3cb3e5ad1e7c9c760d7d0b156ff83cede903d7a0` |
| Successful exact compatibility adapter | Source `5ad21fe723fbc5cb68327e00e0e1deb379cc2b44`; [run 47693540642](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47693540642), job `146221360081` |
| Successful adapter evidence | Artifact `16004949740`, 755,861 bytes; ZIP SHA-256 `d82c82c900e1214ad0121ae004e5a408acdeabbbc5c628ffd44211f9057d24aa` |
| Adapter object | `HuDifferentiabilityCompatibility.olean`, SHA-256 `d81936e7081f4d782237fbe6631679d7c13628bd906e87896c46972f403a29e5` |
| Exact original root proof expression | SHA-256 `b27f47f67ef6a41d1a3cbb28620a2a30201384908994e9effe56ffffb19ae400` |

`input-pins.json` fixes the artifact names, run/job/source/workflow identities,
ZIP bytes, and all 123 original-evidence and 31 adapter-evidence member hashes.
Downloads authenticate GitHub metadata before extracting bounded, safe ZIP
members. The unchanged `candidate_inputs.verify_bundle()` and
`hygiene_checkpoint.verify()` recheck the original candidate's sealed source,
configuration and object families. The completed compatibility validators are
also reused from their exact protected source bytes.

## Carried original gates

`evidence.py` authenticates the original full-export stable-kernel receipt and
the original complete-map replay: 255,014 archived declarations, 139,353
selected originals and 139,392 saved declarations. It rechecks the exact
original/repaired source guards using the unchanged materializer. These guards
cover `compatibleConstructors`, `movesConstructorDependency`, `closurePass`,
`closedDelta`, the full one-shot kernel replay, root type/value identity, and
every original post-replay helper/native/axiom check.

The carried helper checks retain `HeckeCharacter`, `IsUnramifiedAt`,
`primeValue`, and `coeff`, all three coefficient proofs, and both before/after
sets of all five auxiliaries:

- `HeckeSevenEighths.HeckeCharacter._proof_1`
- `HeckeSevenEighths.primeValue._proof_1`
- `HeckeSevenEighths.coeff._proof_1`
- `HeckeSevenEighths.coeff._proof_2`
- `HeckeSevenEighths.coeff._proof_3`

Both original contexts retain all four anchors:

- `NumberField.instCommRingAdeleRing`
- `NumberField.IdeleGroup.principalSubgroup`
- `IsDedekindDomain.HeightOneSpectrum.adicCompletion.instValuedWithZeroMultiplicativeInt`
- `NumberField.IdeleClassGroup.ofAdicCompletion`

The completion homomorphism's separate exact type/value/kernel check is
required. The actual constructor layouts remain recorded: incompatible
families are correctly relocated and replayed; the protocol does not demand
that every `constructorsCompatible` diagnostic flag be true.

The original names-only witness capsule does not contain reusable
`ConstantInfo` values. These completed checks are carried forward through
their exact source/object/log hashes and identified original run/job. This
workflow never claims to execute original witness checks again.

The saved checkpoint's `independentReplayCompleted=false` remains unchanged.
Its later independent replay is separately authenticated through the exact
continuation manifest and log SHA-256
`80a470e078347c60cce52ecd26b06b456934eda6dbed6cd05421341910b7aa69`.
The original native comparison remains a completed genuine mismatch with
`matches=false`; neither old success markers nor an old native-provider
receipt are manufactured.

## New native entry and fresh gates

The effective `HeckeSevenEighthsSolution.lean` differs from the protected
original in exactly two places: its adapter import and proof RHS. The public
theorem remains:

```lean
theorem HeckeSevenEighths.heckeL_zeroFree :
    HeckeSevenEighths.heckeL_zeroFreeStatement
```

Its proof is exactly `HuDifferentiabilityCompatibility.nativeHecke`. The
unchanged statement quantifies over every number field and its stated Hecke
character type, retains the pole/analyticity/coefficient clauses and the
`Re(s) > 7/8` conclusion. No hypothesis or quantifier is weakened.

The workflow first runs Python rejection fixtures and a Lean-only auditor
smoke. The smoke kernel-checks a small `True` theorem dependency chain and
checks exact-type success, mismatch rejection and missing-dependency rejection.
It binds every provider source file before any artifact download. It does not
claim to compile the real native entry without its authenticated imports.

After authenticating the small evidence artifacts, the workflow downloads and
verifies the existing candidate, restores the full `Mathlib` cache used by that
candidate, and performs these bounded new checks:

1. Compile the canonical entry under the exact fixed Lean/Mathlib versions.
2. Resolve each of the four object families to the exact staged paths.
3. Freshly inspect the original root and all five checked adapter theorem
   types/proofs, comparing their expression hashes to the successful adapter.
4. Check the entry and `nativeHecke` against the exact full native statement,
   retain their dependency chain to the actual original root and both actual
   `iff_isLittleO` lemmas, and require the standard three transitive axioms.
5. Independently replay the new `HeckeSevenEighthsSolution` module using the
   unchanged `ReplayOne.lean`, then recheck all object and source hashes.

New Lean processes use `-j1 -M12000 --tstack=65536`; the original full Hu
replay's `-M13000` cap remains unchanged. The existing candidate and adapter
are not recompiled or re-replayed. Kernel comparison errors remain distinct
from completed mismatches.

Only after every carried and fresh gate passes does `provider.py` write
`provider-receipt.json` with the distinct schema `hu-compatible-provider-v1`.
The original issuer remains uninvoked/unissued, and the archived-root
definitional mismatch remains false. A partial or failed execution writes only
the diagnostic `provider-result.json`, its exact logs and failure evidence.

## Four-family manifest and retention

The complete checked object manifest names these exact families, including
every emitted `.olean.private` and `.olean.server` sidecar:

1. `HeckeStableChallenge`
2. `HuTransportedCandidate`
3. `HuDifferentiabilityCompatibility`
4. `HeckeSevenEighthsSolution`

`HuTransportedProof` is never created as a renamed candidate or empty façade.
All four families are staged and hash-bound during compilation, audit and
replay. The output artifact includes the three small challenge/adapter/entry
families, the complete manifest, all new logs/sources, and both authenticated
small evidence ZIPs. The large unchanged candidate remains an explicit
external artifact dependency, so `selfContainedWithoutCandidateArtifact` is
false. A manifest listing four families does not claim that four families'
bytes are present in this new upload.

The exact candidate already has a retained copy in artifact `16004797063`,
run `47691136584`, source `fe938d658a87f51d399ac89f9ffbc1fb47930818`,
outer ZIP SHA-256
`6154d2ace42eaa95d71be9329dbe05cde20991c3fb1b8b6b5c850518a6cb9a16`,
expiring `2027-01-05T19:24:32Z`. That archive contains the original candidate
ZIP `47938d7d…5761e2`. Its reference is preserved, without another redundant
760 MB upload. All newly generated provider outputs have 30-day retention.

## Consumer boundary

Downstream consumers must explicitly validate `hu-compatible-provider-v1`,
authenticate and assemble all four families, and preserve their original
supplier/type/axiom/replay gates. The original `native_gate.py` transfer reader
still expects the old schema and `HuTransportedProof` module. It is unchanged.
Dottie's `Audit.prepare_hu` also directly invokes the old provider script and
hardcodes its three-family recipe; it requires a separate version-aware
consumer change after this provider succeeds.

This workflow does not launch downstream transfer or Dottie work. It does not
claim unconditional ERH, full Hecke realization, cofinal/all-height control,
or a complete height-31 census. Dottie's existing Hu → outer-strip supplier →
complete-census dependency remains explicit and gains no Axiom dependency.
