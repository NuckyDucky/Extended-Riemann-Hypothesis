# Exact Axiom compatibility-provider continuation

This isolated continuation is prepared after the two native compatibility
wrappers passed all their hosted gates. It does not modify the original issuer,
its archived-root comparisons, its receipt schema, or any protected proof source.

## Checked input and unchanged statements

The successful wrapper source is
`f6c9f8d6dbba397de5c0ca087de2b599fd2fdf82`, run `47693277185`, smoke
`146220409264`, main job `146220541012`. Artifact `16006072622` has 217,222
bytes and SHA-256
`5552d65bf81a2ab86545a9ffae31db72727b29e44795acd4e9ff6a531b6a22a2`.
Its exact result SHA-256 is
`9a0024482403faa50ecdc73385913b565a4310e25c4a4a6f005502310f5eaf6d`.
All six adapter theorems compiled; both `nativeMain` and `nativeQuantitative`
matched `AxiomDedekindStableChallenge.statement`, each retained its own
archived proof, and fresh adapter replay passed. The ordinary axiom set is
exactly `propext`, `Classical.choice`, `Quot.sound`. The adapter object's
SHA-256 is `15d16a6986ab26ff6d02d48fa704b7f00b64f88b2747bbf83e3f74bc918aed95`.
That receipt remains `accepted=false`, `providerIssued=false`.

The canonical quantitative entry preserves its entire theorem statement:
for every number field `K`, there exists a complex function differentiable away
from `{1}`, agreeing with `NumberField.dedekindZeta K` on `Re(s)>1`, and nonzero
on `Re(s)>31/32` with `s≠1`. Its compatibility substitutions are the import
`AxiomDedekindTransportedProof` → `AxiomDifferentiabilityCompatibility` and the
proof RHS → `AxiomDifferentiabilityCompatibility.nativeQuantitative K`.
The protected original Main file remains unchanged, SHA-256
`832d4396b54bcda18eb310e8de4f9c8ff1dd2a2d8b3e328d123ea69bee7c075b`.
The two new entries adapt their exact original module headers to ordinary
imports, matching the authenticated challenge and adapter: remove the initial
`module`, change the single header `public import` to `import`, and remove the
`@[expose] public section` header. The Main namespace/theorem/proof body is
byte-identical; the quantitative body has only the compatibility RHS change
above. Public declaration names and theorem statements are unchanged. The
source gate compares each whole adapted file to this exact transformation of
its still-hash-pinned original; the provider receipt records both adapted hashes.

This repairs the first provider run `47697623556` at source
`49107a98c03ab9e71331387bce7d2576e2a4bffc`. Its quantitative compilation stopped
after 0.415 seconds with `cannot import non-\`module\`
AxiomDedekindStableChallenge from \`module\``. That failure and its
`accepted=false`, `providerIssued=false` status remain historical evidence.
Both entry headers must be adapted because Main imports the quantitative entry.

## Carried evidence and fresh gates

The unchanged candidate authenticator and sealer verify the original complete
113,343-declaration candidate from run `47628758082`, source
`fcd88b3c6002cd59b7a299378faf1ec61576ee72`, artifact `15982458325`. The original
ZIP SHA-256 is `17acd0a699a52c48a853a51ead793fbe124ec3385b7f81c2a07b0f9966c69370`;
the exact object is `5b5e42b2cc61e903a39c1ecc0a8e1d69bf1c51f03c96fa10192968688596021d`.
The pinned original driver checked both renamed Main/quantitative types and
proof values after complete selected-map kernel replay and retained its
constructor/recursor selection. The original checkpoint records independent
replay as incomplete; that historical snapshot is not rewritten.

The later independent candidate replay is carried separately from run
`47644316753`, job `146065724119`; its exact marker occurs once and its duration
is 1,470.55 seconds. Both original root comparisons from job `146065724049`
completed with genuine mismatches. `carried/` contains fourteen exact original
members and provenance files copied from durable ledger commit
`8745dbb4b941c9db8cac4363c6ec6c94edcaa319`, under
`verification/bridge-status-20261206/evidence/axiom-continuation-{replay,interface}`.
Each member is checked against its fixed original digest. The source-bound
smoke checks these retained bytes; the old diagnostic ZIPs are not downloaded
again or described as freshly authenticated ZIP bytes. Their original artifact
IDs, hashes and run/job evidence remain explicit in the carried provenance.

The new workflow requires, in order:

1. Rejection fixtures, protected-source checks, exact entry-source transformation
   checks, complete core-Lean auditor smoke and source-byte binding, before any
   original candidate download. This smoke does not pretend to compile the
   actual entries without their imports.
2. Authentication of the newly successful compatibility ZIP, job/run provenance,
   original candidate through the unchanged verifier, and retained original
   replay/interface evidence.
3. Staging of exactly five object families: `AxiomDedekindStableChallenge`,
   `AxiomDedekindTransportedCandidate`, `AxiomDifferentiabilityCompatibility`,
   the canonical quantitative entry and `DedekindZetaZeroFree.Main`, including
   every emitted `.olean.private`/`.olean.server` sidecar.
4. Fresh compilation and independent exact-path named replay of each new entry.
   The protected original `AuditAxiomMain.lean` checks both public types and
   axiom lists. The new auditor separately checks each entry's actual direct
   dependency, both verified wrappers' own original roots, unchanged original
   type/proof hashes, exact native types, standard axiom sets, all family paths
   and the complete actual imported-module inventory.
5. Hashing every actual import object family, checking object stability, and
   deterministic recomputation of the distinct provider receipt. Only then is
   `axiom-compatible-provider-receipt.json` written with schema
   `erh-axiom-compatible-provider-v1` and `accepted=true`, `providerIssued=true`.

The original archived-root mismatch remains false in the receipt. The original
issuer is never called, and no old `AXIOM_MAIN_EXACT_TYPE` marker or old accepted
receipt is manufactured. Both original wrapper obligations remain required even
though the public Main source delegates through the quantitative public entry.

## Output and reuse boundary

The artifact retains all new entry objects, logs, audit expressions, source and
configuration hashes, the complete import-object manifest, the small successful
compatibility ZIP, and the explicit new receipt or failure status. It does not
upload another copy of the already-retained 609 MB original candidate archive.
The complete five-family manifest names the existing candidate and adapter
artifacts and the newly retained entry families. An explicit compatibility
consumer must authenticate these inputs and stage all five exact families before
using the provider; the old native provider schema does not validate this result.

The dependency inventory separately records the three exact Mathlib cache
metadata names `.olean.hash`, `.olean.private.hash` and `.olean.server.hash`.
They are not kernel objects and remain forbidden in the five provider families.
Failed runs retain any emitted new entry bytes and sidecars under
`quarantined-new-objects/`, labelled unaccepted; the workflow's unconditional
retention step also covers termination before the driver's `finally` block.

This directory contains source preparation until its own hosted run completes.
All Lean compilation and replay must run on GitHub. No original full transport,
unchanged deterministic mismatch, candidate replay or accepted adapter replay is
repeated. There is no new mathematical premise, no unconditional ERH claim, no
full Hecke realization, no cofinal/all-height claim, and no downstream Dottie
supplier/census acceptance or invented Axiom dependency.
