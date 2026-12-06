# Axiom compatibility adapter: verified scoped result

The six compatibility theorems and both exact native wrappers passed hosted compilation, audit and a fresh independent adapter-module kernel replay. The original provider remains unissued: `compatibilityVerified=true`, `accepted=false`, `providerIssued=false`, `originalProviderGatesRun=false`. This evidence records an interface adapter, not unconditional ERH or a fresh successful direct comparison of either original relocated root.

## Exact execution and artifacts

- Source: [f6c9f8d6dbba397de5c0ca087de2b599fd2fdf82](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/commit/f6c9f8d6dbba397de5c0ca087de2b599fd2fdf82).
- Hosted run: [47693277185](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47693277185); main job [146220541012](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47693277185/job/146220541012), smoke job 146220409264.
- Diagnostics artifact: [16006072622](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47693277185/artifacts/16006072622), 217222 bytes, SHA256 `5552d65bf81a2ab86545a9ffae31db72727b29e44795acd4e9ff6a531b6a22a2`. GitHub expiry: 2027-01-05T19:48:15Z; the complete archive is also preserved here in base64.
- Exact receipt: `compatibility-result.json`, SHA256 `9a0024482403faa50ecdc73385913b565a4310e25c4a4a6f005502310f5eaf6d`.
- Fresh adapter object: `AxiomDifferentiabilityCompatibility.olean`, 55448 bytes, SHA256 `15d16a6986ab26ff6d02d48fa704b7f00b64f88b2747bbf83e3f74bc918aed95`; it is retained losslessly inside the base64 archive.
- Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Exact theorem scope

Four lemmas adapt complex Fréchet differentiability, for arbitrary `f : ℂ → ℂ`, derivative `f' : ℂ →L[ℂ] ℂ`, filter `L : Filter (ℂ × ℂ)`, set `s : Set ℂ` and point `x : ℂ` as applicable. `hasFDerivAtFilter_iff` uses both actually inspected native and archived `hasFDerivAtFilter_iff_isLittleO` theorems. The remaining lemmas extend that equivalence through `HasFDerivWithinAt`, `DifferentiableWithinAt` and `DifferentiableOn`. The filter product is the checked `SProd.sprod` application; the earlier `Filter.prod` compiler failure remains historical evidence.

`nativeMain` and `nativeQuantitative` each have the unchanged exact type `AxiomDedekindStableChallenge.statement`, whose authenticated source is retained under `authenticated-input-sources/`. Its full quantifiers and conclusion are:

```lean
∀ (K : Type) [Field K] [NumberField K],
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
    (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
    ∀ s : ℂ, 31 / 32 < s.re → s ≠ 1 → f s ≠ 0
```

Each wrapper directly uses its own unchanged original archived theorem. Both kernel native comparisons completed with `match`. All six exact type and proof expressions are preserved in the full ZIP member `audit/theorems.json` (archive-only), alongside their direct proof constants and the transitive axiom set `Classical.choice`, `propext`, `Quot.sound`. The audit retained both original root proof expressions and types. `rootTypesIdentical=true` means that the two original archived roots have the same type; it does not report an original-root/native definitional match.

## Verified chain and resource measurements

| Hosted phase | Receipt elapsed seconds | Maximum RSS (KiB) | Exit |
| --- | ---: | ---: | ---: |
| Compile adapter | 23.009 | 5,512,184 | 0 |
| Audit six targets | 50.009 | 6,099,700 | 0 |
| Independently replay adapter | 1.667 | 5,399,240 | 0 |

Each invocation retained `-M14000`. The exact audit completion marker occurs once and the exact `KERNEL_REPLAY AxiomDifferentiabilityCompatibility` marker occurs once. The original candidate was authenticated and preserved by the hosted workflow. This review verifies the full diagnostics ZIP, every receipt-linked source/log/resource/audit/object hash, the original manifest hash and candidate link, all fixed configuration hashes, prerequisite type/body pins, exact six targets, both native types, required proof dependencies and the unchanged root type pins against the prior retained frontier. It performs no local Lean execution and does not claim a new hash or replay of the large original candidate bundle.

The candidate remains SHA256 `5b5e42b2cc61e903a39c1ecc0a8e1d69bf1c51f03c96fa10192968688596021d` from original artifact 15982458325, source `fcd88b3c6002cd59b7a299378faf1ec61576ee72`. Its earlier independent candidate replay remains run 47644316753/job 146065724119. The successful adapter proof does not rerun or erase either completed original-root mismatch. Original provider identity/helper/constructor/axiom/object/entry obligations still require the separately reviewed compatibility-provider protocol.

## Durable retention and reproduction

`artifact-16006072622.zip.base64.txt` contains the entire original ZIP, including the binary adapter object and every complete original UTF-8 report. Small UTF-8 members are also retained as exact loose files. Expanded text reports larger than 300,000 bytes are preserved only inside the ZIP to avoid duplicate large repository files; no proof or type data has been dropped. This includes `audit/original-root-types.json`, `audit/inspected-prerequisites.json` and `audit/theorems.json`. These are original archive member names, not claims that loose files exist. Decoding must yield exactly 217222 bytes and SHA256 `5552d65bf81a2ab86545a9ffae31db72727b29e44795acd4e9ff6a531b6a22a2`. `provenance.json` binds every member and retained file; `validation.json` records the independent checks and individual theorem expression hashes. `github-observation.json` preserves the supplied GitHub metadata, including source/job/artifact association and expiry. The two files under `authenticated-input-sources/` are supplementary source copies verified against the original candidate manifest, not invented archive members.

Run `python3 verify-retained-evidence.py` from this directory to recheck file hashes, decode the archive and compare each original member. It does not invoke Lean. No map files, source protocol or GitHub state were changed by this preservation task.

### Recover any original member exactly

The `exactOriginalMembers` inventory records the original member name, decoded byte length and SHA256. A `loosePath` value of `null` means that recovery from the complete archive is required. `validation.json` retains a clearly labelled hash/dependency summary of the checked theorem records; it does not replace the complete expression reports in the ZIP.

From this evidence directory, decode the original archive without changing any bytes:

```python
from pathlib import Path
import base64
encoded = Path("artifact-16006072622.zip.base64.txt").read_bytes()
Path("artifact-16006072622.zip").write_bytes(base64.b64decode(encoded))
```

After decoding, standard ZIP tools can recover any listed original member. For example, Python `zipfile.ZipFile("artifact-16006072622.zip").read("audit/theorems.json")` returns the complete original theorem report bytes. Match the member's byte count and SHA256 against `provenance.json`. `verify-retained-evidence.py` already performs this check for every member, including archive-only reports and binary objects.
