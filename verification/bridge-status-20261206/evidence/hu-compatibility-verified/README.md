# Hu compatibility adapter: verified scoped result

The actual prerequisite RHS preflight, five compatibility theorems, exact native Hecke wrapper and fresh independent adapter-module replay all completed successfully on GitHub. The evidence retains `compatibilityVerified=true`, `accepted=false`, `providerIssued=false`, `originalProviderGatesRun=false`. Original provider integration remains a separate obligation. This adapter result neither erases the original relocated-root definitional mismatch nor asserts unconditional ERH.

## Exact execution and artifacts

- Source: [5ad21fe723fbc5cb68327e00e0e1deb379cc2b44](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/commit/5ad21fe723fbc5cb68327e00e0e1deb379cc2b44).
- Hosted run: [47693540642](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47693540642); main job [146221360081](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47693540642/job/146221360081), smoke job 146221236496.
- Diagnostics artifact: [16004949740](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47693540642/artifacts/16004949740), 755861 bytes, SHA256 `d82c82c900e1214ad0121ae004e5a408acdeabbbc5c628ffd44211f9057d24aa`. GitHub expiry: 2027-01-05T19:50:24Z; the complete archive is also preserved here in base64.
- Exact receipt SHA256: `8ff7ace6de04833aeb039c8b8984ab28db1a0cbb7c5d2c3fbdac5fc1be30ad3a`.
- Fresh adapter object `HuDifferentiabilityCompatibility.olean`: 81912 bytes, SHA256 `d81936e7081f4d782237fbe6631679d7c13628bd906e87896c46972f403a29e5`. The ZIP also preserves the complete original `HeckeStableChallenge.olean`, `.olean.private`, `.olean.server` family, independently matched to the sealed original candidate manifest.
- Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Exact hypotheses and native scope

The preflight inspected the actual `HuArchived.hasFDerivAtFilter_iff_isLittleO` and native `hasFDerivAtFilter_iff_isLittleO` theorem declarations. It extracted each final `Iff` RHS while retaining every original `forall` domain, binder order and declared universe parameter (`u_1`, `u_2`, `u_3`). Both extracted closed propositions were kernel checked, including their exact level scopes, and their kernel comparison completed with `match`. The ephemeral safe definitions used to check universe scope were not exported and did not assert either proposition. This preflight authorized the subsequent proof attempt; it was not itself the compatibility proof.

Four compiled lemmas adapt complex Fréchet differentiability for arbitrary `f : ℂ → ℂ`, derivative `f' : ℂ →L[ℂ] ℂ`, filter `L : Filter (ℂ × ℂ)`, set `s : Set ℂ` and point `x : ℂ` as applicable. The first uses both actual iff theorems; the other three preserve the chain through `HasFDerivWithinAt`, `DifferentiableWithinAt` and `DifferentiableOn`.

`nativeHecke` has the exact unchanged type `HeckeSevenEighths.heckeL_zeroFreeStatement` and directly invokes `HuArchived.HeckeSevenEighths.heckeL_zeroFree`. The original statement and helper definitions are retained in the manifest-authenticated `authenticated-input-sources/HeckeStableChallenge.lean`. In particular, `HeckeCharacter K` is exactly `IdeleClassGroup (𝓞 K) K →ₜ* Circle`; the existing finite-idèle interface scope remains explicit, while full Hecke coverage is a separate obligation. The native statement is:

```lean
∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K),
  ∃ f : ℂ → ℂ, ∃ P : Set ℂ, P.Subsingleton ∧
    DifferentiableOn ℂ f Pᶜ ∧
    (∀ p ∈ P, p.re = 1 ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      ∀ᶠ s in 𝓝[≠] p, f s = g s / (s - p)) ∧
    (∀ s : ℂ, 1 < s.re →
      HasSum (fun I : Ideal (𝓞 K) => coeff χ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f s)) ∧
    ∀ s : ℂ, 7 / 8 < s.re → s ∉ P → f s ≠ 0
```

Its number-field/character quantifiers, pole condition, original coefficient series and exact `Re(s)>7/8` nonvanishing conclusion are all retained. All five theorem type/proof expressions, direct proof constants and transitive axiom sets are recorded in full. Each has exactly `Classical.choice`, `propext`, `Quot.sound`. The native wrapper type comparison completed with `match`.

## Verified chain and resources

| Hosted phase | Receipt elapsed seconds | Maximum RSS (KiB) | Exit |
| --- | ---: | ---: | ---: |
| Actual iff RHS preflight | 3.570394344 | 6,864,280 | 0 |
| Compile adapter | 30.216795652 | 6,910,888 | 0 |
| Audit five targets | 34.973621423 | 7,485,300 | 0 |
| Independently replay adapter | 1.867450369 | 6,631,856 | 0 |

All four phases retained `-M12000`. Each exact preflight/audit/replay marker occurs once. Independent byte review verified the ZIP/CRC/unique safe members, all source/log/resource/audit/preflight/object receipt links, challenge object family, configuration hashes, sealed original manifest and candidate link, actual prerequisite types, five exact targets, proof dependencies, root type/proof pins, and retained earlier declaration-probe provenance. No Lean execution occurred locally.

The preserved original root proof expression SHA256 is `b27f47f67ef6a41d1a3cbb28620a2a30201384908994e9effe56ffffb19ae400` in both preflight and final audit. Candidate SHA256 remains `89c396476a097c498862ebd3c68c75f5d0c3c95f4e060a313153cc0a9ab31c22`, from run 47652015879, source `4e7285406df51c81dd7ee9b640ee03771d2f8767`, original artifact 15995084375. The prior independent candidate replay remains run 47652015879/job 146090129672. This review did not redownload or freshly replay the 760265548-byte candidate archive. The hosted workflow reauthenticated it with the unchanged original verifier and refers to the already retained authenticated input artifact 16004797063, expiring 2027-01-05T19:24:32Z.

Original identity, helper, five auxiliary, four anchor, constructor, native-target, axiom, candidate/entry replay and provider obligations remain required by the separate compatibility-provider protocol. The names-only witness capsule does not constitute a fresh replay of the original declaration witnesses. Dottie height 31 retains its Hu → outer-strip supplier → complete-census dependency.

## Durable retention

`artifact-16004949740.zip.base64.txt` contains the entire original ZIP, including every complete UTF-8 report and all four binary objects. Small UTF-8 members are also retained as exact loose files. Expanded text reports larger than 300,000 bytes are preserved only inside the ZIP to avoid duplicate large repository files; no proof or type data has been dropped. Archive-only text members are `audit/original-root-types.json`, `preflight/original-root-types.json`, `audit/inspected-prerequisites.json` and `audit/theorems.json`. These are original archive member names, not claims that loose files exist. Decoding must yield 755861 bytes and SHA256 `d82c82c900e1214ad0121ae004e5a408acdeabbbc5c628ffd44211f9057d24aa`. `provenance.json` binds every original member and retained file; `validation.json` records all independent checks and exact expression hashes. `github-observation.json` retains the supplied artifact metadata. Supplementary challenge/replayer source copies are manifest authenticated and clearly separated from archive members.

Run `python3 verify-retained-evidence.py` from this directory to recheck retained hashes and compare every member against the decoded archive. It does not invoke Lean. No map, provider source or GitHub state was changed by this preservation task.

### Recover any original member exactly

The `exactOriginalMembers` inventory records the original member name, decoded byte length and SHA256. A `loosePath` value of `null` means that recovery from the complete archive is required. `validation.json` retains a clearly labelled hash/dependency summary of the checked theorem records; it does not replace the complete expression reports in the ZIP.

From this evidence directory, decode the original archive without changing any bytes:

```python
from pathlib import Path
import base64
encoded = Path("artifact-16004949740.zip.base64.txt").read_bytes()
Path("artifact-16004949740.zip").write_bytes(base64.b64decode(encoded))
```

After decoding, standard ZIP tools can recover any listed original member. For example, Python `zipfile.ZipFile("artifact-16004949740.zip").read("audit/theorems.json")` returns the complete original theorem report bytes. Match the member's byte count and SHA256 against `provenance.json`. `verify-retained-evidence.py` already performs this check for every member, including archive-only reports and binary objects.
