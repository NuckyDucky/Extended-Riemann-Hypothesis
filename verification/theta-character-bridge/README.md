# Theta character bridge

This integration makes a reusable part of the upstream theta-character machinery available to the project's actual discriminant-23 coefficients. The [reinforcement map](../../docs/proofs/theta-lift-reinforcement-map.md) places these files beside the existing two-scale identity, ordered painting, cylinder criteria, finite Dottie certificates, and spectral construction.

**Status at publication:** the new source has been independently reviewed and is queued for fresh Lean compilation and replay. The mathematical acceptance is the GitHub job's exact source-bound stage receipt. Source review and the map's structural check do not replace that receipt.

## Two supplied source modules

| Module | Construction and conclusions | Explicit remaining premises |
|---|---|---|
| [ThetaClassCharacterBridge](source/ThetaClassCharacterBridge.lean) | Restricts the square of an actual upstream `HeckeChar` to norm-one ideles, producing an `AutChar`; proves recovery by the actual upstream `baseChange`, equality of the entire finite-idele character and all local uniformizer values, and preservation of nontriviality. | The input character is anticyclotomic and its cube is one. Nontriviality is an additional premise only for the nontriviality conclusion. |
| [Discriminant23ThetaCharacter](source/Discriminant23ThetaCharacter.lean) | Packages the project's existing faithful cubic ideal-class character as Circle-valued, preserves its values and injectivity, proves the cubic recovery calculation, and identifies the existing ideal weights and convergent Euler product with that character. | The Euler-product statement retains its original domain `1 < w.re`. It uses the existing class character and its supplied proofs. |

There are 21 named exports in the focused type/axiom report: twelve in the abstract module and nine in the concrete module. The predicate and definitions are printed as well as the complete theorem types. The new files contain no added axiom, admission, or target RH premise.

For an anticyclotomic character whose cube is one, the algebra behind the adapter is

$$
\mu=\psi^2|_{U(1)},\qquad
\mu(x/\bar x)=\left(\frac{\psi(x)}{\psi(\bar x)}\right)^2
=\psi(x)^4=\psi(x).
$$

The abstract theorem uses equality in the upstream `HeckeChar` type, so finite-idele and uniformizer equalities follow for every place. The concrete module uses the original project character, not a replacement list of prime coefficients.

## The next arithmetic connection

The actual ideal-class character still needs its adelic realization. Upstream's [idele divisor/class map](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/ClassField/Places/AdeleNorm.lean) provides a starting point and exact uniformizer and principal-idele formulas. The next implementation should:

1. Supply the appropriate CM interface for the project's quadratic field and compose the existing idele/class map with `discriminant23CircleCharacter`.
2. Prove continuity and triviality on principal ideles.
3. Prove that idele conjugation gives the inverse ideal-class character value, keeping the ideal-class orientation explicit.
4. Prove its uniformizer values agree with the original `discriminant23ClassWeight` values and instantiate `baseChange_cubicAutChar`.

The class-inverse calculation in the concrete file does not itself identify complex conjugation of ideles with class inversion. After this adapter, the quantitative task is still to match the theta data and its height/divisibility losses to the existing `complementaryChange` estimate. The [existing two-scale map](../../docs/proofs/grant-two-scale.md) records that exact signed quantity and its cofinal-window quantifiers.

## Pinned environment and ownership

- Mathematical project sources: `388230f992d2b49255e26b648716bc497be9a781`.
- Lean 4.35.0: `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- `lsernau/grh-lean`: `72fead102f663d5c7a407964a13dc0cf9d977207`, package `grh-compact`, source directory `src`.
- New adapter and runner bytes: the workflow's checked-out commit and recorded SHA-256 hashes.

The compact API's `HeckeChar` and `AutChar` names are global. Their counterparts in the survey's larger `grh/` presentation are in `New`. The job compiles the actual compact source owners and records the pinned package's `srcDir`, Lean options, argument list, and configuration hash.

## GitHub verification

[Workflow definition](../../.github/workflows/theta-character-bridge.yml)

The root Lake configuration registers the two modules as the `ThetaCharacterBridge` library. A prepared project environment can build this explicit target with `lake build ThetaCharacterBridge`; downstream files can import either module by name. The focused GitHub audit below additionally preserves exact types, source/object identities and replay evidence.

The focused job runs the inexpensive map check first, then compiles and independently replays two stages in order:

1. `AbstractCharacter`: the generic upstream character construction.
2. `Discriminant23Character`: the actual class-character and Euler-coefficient integration.

A completed first-stage receipt remains available if the second stage fails. Whole-run `accepted.json` is written only after both stages succeed. Each stage includes exact printed types, an axiom gate allowing only `propext`, `Classical.choice`, and `Quot.sound`, fresh source/object hashes, and LeanChecker replay of the exact newly produced root object. Failed compilation stops that stage and preserves its diagnostic log.

The runner reuses pinned source-owner initialization and serial build/replay methods. It invokes neither the spectral dependency audit nor the finite-certificate/Hu-provider pipeline. It rejects unexpected terminal proof roots in this character-only closure. That build-scope guard is separate from the declaration-level provenance audit documented elsewhere.

The workflow has a 90-minute job limit and an 80-minute bounded compiler pipeline. Those are resource ceilings, not runtime forecasts. Evidence artifacts are retained for 30 days; partial dependency objects from a failure are retained for three days. Use fresh evidence and object directories for a standalone rerun. The evidence directory may initially contain the map-validation report and log produced by the first workflow step.

In the prepared GitHub environment:

```sh
python3 changes/verification/theta-character-bridge/run_audit.py \
  --repo /path/to/pinned-source-checkout \
  --changes /path/to/this-change-checkout \
  --evidence /path/to/fresh-evidence \
  --objects /path/to/fresh-objects
```

The [map checker](../../tools/check_reinforcement_map.py) checks node/edge references, allowed immutable source pins, and current checkout-relative sources. Its receipt explicitly says `kernel_verification_performed: false` and `mathematical_statuses_promoted: false`. Historical source URLs remain attributed to their recorded commits; remote contents are not re-fetched by that inexpensive structural check.

## Updating the map

Give each new connection a stable node/edge ID, field scope, actual quantifiers, named source declaration, and evidence status in [the JSON map](../../docs/proofs/theta-lift-reinforcement-map.json). Keep the readable explanation in the companion Markdown. Existing sources use immutable commit URLs; new files in the same change use checkout-relative links, whose bytes are hashed by the map job. A new historical source revision must be listed explicitly in `additional_source_pins` with its provenance reason.

Promote a prepared mathematical entry only when the relevant compiler/replay evidence exists. Preserve the theorem's real premises when doing so: a verified conditional theorem supplies its stated implication. The next task is the first required connection that the preceding accepted construction actually exposes.
