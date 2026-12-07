# Theta character bridge

This integration makes a reusable part of the upstream theta-character machinery available to the project's actual discriminant-23 coefficients. The [reinforcement map](../../docs/proofs/theta-lift-reinforcement-map.md) places these files beside the existing two-scale identity, ordered painting, cylinder criteria, finite Dottie certificates, and spectral construction.

**Recorded result, December 6, 2026:** [run 47645204731](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47645204731), at `baa7784727ebf8c3e2560d4d04a4349331ef53f8`, passed all three independent jobs: twelve abstract targets, nine concrete Circle-character targets and thirteen finite-idele targets. Each job freshly compiled its adapters, checked exact types, axiom dependencies and printed definitions, and independently replayed its selected root. The concrete and finite-idele jobs used authenticated completed-library checkpoints. The [finite-idele evidence note](FINITE_IDELE.md) records the retry and artifact hashes.

The earlier [run 47620596036](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47620596036), at `1fb0057206383cd84297a98b2cd80655ae3023f1`, accepted the abstract stage and then stopped during concrete dependency compilation. Its [original stage receipt](receipts/run-47620596036/stage-acceptance/AbstractCharacter.json), [printed types](receipts/run-47620596036/logs/AbstractCharacter-types-and-axioms.log), [replay log](receipts/run-47620596036/logs/replay-ThetaClassCharacterBridge.log) and [provenance](receipts/run-47620596036/provenance.json) remain unchanged. The later three-stage success supersedes that incomplete concrete status.

The expanded full-clean continuation in [PR187](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/187) and [PR190](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/pull/190) has separate source and run identities. Its additional topological, CM, conjugation and anticyclotomic/base-change declarations remain prepared, with hosted mathematical gates pending at this update.

## Three accepted source modules

| Module | Construction and conclusions | Explicit remaining premises |
|---|---|---|
| [ThetaClassCharacterBridge](source/ThetaClassCharacterBridge.lean) | Restricts the square of an actual upstream `HeckeChar` to norm-one ideles, producing an `AutChar`; proves recovery by the actual upstream `baseChange`, equality of the entire finite-idele character and all local uniformizer values, and preservation of nontriviality. | The input character is anticyclotomic and its cube is one. Nontriviality is an additional premise only for the nontriviality conclusion. |
| [Discriminant23ThetaCharacter](source/Discriminant23ThetaCharacter.lean) | Packages the project's existing faithful cubic ideal-class character as Circle-valued, preserves its values and injectivity, proves the cubic recovery calculation, and identifies the existing ideal weights and convergent Euler product with that character. | The Euler-product statement retains its original domain `1 < w.re`. It uses the existing class character and its supplied proofs. |
| [Discriminant23FiniteIdeleCharacter](source/Discriminant23FiniteIdeleCharacter.lean) | Pulls the same Circle character back through the upstream finite-idele divisor and class maps; proves principal-idele triviality, the cube identity, every uniformizer value, and the original prime coefficients/Euler product. | This stage is algebraic. The Euler product retains `1 < w.re`; full adelic continuity and conjugation are supplied by the separate prepared continuation. |

There are 34 named exports across the focused reports: twelve in the abstract module, nine in the Circle-character module and thirteen in the finite-idele module. The predicate and definitions are printed as well as the complete theorem types. The new files contain no added axiom, admission, or target RH premise.

For an anticyclotomic character whose cube is one, the algebra behind the adapter is

$$
\mu=\psi^2|_{U(1)},\qquad
\mu(x/\bar x)=\left(\frac{\psi(x)}{\psi(\bar x)}\right)^2
=\psi(x)^4=\psi(x).
$$

The abstract theorem uses equality in the upstream `HeckeChar` type, so finite-idele and uniformizer equalities follow for every place. The concrete module uses the original project character, not a replacement list of prime coefficients.

## Prepared continuation and next arithmetic gates

The accepted finite-idele pullback already retains the original principal and uniformizer identities. At [PR190's source commit](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/9ac0f1ca9dd5bcb2bfedba1d2c821d3bcd7340ca), the prepared continuation adds 24 topological targets, 11 CM/Hecke targets and 18 conjugation/anticyclotomic targets. It constructs the actual `discriminant23HeckeChar` and `discriminant23AutChar` and supplies source proofs of exact base-change, finite-part, prime-coefficient and Euler-product recovery.

[Full clean run 47738851501](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/47738851501) checks all **87 named targets and seven independent roots** at that commit. Its preflight passed; the mathematical compilation, axiom and replay gates remain pending at this update. Its same-run source-built dependency foundation is separate from this directory's historical checkpoint workflow.

The next small character module should prove `discriminant23HeckeChar ≠ 1` using the original nontrivial norm-two class, derive `discriminant23AutChar ≠ 1` through base change, and supply `AutChar.HasWeight discriminant23AutChar 0 1`. The latter asserts zero archimedean weight and trivial tame residue characters. It is a different upstream predicate from the already prepared `IsHeckeOfType` statement on the Hecke finite part. The pointwise cube identity and exact order three can be packaged with those results.

Applying theta estimates then requires an explicit field and coefficient adapter. The generic theta interface assumes `WeilData E`, including `StablyUnram E` and its primitive 5040th-root condition; the current degree-two F23 cannot directly supply it. The quantitative `Parameters` family also has `64 < P.d` and uses an auxiliary field `P.E s`, so `P.d = 23` is not an instance. Choose and justify the field transport or adapt the relevant interface, preserving the actual character and coefficients. Specify the spaces, rank/signature conditions, weights, levels and twists, then match the resulting signed sum to the existing `complementaryChange` at the same cutoff and normalization.

The [next-gate section of the reinforcement map](../../docs/proofs/theta-lift-reinforcement-map.md#next-lean-gates) links the precise primary definitions. The [two-scale map](../../docs/proofs/grant-two-scale.md) retains the signed complementary estimate and its cofinal-window quantifiers. Those quantitative inputs remain to be supplied after the character and field interfaces.

## Pinned environment and ownership

- Mathematical project sources: `388230f992d2b49255e26b648716bc497be9a781`.
- Lean 4.35.0: `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- `lsernau/grh-lean`: `72fead102f663d5c7a407964a13dc0cf9d977207`, package `grh-compact`, source directory `src`.
- New adapter and runner bytes: the workflow's checked-out commit and recorded SHA-256 hashes.

The compact API's `HeckeChar` and `AutChar` names are global. Their counterparts in the survey's larger `grh/` presentation are in `New`. The job compiles the actual compact source owners and records the pinned package's `srcDir`, Lean options, argument list, and configuration hash.

## GitHub verification

[Workflow definition](../../.github/workflows/theta-character-bridge.yml)

The root Lake configuration registers the abstract and Circle modules as the `ThetaCharacterBridge` library. A prepared project environment can build this explicit target with `lake build ThetaCharacterBridge`; downstream files can import either module by name. The focused GitHub audit below also selects the finite-idele module explicitly and preserves exact types, source/object identities and replay evidence.

The workflow exposes three independent jobs, with fail-fast disabled:

1. **Abstract character:** rebuilds its small source closure and runs all twelve declaration checks and the root replay.
2. **Discriminant-23 character:** restores authenticated completed dependencies, freshly builds the adapters, and runs all nine declaration checks and the root replay.
3. **Discriminant-23 finite-idele character:** restores authenticated completed dependencies, freshly builds all three adapters, and runs all thirteen finite-idele declaration checks and its root replay.

Each job writes `accepted.json` only for its selected stage, with `allThetaStagesCheckedInThisJob: false`. All three jobs must pass to accept this combined 34-target integration. A success in one job remains visible when the other stops. Each stage retains exact printed types, the axiom gate allowing only `propext`, `Classical.choice`, and `Quot.sound`, source/object hashes, and LeanChecker replay of its exact newly built root object.

### Continuing completed work

The concrete and finite-idele jobs default to an eligible retained checkpoint from a completed push or manual run of this workflow on the same repository and branch. The first concrete continuation used the authenticated checkpoint from run `47620596036`. The downloader checks GitHub's run identity and artifact SHA-256; the restore gate then checks compiler/version pins, source configuration, actual current source hashes, imports, compiler arguments, completed transitive dependency records and object hashes. Only completed library modules are restored. Interrupted modules and all three adapter objects are excluded. Earlier acceptance receipts and replay markers are not imported.

The historical checkpoint includes IR sidecars whose bytes are authenticated by its full ZIP digest. New checkpoints record individual hashes for those sidecars as well as the Lean objects. A restored dependency is marked as compiled in its original run; each selected adapter, type/axiom report and exact-root replay is executed afresh.

The concrete and finite-idele jobs fail early if no usable checkpoint is available. A manual dispatch may explicitly select an artifact/digest or permit a fresh build. It does not silently restart the full dependency chain after a missing or invalid checkpoint.

### Budgets and evidence

The abstract job has a 25-minute GitHub cap and a 15-minute internal budget, reserving three minutes before starting another module. The concrete job has a 90-minute cap and a 70-minute internal budget, reserving ten minutes before starting another module. The finite-idele job has a 150-minute cap and a 120-minute internal budget, reserving fifteen minutes. Outer process limits and post-run artifact steps retain time for checkpointing. These are resource ceilings, not completion forecasts. The preflight reports the exact restored/pending module counts and the previously measured compilation time recovered.

Completed dependency records are packaged after success or failure, and evidence/checkpoint artifacts request 30-day retention. A timeout leaves verification incomplete and preserves completed work; it never emits theorem acceptance. The runner invokes neither the spectral audit nor the finite-certificate/Hu-provider pipeline, and keeps its guard against unrelated terminal proof roots.

For a prepared GitHub environment, the abstract stage is:

```sh
python3 changes/verification/theta-character-bridge/run_audit.py \
  --repo /path/to/pinned-source-checkout \
  --changes /path/to/this-change-checkout \
  --evidence /path/to/fresh-evidence \
  --objects /path/to/fresh-objects \
  --stage abstract --time-budget-seconds 900 --reserve-seconds 180
```

The other invocations select `--stage concrete` or `--stage finite-idele` and add `--checkpoint-zip` and `--checkpoint-receipt` using the downloader's authenticated outputs. Every invocation starts with empty object and proof-evidence directories; verified checkpoint recovery happens only after pinned setup. The evidence directory may initially contain the map-validation report and log.

The [map checker](../../tools/check_reinforcement_map.py) checks node/edge references, allowed immutable source pins, and current checkout-relative sources. Its receipt explicitly says `kernel_verification_performed: false` and `mathematical_statuses_promoted: false`. Historical source URLs remain attributed to their recorded commits; remote contents are not re-fetched by that inexpensive structural check.

## Updating the map

Give each new connection a stable node/edge ID, field scope, actual quantifiers, named source declaration, and evidence status in [the JSON map](../../docs/proofs/theta-lift-reinforcement-map.json). Keep the readable explanation in the companion Markdown. Existing sources use immutable commit URLs; new files in the same change use checkout-relative links, whose bytes are hashed by the map job. A new historical source revision must be listed explicitly in `additional_source_pins` with its provenance reason.

Promote a prepared mathematical entry only when the relevant compiler/replay evidence exists. Preserve the theorem's real premises when doing so: a verified conditional theorem supplies its stated implication. The next task is the first required connection that the preceding accepted construction actually exposes.
