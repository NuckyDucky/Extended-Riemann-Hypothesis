# Pulse external dependency review

I reproduced the **exact set of 132,939 external names** in [outside.txt](walk-Pulse/outside.txt) from the 18,499 seeds of [WalkPulse](WalkPulse.lean#L131). The pinned engine graph has 3,968,624 directed references out of those names. Every reference resolved. Its reached axioms are `Classical.choice`, `Quot.sound` and `propext`. The disjoint project set has 40,087 names, giving **173,026 across 32 targets**. This agrees with [the seal](clients-Pulse/sealed.json) and [the independent Lean walk](LibraryPulse.log).

**Evidence boundary.** [LibraryPulse](LibraryPulse.lean#L38) checks actual imported constants for safety, partiality, placeholders, missing names and extra axioms. It records the reached names. It does not export its edges. The 3,968,624 references and their digest come from the engine projection. Equality of reached sets alone leaves open edge changes that do not alter reachability. The projection omits safety and partiality flags. [ReplayPulse](ReplayPulse.lean#L143) handles project replay, including the comparison of dependencies of changed reconstructed constants. This review only reads existing evidence.

## Reproduce this snapshot

Run from ERH-Local with the bundled Python runtime. The [script](ExternalReview.py) took about eight seconds locally. It opens two immutable SQLite projections with `mode=ro&immutable=1`. It never opens the live research database, imports project drivers or invokes Lean.

```powershell
$py = "$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe"
& $py -B -X utf8 .\work\orb-reinforce28\ExternalReview.py
```

The verifier pins the [Pulse seal](clients-Pulse/sealed.json) at `7bc16e386fe0b487562de643daa262a96429a1e4de7e773a444d34e1907d1265`, its immediate [Numeric parent](step-Numeric/sealed.json) and [supported baseline](supported/sealed.json). It rehashes the listed files, compares both copies of the project graph after decompression and checks the three driver source/log receipts. Replay and Walk have `supported` scope. Library has `clean` scope. The full ancestry and the original object checks remain with [integrate.py](integrate.py#L258) and [stage.py](stage.py#L28).

The separate engine evidence uses Lean 4.37.0, compiler `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`, Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and the pinned [manifest](../../L37/stable/lake-manifest.json). The script checks the stored export pins, worker sources, upstream data hashes, projected graph hashes and bindings. These revisions identify the evidence used.

| Profile | Revision | Role |
|---|---|---|
| `mathlib437` | `a5a727240511b2e04f0a4a15031b96e8604f1494542779af10b40310b7c19246` | External graph and upstream supplement |
| `sharp437` | `f5dced59e9ddd857682dc083b57ae64195254ff56c0d389fa396fd89eda286de` | Archived project edges for inherited names, separate raw overlap check |
| `live437` | `6c6c7ba1b2ac4c67177182e89e60d77738c57b0b845447ba709240e37f4c7d35` | Original 544-module Orb export. The replacement clients are outside this profile |

The loaded Sharp and live rosters each leave the same 11,701 upstream module names after removing project modules. Mathlib's export covers 11,307 of these. The 394 extras are in `Lean`. The 840 direct imports in [upstream.json](walk-Pulse/upstream.json) match the first-seen order in the project import table and lie in that larger roster. Matching counts alone would not check import flags or the full roster in the actual run. The Lean driver serializes and round-trips the flags. The raw Sharp bulk stream agrees on kind and direct dependency sets for all 9,610 overlapping external names, including resident helpers. No extra Lean module was needed to resolve a name via the Mathlib projection.

## How much of the boundary can be checked independently?

[WalkPulse](WalkPulse.lean#L28) writes local edges by index and one global set of directly referenced external names. It does not save each local declaration's external edges. A second traversal of all project graph rows would overstate the relevant boundary. I stopped at resident names and started at precisely the 32 receipt targets.

* The project walk reproduces [project.txt](walk-Pulse/project.txt) exactly. Two of 29 resident helpers are reached directly, `AddMonoidHom.mk.congr_simp` and `NumberField.minkowskiNormBound.eq_1`. The external walk also reaches `ClosedSubgroup.mk.congr_simp` and `Subring.mk.congr_simp`. Counting all four as direct stops would be incorrect.
* For 39,730 reached declarations with the same name and owner in the supported baseline, I matched theorem status and the complete local dependency set against the pinned live selections (2,269) or the Sharp graph (37,461). The inherited external edges and the two stops recover **18,482** distinct seeds. Every one occurs in [seeds.jsonl](walk-Pulse/seeds.jsonl). The remaining 357 project declarations across 33 modules include the new and substituted owners. The old profile cannot independently reconstruct those parents' edges. An unrestricted lookup by name would even introduce `WithBot.canLift`, absent from the current global external list.
* The **17** additional direct names are printed by the script. Six first appear in the global external roster between Numeric and Pulse. Nine of the 17 are already in the inherited transitive closure. The other eight add pairwise disjoint sets of 642 names in total, accounting for the complete difference from 132,297 names and 3,943,550 references. The source pointers below corroborate these eight uses. They are textual checks. WalkPulse supplies the direct boundary evidence.

| Additional direct name | Additional names including itself | Current source use |
|---|---:|---|
| `Complex.transcendental_log` | 620 | [OrbCutoff](OrbCutoff.lean#L22) |
| `Real.strictConcaveOn_rpow` | 10 | [OrbSplit](OrbSplit.lean#L22) |
| `AddMonoidHom.fiberEquivKerOfSurjective` | 5 | [OrbFibre](OrbFibre.lean#L57) |
| `Transcendental.pow` | 3 | [OrbCutoff](OrbCutoff.lean#L24) |
| `Nat.floor_add_natCast` | 1 | [OrbCharge](OrbCharge.lean#L139) |
| `WithBot.coe_sum` | 1 | [OrbCentered](OrbCentered.lean#L135) |
| `add_min` | 1 | [OrbSlope](OrbSlope.lean#L131) |
| `isAlgebraic_natCast` | 1 | [OrbCutoff](OrbCutoff.lean#L22) |

**Per-root caution.** For `OrbArithmetic.ByPulse.statement` alone the project traversal stops at the same two residents, leaving 39,907 project declarations. The [roots table](clients-Pulse/roots.tsv) counts 39,909 with the two helpers. Its 39,696 inherited parents and resident stops supply 18,480 projected seeds, already enough to reach the same 132,297-name inherited external closure. The exact 132,939 figure belongs to the union. For example, the local graph reaches `PrimeOrb.Cutoff.log_square` from `PrimeOrb.Cutoff.strict` and `OrbArithmetic.Feasible.exact_range` only. The 620-name increment cannot be assigned to the main receiver from these receipts.

## Duplicate handling and residual limits

[Bulk.lean](../lean-research-engine/lean/Bulk.lean#L127) uses `getUsedConstantsAsSet`, as do the replay drivers. [Lookup.lean](../lean-research-engine/lean/Lookup.lean#L48) records kernel-selected winners in its own imports. Of 698 repeated external names, 18 differ in kind or dependencies across recorded variants. None of those 18 enters this closure. The script would stop if one did, because different imports could select different bodies. It checks the remaining winners against the projection. Nineteen repeated names occur at the boundary and 93 in the closure. On the project side 329 repeated rows compare equal. Four comparisons differ in body for three `Clock.Expr` equation helpers, `deg.eq_def`, `mass.eq_def` and `leaves.eq_def`. None enters the project union.

Four seed spellings have numeric components. Lean's [decodeSeed](LibraryPulse.lean#L4) reverses the stored leaf-first components and preserves strings versus numerals. The script's printed-name comparison is valid for this roster. It should not replace typed decoding for arbitrary future Lean names.

The projected edge fingerprint is `c5e74cb14d4c195891340fc04e12350b0a5a8c1ffeb17db3b9c190fc55b0d04b`. [The traversal](ExternalReview.py#L216) hashes JSON records of the name, kind and sorted direct references in deterministic traversal order, including edges back to already visited names. For future edge-by-edge comparison the smallest useful extra evidence would be one digest per reached parent over a canonical typed name and sorted typed children, with the external children of local parents retained. Existing drivers and archives are untouched.
