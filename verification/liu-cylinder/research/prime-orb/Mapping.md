# Where the 5,250 Tensor declarations enter the price pair

[Proof of the pair](orb-arithmetic27/OrbInput.lean#L18) · [Two inputs](orb-arithmetic27/OrbFoundation.lean#L89) · [Module index](#module-index) · [Declaration map](Mapping.tsv) · [Reproduce](Mapping.py)

For any number field and digit prime `Q`, **`OrbArithmetic.price_pair` chooses three compatible objects together**. It gives a price `H` over the algebraic closure of the rationals, an embedding `i` of the number field there, and a price `J` over the residue field modulo `Q.q`. Here a price measures the cost of a tensor in a given layout. Compatibility has two parts.

* **`ProductFormulaAt`** gives a weighted bound at the chosen embedding. Given a nonzero integral tensor, a finite set of finite places and a positive parameter, one can choose local samples so that their weighted price differences plus the scaled archimedean term are nonnegative.
* **`IsReduction`** says that on every finite planar layout, the price after reducing the entries is at most the corresponding global price before reduction.

The conclusion concerns compatible prices. The size of the dependency graph says nothing by itself about the strength of a prime estimate.

## Follow the two inputs

Read the arrows as “uses”. The two inputs meet at `price_exists`, which passes the obstruction as an argument to the local product formula proof.

```text
OrbArithmetic.price_pair
├── price_exists
│   ├── Price.LocalProductFormula.global
│   ├── FieldTarget.OrbPriceInput.local_product (L)
│   │   └── at_identity → field_price and thermalize
│   └── FieldTarget.OrbMatrixInput.matrix_obstruction (M)
│       ├── compression → patch → crossing rule
│       └── host, first cut and second cut
└── reduction → ProductFormulaAt.exists_reduction
```

**M reaches 4,460 Tensor declarations. L reaches 822.** They share 32, comprising 20 in `Layout` and 12 in `Diagonal.PatchCrossing`. The union has 4,428 exclusive to M, 790 exclusive to L and 32 shared. Together these cover every Tensor name reached from the pair. Exclusive means exclusive between these two walks. A third route from the root can still reach the same name.

### M — Why a cheap crossing cannot always work

[The contradiction](orb-arithmetic27/OrbFoundation.lean#L190) proves `FieldTarget.RootedPrice.Obstruction`. There are fixed natural numbers A and D with D positive such that at arbitrarily large widths w, **every injective coding fails** the specified approximation test. The test asks for at most 2^(⌊w/D⌋) binary matrix terms with bounded integer coefficients that fit all four labels simultaneously, up to the prescribed modular error. The failed width rules out all such codes at once.

1. **From matrices to a local rule.** Negating the obstruction gives eventual fits for each admissible pair of parameters. `RootedPrice.local_rule` absorbs the coefficients into the terms and turns the coded crossing into the equality test on two pairs of labels. `CrossingImpliesPatch.assemblyStep` converts these rules into replacements for patches of a network.
2. **From patches to compression.** `HasPanelCert`, `HasOpenLift`, `SparseGenus` and `HasSeparator` supply checks on panels, routing and small cuts. `PatchImpliesCompression.assemblyStep` combines these with the patch rule. The **Disk** modules handle boundaries and genus. **Separator** organizes the cuts and **DSL** implements bounded local checks using bits. **Grammar** describes how windows can be substituted and put back together in a compression round.
3. **Two approximations at one scale.** `CompressionImpliesPhaseA.assemblyStep` and `Recut.assemblyStep` have separate thresholds. The proof chooses one scale above their maximum. For a fast host F the first cut produces a smaller description A₁, then the second turns that very description into B. Each step has error at most 1/4 modulo even integers, for every input. **Soup** is the source name for the scalar descriptions. **PhaseA** arranges the network into the first format. **PhaseB** factors jobs and encodes them in rows for the second. The support modules track scales, rounding, sizes and error.
4. **The decisive input.** `Host.assemblyStep` gives F with a guarantee against every sufficiently small, fast B. Once B is known, there is an input x with F(x) = 1 + B(x). The two bounds at that same x put the difference within 1/2 of an even integer. But 1 is a full unit away from the nearest even integer. This contradiction proves the obstruction. The **Host** modules build and verify the simulation behind that guarantee.

### L — How the obstruction gives prices

[The field argument](orb-arithmetic27/OrbFoundation.lean#L51) takes the obstruction as a hypothesis. `laws` converts it to tensor pricing laws. For a complex embedding, `field_price` uses planar geometry and a finite test to obtain the pair bounds. `of_pairs` converts the planar price to a cold price with the radius and integer estimates. Then `at_identity` applies `thermalize` using the resulting height control. This yields the product formula at the identity of each embedded number field, exactly the input to `local_product`.

* **Layout** records how tensor factors are arranged and restricted. **Price** handles bit costs, powers, sums and sharing. **WireGeometry** translates between price information and distances on finite sets of sites, including comparisons and crossing tests.
* **Flat** handles widths, masks, profiles and the passage to wires. **Dual** supplies symmetric tensor compression, used along the width estimates. **Tropical** supplies separation machinery for ordered products and joins. The six **Robust** entries describe permitted targets and their constructors.

Finally `price_exists` uses global descent to obtain a single H valid for all embeddings. The proof chooses i, specializes the product formula to i, then uses surjectivity of the residue map to obtain J for that same choice. This explains why the reduction proof and the field argument fit together.

## How to inspect a connection

Run from this directory with Python 3.11 or later. The default checks the saved map and table. Use `--write` to regenerate them.

```sh
python -B Mapping.py
python -B Mapping.py --trace OAI.NumberTheory.Transcendence.Tensor.Flat.width
python -B Mapping.py --trace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep
```

The first trace goes through `IsReduction`. That predicate occurs in the **type** of the pair. Its definition uses `Flat.width`. Thus even a different proof of the same statement can retain Tensor references. The second trace goes through `price_exists` and `matrix_obstruction` to the host construction.

[Mapping.tsv](Mapping.tsv) keeps all **8,455** reachable project declarations so the intermediate steps stay visible. Filter out group `context` to obtain the **5,250** Tensor entries. Of these, **3,555** carry Lean’s theorem flag. The other **1,695** include definitions, structures, constructors and generated declarations. A generated proof can have its own row.

| Column | Reading |
|---|---|
| `id`, `name`, `owner` | Zero-based graph row, exact Lean name and owning module. Use the ID to join rows. |
| `group`, `kind`, `branch` | Module family, theorem flag and reachability from M, L, both or neither. |
| `parent` | Follow back to the pair along one shortest path. Ties use ascending graph IDs during breadth-first search. |
| `type` | Direct references in the declaration’s type, including any also present in its body. |
| `additional` | Direct references in the full graph absent from the type. For a theorem these expose additional proof dependencies, for a definition they expose implementation dependencies. |
| `users` | Reverse links from both categories, restricted to this walk. |

All three lists use comma-separated IDs. For example, look up root 36476 and follow its type reference 23809 to `IsReduction`. Use `users` to find alternative routes that the single parent pointer omits.

## Scope and source

[Mapping.py](Mapping.py) checks the two directly published inputs in [clients-Final](orb-reinforce28/clients-Final/) by SHA-256. It uses the full project edges in column 5 of the decompressed graph and the type edges in column 6. It stops before counting or expanding any of the 29 names in [resident.txt](orb-reinforce28/clients-Final/resident.txt). The decompressed graph digest begins `64d8bc34`. The export covers project references within that boundary. Use [Verify.py](Verify.py) for release integrity and [Replay.py](Replay.py) for the compiler workflow.

The module filter is the owner prefix `OAI.NumberTheory.Transcendence.Tensor.`. For example, `Diagonal.Graded.Numeric.assemblyStep` under that namespace belongs to `OrbNumeric` in this export and remains in the context rows. Reachability includes definitions and generated helpers. It establishes neither necessity nor independence of any proposed replacement.

## Module index

The module column omits the common Tensor prefix. Counts include only declarations reached from the pair. Theorems are a subset of Names. The last three columns partition Names by the two walks.

<!-- module table -->
| Group | Module | Names | Theorems | M only | Both | L only |
|---|---|---:|---:|---:|---:|---:|
| DSL | `Diagonal.DSL` | 107 | 74 | 107 | 0 | 0 |
| DSL | `Diagonal.DSLArithmetic` | 104 | 95 | 104 | 0 | 0 |
| DSL | `Diagonal.DSLGrid` | 62 | 47 | 62 | 0 | 0 |
| DSL | `Diagonal.DSLLift` | 35 | 23 | 35 | 0 | 0 |
| DSL | `Diagonal.DSLLogic` | 114 | 108 | 114 | 0 | 0 |
| DSL | `Diagonal.DSLRealize` | 65 | 32 | 65 | 0 | 0 |
| Diagonal support | `Diagonal.BoundCore` | 43 | 30 | 43 | 0 | 0 |
| Diagonal support | `Diagonal.Clip` | 29 | 27 | 29 | 0 | 0 |
| Diagonal support | `Diagonal.Final` | 4 | 1 | 4 | 0 | 0 |
| Diagonal support | `Diagonal.Jobs` | 63 | 44 | 63 | 0 | 0 |
| Diagonal support | `Diagonal.Map` | 51 | 26 | 51 | 0 | 0 |
| Diagonal support | `Diagonal.MesoSpec` | 27 | 14 | 27 | 0 | 0 |
| Diagonal support | `Diagonal.Near` | 21 | 19 | 21 | 0 | 0 |
| Diagonal support | `Diagonal.Scale` | 34 | 20 | 34 | 0 | 0 |
| Diagonal support | `Diagonal.SocketCharge` | 20 | 18 | 20 | 0 | 0 |
| Disk | `Diagonal.Disk` | 28 | 13 | 28 | 0 | 0 |
| Disk | `Diagonal.DiskBasic` | 51 | 46 | 51 | 0 | 0 |
| Disk | `Diagonal.DiskCable` | 24 | 20 | 24 | 0 | 0 |
| Disk | `Diagonal.DiskEuler` | 129 | 96 | 129 | 0 | 0 |
| Disk | `Diagonal.DiskPanel` | 67 | 44 | 67 | 0 | 0 |
| Disk | `Diagonal.DiskRouting` | 93 | 69 | 93 | 0 | 0 |
| Disk | `Diagonal.DiskSpec` | 20 | 9 | 20 | 0 | 0 |
| Disk | `Diagonal.DiskWindow` | 39 | 23 | 39 | 0 | 0 |
| Dual | `Dual.Symmetric` | 12 | 10 | 0 | 0 | 12 |
| Flat | `Flat.Defs` | 3 | 2 | 0 | 0 | 3 |
| Flat | `Flat.Geometry` | 59 | 41 | 0 | 0 | 59 |
| Flat | `Flat.Mask` | 27 | 18 | 0 | 0 | 27 |
| Flat | `Flat.Profile` | 73 | 58 | 0 | 0 | 73 |
| Flat | `Flat.Upgrade` | 73 | 54 | 0 | 0 | 73 |
| Grammar | `Diagonal.GrammarExpand` | 158 | 113 | 158 | 0 | 0 |
| Grammar | `Diagonal.GrammarKnit` | 57 | 22 | 57 | 0 | 0 |
| Grammar | `Diagonal.GrammarProject` | 87 | 67 | 87 | 0 | 0 |
| Grammar | `Diagonal.GrammarReplace` | 171 | 94 | 171 | 0 | 0 |
| Grammar | `Diagonal.GrammarReset` | 116 | 81 | 116 | 0 | 0 |
| Grammar | `Diagonal.GrammarSocket` | 46 | 36 | 46 | 0 | 0 |
| Grammar | `Diagonal.GrammarSpec` | 35 | 16 | 35 | 0 | 0 |
| Grammar | `Diagonal.GrammarStep` | 127 | 103 | 127 | 0 | 0 |
| Grammar | `Diagonal.GrammarZipper` | 94 | 66 | 94 | 0 | 0 |
| Host | `Diagonal.Host` | 16 | 4 | 16 | 0 | 0 |
| Host | `Diagonal.HostCargo` | 97 | 53 | 97 | 0 | 0 |
| Host | `Diagonal.HostCodec` | 14 | 14 | 14 | 0 | 0 |
| Host | `Diagonal.HostNetwork` | 98 | 67 | 98 | 0 | 0 |
| Host | `Diagonal.HostPacket` | 113 | 49 | 113 | 0 | 0 |
| Host | `Diagonal.HostSimulate` | 90 | 58 | 90 | 0 | 0 |
| Host | `Diagonal.HostVerify` | 65 | 41 | 65 | 0 | 0 |
| Layout | `Layout` | 65 | 39 | 0 | 20 | 45 |
| Layout | `Layout.Basic` | 47 | 42 | 0 | 0 | 47 |
| Layout | `Layout.Restrictions` | 33 | 33 | 0 | 0 | 33 |
| Patch | `Diagonal.PatchCrossing` | 16 | 2 | 4 | 12 | 0 |
| Patch | `Diagonal.PatchCut` | 34 | 29 | 34 | 0 | 0 |
| Patch | `Diagonal.PatchDecoder` | 60 | 44 | 60 | 0 | 0 |
| Patch | `Diagonal.PatchFinish` | 40 | 36 | 40 | 0 | 0 |
| Patch | `Diagonal.PatchInitial` | 14 | 13 | 14 | 0 | 0 |
| Patch | `Diagonal.PatchLocal` | 23 | 12 | 23 | 0 | 0 |
| Patch | `Diagonal.PatchNetwork` | 62 | 36 | 62 | 0 | 0 |
| Patch | `Diagonal.PatchPolygon` | 114 | 59 | 114 | 0 | 0 |
| Patch | `Diagonal.PatchSpec` | 23 | 10 | 23 | 0 | 0 |
| Patch | `Diagonal.PatchStraighten` | 56 | 52 | 56 | 0 | 0 |
| Patch | `Diagonal.PatchUncross` | 96 | 57 | 96 | 0 | 0 |
| PhaseA | `Diagonal.PhaseA` | 19 | 14 | 19 | 0 | 0 |
| PhaseA | `Diagonal.PhaseABus` | 79 | 41 | 79 | 0 | 0 |
| PhaseA | `Diagonal.PhaseALoom` | 92 | 49 | 92 | 0 | 0 |
| PhaseA | `Diagonal.PhaseALoomHost` | 21 | 18 | 21 | 0 | 0 |
| PhaseA | `Diagonal.PhaseASpeed` | 18 | 15 | 18 | 0 | 0 |
| PhaseA | `Diagonal.PhaseAWeave` | 61 | 37 | 61 | 0 | 0 |
| PhaseB | `Diagonal.PhaseBOutput` | 98 | 75 | 98 | 0 | 0 |
| PhaseB | `Diagonal.PhaseBProfile` | 109 | 55 | 109 | 0 | 0 |
| PhaseB | `Diagonal.PhaseBRows` | 67 | 31 | 67 | 0 | 0 |
| PhaseB | `Diagonal.PhaseBSlabs` | 51 | 32 | 51 | 0 | 0 |
| Price | `Price` | 24 | 4 | 0 | 0 | 24 |
| Price | `Price.Basic` | 61 | 57 | 0 | 0 | 61 |
| Price | `Price.Power` | 17 | 16 | 0 | 0 | 17 |
| Price | `Price.Sums` | 13 | 12 | 0 | 0 | 13 |
| Price | `Price.Width` | 40 | 31 | 0 | 0 | 40 |
| Robust | `Robust.Spec` | 6 | 0 | 0 | 0 | 6 |
| Separator | `Diagonal.SeparatorBlock` | 25 | 12 | 25 | 0 | 0 |
| Separator | `Diagonal.SeparatorConstruction` | 13 | 8 | 13 | 0 | 0 |
| Separator | `Diagonal.SeparatorDecision` | 56 | 47 | 56 | 0 | 0 |
| Separator | `Diagonal.SeparatorFast` | 40 | 30 | 40 | 0 | 0 |
| Separator | `Diagonal.SeparatorGraded` | 91 | 72 | 91 | 0 | 0 |
| Separator | `Diagonal.SeparatorMeso` | 11 | 7 | 11 | 0 | 0 |
| Separator | `Diagonal.SeparatorProgress` | 74 | 66 | 74 | 0 | 0 |
| Separator | `Diagonal.SeparatorRound` | 49 | 26 | 49 | 0 | 0 |
| Separator | `Diagonal.SeparatorSpec` | 48 | 24 | 48 | 0 | 0 |
| Separator | `Diagonal.SeparatorTree` | 77 | 54 | 77 | 0 | 0 |
| Soup | `Diagonal.Soup` | 64 | 28 | 64 | 0 | 0 |
| Soup | `Diagonal.SoupCalculus` | 24 | 22 | 24 | 0 | 0 |
| Soup | `Diagonal.SoupFast` | 101 | 77 | 101 | 0 | 0 |
| Tropical | `Tropical.Separation` | 81 | 62 | 0 | 0 | 81 |
| WireGeometry | `WireGeometry.Comparison` | 22 | 18 | 0 | 0 | 22 |
| WireGeometry | `WireGeometry.Crossing` | 67 | 46 | 0 | 0 | 67 |
| WireGeometry | `WireGeometry.Defs` | 27 | 15 | 0 | 0 | 27 |
| WireGeometry | `WireGeometry.LogPrice` | 14 | 7 | 0 | 0 | 14 |
| WireGeometry | `WireGeometry.Realize` | 46 | 18 | 0 | 0 | 46 |
| **Total** | **94 modules** | 5250 | 3555 | 4428 | 32 | 790 |
