# The Prime Orb arithmetic receiver

**Start with the [12-page research note](Prime-Orb-Arithmetic.pdf).** The original arithmetic receiver and the upper bound outside a set of bounded logarithmic length have passed the combined replay below. The later pointwise extension is labeled separately.

| Question | Where to look |
|---|---|
| Does the actual prime excess pay for the whole interpolation interval? | [Construction and exact budget](Report.md) and [the direct proof](OrbDirect.lean) |
| Can we read the actual individual contributions at 277 and 139? | [Transformations](OrbCylinders.lean) and [price equality](OrbAccess.lean) |
| Does it satisfy the original partial-price criterion? | [One and two cylinders](OrbApplication.lean) and [criterion](OrbPrior.lean) |
| What if the excess occurs only at isolated points? | [Full-band implication](ArcTrigger.lean) and [proof guide](Points.md) |
| What is the estimate for ordinary weighted primes? | [Uniform estimate](ArcUniform.lean), [band statement](ArcBands.lean), [interval statement](ArcPrime.lean) |
| Where are the printed Lean types? | [Combined type inventory](ArcIndex.log) and [analytic conclusion](OrbDownstream.log) |
| How far does the further written proof go? | [Sharp intervals](Sharp.md) |
| Which papers and historical sources are involved? | [Provenance guide](Sources.md) and [origin hashes](evidence/origins.tsv) |

## Baseline replay

The separate [Lean replay](Replay.log), [live audit](Audit.log), and [archived receipt check](Portable.log) agree. The result is relative to the existing Lean 4.37.0, Mathlib and shared project build. These are local checks. This folder does not claim a new clean build of every upstream source.

| Scope | Result |
|---|---:|
| Private proof modules | 99 |
| Shared project modules | 2,388 |
| Distinct project declarations | 72,612 |
| Safe declarations covered | 72,462 |
| Of those, declarations already in the shared upstream environment | 28 |
| Partial or unsafe compiler entries excluded by Lean replay | 150 |
| Unique local declarations / safe local declarations | 2,088 / 2,070 |
| Printed axiom reports, repetitions included | 349 |
| Selected dependency closures checked | 52 |
| Shared source and artifact digests | 12,572 |

The replay imported 11,701 upstream modules, including the Lean and Mathlib environment. The private modules contributed 2,090 entries before deduplication. In the full project there were 304 repeated theorem entries. All repeated types matched. Four repeated entries for generated equation theorems differed in declaration data. The [repeat log](evidence/repeats.tsv) records both owners, type agreement, declaration agreement and theorem status. One representative per name is used in the combined replay. The four differences concern the degree, mass and leaf count equations for historical clock expressions.

The [axiom log](evidence/axioms.tsv) contains only `propext`, `Classical.choice` and `Quot.sound` or subsets. No skipped compiler entry occurs in a checked root's dependency closure. The [closure table](evidence/closures.tsv) counts reachable modules, declarations and local declarations for each selected root. Each row of [graph.tsv](evidence/graph.tsv) records module, constant, theorem flag, skip flag and comma-separated outgoing row numbers, with rows numbered from zero. The graph follows constants used by values and types within the project. Lean and Mathlib form its upstream boundary.

### Dependencies that matter

- `Windows.direct_joint` reaches 18,516 project declarations in 835 modules. It uses the graded interpolation and the signed fixed-display argument. It constructs a price bound on a joint final copy for every deterministic function of the lane tuple.
- `Cylinders.paid` reaches 18,803 declarations in 839 modules, including the actual last-mask formulas and the price equality for the pair. The separate `Cylinders.only277` and `Cylinders.both277139` calls then use the earlier partial-price criterion.
- `Varying.intervals` reaches 18,664 declarations in 855 modules. Its route through isolated high points and the uniform scale estimate avoids the older no-excess application, the downstream control statement and both final ERH conclusions.
- `Cylinders.statement` reaches 38,974 declarations in 2,013 modules. This is the downstream project result using the new arithmetic application and the historical analytic route. Its statement concerns the pole-removed Dedekind zeta function.

The [audit program](Audit.py) names the required and excluded dependencies. In particular the baseline import set excludes `RootedComparison`, `RootedERH`, `AxisBarrier`, and the historical final extraction and amplification modules. No selected closure uses the auxiliary prime selector. The fixed digit prime, estimates for split primes, the historical tensor price and transfer theory, and the expensive display machinery remain. This establishes a scoped dependency statement. It does not establish independence from the imported mathematics.

## Reproduction

For the archived receipt check, use Python 3.11 or later in the extracted folder. No third-party Python modules are needed. This checks the internal evidence, including source, local direct input and log hashes. It cannot run the kernel without the pinned store.

~~~powershell
python -X utf8 -B .\Audit.py
python -X utf8 -B .\Audit.py --trace Cylinders.paid
python -X utf8 -B .\Audit.py --trace Varying.intervals
~~~

For a local verification with compiled objects use the canonical path in the existing ERH workspace. These commands use the shared single-job guard, the pinned compiler and the package paths from the stable manifest. The ordinary check reuses matching receipts. The kernel run replays the project together even when all receipts match. To force recompilation of private sources, add `-Rebuild` to the check. It takes substantially longer.

~~~powershell
Set-Location "$HOME/ERH-Local"
$dir = "work/orb-arithmetic27"
$py = "$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe"
& "$dir/Check.ps1" -Kernel
& $py -X utf8 -B "$dir/Pins.py"
& $py -X utf8 -B "$dir/Audit.py" --live
~~~

[Pins.py](Pins.py) checks the [import list](evidence/modules.tsv) against the verified shared map in `L37/day19/unified20/verified5214.json`. The [source and object manifest](evidence/upstream.tsv) and [pinned map digest](evidence/pin.sha256) identify that comparison. The shared source for `Discriminant23FactorialSplitMask` differs at one line ending. The matching LF copy was checked along with the normalized text of the shared source. No shared file was changed.

Private compiled objects and temporary typesetting files are omitted from the portable archive. [The TeX source](Prime-Orb-Arithmetic.tex) accompanies the PDF. Links into the parent workspace are local references. All other pages in this folder can be read directly.
