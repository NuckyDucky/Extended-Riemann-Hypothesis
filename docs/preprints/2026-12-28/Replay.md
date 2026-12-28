# A common replay for the four price proofs

[Actions run 52366601589](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52366601589) · [Source revision 468dd6c](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/468dd6c006697d3013a9e5af23b061b82be9ebf1) · [Receipt](Replay.json) · [Graph extension](ReplayDelta.tsv) · [Checker](CheckReplay.py)

The first joint run finished all six jobs successfully. I used this **488-target** result to compare the four proofs in [the exit interviews](Exit.md). It predates the seven added [width targets](Width.md). The [loaded audit](Obstruction.md) records a separate earlier check with different imports.

## Which results were checked together?

| Scope | Result |
|---|---|
| [Fresh baseline](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52366601589/job/161998905138) | The 13 recorded logs match the archived logs after line-ending normalization. The final baseline contains the 278 earlier targets. |
| [Joined replay](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52366601589/job/161998905350) | All 278 earlier and 210 comparison targets checked in the same environment, with all eight replacements installed. |
| Lean 4.37.0 kernel | 3,078 modules and 80,595 eligible declarations, including 29 already present upstream. |
| Transitive dependency walk | 43,867 project names. The separate library walk reached 136,883 names from 18,906 starting references. Zero missing and zero rejected. |
| Axioms in the library walk | `propext`, `Classical.choice`, `Quot.sound`. |

The project walk and the kernel replay generated matching exports of modules, imports, declarations, resident names and repeated names. The 488 roots were the specific targets selected for the transitive walk. The kernel processed a larger collection of declarations. The eight replacements and their earlier suppliers are named in the [receipt](Replay.json).

## What exactly is counted?

The project comparison stops before counting or expanding the 29 declarations already loaded upstream. For every other visited name it follows references in both the declared type and the value. I count a name once and classify it by the module that supplied it. A Tensor owner begins with `OAI.NumberTheory.Transcendence.Tensor.`, including the trailing dot. These counts mix definitions, theorems, fields, constructors and generated helpers.

The graph stores 80,745 rows, including 150 rows excluded from the eligible set. The latter cannot enter a checked target walk. To compare this export to the baseline I indexed rows by declaration name and sorted each list of outgoing references. All 80,047 original rows agree under that normalization. Only 698 new rows were needed. The [extension](ReplayDelta.tsv) gives the new indices, owner, name, theorem and safety flags, full references and type references. A dash means an empty list. The [receipt](Replay.json) contains digests for both the exact hosted export and its normalized form.

## Why the earlier audit reports 5,153

In the loaded group `DirectProbe`, the unrestricted walk on `Direct.pair` reaches 5,153 names attributed to Tensor modules. Applying the same formula to both sides of the joined comparison gives 5,138 for that pair. In the two **sets of names counted as Tensor**, 5,137 names are shared, 16 occur only under the loaded convention and one only under the joined convention.

| Difference | Effect on the count going from loaded to joined |
|---|---:|
| Thirteen private names in `SeparatorNumeric` are absent from the joined graph. | −13 |
| `Graded.Numeric.assemblyStep` and `Flat.width.eq_1` belong to `OrbNumeric` and `OrbPriceScale` in the joined graph. | −2 |
| `AddMonoidHom.mk.congr_simp` is resident upstream and the joined walk stops there. | −1 |
| `Crossing.Term.contract.eq_1` is counted under `Diagonal.PatchUncross` only in the joined Tensor set. | +1 |

The strongest cross-check is independent of that shift. The loaded [supplier table](Producer.tsv) gives $4{,}474-4{,}362=112$. The joined proof gives $4{,}460-4{,}348=112$. Comparing the full names gives **the same set of 112**. The [checker](CheckExits.py) verifies equality by name. Subtracting a loaded total from an archived total would mix two conventions.

## How to check the published evidence

Run the following commands from this directory in a checkout with Python 3.11 or later. They do not require Lean or a network connection.

```sh
python3 -I -B CheckReplay.py
python3 -I -B CheckExits.py --entries
python3 -I -B CheckExits.py --width
```

The first command reconstructs the graph, verifies its digest, checks the 13 baseline log digests and the 210 source bindings and checks the reported project counts. If the original joined artifact is available, pass `--archive orb-extras-1.zip` with the exact file from run 52366601589, artifact 18085840838. This also checks the archive digest, original graph, kernel target list, walk, library summary and each comparison record. It reads the archive without extracting executable files. Pass `--baseline-archive orb-check-1.zip` with artifact 18084599507 to verify the fresh baseline archive in the same invocation.

GitHub retains the large artifacts for a limited time. The compact graph and ledgers remain in this directory. The [branch workflow](../../../.github/workflows/prime-orb.yml) performs the separate operation of compiling Lean, replaying the declarations and walking external dependencies. See [the source guide](../../../verification/liu-cylinder/research/prime-orb/README.md) for the inputs. The later [495-target width replay](Width.md) and [530-target energy comparison](Energy.md) retain the first 488 targets. Each has its own graph extension and separate evidence.
