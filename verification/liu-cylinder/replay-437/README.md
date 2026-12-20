# Fourteen Liu entry points on Lean 4.37.0

The [fourteen files](targets.txt) are the entire Liu subset of the [historical exclusions](../../target-replay-437/outside.tsv). Each entry file is checked in full. We can isolate the parts its proof uses without rebuilding the generated discriminant-23 proofs. [Eighteen supporting files](support.json) use selected source ranges, so this result covers a smaller set of declarations than the original library.

## What the proofs say

* [`LiuCylinder.field_iff`](../LiuCylinder.lean) identifies the field test with the conjunction of the critical-line statements for the given field and for $\mathbb Q$. The line statements occur on the right of an equivalence.
* [`LiuCylinder.conclusion`](../LiuCylinder.lean) **requires** `LiuPrime.Bound`. The two directions in `criterion` relate this bound to `ExtendedRiemannHypothesis.Statement`.
* [`LiuWindows.criterion`](../LiuWindows.lean) relates the same statement to the integer matrix test over **all** finite Galois number fields in its definition.

The replay leaves the arithmetic bound open. In particular it supplies no unconditional estimate for the splitting field of $X^3-X-1$. The [cylinder research checks](../independence/README.md) have a separate dependency audit.

## Evidence

Lean [replayed 40,773 declarations](result.json) across 1,615 project and historical support modules. It recorded 18,310 public theorem entries with 18,183 distinct names. The 127 repeats had no alternative bodies. The separate matrix audit uses the same verified files.

The [joint import](coexistence.json) also loads all [126 earlier targets](../../target-replay-437/README.md) with these fourteen. There are 1,451 shared modules, with identical final source hashes and identical file identities in the local run. The combined import has 2,726 project and historical support modules and 11,701 upstream modules. The name check recorded 94,354 distinct declarations and 252 repeats. It replayed the four modules responsible for the same three alternative proof bodies seen in the 126-target check.

That gives 140 entry files loaded together, with **two separate kernel replays**, one for 126 and one for 14. The wider import includes additional historical arguments. The dependency reports below apply to the isolated Liu run only.

The [dependency report](graphs.json) follows each indicated declaration through its type and proof. The counts overlap.

| Root in `FieldTarget` | Reachable declarations | Dependency edges | Modules with reachable declarations |
| --- | ---: | ---: | ---: |
| `LiuCylinder.conclusion` | 138,914 | 4,731,498 | 4,386 |
| `LiuWindows.criterion` | 139,021 | 4,738,403 | 4,396 |

In each graph the only axiom leaves are `propext`, `Classical.choice` and `Quot.sound`. Both graphs reach 73 OpenAI support modules among 87 imported. The [checker](audit.py) compares the actual set with the [archived record](../closure.json). It rejects imports from the five excluded OpenAI families for tensors, tensor rates, prices, spectral prices and activation. It also checks the presence of the original arithmetic steps and the absence of `Recovery.matrix_obstruction`, `Recovery.control_of_matrix` and `FiniteGrid.supplied_erh`. These checks concern the named declarations and module families. They do not certify independence from every externally developed argument.

## Reproduce the checks

Use Python 3.11 or newer. Start in the repository root. For an offline source check set `OAI` to the `lean` directory of [OpenAI math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) and `LANDAU` to the `src` directory of [Deicyde at ba2a065](https://github.com/Deicyde/riemann-hypothesis/tree/ba2a065656ec7c638baa601994de3e0245ff6665/src). The checker takes 1,457 files directly from this checkout, 132 from `standalone/sources.zip`, seven from `OAI` and 19 from `LANDAU`.

```sh
D=verification/liu-cylinder/replay-437
python -B "$D/test_replay.py"
python -B "$D/build.py" --plan --openai "$OAI" --landau "$LANDAU"
```

The [source inventory](sources.tsv) is in import order. A bare module name inherits its full row from the [finite grid](../../finite-grid-437/source/sources.tsv) or [126 targets](../../target-replay-437/sources.tsv). Expanded rows record the module, origin, transformation and SHA-256 digests before and after the change, with LF line endings. Of 1,615 files, 1,394 are unchanged, 203 use existing port patches and 18 use selections. A selection lists the imports first, then one-based inclusive line ranges and explicit `open` or `end` commands. A null endpoint runs to the end of the file. The checker rejects a selection on an entry file and checks the exact transitive import set.

To rebuild on a fresh machine, put Lean 4.37.0 on `PATH` and point `PACKAGES` to the existing pinned package root. Choose a new, empty destination name that does not exist yet. On a shared machine add `--gate` with the local queue helper. The checker uses the supplied libraries directly. It does not install packages or call Lake.

```sh
python -B "$D/build.py" --out "$OUT" --package-root "$PACKAGES" \
    --openai "$OAI" --landau "$LANDAU"
python -B "$D/audit.py" "$OUT/lib/LiuCylinder.ndjson" "$OUT/matrix/LiuWindows.ndjson"
```

The build already runs the final comparison. The last command repeats only that comparison. [`LiuAudit.lean`](../LiuAudit.lean) writes the first trace. The second run changes its import, output filename and root declaration. Generated objects and raw graphs stay outside Git.

## Check that the two builds load together

The [joint checker](coexist.py) can review both source inventories without Lean. For an import test set `PREVIOUS` to the completed 126-target output and `OUT` to the completed fourteen-target output. Set `JOINT` to a new path on the same volume. The checker reuses the two verified sets of objects through hardlinks. It checks their identity and hashes and runs only the joint import and declaration comparison. Keep the linked files immutable. The original local check needed an extra path only for the two module directories present in both builds with different contents.

```sh
python -B "$D/coexist.py" --plan
python -B "$D/coexist.py" --out "$JOINT" --previous "$PREVIOUS" --recent "$OUT" \
    --package-root "$PACKAGES"
python -B "$D/coexist.py" --inspect "$JOINT"
```

`--inspect` checks the joint logs against the recorded result. The test suite uses temporary hardlink fixtures. The build and joint import accept the same `--gate` option.
