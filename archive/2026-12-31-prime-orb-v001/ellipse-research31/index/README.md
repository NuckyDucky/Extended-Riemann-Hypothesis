# Lean verification index

**76 distinct current modules** across 80 source paths. The current modules contain **1,201 explicit source declarations**, including **923 theorems**. There are **719 axiom reports** after taking one check per current source hash. See the [complete records](Index.json), [log inventory](Logs.md) and [reproduction script](Verify.py).

## Reading the counts

* The current path count includes identical copies. Taking the latest check per path gives 752 reports. Equal source SHA256 values count once in the module table. Each producer path and each recheck retains its own log and receipt.
* The table counts declarations in their source context. The 1,201 declarations contain 1051 distinct written qualified names. A repeated name can have different assumptions or definitions in separate modules. Private names here are source names.
* The 719 reports cover 663 distinct written names. Local reports include 716 theorems and 1 definition. Steps31 also prints 2 results from Geometry31.
* Of 484 declarations without a separate local report, 207 are theorems and 5 are lemmas. In total, 92 of those 212 proofs are private. The theorem count in the table excludes declarations written with the lemma keyword.
* Including 5 archived source versions and all repeated checks gives 86 captures and 819 matching reports. 62 failed logs contributed zero to those totals. Matched logs contained 54 warnings.
* Unresolved evidence items in this run total 0. The output excludes openai/pin.

## Current modules

Each module link opens its multiline statements, local context, import links, producer checks and object hashes. The JSON also records ordered library paths and currently resolved direct import hashes.

| Module | Source declarations | Theorems | Reports | Producer logs |
| --- | ---: | ---: | ---: | --- |
| [ActualGao31](modules/ActualGao31.md) | 17 | 14 | 14 | [gao-q/compile2.log](../gao-q/compile2.log) |
| [Alt31](modules/Alt31.md) | 26 | 14 | 7 | [concave/Check3.log](../concave/Check3.log) |
| [Annulus31](modules/Annulus31.md) | 5 | 4 | 4 | [review-session/growing/mean/Ann1.log](../review-session/growing/mean/Ann1.log) |
| [AreaCube31](modules/AreaCube31.md) | 2 | 2 | 2 | [tools/area-memory/Cube1.log](../tools/area-memory/Cube1.log) |
| [AreaMatch31](modules/AreaMatch31.md) | 16 | 16 | 16 | [tools/area-match/Check4.log](../tools/area-match/Check4.log) |
| [AreaMemory31](modules/AreaMemory31.md) | 12 | 11 | 11 | [tools/area-memory/Check1.log](../tools/area-memory/Check1.log) |
| [AreaTags31](modules/AreaTags31.md) | 2 | 2 | 2 | [tools/area-memory/Tags1.log](../tools/area-memory/Tags1.log) |
| [Blend31](modules/Blend31.md) | 17 | 11 | 11 | [review-session/growing/blend/Check2.log](../review-session/growing/blend/Check2.log) |
| [Box31](modules/Box31.md) | 24 | 19 | 10 | [harmonic/Check-3.log](../harmonic/Check-3.log) |
| [Calibration31](modules/Calibration31.md) | 17 | 12 | 12 | [review-session/growing/calibration/Check2.log](../review-session/growing/calibration/Check2.log) |
| [CircleMean31](modules/CircleMean31.md) | 7 | 7 | 7 | [review-session/growing/circle/Check3.log](../review-session/growing/circle/Check3.log) |
| [Cube31](modules/Cube31.md) | 9 | 7 | 6 | [cube/Full2.log](../cube/Full2.log) |
| [CubeBase31](modules/CubeBase31.md) | 24 | 21 | 10 | [basecube/Replay.log](../basecube/Replay.log) · [cube/Base2.log](../cube/Base2.log) |
| [CubeRead31](modules/CubeRead31.md) | 9 | 8 | 8 | [tools/area-all/Check2.log](../tools/area-all/Check2.log) |
| [Cumulative31](modules/Cumulative31.md) | 6 | 5 | 5 | [review-session/growing/mean/Cum2.log](../review-session/growing/mean/Cum2.log) |
| [DelaySign31](modules/DelaySign31.md) | 13 | 10 | 10 | [gao/delay2.log](../gao/delay2.log) |
| [Deletion31](modules/Deletion31.md) | 20 | 15 | 9 | [basedelete/Check.log](../basedelete/Check.log) · [basemask/Check.log](../basemask/Check.log) · [delete/Check3.log](../delete/Check3.log) |
| [Diagonal31](modules/Diagonal31.md) | 42 | 28 | 18 | [rows/diagonal/Check3.log](../rows/diagonal/Check3.log) |
| [DirectDescent31](modules/DirectDescent31.md) | 30 | 25 | 10 | [rows/val/direct/Check2.log](../rows/val/direct/Check2.log) |
| [DiskSeries31](modules/DiskSeries31.md) | 10 | 7 | 7 | [review-session/growing/mean/Check1.log](../review-session/growing/mean/Check1.log) |
| [DivisorPair31](modules/DivisorPair31.md) | 13 | 13 | 13 | [tools/area-lean/DivisorPair31-3.log](../tools/area-lean/DivisorPair31-3.log) |
| [Double31](modules/Double31.md) | 20 | 18 | 18 | [double/Check2.log](../double/Check2.log) |
| [Eps31](modules/Eps31.md) | 19 | 12 | 11 | [eps/Check3.log](../eps/Check3.log) |
| [Exclusive31](modules/Exclusive31.md) | 24 | 19 | 17 | [exclusive/Check2.log](../exclusive/Check2.log) |
| [Families31](modules/Families31.md) | 26 | 26 | 10 | [double/Families2.log](../double/Families2.log) |
| [Finite31](modules/Finite31.md) | 36 | 20 | 9 | [finite/check3.log](../finite/check3.log) |
| [Fold31](modules/Fold31.md) | 32 | 23 | 23 | [fold/Check2.log](../fold/Check2.log) |
| [FoldRead31](modules/FoldRead31.md) | 12 | 8 | 8 | [fold-read/Check1.log](../fold-read/Check1.log) |
| [Forced31](modules/Forced31.md) | 15 | 13 | 7 | [rows/val/Check2.log](../rows/val/Check2.log) |
| [FreeMask31](modules/FreeMask31.md) | 6 | 5 | 5 | [basemask/Mask.log](../basemask/Mask.log) · [delete/Mask3.log](../delete/Mask3.log) |
| [Gain31](modules/Gain31.md) | 12 | 10 | 10 | [review-session/gain/Check2.log](../review-session/gain/Check2.log) |
| [GaoParity31](modules/GaoParity31.md) | 14 | 6 | 6 | [gao/check1.log](../gao/check1.log) |
| [GaoRational31](modules/GaoRational31.md) | 19 | 13 | 11 | [gao-rational/compile3.log](../gao-rational/compile3.log) |
| [Geo31](modules/Geo31.md) | 13 | 8 | 4 | [concave/GeoCheck2.log](../concave/GeoCheck2.log) |
| [Geometry31](modules/Geometry31.md) | 10 | 8 | 4 | [exclusive/steps/Geo2.log](../exclusive/steps/Geo2.log) |
| [Growing31](modules/Growing31.md) | 12 | 9 | 9 | [review-session/growing/lean/Check3.log](../review-session/growing/lean/Check3.log) |
| [Join31](modules/Join31.md) | 6 | 6 | 6 | [review-session/growing/join/Check1.log](../review-session/growing/join/Check1.log) |
| [Joint31](modules/Joint31.md) | 11 | 10 | 10 | [joint/CheckPinned.log](../joint/CheckPinned.log) · [joint/Check1.log](../joint/Check1.log) |
| [LastTag31](modules/LastTag31.md) | 8 | 7 | 7 | [review-session/last-tag/Check2.log](../review-session/last-tag/Check2.log) |
| [Layers31](modules/Layers31.md) | 11 | 9 | 8 | [layers/Check2.log](../layers/Check2.log) |
| [LocalOrders31](modules/LocalOrders31.md) | 38 | 24 | 21 | [gao-weight/compile3.log](../gao-weight/compile3.log) |
| [Lost31](modules/Lost31.md) | 12 | 7 | 7 | [review-session/growing/lost/Check1.log](../review-session/growing/lost/Check1.log) |
| [Mass31](modules/Mass31.md) | 12 | 11 | 11 | [mass/Check2.log](../mass/Check2.log) |
| [Means31](modules/Means31.md) | 16 | 13 | 7 | [crt/Check2.log](../crt/Check2.log) |
| [Measurement31](modules/Measurement31.md) | 12 | 7 | 7 | [review-session/growing/measurement/Check1.log](../review-session/growing/measurement/Check1.log) |
| [Mixture31](modules/Mixture31.md) | 9 | 8 | 7 | [cube/Mix1.log](../cube/Mix1.log) |
| [NarrowFork31](modules/NarrowFork31.md) | 13 | 12 | 8 | [rows/val/narrow/Check1.log](../rows/val/narrow/Check1.log) |
| [Observed31](modules/Observed31.md) | 5 | 4 | 4 | [review-session/growing/mean/Obs1.log](../review-session/growing/mean/Obs1.log) |
| [Orbit31](modules/Orbit31.md) | 22 | 18 | 10 | [rows/orbit/Check2.log](../rows/orbit/Check2.log) |
| [OrbitHalf31](modules/OrbitHalf31.md) | 15 | 11 | 3 | [rows/orbit/half/Check1.log](../rows/orbit/half/Check1.log) |
| [Pair31](modules/Pair31.md) | 8 | 8 | 8 | [mass/pair/Check1.log](../mass/pair/Check1.log) |
| [PairedArea31](modules/PairedArea31.md) | 23 | 17 | 17 | [tools/area-lean/PairedArea31-2.log](../tools/area-lean/PairedArea31-2.log) |
| [Perturb31](modules/Perturb31.md) | 7 | 6 | 6 | [review-session/growing/lean/Perturb2.log](../review-session/growing/lean/Perturb2.log) |
| [PowerRead31](modules/PowerRead31.md) | 15 | 13 | 13 | [tools/area-powers/Check2.log](../tools/area-powers/Check2.log) |
| [PrimeRule31](modules/PrimeRule31.md) | 11 | 10 | 6 | [rows/val/three/Check1.log](../rows/val/three/Check1.log) |
| [Primitive31](modules/Primitive31.md) | 13 | 11 | 6 | [rows/val/primitive/Check1.log](../rows/val/primitive/Check1.log) |
| [Principal31](modules/Principal31.md) | 5 | 4 | 4 | [principal/Check2.log](../principal/Check2.log) |
| [Radial31](modules/Radial31.md) | 15 | 7 | 7 | [review-session/growing/radial/Check1.log](../review-session/growing/radial/Check1.log) |
| [RadialContinuous31](modules/RadialContinuous31.md) | 4 | 4 | 4 | [review-session/growing/radial/Cont1.log](../review-session/growing/radial/Cont1.log) |
| [Round31](modules/Round31.md) | 14 | 12 | 7 | [interval/Check2.log](../interval/Check2.log) |
| [RowClosure31](modules/RowClosure31.md) | 25 | 20 | 20 | [tools/area-closure/Check3.log](../tools/area-closure/Check3.log) |
| [Rows31](modules/Rows31.md) | 18 | 12 | 7 | [rows/Check2.log](../rows/Check2.log) |
| [SecondProduct31](modules/SecondProduct31.md) | 16 | 14 | 13 | [tools/area-product/Check1.log](../tools/area-product/Check1.log) |
| [SexticBridge31](modules/SexticBridge31.md) | 15 | 11 | 10 | [gao-link/compile2.log](../gao-link/compile2.log) |
| [Sharp31](modules/Sharp31.md) | 129 | 95 | 59 | [core/Check2.log](../core/Check2.log) |
| [SharpEquality31](modules/SharpEquality31.md) | 3 | 3 | 2 | [rows/equality/Check2.log](../rows/equality/Check2.log) |
| [Signed31](modules/Signed31.md) | 12 | 8 | 6 | [signed/Check2.log](../signed/Check2.log) |
| [SignedDeletion31](modules/SignedDeletion31.md) | 4 | 4 | 4 | [delete/Signed2.log](../delete/Signed2.log) |
| [Start31](modules/Start31.md) | 10 | 8 | 8 | [exclusive/steps/A4.log](../exclusive/steps/A4.log) |
| [Steps31](modules/Steps31.md) | 11 | 9 | 10 | [exclusive/steps/Check1.log](../exclusive/steps/Check1.log) |
| [Tao31](modules/Tao31.md) | 21 | 16 | 7 | [tao/Check2.log](../tao/Check2.log) |
| [TiltRead31](modules/TiltRead31.md) | 18 | 14 | 14 | [tools/area-lean/TiltRead31-2.log](../tools/area-lean/TiltRead31-2.log) |
| [Unified31](modules/Unified31.md) | 8 | 6 | 6 | [review-session/growing/unified/Check1.log](../review-session/growing/unified/Check1.log) |
| [Unique31](modules/Unique31.md) | 8 | 8 | 8 | [review-session/growing/unique/Check1.log](../review-session/growing/unique/Check1.log) |
| [UnitDisk31](modules/UnitDisk31.md) | 5 | 5 | 5 | [review-session/growing/unified/Disk1.log](../review-session/growing/unified/Disk1.log) |
| [ValWitness31](modules/ValWitness31.md) | 2 | 2 | 2 | [mass/witness/Check3.log](../mass/witness/Check3.log) |

## Earlier successful sources

These entries use archived bytes identified by the receipt. They are excluded from current results.

| Module | Source declarations | Theorems | Reports | Producer logs |
| --- | ---: | ---: | ---: | --- |
| [ActualGao31](modules/ActualGao31-1e8e8016bf66.md) | 15 | 12 | 11 | [gao-q/compile1.log](../gao-q/compile1.log) |
| [GaoRational31](modules/GaoRational31-9dec1d61b9ea.md) | 16 | 10 | 8 | [gao-rational/compile2.log](../gao-rational/compile2.log) |
| [LocalOrders31](modules/LocalOrders31-467810af856e.md) | 30 | 20 | 18 | [gao-weight/compile2.log](../gao-weight/compile2.log) |
| [PowerRead31](modules/PowerRead31-5f6aeff9fc23.md) | 11 | 9 | 9 | [tools/area-powers/Check1.log](../tools/area-powers/Check1.log) |
| [RowClosure31](modules/RowClosure31-6f4fb52e0a53.md) | 14 | 11 | 11 | [tools/area-closure/Check1.log](../tools/area-closure/Check1.log) |

## Earlier draft with incomplete evidence

The [first Perturb31 log](../review-session/growing/lean/Perturb1.log) has a separate capture and matching object hash. Its source bytes are unavailable in the archive, and the log prints Energy three times. Those six lines are excluded from all matched totals. The [final check](../review-session/growing/lean/Perturb2.log) prints each of the six theorem names separately. The JSON preserves the earlier receipt and object under `limited_evidence`.

## Scope of verification

The script hashes the source, receipt and every captured object. It matches each producer log by directory and ordered axiom requests, checks the reported names and axiom sets, and uses the separate library records for Joint31’s original and pinned checks. Log association is inferred from these local records. The receipt does not sign the log. The local package and project paths describe current resolution. A receipt alone cannot certify a dependency graph or an independent replay.

The declaration scanner covers explicit top-level commands in this collection. It retains section variables, local notation, structures, inductive data and definitions. It excludes proof bodies, generated names and tactic-local declarations. The displayed types are source signatures before elaboration.

## Reproduction

From this directory in the original Windows workspace, run the following command with the local engine captures and package store available.

```powershell
& "$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe" -B -X utf8 Verify.py --check
```

Omit `--check` to regenerate this directory after a new check. The script reads local files only and never launches Lean or edits a registry.
