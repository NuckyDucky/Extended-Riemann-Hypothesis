# Joint31 input audit

The two rejected libraries are **entries 2 and 3** of the original 15-entry joint/Libs.json list. The original workflow is preserved in [JointInputsBefore.json](JointInputsBefore.json). The capture matched the list exactly before the proposed recheck. The archived receipt SHA256 is 902bf6b2917f75fa3e72435b5917e5d953aaf7d900f9a302f9edf7fabf088bd1.

* Entry 2 is the three-file artifact path from [Cube31-Link.json](../cube/Cube31-Link.json), beginning 265cc2ba. It contains CubeBase31, Cube31 and Mixture31.
* Entry 3 is the three-file artifact path from [SignedLink.json](../delete/SignedLink.json), beginning cebee5c0. It contains Deletion31, FreeMask31 and SignedDeletion31.

Both are build receipts. Neither matches an issued loaded library, and a three-module directory cannot qualify for the single-module fallback. I called the engine's adapters.project_inputs.inputs separately for all 15 roots with SQLite mode=ro and query_only enabled. Each of these two entries independently raised “Unregistered catalogue input library”. Entry 1 passed loaded_module_family, entries 4–6 and 12 passed identical_library. The remaining roots were outside this classifier and did not raise this error. See [per-root results](JointInputsOld.json).

## Producer pins and order

I followed the module-specific project_libs rule in [Projects.md](../../lean-research-engine/Projects.md). [JointInputsPins.json](JointInputsPins.json) holds five separate Link-Proof results using the revision in review/SharpWorkflow2.json or matrix/{cube,delete,mass}-latest.json. The command for each module was

```powershell
& ../lean-research-engine/Link-Proof.ps1 -Project $w.project -Module $m -Revision $w.loaded.revision
```

[JointInputs.json](JointInputs.json) orders the four loaded overlays as Sharp31, Cube31 including Mixture31, SignedDeletion31, Mass31, followed by the common unified20/lib. This preserves the order within every selected group. All four catalogue roots pass identical_library. The unified library is the common package root supplied by the linker.

| Import | Old position | New position | Object SHA256 |
| --- | ---: | ---: | --- |
| Sharp31 | 1 | 1 | 58695bdc9af224a9af5492940a08190a65bb673044bd860ada68b3e62a380116 |
| Cube31 | 2 | 2 | 2ebb1ce9686991be6a13ba5e3b7f5286ec23aa3cbf0178b486ce5f85fa4239c6 |
| Mixture31 | 2 | 2 | 9073b84efc978b9179ffa5afd2e863b49b1683432dbf71e1e5f8f273393906f7 |
| SignedDeletion31 | 3 | 3 | 94f89c00be59db71a6ff5f749cbbd09b6f8d6342477d69a07a04ed2925cdb16c |
| Mass31 | 13 | 4 | 50b836e7120af7527689eaaebb92b42b3b1d3b413f14d274f8cc1c743c0d5446 |

The old and new first-resolved files and the loaded manifest agree on every digest. The first four are also the same physical file. Mass31 is byte-identical in a separate file. Across the producer overlays all 125 distinct files match the old first-resolved hashes and no overlapping manifests conflict. The check covers those overlays, not every unrelated file in unified20. [Evidence](JointInputsEvidence.json) and [read-only classifier and file checker](JointInputsCheck.py) retain the exact revisions and per-file results.

## Consumer action

Only joint/Joint31.lean needs a new shared check to bind the loaded input groups to its capture. The four producer groups already have loaded revisions. No source edit, producer rebuild or registry edit is indicated. From the ERH-Local root the command for the lead is

```powershell
$libs = Get-Content work/ellipse-research31/matrix/JointInputs.json -Raw | ConvertFrom-Json
& ./L37/Check-SharedLean.ps1 -Source work/ellipse-research31/joint/Joint31.lean -ProjectLib $libs
```

Then verify that the new receipt lists those five paths and rerun the pinned workflow and full graph checks for joint-6e9a2111cc, Joint31, E31.squarefree_bound and the other Joint31 targets. The present input audit did not perform a Lean build or certify a new consumer graph.
