# Theta workflow timeout repair — source and checkpoint review

Prepared for publication; no Lean was executed locally and no GitHub state was changed by this agent.

## Observed result of run 47620596036

The AbstractCharacter stage was accepted before the later timeout. Its exact type/axiom audit and independent object replay both completed. Its receipt must remain a historical accepted result, not be described as an untested bridge.

The Discriminant23Character stage exhausted the old 80-minute outer limit while compiling `ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceCyclotomicFrobeniusLift`. The concrete new theorem had not reached its own compilation. The archive contains 850 completed records; the interrupted module is absent from those records. This is evidence of a bounded dependency build stopping, not evidence of a failed mathematical statement.

## New execution and acceptance boundaries

- Two independent matrix jobs: **Abstract character** and **Discriminant-23 character**, with `fail-fast: false`.
- Abstract: 25-minute job cap, 20-minute outer process cap, 900-second soft budget with 180 seconds reserved for final checks.
- Concrete: 90-minute job cap, 75-minute outer process cap, 4,200-second soft budget with 600 seconds reserved for final checks.
- Concrete requires an authenticated retained checkpoint unless explicitly dispatched with `allow_fresh_concrete=true`.
- Running jobs are not automatically cancelled by a later push (`cancel-in-progress: false`). Later runs queue; completed work can be packaged before handoff.
- Both diagnostics and completed-dependency bundles are retained for 30 days after success or failure. New bundles never contain an acceptance receipt as a substitute for a theorem check.
- Each job accepts only its selected stage. The manifest states that the unselected stage was not evaluated by that job.
- New adapter objects are always rebuilt. Exact statement printing, the standard-three-axiom gate, and independent replay of the selected exact root object remain fresh requirements.
- The runner uses the shared pinned source setup and serial compiler/checker methods. It does not invoke the full spectral or Hu proof pipelines; unexpected global proof roots are rejected.

## Checkpoint authentication and reuse

Automatic selection accepts completed runs only from the same repository, the expected workflow path, the expected branch, and a `push` or `workflow_dispatch` event. Fork head repositories and pull-request events are rejected. The historical bootstrap additionally has a fixed artifact ID, run ID, branch and ZIP digest.

GitHub's artifact digest authenticates the outer ZIP. For newly produced checkpoints, the inner dependency ZIP is also checked against its authenticated sidecar hash. Restoration checks compiler/source pins, pinned configuration hashes, current source bytes, exact imports, compiler options with only paths normalized, every recorded object hash, and dependency closure. It installs only completed library records from the actual current source plan.

The old checkpoint did not hash IR sidecars separately. Its fixed whole-archive digest authenticates those files. The restore helper copies sidecars only for completed eligible records, verifies their actual archive bytes, and records their individual hashes in the new records. Later checkpoints therefore hash all object and IR sidecars explicitly.

All copied records are marked `compiledInCurrentRun=false`, with their artifact/run provenance. Old replay and theorem-acceptance metadata is not used for acceptance. Unrecorded interrupted output is excluded.

## Offline checks completed

Twelve pure-Python tests passed, including modified pins, compiler identity/options, source bytes, imports, object bytes and outer ZIP hashes; incomplete transitive caches; new-bundle round trips; expired-bootstrap independence; and fork/PR/branch/workflow rejection. Python AST parsing, YAML parsing and Bash syntax checks passed. Fake objects in these tests were never loaded by Lean.

The actual historical checkpoint was independently inspected: 850 completed records, 2,508 original recorded object hashes verified, and 1,658 authenticated IR sidecars. Its completed import graph is closed.

A complete offline restore of the actual ZIP then passed using the authenticated historical source-hash/import plan as a fixture. Compiler options were independently reconstructed from the pinned project and compact-GRH Lake configurations. It restored **849 library modules, 4,165 object/IR files**, leaving **110 pending modules** in the 959-module concrete plan because the already accepted new abstract adapter is deliberately rebuilt. No old target receipt or new adapter object was restored.

The historical archive does not contain every dependency's source bytes. The offline recorded-plan fixture therefore does not certify their comparison with a new checkout. That check remains mandatory in the actual GitHub job. The report is `diagnostics/offline-restore-report.json`; the reproducing Python script performs no Lean execution.

## Publication files

| Local file | Repository destination | SHA-256 |
|---|---|---|
| `source/checkpoint.py` | `verification/theta-character-bridge/checkpoint.py` | `0cd9a84af8ba004a0a57541fcaca5d630b259665cdec3a361ad0d046c564efe1` |
| `source/fetch_checkpoint.py` | `verification/theta-character-bridge/fetch_checkpoint.py` | `fb908f6d1e8ded2570a11e21ca6fdf15267938f58399aee709367e26dfc6794e` |
| `source/run_audit.py` | `verification/theta-character-bridge/run_audit.py` | `e28189f46559700f2f62011329710ce051c51e00a5d3360188410fb02323302f` |
| `tests/test_checkpoint.py` | `verification/theta-character-bridge/tests/test_checkpoint.py` | `8be90ce5073b37050ba6fbbfed3f0a7ca672976b1c1045b9430d037795b44231` |
| `theta-character-bridge.yml` | `.github/workflows/theta-character-bridge.yml` | `0e697ebaabdbdfeb9d04d167a8e890a476b52e65dcfcc8db7ce6047499f93534` |

No Lean theorem source or shared builder was modified. Actual resumed compilation and fresh kernel acceptance remain pending execution on GitHub.
