# Sextic root-window proofs on Lean 4.35

The four isolated modules contain the original marked-volume results, the
bridge from exact sextic area to the critical-line criterion, the resulting
marked-volume implication and excess bound, and the specialization to the
recovered Mellin root marks. The recorded Windows run compiled and independently
kernel-replayed each module. The eleven named `#print axioms` reports list
`propext`, `Classical.choice`, and `Quot.sound`.

The volume, analytic bridge, and terminal use exact declaration bytes from
archive commit `2636a3adecd9f8a2f4802e239291e1aa0fd47dc6`. Their import headers
reference the owners of the declarations each slice actually uses. The Mellin
specialization keeps its prepared declaration body and points its import to the
terminal scope. The retained archive blocks, prepared original Mellin text,
effective sources, and receipt identities are recorded in `plan.json`.

Keep these four modules in their own object directory. The archived full
`SexticRootWindow` owns several of the same declarations. The previously
published `verification/stable-prime-horn-all-ranks` package supplies the checked
arithmetic and exact-reading scope. The terminal imports the actual checked
`Discriminant23PrimeAreaClosure` and `CompactDirichletFieldLink` declarations.

## Inspect the sources and named proof evidence

From a checkout with the pinned history available, run the check with Python
3.12 or later. This reads the archive declarations and supplier plan, then checks
the source, dependency, kernel and named axiom evidence without starting Lean.

```text
python verification/stable-sextic-root-window/replay.py check
```

The logs in `windows-receipts` preserve the two original build failures.
`SexticRootWindowTerminal` and `StableSexticRootReading` each raised a typed Lean
memory exception at 3,500 MiB. Each then built and kernel-replayed at 5,500 MiB
after the gate measured at least 12 GiB of available RAM and 14 GiB of commit
headroom. The accepted source bytes and dependency checkpoints are shared by the
initial and recovered attempts.

## Replay the four scopes against the checked Windows inputs

Use the official Windows Lean 4.35.0 release, the pinned Lake package cache, and
the six retained project object trees. `check-objects` takes the six `--owner`
arguments below and checks the entire object families, their shared bytes, and
all 22 published Prime Horn area modules before any use. The object roots must
carry the established Windows bytes. The replay expects six input roles.

| Role | Checked input |
| --- | --- |
| `area` | Prime Horn all-ranks area closure, including the 22 published slices |
| `analytic` | Discriminant −23 split-band frontier with `Discriminant23PrimeAreaClosure` |
| `compact-link` | `CompactDirichletFieldStatements` and `CompactDirichletFieldLink` |
| `compact-dirichlet` | GRH compact source closure at `72fead102f663d5c7a407964a13dc0cf9d977207`, including `ERH.StableCompactDirichlet` |
| `cylinder` | Cylinder core ending at `SuperZeta.CylinderWindowStability` |
| `mellin` | Mellin root-shell scope ending at `SuperZeta.MellinCylinderShell` |

The original Lean lookup order is recorded in `plan.json`. The Mellin tree
supplies the first `SuperZeta` namespace directory and contains the matching
cylinder object family as well as the full Mellin shell.

Pass `--project` as a checkout with the same nine pinned Lake dependency
packages and their compiled cache. A checkout carrying the published GRH pin
can supply this cache. The replay selects the GRH objects from the separate,
sealed `compact-dirichlet` input tree. Pass `--project` and `--lean` to
`check-objects` to verify the release and dependency identities without starting
Lean. The `replay` command builds and independently replays one module at a time
with the recorded successful caps, then saves the fresh logs and
`scoped-receipts.json` in a new working directory.

```text
python verification/stable-sextic-root-window/replay.py replay --owner area=AREA_OBJECTS --owner analytic=ANALYTIC_OBJECTS --owner compact-link=LINK_OBJECTS --owner compact-dirichlet=DIRICHLET_OBJECTS --owner cylinder=CYLINDER_OBJECTS --owner mellin=MELLIN_OBJECTS --project PINNED_PACKAGE_CACHE --lean RELEASE_LEAN_EXE --work NEW_DIRECTORY
```

The published area package provides its own cold source replay. A cold replay of
the combined six-supplier graph on Linux remains untested. It requires a fresh
compatible object graph for the compact, analytic and spectral inputs and a
coherence check with the separately built area package. The original Windows
receipts and the warm object seals cover the graph used for these four proofs.

[The fresh Windows wrapper receipt](fresh-windows-replay.json) records all four module replays with the published search order. Each resulting object, build log and kernel log matched the original accepted bytes.
