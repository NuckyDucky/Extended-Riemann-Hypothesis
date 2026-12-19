# Working on the Lean proofs

Read [the 4.37 verification guide](verification/lean437/README.md) before building. Share these instructions with every worker that runs Lean.

* Reuse one pinned compiler and one prepared package root for all worktrees on a machine. Check the toolchain and manifest first. Run the checker with `--plan` before compiling a new scope.
* Use `--package-root` with the existing shared directory. The `--prepare` option is for a genuinely new store. Avoid per-agent downloads, cache extraction, Lake updates and full dependency builds.
* If the local ERH workspace has `~/ERH-Local/L37/Check-SharedLean.ps1`, run its preflight and follow the local queue instructions in `~/ERH-Local/AGENTS.md`. The prepared root there is `~/ERH-Local/L37/stable`. A failed preflight warrants checking the pins and the existing artifacts before preparing anything else.
* Prefer direct import paths. Use same-volume hardlinks only when an additional path to a verified immutable file is necessary. Check the source, compiler and dependency hashes first. Every hardlink shares the same bytes. Keep mutable sources, build destinations and logs private to the job.
* Use only artifacts appropriate for the selected toolchain. Keep historical replays isolated. Do not commit build trees, local package copies or caches.

## Independent cylinder proofs

Keep the historical finite-grid proof separate from the independent approach to Liu's question. Inspect the hypotheses as well as the axioms. The [dependency review](verification/liu-cylinder/independence/README.md) records the selected claims, statements, sources and transitive dependencies. If one of those sources changes, review the affected proof paths before refreshing its record. Keep the signed-list estimate explicit until there is an independent proof.
