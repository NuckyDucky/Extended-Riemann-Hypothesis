"""Rebuild the transferred compact Dirichlet theorem against the field pin."""

import argparse
import os
from pathlib import Path
import sys

from replay import FIELD, HERE, MATHLIB, PIN, ROOT, Replay, get_paths, run

COMPACT = "72fead102f663d5c7a407964a13dc0cf9d977207"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="uncompressed compact-solution.ndjson")
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--imports", type=Path, required=True)
    parser.add_argument("--stage", type=Path, required=True)
    native = parser.add_mutually_exclusive_group(required=True)
    native.add_argument("--native-lib", type=Path, help="compact prerequisite objects built on the field pin")
    native.add_argument("--compact-checkout", type=Path,
                        help="compile the native prerequisites from this pinned grh-lean checkout")
    args = parser.parse_args()

    lean = args.lean.resolve()
    version = run([lean, "--version"])
    revision = run(["git", "-C", args.mathlib, "rev-parse", "HEAD"])
    if PIN not in version or revision != MATHLIB:
        raise ValueError("Lean or Mathlib differs from the field pin")
    stage = args.stage.resolve()
    if stage.exists() and any(stage.iterdir()):
        raise ValueError("Choose an empty stage for the linked proof")
    stage.mkdir(exist_ok=True, parents=True)
    libraries = get_paths(args.imports)
    if args.native_lib and not args.native_lib.is_dir():
        raise ValueError("The native compact library directory does not exist")
    if args.native_lib:
        libraries.insert(0, args.native_lib.resolve())
    sources = [HERE, FIELD, ROOT / "validation" / "alpoge-super-zeta",
               ROOT / "lean-ideal73", ROOT / "lean"]
    replay = Replay(lean, stage, libraries, sources, source_deps=True)

    export = args.export.resolve()
    public_check = run([sys.executable, HERE / "check-published-export.py", export,
                        "--lean-bin", lean.parent])
    (stage / "published-kernel.txt").write_text(public_check + "\n", encoding="utf-8")

    if args.compact_checkout:
        compact = args.compact_checkout.resolve()
        commit = run(["git", "-C", compact, "rev-parse", "HEAD"])
        if commit != COMPACT:
            raise ValueError("Compact source differs from the published revision")
        source_root = compact / "grh-compact" / "src"
        if not source_root.is_dir():
            raise ValueError("Missing grh-compact/src in the pinned checkout")
        native_replay = Replay(lean, stage, libraries, [source_root], source_deps=True)
        native_replay.flags = [lean, "-j1", "-M10000", "--tstack=400000",
                               "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                               "-DmaxSynthPendingDepth=3", "-DmaxHeartbeats=4000000"]
        imports = (HERE / "ReplayWithNativePrefix.lean").read_text(encoding="utf-8")
        compact_modules = [line.split()[-1] for line in imports.splitlines()
                           if line.startswith(("import Lib.", "import New."))]
        for name in ["Statements", *compact_modules]:
            native_replay.compile(name, required=True)

    replay.flags = [lean, "-j1", "-M21500", "-s65536", "-DwarningAsError=true"]
    for name in ("CompactDirichletInterface", "DirichletMathlibAdapters", "PortDirichletExport"):
        replay.compile(name, required=True)
    cache = stage / "compact-cache"
    run([*replay.flags, "--run", HERE / "PrepareDirichletExport.lean", export, cache], env=replay.env)
    root_audit = run([*replay.flags, "--run", HERE / "AuditPublishedRoot.lean", cache], env=replay.env)
    (stage / "published-root-axioms.txt").write_text(root_audit + "\n", encoding="utf-8")
    for key in ("DIRICHLET_ALIASES", "DIRICHLET_ALIAS_REPORT"):
        replay.env.pop(key, None)
    replay.env.update(DIRICHLET_TARGET="LFunction_eq_zero_re",
                      DIRICHLET_PROPAGATE="1", DIRICHLET_NATIVE_FIRST="0",
                      DIRICHLET_PARSED=str(cache), DIRICHLET_MODULE_NAME="CompactDirichletLinked",
                      DIRICHLET_MODULE=str(stage / "CompactDirichletLinked.olean"))
    linked = run([*replay.flags, "--root=" + str(HERE), HERE / "ReplayWithNativePrefix.lean"],
                 env=replay.env)
    if "Kernel accepted" not in linked or not (stage / "CompactDirichletLinked.olean").is_file():
        raise RuntimeError("The transfer did not produce a kernel-accepted module")
    replay.lines.extend([version, "Mathlib " + revision, linked])
    replay.kernel_replay(("CompactDirichletLinked",))
    (stage / "linked-replay.txt").write_text("\n".join(replay.lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError) as error:
        sys.exit(str(error))
