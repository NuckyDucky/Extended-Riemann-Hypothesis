"""Verify the height-33 extension against the already replayed height-32 objects."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys


MODULES = {
    "Gauss23Height32HiValues33": 1,
    "DedekindDiscriminant23ThirtyThreeCount": 3,
    "DedekindDiscriminant23SexticThirtyThree": 2,
    "Discriminant23CharacterFoldRefinedValue": 3,
    "Discriminant23CharacterFoldRefinedDerivative": 1,
    "Discriminant23CharacterFoldExactPanelDerivative": 1,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--sources", type=Path, default=Path(__file__).parent)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--lean-path-file", type=Path, required=True)
    parser.add_argument("--height32-objects", type=Path, required=True)
    parser.add_argument("--linked-base-objects", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--module", choices=tuple(MODULES), action="append",
                        help="run individual stages against previously verified local objects")
    args = parser.parse_args()
    repo, sources, lean, previous, linked, out = (
        path.resolve() for path in (args.repo, args.sources, args.lean, args.height32_objects,
                                    args.linked_base_objects, args.out)
    )
    out.mkdir(parents=True, exist_ok=True)
    spec = importlib.util.spec_from_file_location(
        "height32_replay", repo / "verification/height32-class-count/replay_height32.py")
    prior = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(prior)
    env = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH"}}
    suppliers = args.lean_path_file.read_text(encoding="utf-8-sig").strip().split(os.pathsep)
    env["LEAN_PATH"] = os.pathsep.join([str(out), str(previous), str(linked), *suppliers])
    ver = subprocess.check_output([lean, "--version"], env=env, encoding="utf-8").strip()
    if ver != prior.VERSION:
        raise ValueError(f"Unexpected compiler: {ver}")
    audit = repo / "verification/ordered-mass-cylinder/verify_axioms.py"
    replay = repo / "verification/stable-prime-horn-all-ranks/ReplayOne.lean"
    receipt_file = out / "receipt.json"
    if args.module and receipt_file.exists():
        receipt = json.loads(receipt_file.read_text(encoding="utf-8"))
    else:
        receipt = {"compiler": ver, "imports_sha256": {}, "modules": {}}
    for path in (previous / "Gauss23Height32Precision.olean",
                 previous / "Gauss23Height32HiValues32.olean",
                 previous / "DedekindDiscriminant23ThirtyTwoCount.olean",
                 linked / "DirectAbelianScope.olean"):
        receipt["imports_sha256"][path.name] = prior.hash_file(path)
    for name in ("Gauss23RightHeightError", "Discriminant23ClassMellinRefined",
                 "Discriminant23ClassMellinExactPanel"):
        filename = name + ".olean"
        search = (Path(x) / filename for x in env["LEAN_PATH"].split(os.pathsep))
        obj = next(path for path in search if path.is_file())
        receipt["imports_sha256"][filename] = prior.hash_file(obj)
    for name in args.module or MODULES:
        count = MODULES[name]
        src, obj = sources / f"{name}.lean", out / f"{name}.olean"
        build, ax, kernel = (out / f"{name}.{stage}.log" for stage in ("build", "axioms", "replay"))
        common = [lean, "-j1", "-M10000", "--tstack=65536", "-DwarningAsError=true"]
        print(f"Checking {name}", flush=True)
        prior.run([*common, f"--root={sources}", "-o", obj, src], env, build)
        ax_result = prior.run([sys.executable, "-X", "utf8", audit, src, build], env, ax)
        if ax_result != f"AXIOM_ALLOWLIST_PASS {count}":
            raise ValueError(f"{name}: {ax_result}")
        replay_env = dict(env, ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(obj))
        kernel_result = prior.run([*common, replay], replay_env, kernel)
        if kernel_result != f"KERNEL_REPLAY {name}":
            raise ValueError(f"{name}: {kernel_result}")
        receipt["modules"][name] = {
            "source_sha256_lf": hashlib.sha256(src.read_text(encoding="utf-8").encode("utf-8")).hexdigest(),
            "object_sha256": prior.hash_file(obj),
            "axioms": build.read_text(encoding="utf-8").strip().splitlines(),
            "audit": ax_result,
            "replay": kernel_result,
        }
        receipt_file.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(ax_result, kernel_result, sep="\n", flush=True)


if __name__ == "__main__":
    main()
