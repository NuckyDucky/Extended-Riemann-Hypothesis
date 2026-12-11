"""Strictly compile, audit and independently replay the count and optional sextic link."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


MODULES = {
    "Gauss23Height32Precision": 1,
    "Gauss23Height32HiValues31": 1,
    "Gauss23Height32HiValues32": 1,
    "DedekindDiscriminant23ThirtyTwoCount": 3,
}
VERSION = "Lean (version 4.35.0, x86_64-w64-windows-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)"


def hash_file(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def run(command, env, log):
    try:
        with log.open("wb") as output:
            subprocess.run(command, check=True, env=env, stdout=output, stderr=subprocess.STDOUT)
    except subprocess.CalledProcessError:
        print(log.read_text(encoding="utf-8", errors="replace"), file=sys.stderr)
        raise
    return log.read_text(encoding="utf-8").strip()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", required=True, type=Path)
    p.add_argument("--sources", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--lean", required=True, type=Path)
    p.add_argument("--lean-path-file", required=True, type=Path)
    p.add_argument("--linked-base-objects", type=Path,
                   help="also replay the sextic theorem using the linked quadratic-base objects")
    a = p.parse_args()
    repo, sources, out, lean = (x.resolve() for x in (a.repo,a.sources,a.out,a.lean))
    out.mkdir()
    env = {k:v for k,v in os.environ.items() if k not in {"LEAN_PATH","LEAN_SYSROOT","LEAN_SRC_PATH"}}
    supplies = a.lean_path_file.read_text(encoding="utf-8-sig").strip().split(os.pathsep)
    if str(sources) in supplies:
        supplies.remove(str(sources))
    env["LEAN_PATH"] = os.pathsep.join([str(out), *supplies])
    version = subprocess.check_output([lean, "--version"], env=env, encoding="utf-8").strip()
    if version != VERSION:
        raise RuntimeError(f"unexpected compiler {version}")
    receipt = {"compiler":version, "supplierPaths":supplies, "modules":{}}
    receipt_path = out / "receipt.json"
    replay = repo / "verification/stable-prime-horn-all-ranks/ReplayOne.lean"
    auditor = repo / "verification/ordered-mass-cylinder/verify_axioms.py"
    modules = dict(MODULES)
    if a.linked_base_objects:
        linked = a.linked_base_objects.resolve(strict=True)
        if not (linked / 'DirectAbelianScope.olean').is_file():
            raise ValueError('Linked base requires DirectAbelianScope.olean')
        modules['DedekindDiscriminant23SexticThirtyTwo'] = 2
    for mod, count in modules.items():
        if mod == 'DedekindDiscriminant23SexticThirtyTwo':
            env['LEAN_PATH'] = os.pathsep.join([str(out), str(linked), *supplies])
            receipt['linkedBaseSha256'] = hash_file(linked / 'DirectAbelianScope.olean')
        src, obj = sources / f"{mod}.lean", out / f"{mod}.olean"
        build, audit, kernel = (out / f"{mod}.{stage}.log" for stage in ("build","axioms","replay"))
        print(f"Checking {mod}", flush=True)
        common = [lean, "-j1", "-M10000", "--tstack=65536", "-DwarningAsError=true"]
        run([*common, f"--root={sources}", "-o", obj, src], env, build)
        if run([sys.executable, "-X", "utf8", auditor, src, build], env, audit) != f"AXIOM_ALLOWLIST_PASS {count}":
            raise RuntimeError(f"incorrect axiom report count for {mod}")
        replay_env = dict(env, ERH_BATCH_MODULE=mod, ERH_BATCH_OLEAN=str(obj))
        if run([*common, replay], replay_env, kernel) != f"KERNEL_REPLAY {mod}":
            raise RuntimeError(f"incorrect independent replay report for {mod}")
        receipt["modules"][mod] = {path.name:hash_file(path) for path in (src,obj,build,audit,kernel)}
        receipt_path.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
        print(f"AXIOM_ALLOWLIST_PASS {count}; KERNEL_REPLAY {mod}", flush=True)


if __name__ == "__main__":
    main()
